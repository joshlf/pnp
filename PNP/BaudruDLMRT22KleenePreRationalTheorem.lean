/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BaudruDLMRT22RationallyAdditiveCore
import PNP.BaudruDLMRT22ConcreteSemiringsCore
import PNP.BaudruDLMRT22CountableKleeneCore
import PNP.BaudruDLMRT22RegularLanguageSemiringCore
import PNP.BaudruDLMRT22WeightedAutomatonCore

/-!
# Kleene-Schutzenberger Theorem over Pre-Rational Monoids (Baudru et al. 2022)

Independent pure-Lean formalization of Sections 3-6 of Nicolas Baudru, Louis-Marie Dando,
Nathan Lhote, Benjamin Monmege, Pierre-Alain Reynier, and Jean-Marc Talbot, *"Weighted Automata
and Expressions over Pre-Rational Monoids"*, *CSL 2022* (`doi:10.4230/LIPIcs.CSL.2022.6`,
full version `arXiv:2110.12395v1`, `doi:10.48550/arXiv.2110.12395`).

## Contents

1. **Weighted Expressions, Unambiguity (`una`, `col`), and Repaired `Lemma 13` (`Theorem 12`, `Lemma 14-15`):**
   - Weighted expressions `WExp K M`, `una` and disjoint-index `col` translation (`IsPrefixCode`
     proof of **Lemma 15**), **Repaired Lemma 13** with explicit `F^n` summability hypothesis,
     constructive `M = (Int, +)` counterexample over `RatLang Bool` refuting the literal `Lemma 13`
     statement, and universal validity (**Theorem 12**).
2. **Glushkov Position Automaton, Kleene Equivalence (`Theorem 16`), and Repaired `Theorem 19`:**
   - Bidirectional constructive equivalence `WAutomaton <-> WExp` (**Theorem 16**) over
     `glushkovWAutomaton`, **Repaired Theorem 19** for all `k : Nat` (including `k = 0`),
     and explicit `k = 0` counterexample (`0` and `0*`).
-/

set_option autoImplicit false

namespace PNP.Baudru21

/-! ## Section 1: Weighted Expressions, Unambiguity (`una`, `col`), and Repaired Lemma 13 -/

/-- Weighted expressions over semiring `K` and monoid `M` (`Definition 7` / Section 5). -/
inductive WExp (K M : Type) : Type
  | const : K -> WExp K M
  | gen : M -> WExp K M
  | add : WExp K M -> WExp K M -> WExp K M
  | mul : WExp K M -> WExp K M -> WExp K M
  | star : WExp K M -> WExp K M

/-- Iterated product `W^n` (`W^0 = const 1`, `W^(n+1) = mul W (W^n)`). -/
def WExp.pow {K M : Type} [SemiringStr K] (W : WExp K M) : Nat -> WExp K M
  | 0 => .const SemiringStr.one
  | n + 1 => .mul W (W.pow n)

/-- Map scalar constants of a `WExp` through `f : K1 -> K2`. -/
def WExp.mapWeight {K1 K2 M : Type} (f : K1 -> K2) : WExp K1 M -> WExp K2 M
  | .const k => .const (f k)
  | .gen m => .gen m
  | .add U V => .add (U.mapWeight f) (V.mapWeight f)
  | .mul U V => .mul (U.mapWeight f) (V.mapWeight f)
  | .star U => .star (U.mapWeight f)

/-- Inductive semantics graph `W.IsSem s` encoding valid series `s : M -> K` for `W`
and all its subexpressions (`W^n` included for `star`). -/
inductive WExp.IsSem {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] : WExp K M -> (M -> K) -> Prop
  | const (k : K) (s : M -> K)
      (hs : forall m : M, s m = if m = MonoidStr.one then k else SemiringStr.zero) :
      WExp.IsSem (.const k) s
  | gen (m0 : M) (s : M -> K)
      (hs : forall m : M, s m = if m = m0 then SemiringStr.one else SemiringStr.zero) :
      WExp.IsSem (.gen m0) s
  | add {U V : WExp K M} {sU sV s : M -> K}
      (hU : WExp.IsSem U sU) (hV : WExp.IsSem V sV)
      (hs : forall m : M, s m = SemiringStr.add (sU m) (sV m)) :
      WExp.IsSem (.add U V) s
  | mul {U V : WExp K M} {sU sV s : M -> K}
      (hU : WExp.IsSem U sU) (hV : WExp.IsSem V sV)
      (hs : forall m : M, SumOver K (fun p : Prod M M => MonoidStr.mul p.1 p.2 = m)
        (fun p => SemiringStr.mul (sU p.1) (sV p.2)) (s m)) :
      WExp.IsSem (.mul U V) s
  | star {U : WExp K M} {sU : M -> K} {sPow : Nat -> M -> K} {s : M -> K}
      (hU : WExp.IsSem U sU) (hPow : forall n : Nat, WExp.IsSem (U.pow n) (sPow n))
      (hs : forall m : M, SumOver K (fun _ : Nat => True) (fun n => sPow n m) (s m)) :
      WExp.IsSem (.star U) s

/-- Validity predicate for a `WExp`: existence of a total semantic series `s : M -> K`. -/
def WExp.Valid {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] (W : WExp K M) : Prop :=
  Exists fun s : M -> K => W.IsSem s

private theorem isSem_pow_unique {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] {U : WExp K M}
    (ihU : forall {s1 s2 : M -> K}, U.IsSem s1 -> U.IsSem s2 -> s1 = s2)
    (n : Nat) {s1 s2 : M -> K} (h1 : (U.pow n).IsSem s1) (h2 : (U.pow n).IsSem s2) :
    s1 = s2 := by
  induction n generalizing s1 s2 with
  | zero =>
    cases h1 with | const _ _ hs1 => cases h2 with | const _ _ hs2 =>
      funext m; exact (hs1 m).trans (hs2 m).symm
  | succ k ihk =>
    cases h1 with | mul hu1 hp1 hs1 => cases h2 with | mul hu2 hp2 hs2 =>
      have eu := ihU hu1 hu2; have ep := ihk hp1 hp2
      subst eu; subst ep; funext m; exact sumOver_unique (hs1 m) (hs2 m)

/-- Unicity of `WExp.IsSem`. -/
theorem WExp.isSem_unique {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] {W : WExp K M} {s1 s2 : M -> K}
    (h1 : W.IsSem s1) (h2 : WExp.IsSem W s2) : s1 = s2 := by
  induction W generalizing s1 s2 with
  | const k =>
    cases h1 with | const _ _ hs1 => cases h2 with | const _ _ hs2 =>
      funext m; exact (hs1 m).trans (hs2 m).symm
  | gen m0 =>
    cases h1 with | gen _ _ hs1 => cases h2 with | gen _ _ hs2 =>
      funext m; exact (hs1 m).trans (hs2 m).symm
  | add U V ihU ihV =>
    cases h1 with | add hU1 hV1 hs1 => cases h2 with | add hU2 hV2 hs2 =>
      have eU := ihU hU1 hU2; have eV := ihV hV1 hV2
      subst eU; subst eV; funext m; exact (hs1 m).trans (hs2 m).symm
  | mul U V ihU ihV =>
    cases h1 with | mul hU1 hV1 hs1 => cases h2 with | mul hU2 hV2 hs2 =>
      have eU := ihU hU1 hU2; have eV := ihV hV1 hV2
      subst eU; subst eV; funext m; exact sumOver_unique (hs1 m) (hs2 m)
  | star U ihU =>
    match h1, h2 with
    | .star (sPow := sPow1) _ hP1 hs1, .star (sPow := sPow2) _ hP2 hs2 =>
      have heq : forall n, sPow1 n = sPow2 n :=
        fun n => isSem_pow_unique (fun a b => ihU a b) n (hP1 n) (hP2 n)
      funext m
      have hs1' := hs1 m
      have hfn : (fun n => sPow1 n m) = (fun n => sPow2 n m) := funext fun n => congrFun (heq n) m
      rw [hfn] at hs1'; exact sumOver_unique hs1' (hs2 m)

/-- Star-padding transformation `una(W)` separating nested Kleene stars (`Lemma 14-15`). -/
def WExp.una {K M : Type} [SemiringStr K] : WExp K M -> WExp K M
  | .const k => .const k
  | .gen m => .gen m
  | .add U V => .add U.una V.una
  | .mul U V => .mul U.una V.una
  | .star U => .mul (.star U.una) (.const SemiringStr.one)

private theorem isSem_mul_const_one {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] {W : WExp K M} {s : M -> K} (h : W.IsSem s) :
    (WExp.mul W (.const SemiringStr.one)).IsSem s := by
  classical
  let f : Prod M M -> K := fun p =>
    SemiringStr.mul (s p.1) (if p.2 = MonoidStr.one then SemiringStr.one else SemiringStr.zero)
  refine WExp.IsSem.mul h (WExp.IsSem.const SemiringStr.one _ (fun _ => rfl)) (fun m => ?_)
  rw [sumOver_support (alpha := Prod M M) (fun p : Prod M M => MonoidStr.mul p.1 p.2 = m) f (s m)]
  have hs : SumOver K (fun p : Prod M M => p = (m, MonoidStr.one)) f (s m) := by
    have hfm : f (m, MonoidStr.one) = s m := by simp [f, SemiringStr.mul_one]
    have hsing := sumOver_singleton (m, (MonoidStr.one : M)) f
    rwa [hfm] at hsing
  by_cases hsz : s m = SemiringStr.zero
  . rw [hsz]; refine sumOver_allZero (K := K) (alpha := Prod M M) _ _ (fun p hp => ?_)
    have hne : Not (p.2 = MonoidStr.one) -> False := fun hn => by
      apply hp.2; dsimp only [f]; simp [hn, SemiringStr.mul_zero]
    have h2 : p.2 = MonoidStr.one := Classical.byContradiction (fun hn => hne hn)
    have h1 : p.1 = m := by have hm := hp.1; rw [h2, MonoidStr.mul_one] at hm; exact hm
    simp [f, h1, h2, hsz, SemiringStr.mul_one]
  . refine (sumOver_congr (fun p => Iff.intro
      (fun hp => by
        have h2 : p.2 = MonoidStr.one := Classical.byContradiction (fun hn =>
          hp.2 (by dsimp only [f]; simp [hn, SemiringStr.mul_zero]))
        have h1 : p.1 = m := by have hm := hp.1; rw [h2, MonoidStr.mul_one] at hm; exact hm
        exact Prod.ext h1 h2)
      (fun hp => by
        subst hp
        refine And.intro (MonoidStr.mul_one m) ?_
        dsimp only [f]; simp [SemiringStr.mul_one, hsz]))
      (fun _ _ => rfl)).mpr hs

private theorem isSem_of_mul_const_one {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] {W : WExp K M} {s : M -> K}
    (h : (WExp.mul W (.const SemiringStr.one)).IsSem s) : W.IsSem s := by
  cases h with
  | mul hW h1 hs =>
    have heq := WExp.isSem_unique (isSem_mul_const_one hW) (WExp.IsSem.mul hW h1 hs)
    subst heq; exact hW

private theorem una_pow_sem_iff {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] {U : WExp K M} (ih : forall s, U.una.IsSem s <-> U.IsSem s)
    (n : Nat) (s : M -> K) : (U.una.pow n).IsSem s <-> (U.pow n).IsSem s := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ k ihk =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with | mul ha hb hs => exact WExp.IsSem.mul ((ih _).mp ha) ((ihk _).mp hb) hs
    . cases h with | mul ha hb hs => exact WExp.IsSem.mul ((ih _).mpr ha) ((ihk _).mpr hb) hs

/-- `WExp.una` preserves exact semantics and validity (`Section 5`). -/
theorem WExp.una_sem {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] (W : WExp K M) (s : M -> K) : W.una.IsSem s <-> W.IsSem s := by
  induction W generalizing s with
  | const k => exact Iff.rfl
  | gen m0 => exact Iff.rfl
  | add U V ihU ihV =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with | add hu hv hs => exact WExp.IsSem.add ((ihU _).mp hu) ((ihV _).mp hv) hs
    . cases h with | add hu hv hs => exact WExp.IsSem.add ((ihU _).mpr hu) ((ihV _).mpr hv) hs
  | mul U V ihU ihV =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with | mul hu hv hs => exact WExp.IsSem.mul ((ihU _).mp hu) ((ihV _).mp hv) hs
    . cases h with | mul hu hv hs => exact WExp.IsSem.mul ((ihU _).mpr hu) ((ihV _).mpr hv) hs
  | star U ihU =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases isSem_of_mul_const_one h with
      | star hu hpow hs =>
        exact WExp.IsSem.star ((ihU _).mp hu) (fun n => (una_pow_sem_iff ihU n _).mp (hpow n)) hs
    . cases h with
      | star hu hpow hs =>
        exact isSem_mul_const_one
          (WExp.IsSem.star ((ihU _).mpr hu) (fun n => (una_pow_sem_iff ihU n _).mpr (hpow n)) hs)

/-- Substitutes a `KleeneRegex A` back into a `WExp K M` via `lam : A -> M` and `pi : A -> K` (`E_{lam, pi}`). -/
def substRegex {K M A : Type} [SemiringStr K] [MonoidStr M]
    (lam : A -> M) (pi : A -> K) : KleeneRegex A -> WExp K M
  | .empty => .const SemiringStr.zero
  | .eps => .const SemiringStr.one
  | .atom a => .mul (.gen (lam a)) (.const (pi a))
  | .alt F G => .add (substRegex lam pi F) (substRegex lam pi G)
  | .cat F G => .mul (substRegex lam pi F) (substRegex lam pi G)
  | .star F => .star (substRegex lam pi F)

/-- Iterated concatenation `r^n` (`r^0 = .eps`, `r^(n+1) = .cat r (r.pow n)`). -/
def KleeneRegex.pow {A : Type} (r : KleeneRegex A) : Nat -> KleeneRegex A
  | 0 => .eps
  | n + 1 => .cat r (r.pow n)

/-- Substitution commutes with Kleene power. -/
theorem substRegex_pow {K M A : Type} [SemiringStr K] [MonoidStr M]
    (lam : A -> M) (pi : A -> K) (r : KleeneRegex A) (k : Nat) :
    substRegex lam pi (r.pow k) = (substRegex lam pi r).pow k := by
  induction k with
  | zero => rfl
  | succ m ih => exact congrArg (WExp.mul _) ih

/-- Disjoint-index coloring builder returning accumulated `(Sum K M)` atoms and a `KleeneRegex Nat`. -/
def colBuild {K M : Type} (acc : List (Sum K M)) :
    WExp K M -> Prod (List (Sum K M)) (KleeneRegex Nat)
  | .const k => (acc ++ [Sum.inl k], .atom acc.length)
  | .gen m => (acc ++ [Sum.inr m], .atom acc.length)
  | .add U V =>
    let p1 := colBuild acc U
    let p2 := colBuild p1.1 V
    (p2.1, .alt p1.2 p2.2)
  | .mul U V =>
    let p1 := colBuild acc U
    let p2 := colBuild p1.1 V
    (p2.1, .cat p1.2 p2.2)
  | .star U =>
    let p1 := colBuild acc U
    (p1.1, .star p1.2)

/-- Atom occurrence predicate inside a `KleeneRegex`. -/
def krHasAtom {A : Type} : KleeneRegex A -> A -> Prop
  | .empty => fun _ => False
  | .eps => fun _ => False
  | .atom a => fun b => b = a
  | .alt F G => fun b => krHasAtom F b \/ krHasAtom G b
  | .cat F G => fun b => krHasAtom F b \/ krHasAtom G b
  | .star F => fun b => krHasAtom F b

/-- Every letter in a word matched by `r` satisfies `krHasAtom r`. -/
theorem krHasAtom_of_lang {A : Type} {r : KleeneRegex A} {w : List A} (hw : r.Lang w) :
    forall a, Membership.mem w a -> krHasAtom r a := by
  induction r generalizing w with
  | empty => cases hw
  | eps => intro a ha; rw [hw] at ha; cases ha
  | atom b => intro a ha; rw [hw] at ha; cases ha with | head => rfl | tail _ ht => cases ht
  | alt F G ihF ihG =>
    intro a ha; cases hw with | inl hf => exact Or.inl (ihF hf a ha) | inr hg => exact Or.inr (ihG hg a ha)
  | cat F G ihF ihG =>
    intro a ha
    match hw with
    | Exists.intro p (And.intro hcat (And.intro h1 h2)) =>
      rw [<- hcat] at ha
      cases List.mem_append.mp ha with
      | inl hl => exact Or.inl (ihF h1 a hl)
      | inr hr => exact Or.inr (ihG h2 a hr)
  | star F ihF =>
    intro a ha
    match hw with
    | Exists.intro xs (And.intro hflat hxs) =>
      rw [<- hflat] at ha
      match List.mem_flatten.mp ha with
      | Exists.intro u (And.intro hum hau) => exact ihF (hxs u hum) a hau

private theorem colBuild_props {K M : Type} (acc : List (Sum K M)) (W : WExp K M) :
    let res := colBuild acc W
    acc.length <= res.1.length /\
    (forall i : Nat, i < acc.length -> res.1[i]? = acc[i]?) /\
    (forall i : Nat, krHasAtom res.2 i -> acc.length <= i /\ i < res.1.length) := by
  induction W generalizing acc with
  | const k =>
    refine And.intro (by simp [colBuild]) (And.intro (fun i hi => ?_) (fun i hi => ?_))
    . exact List.getElem?_append_left hi
    . simp only [colBuild, krHasAtom] at hi; subst hi; simp [colBuild]
  | gen m =>
    refine And.intro (by simp [colBuild]) (And.intro (fun i hi => ?_) (fun i hi => ?_))
    . exact List.getElem?_append_left hi
    . simp only [colBuild, krHasAtom] at hi; subst hi; simp [colBuild]
  | add U V ihU ihV =>
    have h1 := ihU acc
    have h2 := ihV (colBuild acc U).1
    refine And.intro (Nat.le_trans h1.1 h2.1) (And.intro (fun i hi => ?_) (fun i hi => ?_))
    . exact (h2.2.1 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2.1 i hi)
    . cases hi with
      | inl hU => have b := h1.2.2 i hU; exact And.intro b.1 (Nat.lt_of_lt_of_le b.2 h2.1)
      | inr hV => have b := h2.2.2 i hV; exact And.intro (Nat.le_trans h1.1 b.1) b.2
  | mul U V ihU ihV =>
    have h1 := ihU acc
    have h2 := ihV (colBuild acc U).1
    refine And.intro (Nat.le_trans h1.1 h2.1) (And.intro (fun i hi => ?_) (fun i hi => ?_))
    . exact (h2.2.1 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2.1 i hi)
    . cases hi with
      | inl hU => have b := h1.2.2 i hU; exact And.intro b.1 (Nat.lt_of_lt_of_le b.2 h2.1)
      | inr hV => have b := h2.2.2 i hV; exact And.intro (Nat.le_trans h1.1 b.1) b.2
  | star U ihU => exact ihU acc

private theorem colBuild_nonempty_acc {K M : Type} (acc : List (Sum K M)) (W : WExp K M) :
    0 < (colBuild acc W).1.length := by
  induction W generalizing acc with
  | const k => simp [colBuild]
  | gen m => simp [colBuild]
  | add U V ihU ihV => exact Nat.lt_of_lt_of_le (ihU acc) (colBuild_props _ V).1
  | mul U V ihU ihV => exact Nat.lt_of_lt_of_le (ihU acc) (colBuild_props _ V).1
  | star U ihU => exact ihU acc

/-- Reindex a `KleeneRegex Nat` whose atoms are `< n` into `KleeneRegex (Fin n)` (`n > 0`). -/
def reidxFin (n : Nat) (hn : 0 < n) : KleeneRegex Nat -> KleeneRegex (Fin n)
  | .empty => .empty
  | .eps => .eps
  | .atom i => .atom (if h : i < n then Fin.mk i h else Fin.mk 0 hn)
  | .alt F G => .alt (reidxFin n hn F) (reidxFin n hn G)
  | .cat F G => .cat (reidxFin n hn F) (reidxFin n hn G)
  | .star F => .star (reidxFin n hn F)

private theorem reidxFin_lang {n : Nat} (hn : 0 < n) {r : KleeneRegex Nat}
    (hb : forall i, krHasAtom r i -> i < n) (w : List (Fin n)) :
    (reidxFin n hn r).Lang w <-> r.Lang (w.map Fin.val) := by
  induction r generalizing w with
  | empty => simp [reidxFin, KleeneRegex.Lang]
  | eps =>
    simp only [reidxFin, KleeneRegex.Lang]
    cases w with | nil => simp | cons _ _ => simp
  | atom i =>
    have hi : i < n := hb i rfl
    simp only [reidxFin, KleeneRegex.Lang, hi, dite_true]
    cases w with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp [Fin.ext_iff]
      | cons _ _ => simp
  | alt F G ihF ihG =>
    have hF := ihF (fun i h => hb i (Or.inl h)) w
    have hG := ihG (fun i h => hb i (Or.inr h)) w
    exact or_congr hF hG
  | cat F G ihF ihG =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro p (And.intro hcat (And.intro h1 h2)) =>
        refine Exists.intro (p.1.map Fin.val, p.2.map Fin.val) (And.intro ?_ (And.intro ?_ ?_))
        . rw [<- List.map_append, hcat]
        . exact (ihF (fun i hi => hb i (Or.inl hi)) p.1).mp h1
        . exact (ihG (fun i hi => hb i (Or.inr hi)) p.2).mp h2
    . match h with
      | Exists.intro p (And.intro hcat (And.intro h1 h2)) =>
        let u := w.take p.1.length
        let v := w.drop p.1.length
        have hu : u.map Fin.val = p.1 := by
          have h1' : (w.map Fin.val).take p.1.length = p.1 := by
            rw [<- hcat, List.take_left]
          rw [<- List.map_take] at h1'; exact h1'
        have hv : v.map Fin.val = p.2 := by
          have h2' : (w.map Fin.val).drop p.1.length = p.2 := by
            rw [<- hcat, List.drop_left]
          rw [<- List.map_drop] at h2'; exact h2'
        exact Exists.intro (u, v) (And.intro (List.take_append_drop _ _)
          (And.intro ((ihF (fun i hi => hb i (Or.inl hi)) u).mpr (by rw [hu]; exact h1))
            ((ihG (fun i hi => hb i (Or.inr hi)) v).mpr (by rw [hv]; exact h2))))
  | star F ihF =>
    have hbF : forall i, krHasAtom F i -> i < n := fun i hi => hb i hi
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro xs (And.intro hflat hxs) =>
        refine Exists.intro (xs.map (List.map Fin.val)) (And.intro ?_ ?_)
        . rw [<- hflat]; clear hflat hxs
          induction xs with
          | nil => rfl
          | cons u us ih => rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]
        . intro u hu
          match List.mem_map.mp hu with
          | Exists.intro v (And.intro hvm hveq) =>
            subst hveq; exact (ihF hbF v).mp (hxs v hvm)
    . match h with
      | Exists.intro xs (And.intro hflat hxs) =>
        have : forall (m : Nat) (w : List (Fin n)) (xs : List (List Nat)),
            xs.length <= m -> xs.flatten = w.map Fin.val ->
            (forall u, Membership.mem xs u -> F.Lang u) -> (reidxFin n hn (.star F)).Lang w := by
          intro m; induction m with
          | zero =>
            intro w0 xs0 hm hf _
            have h0 : xs0 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
            subst h0
            have hw0 : w0 = [] := by cases w0 with | nil => rfl | cons _ _ => cases hf
            subst hw0; exact Exists.intro [] (And.intro rfl (fun _ h => by cases h))
          | succ k ihk =>
            intro w0 xs0 hm hf hmem
            cases xs0 with
            | nil =>
              have hw0 : w0 = [] := by cases w0 with | nil => rfl | cons _ _ => cases hf
              subst hw0; exact Exists.intro [] (And.intro rfl (fun _ h => by cases h))
            | cons u us =>
              let w1 := w0.take u.length
              let w2 := w0.drop u.length
              have hw1 : w1.map Fin.val = u := by
                have h := congrArg (List.take u.length) hf
                rw [List.flatten_cons, List.take_left, <- List.map_take] at h
                exact h.symm
              have hw2 : w2.map Fin.val = us.flatten := by
                have h := congrArg (List.drop u.length) hf
                rw [List.flatten_cons, List.drop_left, <- List.map_drop] at h
                exact h.symm
              match ihk w2 us (Nat.le_of_succ_le_succ hm) hw2.symm (fun v hv => hmem v (List.Mem.tail u hv)) with
              | Exists.intro ys (And.intro hys1 hys2) =>
                refine Exists.intro (w1 :: ys) (And.intro ?_ (fun v hv => ?_))
                . rw [List.flatten_cons, hys1]; exact List.take_append_drop _ _
                . cases hv with
                  | head => exact (ihF hbF w1).mpr (by rw [hw1]; exact hmem u (List.Mem.head us))
                  | tail _ ht => exact hys2 v ht
        exact this xs.length w xs (Nat.le_refl _) hflat hxs

/-- Indexed atom list for `W.una`. -/
def colAtoms {K M : Type} [SemiringStr K] (W : WExp K M) : List (Sum K M) :=
  (colBuild [] W.una).1

/-- Indexed regex over `Fin (colAtoms W).length`. -/
def colFinRegex {K M : Type} [SemiringStr K] (W : WExp K M) : KleeneRegex (Fin (colAtoms W).length) :=
  reidxFin (colAtoms W).length (colBuild_nonempty_acc [] W.una) (colBuild [] W.una).2

/-- Monoid morphism on `Fin (colAtoms W).length` extracted from `colAtoms W`. -/
def colLam {K M : Type} [SemiringStr K] [MonoidStr M] (W : WExp K M) (i : Fin (colAtoms W).length) : M :=
  match (colAtoms W).get i with
  | Sum.inl _ => MonoidStr.one
  | Sum.inr m => m

/-- Semiring morphism on `Fin (colAtoms W).length` extracted from `colAtoms W`. -/
def colPi {K M : Type} [SemiringStr K] (W : WExp K M) (i : Fin (colAtoms W).length) : K :=
  match (colAtoms W).get i with
  | Sum.inl k => k
  | Sum.inr _ => SemiringStr.one

private theorem substAtom_base {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] (m0 : M) (k0 : K) :
    (WExp.mul (.gen m0) (.const k0)).IsSem (fun m => if m = m0 then k0 else SemiringStr.zero) := by
  classical
  let f : Prod M M -> K := fun p =>
    SemiringStr.mul (if p.1 = m0 then SemiringStr.one else SemiringStr.zero)
      (if p.2 = MonoidStr.one then k0 else SemiringStr.zero)
  refine WExp.IsSem.mul (WExp.IsSem.gen m0 _ (fun _ => rfl)) (WExp.IsSem.const k0 _ (fun _ => rfl)) (fun m => ?_)
  by_cases hm : m = m0
  . rw [hm]; simp only [ite_true]
    rw [sumOver_support (alpha := Prod M M) (fun p => MonoidStr.mul p.1 p.2 = m0) f k0]
    by_cases hk : k0 = SemiringStr.zero
    . rw [hk]; refine sumOver_allZero (K := K) (alpha := Prod M M) _ _ (fun p hp => ?_)
      have h1 : p.1 = m0 := Classical.byContradiction (fun hn => hp.2 (by simp [f, hn, SemiringStr.zero_mul]))
      have h2 : p.2 = MonoidStr.one :=
        Classical.byContradiction (fun hn => hp.2 (by simp [f, hn, SemiringStr.mul_zero]))
      simp [f, h1, hk, SemiringStr.one_mul]
    . have hsing := sumOver_singleton (m0, (MonoidStr.one : M)) f
      rw [show f (m0, MonoidStr.one) = k0 by simp [f, SemiringStr.one_mul]] at hsing
      refine (sumOver_congr (fun p => Iff.intro (fun hp => Prod.ext
        (Classical.byContradiction (fun hn => hp.2 (by simp [f, hn, SemiringStr.zero_mul])))
        (Classical.byContradiction (fun hn => hp.2 (by simp [f, hn, SemiringStr.mul_zero]))))
        (fun hp => by subst hp; exact And.intro (MonoidStr.mul_one m0) (by simp [f, SemiringStr.one_mul, hk])))
        (fun _ _ => rfl)).mpr hsing
  . simp only [hm, ite_false]
    refine sumOver_allZero (K := K) (alpha := Prod M M) _ _ (fun p hp => ?_)
    by_cases h1 : p.1 = m0
    . by_cases h2 : p.2 = MonoidStr.one
      . rw [h1, h2, MonoidStr.mul_one] at hp; exact False.elim (hm hp.symm)
      . simp [h2, SemiringStr.mul_zero]
    . simp [h1, SemiringStr.zero_mul]

private theorem substAtom_isSem_iff {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] (m0 : M) (k0 : K) (s : M -> K) :
    (WExp.mul (.gen m0) (.const k0)).IsSem s <->
      forall m : M, s m = if m = m0 then k0 else SemiringStr.zero := by
  refine Iff.intro (fun h m => ?_) (fun h => ?_)
  . rw [WExp.isSem_unique h (substAtom_base m0 k0)]
  . rw [show s = fun m => if m = m0 then k0 else SemiringStr.zero from funext h]
    exact substAtom_base m0 k0

private theorem colBuild_subst_sem {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] {n : Nat} (hn : 0 < n) (lam : Fin n -> M) (pi : Fin n -> K)
    (acc : List (Sum K M)) (W : WExp K M) (hle : (colBuild acc W).1.length <= n)
    (hmatch : forall i (hi : i < (colBuild acc W).1.length),
      acc.length <= i ->
      let fi : Fin n := Fin.mk i (Nat.lt_of_lt_of_le hi hle)
      match (colBuild acc W).1[i] with
      | Sum.inl k => lam fi = MonoidStr.one /\ pi fi = k
      | Sum.inr m => lam fi = m /\ pi fi = SemiringStr.one)
    (s : M -> K) :
    (substRegex lam pi (reidxFin n hn (colBuild acc W).2)).IsSem s <-> W.IsSem s := by
  induction W generalizing acc s with
  | const k =>
    have hi : acc.length < (colBuild acc (.const k)).1.length := by simp [colBuild]
    have hm := hmatch acc.length hi (Nat.le_refl _)
    have hget : (colBuild acc (.const k)).1[acc.length] = Sum.inl k := by simp [colBuild]
    rw [hget] at hm; dsimp only at hm
    have hlt : acc.length < n := Nat.lt_of_lt_of_le hi hle
    simp only [colBuild, reidxFin, hlt, dite_true, substRegex, hm.1, hm.2]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . have hs := (substAtom_isSem_iff (MonoidStr.one : M) k s).mp h
      exact WExp.IsSem.const k s hs
    . cases h with | const _ _ hs => exact (substAtom_isSem_iff (MonoidStr.one : M) k s).mpr hs
  | gen m0 =>
    have hi : acc.length < (colBuild acc (.gen m0)).1.length := by simp [colBuild]
    have hm := hmatch acc.length hi (Nat.le_refl _)
    have hget : (colBuild acc (.gen m0)).1[acc.length] = Sum.inr m0 := by simp [colBuild]
    rw [hget] at hm; dsimp only at hm
    have hlt : acc.length < n := Nat.lt_of_lt_of_le hi hle
    simp only [colBuild, reidxFin, hlt, dite_true, substRegex, hm.1, hm.2]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . have hs := (substAtom_isSem_iff m0 (SemiringStr.one : K) s).mp h
      exact WExp.IsSem.gen m0 s hs
    . cases h with | gen _ _ hs => exact (substAtom_isSem_iff m0 (SemiringStr.one : K) s).mpr hs
  | add U V ihU ihV =>
    have hpU := colBuild_props acc U
    have hpV := colBuild_props (colBuild acc U).1 V
    have hleU : (colBuild acc U).1.length <= n := Nat.le_trans hpV.1 hle
    have hmatchU : forall i (hi : i < (colBuild acc U).1.length), acc.length <= i ->
        let fi : Fin n := Fin.mk i (Nat.lt_of_lt_of_le hi hleU)
        match (colBuild acc U).1[i] with
        | Sum.inl k => lam fi = MonoidStr.one /\ pi fi = k
        | Sum.inr m => lam fi = m /\ pi fi = SemiringStr.one := by
      intro i hi hge
      have hi2 : i < (colBuild (colBuild acc U).1 V).1.length := Nat.lt_of_lt_of_le hi hpV.1
      have hge2 := hmatch i hi2 hge
      have hget : (colBuild (colBuild acc U).1 V).1[i]? = (colBuild acc U).1[i]? := hpV.2.1 i hi
      simp only [List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hi] at hget
      injection hget with hgv; rwa [<- hgv]
    have hmatchV : forall i (hi : i < (colBuild (colBuild acc U).1 V).1.length),
        (colBuild acc U).1.length <= i ->
        let fi : Fin n := Fin.mk i (Nat.lt_of_lt_of_le hi hle)
        match (colBuild (colBuild acc U).1 V).1[i] with
        | Sum.inl k => lam fi = MonoidStr.one /\ pi fi = k
        | Sum.inr m => lam fi = m /\ pi fi = SemiringStr.one :=
      fun i hi hge => hmatch i hi (Nat.le_trans hpU.1 hge)
    simp only [colBuild, reidxFin, substRegex]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with | add h1 h2 hs =>
      exact WExp.IsSem.add ((ihU _ hleU hmatchU _).mp h1) ((ihV _ hle hmatchV _).mp h2) hs
    . cases h with | add h1 h2 hs =>
      exact WExp.IsSem.add ((ihU _ hleU hmatchU _).mpr h1) ((ihV _ hle hmatchV _).mpr h2) hs
  | mul U V ihU ihV =>
    have hpU := colBuild_props acc U
    have hpV := colBuild_props (colBuild acc U).1 V
    have hleU : (colBuild acc U).1.length <= n := Nat.le_trans hpV.1 hle
    have hmatchU : forall i (hi : i < (colBuild acc U).1.length), acc.length <= i ->
        let fi : Fin n := Fin.mk i (Nat.lt_of_lt_of_le hi hleU)
        match (colBuild acc U).1[i] with
        | Sum.inl k => lam fi = MonoidStr.one /\ pi fi = k
        | Sum.inr m => lam fi = m /\ pi fi = SemiringStr.one := by
      intro i hi hge
      have hi2 : i < (colBuild (colBuild acc U).1 V).1.length := Nat.lt_of_lt_of_le hi hpV.1
      have hge2 := hmatch i hi2 hge
      have hget : (colBuild (colBuild acc U).1 V).1[i]? = (colBuild acc U).1[i]? := hpV.2.1 i hi
      simp only [List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hi] at hget
      injection hget with hgv; rwa [<- hgv]
    have hmatchV : forall i (hi : i < (colBuild (colBuild acc U).1 V).1.length),
        (colBuild acc U).1.length <= i ->
        let fi : Fin n := Fin.mk i (Nat.lt_of_lt_of_le hi hle)
        match (colBuild (colBuild acc U).1 V).1[i] with
        | Sum.inl k => lam fi = MonoidStr.one /\ pi fi = k
        | Sum.inr m => lam fi = m /\ pi fi = SemiringStr.one :=
      fun i hi hge => hmatch i hi (Nat.le_trans hpU.1 hge)
    simp only [colBuild, reidxFin, substRegex]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with | mul h1 h2 hs =>
      exact WExp.IsSem.mul ((ihU _ hleU hmatchU _).mp h1) ((ihV _ hle hmatchV _).mp h2) hs
    . cases h with | mul h1 h2 hs =>
      exact WExp.IsSem.mul ((ihU _ hleU hmatchU _).mpr h1) ((ihV _ hle hmatchV _).mpr h2) hs
  | star U ihU =>
    have ihP : forall k (s' : M -> K),
        (substRegex lam pi ((reidxFin n hn (colBuild acc U).2).pow k)).IsSem s' <-> (U.pow k).IsSem s' := by
      intro k s'; induction k generalizing s' with
      | zero => exact Iff.rfl
      | succ m ihm =>
        rw [KleeneRegex.pow, substRegex]
        refine Iff.intro (fun h => ?_) (fun h => ?_)
        . cases h with | mul ha hb hs =>
          exact WExp.IsSem.mul ((ihU _ hle hmatch _).mp ha) ((ihm _).mp hb) hs
        . cases h with | mul ha hb hs =>
          exact WExp.IsSem.mul ((ihU _ hle hmatch _).mpr ha) ((ihm _).mpr hb) hs
    simp only [colBuild, reidxFin, substRegex]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with | star hu hpow hs =>
      exact WExp.IsSem.star ((ihU _ hle hmatch _).mp hu)
        (fun k => (ihP k _).mp (by rw [substRegex_pow]; exact hpow k)) hs
    . cases h with | star hu hpow hs =>
      exact WExp.IsSem.star ((ihU _ hle hmatch _).mpr hu)
        (fun k => by rw [<- substRegex_pow]; exact (ihP k _).mpr (hpow k)) hs

/-- **Lemma 14 (Baudru et al. 2022):** `col(una(W))` interpreted via `(colLam W, colPi W)` has
the exact same semantics as `W`. -/
theorem lemma14_col_sem {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] (W : WExp K M) (s : M -> K) :
    (substRegex (colLam W) (colPi W) (colFinRegex W)).IsSem s <-> W.IsSem s := by
  refine (colBuild_subst_sem (colBuild_nonempty_acc [] W.una) (colLam W) (colPi W)
    [] W.una (Nat.le_refl _) (fun i hi _ => ?_) s).trans (W.una_sem s)
  unfold colLam colPi colAtoms
  cases h : (colBuild [] W.una).1[i] with
  | inl k => simp [h]
  | inr m => simp [h]

private theorem prefix_unique_marker {A : Type} {m : A} {z1 z2 r : List A}
    (h1 : Not (Membership.mem z1 m)) (h2 : Not (Membership.mem z2 m))
    (heq : (z1 ++ [m]) ++ r = z2 ++ [m]) : z1 = z2 /\ r = [] := by
  have heq' : z1 ++ ([m] ++ r) = z2 ++ [m] := by simpa [List.append_assoc] using heq
  match append_prefix_case z1 ([m] ++ r) z2 [m] heq' with
  | Or.inl (Exists.intro s hs) =>
    cases s with
    | nil =>
      rw [List.append_nil] at hs; subst hs
      have htail : [m] ++ r = [m] := List.append_cancel_left heq'
      simp at htail; exact And.intro rfl htail
    | cons c cs =>
      have hcancel : [m] ++ r = (c :: cs) ++ [m] := by
        rw [<- hs, List.append_assoc] at heq'; exact List.append_cancel_left heq'
      simp only [List.cons_append] at hcancel
      injection hcancel with hmc _
      have hmem : Membership.mem z2 m := by rw [<- hs, hmc]; simp
      exact False.elim (h2 hmem)
  | Or.inr (Exists.intro s hs) =>
    cases s with
    | nil =>
      rw [List.append_nil] at hs; subst hs
      have htail : [m] ++ r = [m] := List.append_cancel_left heq'
      simp at htail; exact And.intro rfl htail
    | cons c cs =>
      have hcancel : (c :: cs) ++ ([m] ++ r) = [m] := by
        rw [<- hs, List.append_assoc] at heq'; exact List.append_cancel_left heq'
      simp only [List.cons_append] at hcancel
      injection hcancel with hmc _
      have hmem : Membership.mem z1 m := by rw [<- hs, hmc]; simp
      exact False.elim (h1 hmem)

private theorem cat_disjoint_prefix_eq {A : Type} {r1 r2 : KleeneRegex A}
    (hne2 : forall w, r2.Lang w -> Not (w = []))
    (hdisj : forall c, krHasAtom r1 c -> krHasAtom r2 c -> False)
    {u1 u2 v1 v2 rest : List A}
    (hu1 : r1.Lang u1) (hu2 : r1.Lang u2) (hv1 : r2.Lang v1) (hv2 : r2.Lang v2)
    (heq : u1 ++ (v1 ++ rest) = u2 ++ v2) : u1 = u2 /\ v1 ++ rest = v2 := by
  have huu : u1 = u2 := by
    match append_prefix_case u1 (v1 ++ rest) u2 v2 heq with
    | Or.inl (Exists.intro s hs) =>
      cases s with
      | nil => rw [List.append_nil] at hs; exact hs
      | cons c cs =>
        have hcr1 : krHasAtom r1 c := krHasAtom_of_lang hu2 c (by rw [<- hs]; simp)
        have hc1 : v1 ++ rest = (c :: cs) ++ v2 := by
          rw [<- hs, List.append_assoc] at heq; exact List.append_cancel_left heq
        cases hv1' : v1 with
        | nil => exact False.elim (hne2 [] (by rw [<- hv1']; exact hv1) rfl)
        | cons a as =>
          rw [hv1'] at hc1; injection hc1 with hac _
          exact False.elim (hdisj c hcr1 (krHasAtom_of_lang hv1 c (by rw [hv1', <- hac]; exact List.Mem.head as)))
    | Or.inr (Exists.intro s hs) =>
      cases s with
      | nil => rw [List.append_nil] at hs; exact hs.symm
      | cons c cs =>
        have hcr1 : krHasAtom r1 c := krHasAtom_of_lang hu1 c (by rw [<- hs]; simp)
        have hc2 : v2 = (c :: cs) ++ (v1 ++ rest) := by
          rw [<- hs, List.append_assoc] at heq; exact (List.append_cancel_left heq).symm
        exact False.elim (hdisj c hcr1 (krHasAtom_of_lang hv2 c (by rw [hc2]; exact List.Mem.head _)))
  subst huu; exact And.intro rfl (List.append_cancel_left heq)

private theorem colBuild_una_unambig {K M : Type} [SemiringStr K]
    (acc : List (Sum K M)) (W : WExp K M) :
    let r := (colBuild acc W.una).2
    (forall w, r.Lang w -> Not (w = [])) /\ IsPrefixCode r.Lang /\ IsUnambigRegex r := by
  induction W generalizing acc with
  | const k =>
    refine And.intro (fun w hw => by rw [hw]; simp) (And.intro (And.intro
      (fun w hw => by rw [hw]; simp)
      (fun u v r hu hv hur => by rw [hu, hv] at hur; simp at hur; exact hur))
      (IsUnambigRegex.atom _))
  | gen m =>
    refine And.intro (fun w hw => by rw [hw]; simp) (And.intro (And.intro
      (fun w hw => by rw [hw]; simp)
      (fun u v r hu hv hur => by rw [hu, hv] at hur; simp at hur; exact hur))
      (IsUnambigRegex.atom _))
  | add U V ihU ihV =>
    have hU := ihU acc
    have hV := ihV (colBuild acc U.una).1
    have hpU := colBuild_props acc U.una
    have hpV := colBuild_props (colBuild acc U.una).1 V.una
    have hne : forall w, (KleeneRegex.alt (colBuild acc U.una).2
        (colBuild (colBuild acc U.una).1 V.una).2).Lang w -> Not (w = []) := fun w hw => by
      cases hw with | inl hl => exact hU.1 w hl | inr hr => exact hV.1 w hr
    have hdisj : forall w, Not ((colBuild acc U.una).2.Lang w /\
        (colBuild (colBuild acc U.una).1 V.una).2.Lang w) := fun w hc => by
      cases hw : w with
      | nil => exact hU.1 [] (by rw [<- hw]; exact hc.1) rfl
      | cons a as =>
        have ha1 := (hpU.2.2 a (krHasAtom_of_lang hc.1 a (by rw [hw]; exact List.Mem.head as))).2
        have ha2 := (hpV.2.2 a (krHasAtom_of_lang hc.2 a (by rw [hw]; exact List.Mem.head as))).1
        omega
    refine And.intro hne (And.intro (And.intro hne (fun u v r hu hv hur => ?_))
      (IsUnambigRegex.alt hU.2.2 hV.2.2 hdisj))
    cases hu with
    | inl hu1 =>
      cases hv with
      | inl hv1 => exact hU.2.1.2 u v r hu1 hv1 hur
      | inr hv2 =>
        cases hu' : u with
        | nil => exact False.elim (hU.1 [] (by rw [<- hu']; exact hu1) rfl)
        | cons a us =>
          cases hv' : v with
          | nil => exact False.elim (hV.1 [] (by rw [<- hv']; exact hv2) rfl)
          | cons b vs =>
            rw [hu', hv'] at hur; injection hur with hab _
            have ha1 := (hpU.2.2 a (krHasAtom_of_lang hu1 a (by rw [hu']; exact List.Mem.head us))).2
            have ha2 := (hpV.2.2 b (krHasAtom_of_lang hv2 b (by rw [hv']; exact List.Mem.head vs))).1
            omega
    | inr hu2 =>
      cases hv with
      | inl hv1 =>
        cases hu' : u with
        | nil => exact False.elim (hV.1 [] (by rw [<- hu']; exact hu2) rfl)
        | cons a us =>
          cases hv' : v with
          | nil => exact False.elim (hU.1 [] (by rw [<- hv']; exact hv1) rfl)
          | cons b vs =>
            rw [hu', hv'] at hur; injection hur with hab _
            have ha1 := (hpV.2.2 a (krHasAtom_of_lang hu2 a (by rw [hu']; exact List.Mem.head us))).1
            have ha2 := (hpU.2.2 b (krHasAtom_of_lang hv1 b (by rw [hv']; exact List.Mem.head vs))).2
            omega
      | inr hv2 => exact hV.2.1.2 u v r hu2 hv2 hur
  | mul U V ihU ihV =>
    have hU := ihU acc
    have hV := ihV (colBuild acc U.una).1
    have hpU := colBuild_props acc U.una
    have hpV := colBuild_props (colBuild acc U.una).1 V.una
    have hdisj : forall c, krHasAtom (colBuild acc U.una).2 c ->
        krHasAtom (colBuild (colBuild acc U.una).1 V.una).2 c -> False := fun c h1 h2 => by
      have b1 := (hpU.2.2 c h1).2; have b2 := (hpV.2.2 c h2).1; omega
    have hsplit : forall u1 v1 u2 v2,
        (colBuild acc U.una).2.Lang u1 -> (colBuild (colBuild acc U.una).1 V.una).2.Lang v1 ->
        (colBuild acc U.una).2.Lang u2 -> (colBuild (colBuild acc U.una).1 V.una).2.Lang v2 ->
        u1 ++ v1 = u2 ++ v2 -> u1 = u2 /\ v1 = v2 := fun u1 v1 u2 v2 hu1 hv1 hu2 hv2 hcat => by
      have hres := cat_disjoint_prefix_eq hV.1 hdisj hu1 hu2 hv1 hv2 (by rw [List.append_nil]; exact hcat)
      exact And.intro hres.1 (by rw [List.append_nil] at hres; exact hres.2)
    have hne : forall w, (KleeneRegex.cat (colBuild acc U.una).2
        (colBuild (colBuild acc U.una).1 V.una).2).Lang w -> Not (w = []) := fun w hw => by
      match hw with
      | Exists.intro p (And.intro hc (And.intro h1 _)) =>
        rw [<- hc]
        cases hp1 : p.1 with
        | nil => exact False.elim (hU.1 [] (by rw [<- hp1]; exact h1) rfl)
        | cons _ _ => simp
    refine And.intro hne (And.intro (And.intro hne (fun u v r hu hv hur => ?_))
      (IsUnambigRegex.cat hU.2.2 hV.2.2 hsplit))
    match hu, hv with
    | Exists.intro p1 (And.intro hc1 (And.intro hu1 hv1)),
      Exists.intro p2 (And.intro hc2 (And.intro hu2 hv2)) =>
      rw [<- hc1, <- hc2, List.append_assoc] at hur
      have hp := cat_disjoint_prefix_eq hV.1 hdisj hu1 hu2 hv1 hv2 hur
      exact hV.2.1.2 p1.2 p2.2 r hv1 hv2 hp.2
  | star U ihU =>
    have hU := ihU acc
    have hpU := colBuild_props acc U.una
    let a1 := (colBuild acc U.una).1
    let r1 := (colBuild acc U.una).2
    let rstar : KleeneRegex Nat := .star r1
    let rend : KleeneRegex Nat := .atom a1.length
    have hnotmem : forall z, rstar.Lang z -> Not (Membership.mem z a1.length) := fun z hz hm =>
      Nat.lt_irrefl a1.length (hpU.2.2 a1.length (krHasAtom_of_lang hz a1.length hm)).2
    have hne : forall w, (KleeneRegex.cat rstar rend).Lang w -> Not (w = []) := fun w hw => by
      match hw with
      | Exists.intro p (And.intro hc (And.intro _ hm)) =>
        have hmp : p.2 = [a1.length] := hm
        rw [<- hc, hmp]; cases p.1 <;> simp
    have hcat_unambig : IsUnambigRegex (.cat rstar rend) := by
      refine IsUnambigRegex.cat (IsUnambigRegex.star hU.2.2 hU.2.1) (IsUnambigRegex.atom _) ?_
      intro z1 e1 z2 e2 hz1 he1 hz2 he2 hcat
      have he1' : e1 = [a1.length] := he1
      have he2' : e2 = [a1.length] := he2
      subst he1'; subst he2'
      have hp := prefix_unique_marker (hnotmem z1 hz1) (hnotmem z2 hz2)
        (by rw [List.append_nil]; exact hcat)
      exact And.intro hp.1 rfl
    refine And.intro hne (And.intro (And.intro hne (fun u v r hu hv hur => ?_)) hcat_unambig)
    match hu, hv with
    | Exists.intro p1 (And.intro hc1 (And.intro hz1 he1)),
      Exists.intro p2 (And.intro hc2 (And.intro hz2 he2)) =>
      have he1' : p1.2 = [a1.length] := he1
      have he2' : p2.2 = [a1.length] := he2
      rw [<- hc1, <- hc2, he1', he2'] at hur
      exact (prefix_unique_marker (hnotmem p1.1 hz1) (hnotmem p2.1 hz2) hur).2

private theorem map_finVal_inj {n : Nat} {u v : List (Fin n)} (h : u.map Fin.val = v.map Fin.val) :
    u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases v with
    | nil => cases h
    | cons b bs =>
      simp only [List.map_cons] at h; injection h with hab htl
      have ha : a = b := Fin.ext hab
      have hs : as = bs := ih htl
      rw [ha, hs]

private theorem reidxFin_prefixCode {n : Nat} (hn : 0 < n) {r : KleeneRegex Nat}
    (hb : forall i, krHasAtom r i -> i < n) (hpc : IsPrefixCode r.Lang) :
    IsPrefixCode (reidxFin n hn r).Lang := by
  refine And.intro (fun w hw => ?_) (fun u v s hu hv hur => ?_)
  . intro hnil; subst hnil; exact hpc.1 [] ((reidxFin_lang hn hb []).mp hw) rfl
  . have hs := hpc.2 (u.map Fin.val) (v.map Fin.val) (s.map Fin.val)
      ((reidxFin_lang hn hb u).mp hu) ((reidxFin_lang hn hb v).mp hv)
      (by rw [<- List.map_append, hur])
    cases s with | nil => rfl | cons _ _ => cases hs

private theorem reidxFin_unambig {n : Nat} (hn : 0 < n) {r : KleeneRegex Nat}
    (hb : forall i, krHasAtom r i -> i < n) (hu : IsUnambigRegex r) :
    IsUnambigRegex (reidxFin n hn r) := by
  induction hu with
  | empty => exact IsUnambigRegex.empty
  | eps => exact IsUnambigRegex.eps
  | atom a => exact IsUnambigRegex.atom _
  | @alt r1 r2 _ _ hdisj ih1 ih2 =>
    have hb1 : forall i, krHasAtom r1 i -> i < n := fun i h => hb i (Or.inl h)
    have hb2 : forall i, krHasAtom r2 i -> i < n := fun i h => hb i (Or.inr h)
    refine IsUnambigRegex.alt (ih1 hb1) (ih2 hb2) (fun w hc => ?_)
    exact hdisj (w.map Fin.val) (And.intro ((reidxFin_lang hn hb1 w).mp hc.1) ((reidxFin_lang hn hb2 w).mp hc.2))
  | @cat r1 r2 _ _ hsplit ih1 ih2 =>
    have hb1 : forall i, krHasAtom r1 i -> i < n := fun i h => hb i (Or.inl h)
    have hb2 : forall i, krHasAtom r2 i -> i < n := fun i h => hb i (Or.inr h)
    refine IsUnambigRegex.cat (ih1 hb1) (ih2 hb2) (fun u1 v1 u2 v2 h1 h2 h3 h4 hcat => ?_)
    have hsp := hsplit (u1.map Fin.val) (v1.map Fin.val) (u2.map Fin.val) (v2.map Fin.val)
      ((reidxFin_lang hn hb1 u1).mp h1) ((reidxFin_lang hn hb2 v1).mp h2)
      ((reidxFin_lang hn hb1 u2).mp h3) ((reidxFin_lang hn hb2 v2).mp h4)
      (by rw [<- List.map_append, <- List.map_append, hcat])
    exact And.intro (map_finVal_inj hsp.1) (map_finVal_inj hsp.2)
  | @star r1 _ hpc ih =>
    exact IsUnambigRegex.star (ih hb) (reidxFin_prefixCode hn hb hpc)

/-- **Lemma 15 (Baudru et al. 2022):** `col(una(W))` is an unambiguous regular expression over
its disjoint leaf alphabet (forming an `eps`-free prefix code). -/
theorem lemma15_col_unambig {K M : Type} [SemiringStr K] (W : WExp K M) :
    IsUnambigRegex (colFinRegex W) /\ IsPrefixCode (colFinRegex W).Lang := by
  have hc := colBuild_una_unambig ([] : List (Sum K M)) W
  have hb : forall i, krHasAtom (colBuild [] W.una).2 i -> i < (colAtoms W).length := fun i hi =>
    ((colBuild_props [] W.una).2.2 i hi).2
  exact And.intro (reidxFin_unambig (colBuild_nonempty_acc [] W.una) hb hc.2.2)
    (reidxFin_prefixCode (colBuild_nonempty_acc [] W.una) hb hc.2.1)

/-- Fiber sum `SumOver K {w | F.Lang w /\ evalWord lam w = m} (evalWordMult pi) s`. -/
def ExprFiberSum {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M] [CountableType A]
    (lam : A -> M) (pi : A -> K) (F : KleeneRegex A) (m : M) (s : K) : Prop :=
  SumOver K (fun w : List A => F.Lang w /\ evalWord lam w = m) (evalWordMult pi) s

/-- Subexpression + star-power summability condition for **Repaired Lemma 13**. -/
def ExprValidCond {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M] [CountableType A]
    (lam : A -> M) (pi : A -> K) : KleeneRegex A -> Prop
  | .empty => True
  | .eps => True
  | .atom _ => True
  | .alt F G => (forall m : M, Exists (ExprFiberSum lam pi (.alt F G) m)) /\
      ExprValidCond lam pi F /\ ExprValidCond lam pi G
  | .cat F G => (forall m : M, Exists (ExprFiberSum lam pi (.cat F G) m)) /\
      ExprValidCond lam pi F /\ ExprValidCond lam pi G
  | .star F => (forall m : M, Exists (ExprFiberSum lam pi (.star F) m)) /\
      ExprValidCond lam pi F /\ (forall (n : Nat) (m : M), Exists (ExprFiberSum lam pi (F.pow n) m))

private theorem exprFiberSum_cat_equiv {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [CountableType A] (lam : A -> M) (pi : A -> K) {F G : KleeneRegex A}
    (hsplit : forall u1 v1 u2 v2, F.Lang u1 -> G.Lang v1 -> F.Lang u2 -> G.Lang v2 ->
      u1 ++ v1 = u2 ++ v2 -> u1 = u2 /\ v1 = v2)
    (sF sG : M -> K) (hsF : forall m, ExprFiberSum lam pi F m (sF m))
    (hsG : forall m, ExprFiberSum lam pi G m (sG m)) (m : M) (s : K) :
    SumOver K (fun p : Prod M M => MonoidStr.mul p.1 p.2 = m)
      (fun p => SemiringStr.mul (sF p.1) (sG p.2)) s <-> ExprFiberSum lam pi (.cat F G) m s := by
  classical
  let proj : Prod (List A) (List A) -> Prod M M := fun q => (evalWord lam q.1, evalWord lam q.2)
  let Qpair : Prod (List A) (List A) -> Prop := fun q =>
    F.Lang q.1 /\ G.Lang q.2 /\ evalWord lam (q.1 ++ q.2) = m
  let vpair : Prod (List A) (List A) -> K := fun q => evalWordMult pi (q.1 ++ q.2)
  have hfib : forall p : Prod M M, MonoidStr.mul p.1 p.2 = m ->
      SumOver K (fun q => Qpair q /\ proj q = p) vpair (SemiringStr.mul (sF p.1) (sG p.2)) := by
    intro p hp
    have hprod := sumOver_prod (hsF p.1) (hsG p.2)
    refine (sumOver_congr (fun q => Iff.intro (fun hq => ?_) (fun hq => ?_)) (fun _ _ => ?_)).mp hprod
    . refine And.intro (And.intro hq.1.1 (And.intro hq.2.1 ?_)) (Prod.ext hq.1.2 hq.2.2)
      rw [evalWord_append, hq.1.2, hq.2.2]; exact hp
    . have h1 : evalWord lam q.1 = p.1 := congrArg Prod.fst hq.2
      have h2 : evalWord lam q.2 = p.2 := congrArg Prod.snd hq.2
      exact And.intro (And.intro hq.1.1 h1) (And.intro hq.1.2.1 h2)
    . exact (evalWordMult_append pi _ _).symm
  have hact : forall q, Qpair q -> MonoidStr.mul (proj q).1 (proj q).2 = m := fun q hq => by
    have h := hq.2.2; rw [evalWord_append] at h; exact h
  have hcat_bij : SumOver K Qpair vpair s <-> ExprFiberSum lam pi (.cat F G) m s := by
    let toA : List A -> Prod (List A) (List A) := fun w =>
      if h : (KleeneRegex.cat F G).Lang w then Classical.choose h else ([], [])
    refine sumOver_bijection (K := K) (alpha := Prod (List A) (List A)) (beta := List A)
      (fun q => q.1 ++ q.2) toA
      (fun q hq => by
        have hc : (KleeneRegex.cat F G).Lang (q.1 ++ q.2) := Exists.intro q (And.intro rfl (And.intro hq.1 hq.2.1))
        have hspec := Classical.choose_spec hc
        have hu := hsplit _ _ q.1 q.2 hspec.2.1 hspec.2.2 hq.1 hq.2.1 hspec.1
        have hpeq : Classical.choose hc = q := Prod.ext hu.1 hu.2
        have hta : toA (q.1 ++ q.2) = Classical.choose hc := by
          dsimp only [toA]; split; rfl; next hno => exact False.elim (hno hc)
        exact And.intro (And.intro hc hq.2.2) (And.intro (by rw [hta, hpeq]) rfl))
      (fun w hw => by
        have hspec := Classical.choose_spec hw.1
        have hta : toA w = Classical.choose hw.1 := by
          dsimp only [toA]; split; rfl; next hno => exact False.elim (hno hw.1)
        rw [hta]
        have hlam : evalWord lam ((Classical.choose hw.1).1 ++ (Classical.choose hw.1).2) = m := by
          rw [hspec.1]; exact hw.2
        exact And.intro (And.intro hspec.2.1 (And.intro hspec.2.2 hlam))
          (And.intro hspec.1 (congrArg (evalWordMult pi) hspec.1)))
      s
  refine Iff.intro (fun h => hcat_bij.mp (sumOver_fiber_join proj Qpair _ vpair _ hact hfib h))
    (fun h => sumOver_fiber_split proj Qpair _ vpair _ hact hfib (hcat_bij.mpr h))

private theorem pow_prefix_disjoint {A : Type} {F : KleeneRegex A} (hpc : IsPrefixCode F.Lang)
    {n1 n2 : Nat} {w : List A} (h1 : (F.pow n1).Lang w) (h2 : (F.pow n2).Lang w) : n1 = n2 := by
  induction n1 generalizing n2 w with
  | zero =>
    have hw : w = [] := h1; subst hw
    cases n2 with
    | zero => rfl
    | succ k =>
      match h2 with
      | Exists.intro p (And.intro hcat (And.intro hp _)) =>
        have hnil : p.1 = [] := by cases hp1 : p.1 with | nil => rfl | cons _ _ => rw [hp1] at hcat; cases hcat
        exact False.elim (hpc.1 p.1 hp hnil)
  | succ k ih =>
    cases n2 with
    | zero =>
      have hw : w = [] := h2; subst hw
      match h1 with
      | Exists.intro p (And.intro hcat (And.intro hp _)) =>
        have hnil : p.1 = [] := by cases hp1 : p.1 with | nil => rfl | cons _ _ => rw [hp1] at hcat; cases hcat
        exact False.elim (hpc.1 p.1 hp hnil)
    | succ k' =>
      match h1, h2 with
      | Exists.intro p1 (And.intro hc1 (And.intro hu1 hv1)),
        Exists.intro p2 (And.intro hc2 (And.intro hu2 hv2)) =>
        have huu : p1.1 = p2.1 := by
          match append_prefix_case p1.1 p1.2 p2.1 p2.2 (hc1.trans hc2.symm) with
          | Or.inl (Exists.intro r hr) => have := hpc.2 p1.1 p2.1 r hu1 hu2 hr; subst this; simpa using hr
          | Or.inr (Exists.intro r hr) => have := hpc.2 p2.1 p1.1 r hu2 hu1 hr; subst this; simpa using hr.symm
        have hvv : p1.2 = p2.2 := List.append_cancel_left (by rw [<- huu] at hc2; exact hc1.trans hc2.symm)
        exact congrArg Nat.succ (ih hv1 (by rw [hvv]; exact hv2))

private theorem star_lang_iff_exists_pow {A : Type} (F : KleeneRegex A) (w : List A) :
    (KleeneRegex.star F).Lang w <-> Exists fun n : Nat => (F.pow n).Lang w := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . match h with
    | Exists.intro xs (And.intro hflat hxs) =>
      refine Exists.intro xs.length ?_
      rw [<- hflat]; clear hflat
      induction xs with
      | nil => exact rfl
      | cons u us ih =>
        rw [List.flatten_cons]
        exact Exists.intro (u, us.flatten) (And.intro rfl (And.intro (hxs u (List.Mem.head us))
          (ih (fun v hv => hxs v (List.Mem.tail u hv)))))
  . match h with
    | Exists.intro n hn =>
      clear h
      induction n generalizing w with
      | zero => exact Exists.intro [] (And.intro hn.symm (fun _ hm => by cases hm))
      | succ k ih =>
        match hn with
        | Exists.intro p (And.intro hcat (And.intro hu hv)) =>
          match ih p.2 hv with
          | Exists.intro ys (And.intro hfl hys) =>
            refine Exists.intro (p.1 :: ys) (And.intro ?_ (fun v hm => ?_))
            . rw [List.flatten_cons, hfl, hcat]
            . cases hm with | head => exact hu | tail _ ht => exact hys v ht

private theorem eps_exprFiberSum_iff {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType A] [DecidableEq M] (lam : A -> M) (pi : A -> K) (m : M) (k : K) :
    ExprFiberSum lam pi (.eps : KleeneRegex A) m k <->
      k = if m = MonoidStr.one then SemiringStr.one else SemiringStr.zero := by
  classical
  by_cases hm : m = MonoidStr.one
  . subst hm
    have he : ExprFiberSum lam pi (.eps : KleeneRegex A) MonoidStr.one SemiringStr.one := by
      refine (sumOver_congr (fun w : List A => Iff.intro (fun h => h.1) (fun h => by subst h; exact And.intro rfl rfl))
        (fun _ _ => rfl)).mpr ?_
      have h1 : evalWordMult pi ([] : List A) = SemiringStr.one := rfl
      rw [<- h1]; exact sumOver_singleton ([] : List A) (evalWordMult pi)
    refine Iff.intro (fun h => by simp [sumOver_unique h he])
      (fun h => by simp only [ite_true] at h; rw [h]; exact he)
  . have he : ExprFiberSum lam pi (.eps : KleeneRegex A) m SemiringStr.zero := by
      refine sumOver_allZero _ _ (fun w hw => ?_)
      have hnil : w = [] := hw.1
      have h1 : evalWord lam ([] : List A) = MonoidStr.one := rfl
      rw [hnil, h1] at hw; exact False.elim (hm hw.2.symm)
    refine Iff.intro (fun h => by simp [hm, sumOver_unique h he])
      (fun h => by simp only [hm, ite_false] at h; rw [h]; exact he)

private theorem atom_exprFiberSum_iff {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType A] [DecidableEq M] (lam : A -> M) (pi : A -> K) (a : A) (m : M) (k : K) :
    ExprFiberSum lam pi (.atom a) m k <->
      k = if m = lam a then pi a else SemiringStr.zero := by
  classical
  by_cases hm : m = lam a
  . subst hm
    have he : ExprFiberSum lam pi (.atom a) (lam a) (pi a) := by
      refine (sumOver_congr (fun w : List A => Iff.intro (fun h => h.1)
        (fun h => by subst h; exact And.intro rfl (by simp [evalWord, MonoidStr.mul_one])))
        (fun _ _ => rfl)).mpr ?_
      have h1 : evalWordMult pi [a] = pi a := by simp [evalWordMult, SemiringStr.mul_one]
      rw [<- h1]; exact sumOver_singleton [a] (evalWordMult pi)
    refine Iff.intro (fun h => by simp [sumOver_unique h he])
      (fun h => by simp only [ite_true] at h; rw [h]; exact he)
  . have he : ExprFiberSum lam pi (.atom a) m SemiringStr.zero := by
      refine sumOver_allZero _ _ (fun w hw => ?_)
      have hwa : w = [a] := hw.1
      rw [hwa] at hw
      have hlam : evalWord lam [a] = lam a := by simp [evalWord, MonoidStr.mul_one]
      rw [hlam] at hw; exact False.elim (hm hw.2.symm)
    refine Iff.intro (fun h => by simp [hm, sumOver_unique h he])
      (fun h => by simp only [hm, ite_false] at h; rw [h]; exact he)

private theorem exprValidCond_has_fiberSum {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType A] [DecidableEq M] (lam : A -> M) (pi : A -> K) (E : KleeneRegex A)
    (hc : ExprValidCond lam pi E) (m : M) : Exists (ExprFiberSum lam pi E m) := by
  cases E with
  | empty => exact Exists.intro SemiringStr.zero (sumOver_allZero _ _ (fun _ hf => False.elim hf.1))
  | eps =>
    exact Exists.intro (if m = MonoidStr.one then SemiringStr.one else SemiringStr.zero)
      ((eps_exprFiberSum_iff lam pi m _).mpr rfl)
  | atom a =>
    exact Exists.intro (if m = lam a then pi a else SemiringStr.zero)
      ((atom_exprFiberSum_iff lam pi a m _).mpr rfl)
  | alt _ _ => exact hc.1 m
  | cat _ _ => exact hc.1 m
  | star _ => exact hc.1 m

private theorem prefixCode_pow_split {A : Type} {F : KleeneRegex A} (hpc : IsPrefixCode F.Lang)
    (k : Nat) (u1 v1 u2 v2 : List A) (h1 : F.Lang u1) (_h2 : (F.pow k).Lang v1)
    (h3 : F.Lang u2) (_h4 : (F.pow k).Lang v2) (hcat : u1 ++ v1 = u2 ++ v2) :
    u1 = u2 /\ v1 = v2 := by
  have huu : u1 = u2 := by
    match append_prefix_case u1 v1 u2 v2 hcat with
    | Or.inl (Exists.intro r hr) => have := hpc.2 u1 u2 r h1 h3 hr; subst this; simpa using hr
    | Or.inr (Exists.intro r hr) => have := hpc.2 u2 u1 r h3 h1 hr; subst this; simpa using hr.symm
  subst huu; exact And.intro rfl (List.append_cancel_left hcat)

private theorem pow_isSem_to_fiberSum {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] [CountableType A] (lam : A -> M) (pi : A -> K)
    {F : KleeneRegex A} (hpc : IsPrefixCode F.Lang)
    {sF : M -> K} (hsF : forall m, ExprFiberSum lam pi F m (sF m))
    (n : Nat) {sP : M -> K} (hP : ((substRegex lam pi F).pow n).IsSem sP)
    (hsFu : (substRegex lam pi F).IsSem sF) :
    forall m : M, ExprFiberSum lam pi (F.pow n) m (sP m) := by
  induction n generalizing sP with
  | zero =>
    intro m; cases hP with | const _ _ hs => exact (eps_exprFiberSum_iff lam pi m (sP m)).mpr (hs m)
  | succ k ih =>
    intro m
    match hP with
    | .mul (sU := sU') (sV := sV') ha hb hs =>
      have eF := WExp.isSem_unique ha hsFu
      rw [eF] at hs
      exact (exprFiberSum_cat_equiv lam pi (prefixCode_pow_split hpc k) sF sV' hsF (ih hb) m (sP m)).mp (hs m)

private theorem pow_fiberSum_to_isSem {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] [CountableType A] (lam : A -> M) (pi : A -> K)
    {F : KleeneRegex A} (hpc : IsPrefixCode F.Lang)
    {sF : M -> K} (hFs : (substRegex lam pi F).IsSem sF) (hsF : forall m, ExprFiberSum lam pi F m (sF m))
    (sPow : Nat -> M -> K) (hsPow : forall n m, ExprFiberSum lam pi (F.pow n) m (sPow n m))
    (n : Nat) : ((substRegex lam pi F).pow n).IsSem (sPow n) := by
  induction n with
  | zero => exact WExp.IsSem.const SemiringStr.one _ (fun m => (eps_exprFiberSum_iff lam pi m _).mp (hsPow 0 m))
  | succ k ih =>
    exact WExp.IsSem.mul hFs ih (fun m =>
      (exprFiberSum_cat_equiv lam pi (prefixCode_pow_split hpc k) sF (sPow k) hsF (hsPow k) m _).mpr
        (hsPow (k + 1) m))

private theorem star_fiberSum_equiv {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType A] (lam : A -> M) (pi : A -> K) {F : KleeneRegex A}
    (hpc : IsPrefixCode F.Lang) (sPow : Nat -> M -> K)
    (hsPow : forall n m, ExprFiberSum lam pi (F.pow n) m (sPow n m)) (m : M) (s_m : K) :
    SumOver K (fun _ : Nat => True) (fun n => sPow n m) s_m <-> ExprFiberSum lam pi (.star F) m s_m := by
  classical
  let Qp : Prod Nat (List A) -> Prop := fun q => (F.pow q.1).Lang q.2 /\ evalWord lam q.2 = m
  have hfib : forall n : Nat, True ->
      SumOver K (fun q : Prod Nat (List A) => Qp q /\ q.1 = n) (fun q => evalWordMult pi q.2) (sPow n m) := by
    intro n _
    refine (sumOver_bijection (K := K) (alpha := List A) (beta := Prod Nat (List A))
      (fun w => (n, w)) Prod.snd (fun w hw => And.intro (And.intro hw rfl) (And.intro rfl rfl))
      (fun q hq => by match hq with | And.intro hqp hqn => subst hqn; exact And.intro hqp (And.intro rfl rfl))
      (sPow n m)).mp (hsPow n m)
  let toA : List A -> Prod Nat (List A) := fun w =>
    if h : (KleeneRegex.star F).Lang w then (Classical.choose ((star_lang_iff_exists_pow F w).mp h), w)
    else (0, w)
  have hbij : SumOver K Qp (fun q => evalWordMult pi q.2) s_m <-> ExprFiberSum lam pi (.star F) m s_m := by
    refine sumOver_bijection (K := K) (alpha := Prod Nat (List A)) (beta := List A)
      Prod.snd toA (fun q hq => ?_) (fun w hw => ?_) s_m
    . have hc : (KleeneRegex.star F).Lang q.2 := (star_lang_iff_exists_pow F q.2).mpr (Exists.intro q.1 hq.1)
      have hspec : (F.pow (Classical.choose ((star_lang_iff_exists_pow F q.2).mp hc))).Lang q.2 :=
        Classical.choose_spec ((star_lang_iff_exists_pow F q.2).mp hc)
      have hnq : Classical.choose ((star_lang_iff_exists_pow F q.2).mp hc) = q.1 :=
        pow_prefix_disjoint hpc hspec hq.1
      have hta : toA q.2 = (Classical.choose ((star_lang_iff_exists_pow F q.2).mp hc), q.2) := by
        dsimp only [toA]; split; rfl; next hno => exact False.elim (hno hc)
      exact And.intro (And.intro hc hq.2) (And.intro (by rw [hta, hnq]) rfl)
    . have hspec := Classical.choose_spec ((star_lang_iff_exists_pow F w).mp hw.1)
      have hta : toA w = (Classical.choose ((star_lang_iff_exists_pow F w).mp hw.1), w) := by
        dsimp only [toA]; split; rfl; next hno => exact False.elim (hno hw.1)
      rw [hta]; exact And.intro (And.intro hspec hw.2) (And.intro rfl rfl)
  refine Iff.intro (fun h => hbij.mp (sumOver_fiber_join Prod.fst Qp _ _ _ (fun _ _ => trivial) hfib h))
    (fun h => sumOver_fiber_split Prod.fst Qp _ _ _ (fun _ _ => trivial) hfib (hbij.mpr h))

private theorem repaired_lemma13_aux {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] [CountableType A] (lam : A -> M) (pi : A -> K)
    {E : KleeneRegex A} (hu : IsUnambigRegex E) (s : M -> K) :
    (substRegex lam pi E).IsSem s <-> ExprValidCond lam pi E /\ forall m : M, ExprFiberSum lam pi E m (s m) := by
  classical
  induction hu generalizing s with
  | empty =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with | const _ _ hs =>
      refine And.intro trivial (fun m => ?_)
      have h0 : s m = SemiringStr.zero := by rw [hs m]; simp
      rw [h0]; exact sumOver_allZero _ _ (fun _ hf => False.elim hf.1)
    . refine WExp.IsSem.const SemiringStr.zero s (fun m => ?_)
      have h0 : ExprFiberSum lam pi (.empty : KleeneRegex A) m SemiringStr.zero :=
        sumOver_allZero _ _ (fun _ hf => False.elim hf.1)
      have heq := sumOver_unique (h.2 m) h0
      simp [heq]
  | eps =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with | const _ _ hs =>
      exact And.intro trivial (fun m => (eps_exprFiberSum_iff lam pi m (s m)).mpr (hs m))
    . exact WExp.IsSem.const SemiringStr.one s (fun m => (eps_exprFiberSum_iff lam pi m (s m)).mp (h.2 m))
  | atom a =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . have hs := (substAtom_isSem_iff (lam a) (pi a) s).mp h
      exact And.intro trivial (fun m => (atom_exprFiberSum_iff lam pi a m (s m)).mpr (hs m))
    . exact (substAtom_isSem_iff (lam a) (pi a) s).mpr (fun m => (atom_exprFiberSum_iff lam pi a m (s m)).mp (h.2 m))
  | @alt F G _ _ hdisj ihF ihG =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with | add hF hG hs =>
      have rF := (ihF _).mp hF; have rG := (ihG _).mp hG
      have hsum : forall m, ExprFiberSum lam pi (.alt F G) m (s m) := fun m => by
        rw [hs m]
        have hu := sumOver_disjoint_union (fun w hc => hdisj w (And.intro hc.1.1 hc.2.1)) (rF.2 m) (rG.2 m)
        exact (sumOver_congr (fun w => Iff.intro
          (fun hw => by cases hw with
            | inl hl => exact And.intro (Or.inl hl.1) hl.2
            | inr hr => exact And.intro (Or.inr hr.1) hr.2)
          (fun hw => by cases hw.1 with
            | inl hl => exact Or.inl (And.intro hl hw.2)
            | inr hr => exact Or.inr (And.intro hr hw.2)))
          (fun _ _ => rfl)).mp hu
      exact And.intro (And.intro (fun m => Exists.intro (s m) (hsum m)) (And.intro rF.1 rG.1)) hsum
    . have eF := fun m => exprValidCond_has_fiberSum lam pi F h.1.2.1 m
      have eG := fun m => exprValidCond_has_fiberSum lam pi G h.1.2.2 m
      let sF : M -> K := fun m => Classical.choose (eF m)
      let sG : M -> K := fun m => Classical.choose (eG m)
      have hsF : forall m, ExprFiberSum lam pi F m (sF m) := fun m => Classical.choose_spec (eF m)
      have hsG : forall m, ExprFiberSum lam pi G m (sG m) := fun m => Classical.choose_spec (eG m)
      refine WExp.IsSem.add ((ihF sF).mpr (And.intro h.1.2.1 hsF)) ((ihG sG).mpr (And.intro h.1.2.2 hsG)) (fun m => ?_)
      have hu := sumOver_disjoint_union (fun w hc => hdisj w (And.intro hc.1.1 hc.2.1)) (hsF m) (hsG m)
      have hu' : ExprFiberSum lam pi (.alt F G) m (SemiringStr.add (sF m) (sG m)) :=
        (sumOver_congr (fun w => Iff.intro
          (fun hw => by cases hw with
            | inl hl => exact And.intro (Or.inl hl.1) hl.2
            | inr hr => exact And.intro (Or.inr hr.1) hr.2)
          (fun hw => by cases hw.1 with
            | inl hl => exact Or.inl (And.intro hl hw.2)
            | inr hr => exact Or.inr (And.intro hr hw.2)))
          (fun _ _ => rfl)).mp hu
      exact sumOver_unique (h.2 m) hu'
  | @cat F G _ _ hsplit ihF ihG =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | .mul (sU := sF) (sV := sG) hF hG hs =>
        have rF := (ihF sF).mp hF; have rG := (ihG sG).mp hG
        have hsum : forall m, ExprFiberSum lam pi (.cat F G) m (s m) := fun m =>
          (exprFiberSum_cat_equiv lam pi hsplit sF sG rF.2 rG.2 m (s m)).mp (hs m)
        exact And.intro (And.intro (fun m => Exists.intro (s m) (hsum m)) (And.intro rF.1 rG.1)) hsum
    . have eF := fun m => exprValidCond_has_fiberSum lam pi F h.1.2.1 m
      have eG := fun m => exprValidCond_has_fiberSum lam pi G h.1.2.2 m
      let sF : M -> K := fun m => Classical.choose (eF m)
      let sG : M -> K := fun m => Classical.choose (eG m)
      have hsF : forall m, ExprFiberSum lam pi F m (sF m) := fun m => Classical.choose_spec (eF m)
      have hsG : forall m, ExprFiberSum lam pi G m (sG m) := fun m => Classical.choose_spec (eG m)
      refine WExp.IsSem.mul ((ihF sF).mpr (And.intro h.1.2.1 hsF)) ((ihG sG).mpr (And.intro h.1.2.2 hsG)) (fun m => ?_)
      exact (exprFiberSum_cat_equiv lam pi hsplit sF sG hsF hsG m (s m)).mpr (h.2 m)
  | @star F _ hpc ihF =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | .star (sU := sF) (sPow := sPow) hF hPow hs =>
        have rF := (ihF sF).mp hF
        have hsPow : forall n m, ExprFiberSum lam pi (F.pow n) m (sPow n m) :=
          fun n => pow_isSem_to_fiberSum lam pi hpc rF.2 n (hPow n) hF
        have hsum : forall m, ExprFiberSum lam pi (.star F) m (s m) := fun m =>
          (star_fiberSum_equiv lam pi hpc sPow hsPow m (s m)).mp (hs m)
        exact And.intro (And.intro (fun m => Exists.intro (s m) (hsum m))
          (And.intro rF.1 (fun n m => Exists.intro (sPow n m) (hsPow n m)))) hsum
    . have eF := fun m => exprValidCond_has_fiberSum lam pi F h.1.2.1 m
      let sF : M -> K := fun m => Classical.choose (eF m)
      have hsF : forall m, ExprFiberSum lam pi F m (sF m) := fun m => Classical.choose_spec (eF m)
      have hFs := (ihF sF).mpr (And.intro h.1.2.1 hsF)
      let sPow : Nat -> M -> K := fun n m => Classical.choose (h.1.2.2 n m)
      have hsPow : forall n m, ExprFiberSum lam pi (F.pow n) m (sPow n m) :=
        fun n m => Classical.choose_spec (h.1.2.2 n m)
      refine WExp.IsSem.star hFs (fun n => pow_fiberSum_to_isSem lam pi hpc hFs hsF sPow hsPow n) (fun m => ?_)
      exact (star_fiberSum_equiv lam pi hpc sPow hsPow m (s m)).mpr (h.2 m)

/-- **Repaired Lemma 13 (Baudru et al. 2022):** For an unambiguous `E : KleeneRegex A`,
`(substRegex lam pi E)` is valid iff `ExprValidCond lam pi E` holds (all subexpressions *and*
iterated powers `F.pow n` for every `star F` subexpression are summable), and then
its semantics at `m` equals `ExprFiberSum lam pi E m (s m)`. -/
theorem repaired_lemma13 {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] [CountableType A] (lam : A -> M) (pi : A -> K)
    {E : KleeneRegex A} (hu : IsUnambigRegex E) :
    ((substRegex lam pi E).Valid <-> ExprValidCond lam pi E) /\
    (forall s : M -> K, (substRegex lam pi E).IsSem s ->
      forall m : M, ExprFiberSum lam pi E m (s m)) := by
  refine And.intro (Iff.intro (fun hv => ?_) (fun hc => ?_)) (fun s hs => ((repaired_lemma13_aux lam pi hu s).mp hs).2)
  . match hv with | Exists.intro s hs => exact ((repaired_lemma13_aux lam pi hu s).mp hs).1
  . have ex := fun m => exprValidCond_has_fiberSum lam pi E hc m
    exact Exists.intro (fun m => Classical.choose (ex m))
      ((repaired_lemma13_aux lam pi hu _).mpr (And.intro hc (fun m => Classical.choose_spec (ex m))))

private theorem preRational_exprValidCond {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [FinAlpha A] [DecidableEq A] [CountableType A] [CountableType M] [DecidableEq M]
    (hpre : PreRationalMonoid M) (lam : A -> M) (pi : A -> K) (E : KleeneRegex A) :
    ExprValidCond lam pi E := by
  have hall : forall (F : KleeneRegex A) (m : M), Exists (ExprFiberSum lam pi F m) := fun F m =>
    lemma8_regular_summable (isRegular_inter (kleeneRegex_isRegular F) (hpre A (evalWordMorphism lam) m)) pi
  induction E with
  | empty => trivial
  | eps => trivial
  | atom _ => trivial
  | alt F G ihF ihG => exact And.intro (hall (.alt F G)) (And.intro ihF ihG)
  | cat F G ihF ihG => exact And.intro (hall (.cat F G)) (And.intro ihF ihG)
  | star F ihF => exact And.intro (hall (.star F)) (And.intro ihF (fun n => hall (F.pow n)))

/-- **Theorem 12 (Baudru et al. 2022):** Every weighted expression over a pre-rational monoid
and a rationally additive semiring is valid (`W.Valid`). -/
theorem weightedExp_valid {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] (hpre : PreRationalMonoid M) (W : WExp K M) : W.Valid := by
  have hc := preRational_exprValidCond (K := K) hpre (colLam W) (colPi W) (colFinRegex W)
  match ((repaired_lemma13 (colLam W) (colPi W) (lemma15_col_unambig W).1).1).mpr hc with
  | Exists.intro s hs => exact Exists.intro s ((lemma14_col_sem W s).mp hs)

/-- Constructive `M = (Int, +)` counterexample over `RatLang Bool` showing that literal Lemma 13 fails:
all syntactic subexpressions of `E = F^*` (including `E` itself) have summable fiber weights at
every `m : Int`, and `E` is unambiguous, yet `substRegex lam pi E` fails validity because `F^2` is
non-regular at weight `0`. -/
theorem literal_lemma13_counterexample :
    Exists fun lam : Fin 6 -> Int => Exists fun pi : Fin 6 -> RatLang Bool => Exists fun F : KleeneRegex (Fin 6) =>
      IsUnambigRegex (.star F) /\ ExprValidCond lam pi F /\
      (forall m : Int, Exists (ExprFiberSum lam pi (.star F) m)) /\
      Not ((substRegex lam pi (.star F)).Valid) := by
  have atomPow_lang : forall (a : Fin 6) (k : Nat) (w : List (Fin 6)),
      ((KleeneRegex.atom a).pow k).Lang w -> w = List.replicate k a := by
    intro a k; induction k with
    | zero => intro w hw; exact hw
    | succ m ih =>
      intro w hw
      match hw with
      | Exists.intro (p1, p2) (And.intro hc (And.intro ha hb)) =>
        have ha' : p1 = [a] := ha; dsimp only at hc; rw [<- hc, ha', ih p2 hb]; rfl
  have ceF6_sub : forall {G : KleeneRegex (Fin 6)},
      (forall u, G.Lang u -> ceF6.Lang u) -> forall m, Exists (ExprFiberSum ceLam6 cePi6 G m) := by
    intro G hsub m
    refine sumOver_at_most_one _ _ (fun u1 u2 h1 h2 => ?_)
    have heq : evalWord ceLam6 u1 = evalWord ceLam6 u2 := h1.2.trans h2.2.symm
    cases ceF6_lam_val u1 (hsub u1 h1.1) with
    | inl a1 =>
      match a1 with
      | Exists.intro k1 (And.intro hk1 hv1) =>
        have hn1 : Int.ofNat k1 = (k1 : Int) := rfl
        rw [hv1, hn1] at heq
        cases ceF6_lam_val u2 (hsub u2 h2.1) with
        | inl a2 =>
          match a2 with
          | Exists.intro k2 (And.intro hk2 hv2) =>
            have hn2 : Int.ofNat k2 = (k2 : Int) := rfl
            rw [hv2, hn2] at heq; have hk : k1 = k2 := by omega
            rw [hk1, hk2, hk]
        | inr r2 =>
          cases r2 with
          | inl b2 =>
            match b2 with
            | Exists.intro k2 (And.intro _ hv2) =>
              have hn2 : Int.ofNat k2 = (k2 : Int) := rfl; rw [hv2, hn2] at heq; omega
          | inr c2 => cases c2 with | inl p2 => rw [p2.2] at heq; omega | inr p2 => rw [p2.2] at heq; omega
    | inr r1 =>
      cases r1 with
      | inl b1 =>
        match b1 with
        | Exists.intro k1 (And.intro hk1 hv1) =>
          have hn1 : Int.ofNat k1 = (k1 : Int) := rfl
          rw [hv1, hn1] at heq
          cases ceF6_lam_val u2 (hsub u2 h2.1) with
          | inl a2 =>
            match a2 with
            | Exists.intro k2 (And.intro _ hv2) =>
              have hn2 : Int.ofNat k2 = (k2 : Int) := rfl; rw [hv2, hn2] at heq; omega
          | inr r2 =>
            cases r2 with
            | inl b2 =>
              match b2 with
              | Exists.intro k2 (And.intro hk2 hv2) =>
                have hn2 : Int.ofNat k2 = (k2 : Int) := rfl
                rw [hv2, hn2] at heq; have hk : k1 = k2 := by omega
                rw [hk1, hk2, hk]
            | inr c2 => cases c2 with | inl p2 => rw [p2.2] at heq; omega | inr p2 => rw [p2.2] at heq; omega
      | inr c1 =>
        cases c1 with
        | inl p1 =>
          rw [p1.2] at heq
          cases ceF6_lam_val u2 (hsub u2 h2.1) with
          | inl a2 => match a2 with | Exists.intro _ (And.intro _ hv2) => rw [hv2] at heq; omega
          | inr r2 =>
            cases r2 with
            | inl b2 => match b2 with | Exists.intro _ (And.intro _ hv2) => rw [hv2] at heq; omega
            | inr c2 => cases c2 with | inl p2 => exact p1.1.trans p2.1.symm | inr p2 => rw [p2.2] at heq; omega
        | inr p1 =>
          rw [p1.2] at heq
          cases ceF6_lam_val u2 (hsub u2 h2.1) with
          | inl a2 => match a2 with | Exists.intro _ (And.intro _ hv2) => rw [hv2] at heq; omega
          | inr r2 =>
            cases r2 with
            | inl b2 => match b2 with | Exists.intro _ (And.intro _ hv2) => rw [hv2] at heq; omega
            | inr c2 => cases c2 with | inl p2 => rw [p2.2] at heq; omega | inr p2 => exact p1.1.trans p2.1.symm
  have hcond : ExprValidCond ceLam6 cePi6 ceF6 := by
    refine And.intro (ceF6_sub (fun _ h => h))
      (And.intro ?_ (And.intro (ceF6_sub (fun _ h => Or.inr h)) (And.intro trivial trivial)))
    refine And.intro (ceF6_sub (fun _ h => Or.inl h)) (And.intro ?_ ?_)
    . refine And.intro (ceF6_sub (fun _ h => Or.inl (Or.inl h))) (And.intro ?_ trivial)
      refine And.intro (fun m => sumOver_at_most_one _ _ (fun u1 u2 h1 h2 => by
        match (starAtom_lang (0 : Fin 6) u1).mp h1.1, (starAtom_lang (0 : Fin 6) u2).mp h2.1 with
        | Exists.intro k1 hk1, Exists.intro k2 hk2 =>
          have heq := h1.2.trans h2.2.symm
          rw [hk1, hk2, evalWord_rep_int, evalWord_rep_int] at heq
          have hl0 : ceLam6 0 = 3 := rfl; rw [hl0] at heq
          have hn1 : Int.ofNat k1 = (k1 : Int) := rfl; have hn2 : Int.ofNat k2 = (k2 : Int) := rfl
          rw [hn1, hn2] at heq
          have hk : k1 = k2 := by omega
          rw [hk1, hk2, hk]))
        (And.intro trivial (fun n m => sumOver_at_most_one _ _ (fun u1 u2 h1 h2 =>
          (atomPow_lang 0 n u1 h1.1).trans (atomPow_lang 0 n u2 h2.1).symm)))
    . refine And.intro (ceF6_sub (fun _ h => Or.inl (Or.inr h))) (And.intro ?_ trivial)
      refine And.intro (fun m => sumOver_at_most_one _ _ (fun u1 u2 h1 h2 => by
        match (starAtom_lang (1 : Fin 6) u1).mp h1.1, (starAtom_lang (1 : Fin 6) u2).mp h2.1 with
        | Exists.intro k1 hk1, Exists.intro k2 hk2 =>
          have heq := h1.2.trans h2.2.symm
          rw [hk1, hk2, evalWord_rep_int, evalWord_rep_int] at heq
          have hl1 : ceLam6 1 = -3 := rfl; rw [hl1] at heq
          have hn1 : Int.ofNat k1 = (k1 : Int) := rfl; have hn2 : Int.ofNat k2 = (k2 : Int) := rfl
          rw [hn1, hn2] at heq
          have hk : k1 = k2 := by omega
          rw [hk1, hk2, hk]))
        (And.intro trivial (fun n m => sumOver_at_most_one _ _ (fun u1 u2 h1 h2 =>
          (atomPow_lang 1 n u1 h1.1).trans (atomPow_lang 1 n u2 h2.1).symm)))
  refine Exists.intro ceLam6 (Exists.intro cePi6 (Exists.intro ceF6 (And.intro
    (IsUnambigRegex.star ceF6_unambig_and_prefix.2 ceF6_unambig_and_prefix.1)
    (And.intro hcond (And.intro ceStarF6_fiber_summable (fun hv => ?_))))))
  have hc := ((repaired_lemma13 ceLam6 cePi6
    (IsUnambigRegex.star ceF6_unambig_and_prefix.2 ceF6_unambig_and_prefix.1)).1).mp hv
  match hc.2.2 2 0 with
  | Exists.intro s hs =>
    have heq : forall u : List (Fin 6), (ceF6.pow 2).Lang u <-> (KleeneRegex.cat ceF6 ceF6).Lang u := fun u => by
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      . match h with
        | Exists.intro (p1, p2) (And.intro hc1 (And.intro hp1
            (Exists.intro (q1, q2) (And.intro hc2 (And.intro hq1 hq2))))) =>
          have hq2' : q2 = [] := hq2; dsimp only at hc1 hc2; rw [<- hc1, <- hc2, hq2', List.append_nil]
          exact Exists.intro (p1, q1) (And.intro rfl (And.intro hp1 hq1))
      . match h with
        | Exists.intro (u1, u2) (And.intro hc1 (And.intro h1 h2)) =>
          dsimp only at hc1
          exact Exists.intro (u1, u2) (And.intro hc1 (And.intro h1
            (Exists.intro (u2, []) (And.intro (List.append_nil u2) (And.intro h2 rfl)))))
    exact ceF6_cat_zero_not_summable (Exists.intro s
      ((sumOver_congr (fun u => and_congr (heq u) Iff.rfl) (fun _ _ => rfl)).mp hs))

/-! ## Section 3: Glushkov Position Automaton and Equivalence Theorem (`Theorem 16`) -/

private theorem krAtomMem_iff_hasAtom {A : Type} (r : KleeneRegex A) (x : A) :
    krAtomMem r x <-> krHasAtom r x := by
  induction r with
  | empty => exact Iff.rfl | eps => exact Iff.rfl | atom _ => exact Iff.rfl
  | alt _ _ ih1 ih2 => exact or_congr ih1 ih2
  | cat _ _ ih1 ih2 => exact or_congr ih1 ih2
  | star _ ih => exact ih

private theorem krAtomMem_reidxFin {n : Nat} (hn : 0 < n) (r : KleeneRegex Nat)
    (hb : forall i, krHasAtom r i -> i < n) (x : Fin n) :
    krAtomMem (reidxFin n hn r) x -> krHasAtom r x.val := by
  induction r with
  | empty => intro h; cases h
  | eps => intro h; cases h
  | atom i =>
    intro h; dsimp only [reidxFin, krAtomMem] at h
    have hi := hb i rfl; simp only [hi, dite_true] at h
    rw [h]; rfl
  | alt F G ihF ihG =>
    intro h; cases h with
    | inl hF => exact Or.inl (ihF (fun i hi => hb i (Or.inl hi)) hF)
    | inr hG => exact Or.inr (ihG (fun i hi => hb i (Or.inr hi)) hG)
  | cat F G ihF ihG =>
    intro h; cases h with
    | inl hF => exact Or.inl (ihF (fun i hi => hb i (Or.inl hi)) hF)
    | inr hG => exact Or.inr (ihG (fun i hi => hb i (Or.inr hi)) hG)
  | star F ihF => exact ihF hb

private theorem colBuild_linear {K M : Type} (acc : List (Sum K M)) (W : WExp K M) :
    LinearRegex (colBuild acc W).2 := by
  induction W generalizing acc with
  | const _ => trivial
  | gen _ => trivial
  | add U V ihU ihV =>
    have hpU := colBuild_props acc U; have hpV := colBuild_props (colBuild acc U).1 V
    refine And.intro (ihU acc) (And.intro (ihV _) (fun i hU hV => ?_))
    have b1 := (hpU.2.2 i ((krAtomMem_iff_hasAtom _ i).mp hU)).2
    have b2 := (hpV.2.2 i ((krAtomMem_iff_hasAtom _ i).mp hV)).1
    omega
  | mul U V ihU ihV =>
    have hpU := colBuild_props acc U; have hpV := colBuild_props (colBuild acc U).1 V
    refine And.intro (ihU acc) (And.intro (ihV _) (fun i hU hV => ?_))
    have b1 := (hpU.2.2 i ((krAtomMem_iff_hasAtom _ i).mp hU)).2
    have b2 := (hpV.2.2 i ((krAtomMem_iff_hasAtom _ i).mp hV)).1
    omega
  | star U ihU => exact ihU acc

private theorem reidxFin_linear {n : Nat} (hn : 0 < n) {r : KleeneRegex Nat}
    (hb : forall i, krHasAtom r i -> i < n) (hlin : LinearRegex r) :
    LinearRegex (reidxFin n hn r) := by
  induction r with
  | empty => trivial | eps => trivial | atom _ => trivial
  | alt F G ihF ihG =>
    have hbF : forall i, krHasAtom F i -> i < n := fun i h => hb i (Or.inl h)
    have hbG : forall i, krHasAtom G i -> i < n := fun i h => hb i (Or.inr h)
    refine And.intro (ihF hbF hlin.1) (And.intro (ihG hbG hlin.2.1) (fun x hF hG => ?_))
    exact hlin.2.2 x.val ((krAtomMem_iff_hasAtom F _).mpr (krAtomMem_reidxFin hn F hbF x hF))
      ((krAtomMem_iff_hasAtom G _).mpr (krAtomMem_reidxFin hn G hbG x hG))
  | cat F G ihF ihG =>
    have hbF : forall i, krHasAtom F i -> i < n := fun i h => hb i (Or.inl h)
    have hbG : forall i, krHasAtom G i -> i < n := fun i h => hb i (Or.inr h)
    refine And.intro (ihF hbF hlin.1) (And.intro (ihG hbG hlin.2.1) (fun x hF hG => ?_))
    exact hlin.2.2 x.val ((krAtomMem_iff_hasAtom F _).mpr (krAtomMem_reidxFin hn F hbF x hF))
      ((krAtomMem_iff_hasAtom G _).mpr (krAtomMem_reidxFin hn G hbG x hG))
  | star F ihF => exact ihF hb hlin

/-- Convert a weighted expression `W : WExp K M` to an equivalent `WAutomaton K M` via `col` and Glushkov. -/
def wexpToAutomaton {K M : Type} [SemiringStr K] [MonoidStr M] (W : WExp K M) : WAutomaton K M :=
  glushkovWAutomaton (colFinRegex W) (colLam W) (colPi W)

/-- Convert a weighted automaton `A : WAutomaton K M` to an equivalent `WExp K M` via `dfaToRegex`. -/
def automatonToWExp {K M : Type} [SemiringStr K] [MonoidStr M] (A : WAutomaton K M) : WExp K M :=
  substRegex A.label A.weight (dfaToRegex A.runDFA)

/-- **Theorem 16 (Baudru et al. 2022):** Over any pre-rational monoid `M` and rationally
additive semiring `K`, weighted expressions and weighted automata compute the exact same series. -/
theorem kleeneTheorem_equivalence {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] (hpre : PreRationalMonoid M) :
    (forall (W : WExp K M) (s : M -> K), W.IsSem s <-> forall m : M, (wexpToAutomaton W).Sem m (s m)) /\
    (forall (A : WAutomaton K M) (s : M -> K), (automatonToWExp A).IsSem s <-> forall m : M, A.Sem m (s m)) := by
  refine And.intro (fun W s => ?_) (fun A s => ?_)
  . have hl := colBuild_linear ([] : List (Sum K M)) W.una
    have hb : forall i, krHasAtom (colBuild [] W.una).2 i -> i < (colAtoms W).length :=
      fun i hi => ((colBuild_props [] W.una).2.2 i hi).2
    have hlin : LinearRegex (colFinRegex W) := reidxFin_linear (colBuild_nonempty_acc [] W.una) hb hl
    have hlem := repaired_lemma13 (colLam W) (colPi W) (lemma15_col_unambig W).1
    have hcond := preRational_exprValidCond (K := K) hpre (colLam W) (colPi W) (colFinRegex W)
    refine (lemma14_col_sem W s).symm.trans (Iff.intro (fun h m => ?_) (fun h => ?_))
    . dsimp only [wexpToAutomaton]
      exact (glushkovWAutomaton_sem hlin (colLam W) (colPi W) m (s m)).mpr (hlem.2 s h m)
    . have hs' : forall m : M, ExprFiberSum (colLam W) (colPi W) (colFinRegex W) m (s m) := fun m => by
        have hm := h m; dsimp only [wexpToAutomaton] at hm
        exact (glushkovWAutomaton_sem hlin (colLam W) (colPi W) m (s m)).mp hm
      match hlem.1.mpr hcond with
      | Exists.intro s0 hs0 =>
        have heq : s = s0 := funext fun m => sumOver_unique (hs' m) (hlem.2 s0 hs0 m)
        rw [heq]; exact hs0
  . letI : CountableType A.E := countableOfFinAlpha
    have hlem := repaired_lemma13 A.label A.weight (dfaToRegex_unambig A.runDFA)
    have hcond := preRational_exprValidCond (K := K) hpre A.label A.weight (dfaToRegex A.runDFA)
    have hlang : forall (m : M) (k : K),
        ExprFiberSum A.label A.weight (dfaToRegex A.runDFA) m k <-> A.Sem m k := fun m k =>
      sumOver_congr (fun w => and_congr (dfaToRegex_spec A.runDFA w) Iff.rfl) (fun _ _ => rfl)
    refine Iff.intro (fun h m => ?_) (fun h => ?_)
    . dsimp only [automatonToWExp] at h
      exact (hlang m (s m)).mp (hlem.2 s h m)
    . match hlem.1.mpr hcond with
      | Exists.intro s0 hs0 =>
        have heq : s = s0 := funext fun m => sumOver_unique ((hlang m (s m)).mpr (h m)) (hlem.2 s0 hs0 m)
        rw [heq]; dsimp only [automatonToWExp]; exact hs0

/-! ## Section 4: Repaired Bounded-Ambiguity Correspondence (`Theorem 19`, `k : Nat`) -/

/-- Repaired ambiguity-tracking lift mapping `0` to `(0, 0)` and nonzero `k` to `(k, 1)`
so zero-weight branches contribute `0` ambiguity even for `k = 0` (`Repaired Theorem 19`). -/
def liftAmbK {K : Type} [SemiringStr K] [DecidableEq K] (k : K) : Prod K NatInfty :=
  if k = SemiringStr.zero then (SemiringStr.zero, SemiringStr.zero) else (k, SemiringStr.one)

/-- Product `IsSem` decomposition over `(s, amb)`. -/
def WExp.AmbSem {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] [DecidableEq K]
    (W : WExp K M) (s : M -> K) (amb : M -> NatInfty) : Prop :=
  (W.mapWeight liftAmbK).IsSem (fun m => (s m, amb m))

/-- Nonzero-transition pruned ambiguity semantics for a `WAutomaton`. -/
def WAutomaton.AmbSem {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M] [DecidableEq K]
    (A : WAutomaton K M) (s : M -> K) (amb : M -> NatInfty) : Prop :=
  forall m : M, (A.pruneZero.mapWeight (fun k => (k, (SemiringStr.one : NatInfty)))).Sem m (s m, amb m)

private theorem liftAmbK_fst {K : Type} [SemiringStr K] [DecidableEq K] (k : K) : (liftAmbK k).1 = k := by
  dsimp only [liftAmbK]; split
  . next h => exact h.symm
  . rfl

private theorem liftAmbK_one {K : Type} [SemiringStr K] [DecidableEq K]
    (hne01 : Not ((SemiringStr.one : K) = SemiringStr.zero)) :
    liftAmbK (SemiringStr.one : K) = (SemiringStr.one, SemiringStr.one) := by
  dsimp only [liftAmbK]; split
  . next h => exact False.elim (hne01 h)
  . rfl

private theorem liftAmbK_eq_zero_iff {K : Type} [SemiringStr K] [DecidableEq K] (k : K) :
    liftAmbK k = (SemiringStr.zero, SemiringStr.zero) <-> k = SemiringStr.zero := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . have hf := congrArg Prod.fst h; rw [liftAmbK_fst] at hf; exact hf
  . rw [h]; dsimp only [liftAmbK]; split; rfl; next hno => exact False.elim (hno rfl)

private theorem mapWeight_una_liftAmbK {K M : Type} [SemiringStr K] [DecidableEq K]
    (hne01 : Not ((SemiringStr.one : K) = SemiringStr.zero)) (W : WExp K M) :
    (W.mapWeight liftAmbK).una = W.una.mapWeight liftAmbK := by
  induction W with
  | const _ => rfl
  | gen _ => rfl
  | add U V ihU ihV => simp only [WExp.mapWeight, WExp.una, ihU, ihV]
  | mul U V ihU ihV => simp only [WExp.mapWeight, WExp.una, ihU, ihV]
  | star U ihU =>
    simp only [WExp.mapWeight, WExp.una, ihU]
    change WExp.mul (.star (U.una.mapWeight liftAmbK)) (.const SemiringStr.one) =
      WExp.mul (.star (U.una.mapWeight liftAmbK)) (.const (liftAmbK SemiringStr.one))
    rw [liftAmbK_one hne01]; rfl

private theorem colBuild_lift_inv {K M : Type} [SemiringStr K] [DecidableEq K]
    (acc : List (Sum (Prod K NatInfty) M)) (U : WExp K M)
    (hacc : forall x, Membership.mem acc x ->
      match x with | .inl p => liftAmbK p.1 = p | .inr _ => True) :
    forall x, Membership.mem (colBuild acc (U.mapWeight liftAmbK)).1 x ->
      match x with | .inl p => liftAmbK p.1 = p | .inr _ => True := by
  induction U generalizing acc with
  | const k =>
    intro x hx; dsimp only [WExp.mapWeight, colBuild] at hx
    cases List.mem_append.mp hx with
    | inl hl => exact hacc x hl
    | inr hr =>
      cases hr with
      | head => change liftAmbK (liftAmbK k).1 = liftAmbK k; rw [liftAmbK_fst]
      | tail _ ht => cases ht
  | gen m =>
    intro x hx; dsimp only [WExp.mapWeight, colBuild] at hx
    cases List.mem_append.mp hx with
    | inl hl => exact hacc x hl
    | inr hr => cases hr with | head => trivial | tail _ ht => cases ht
  | add U V ihU ihV => exact ihV _ (ihU acc hacc)
  | mul U V ihU ihV => exact ihV _ (ihU acc hacc)
  | star U ihU => exact ihU acc hacc

private theorem colPi_liftAmbK {K M : Type} [SemiringStr K] [DecidableEq K]
    (hne01 : Not ((SemiringStr.one : K) = SemiringStr.zero))
    (W : WExp K M) (i : Fin (colAtoms (W.mapWeight liftAmbK)).length) :
    liftAmbK (colPi (W.mapWeight liftAmbK) i).1 = colPi (W.mapWeight liftAmbK) i := by
  have hmem_all : forall x, Membership.mem (colAtoms (W.mapWeight liftAmbK)) x ->
      match x with | .inl p => liftAmbK p.1 = p | .inr _ => True := by
    unfold colAtoms
    rw [mapWeight_una_liftAmbK hne01 W]
    exact colBuild_lift_inv [] W.una (fun _ h => by cases h)
  have hmem := hmem_all ((colAtoms (W.mapWeight liftAmbK)).get i) (List.getElem_mem i.isLt)
  unfold colPi
  cases hc : (colAtoms (W.mapWeight liftAmbK)).get i with
  | inl p =>
    dsimp only [hc]
    rw [hc] at hmem; exact hmem
  | inr m =>
    dsimp only [hc]
    change liftAmbK (SemiringStr.one : K) = (SemiringStr.one, SemiringStr.one)
    exact liftAmbK_one hne01

private theorem subst_mapWeight_liftAmbK {K M A : Type} [SemiringStr K] [DecidableEq K] [MonoidStr M]
    (hne01 : Not ((SemiringStr.one : K) = SemiringStr.zero))
    (lam : A -> M) (w : A -> K) (hw : forall a, Not (w a = SemiringStr.zero)) (r : KleeneRegex A) :
    ((substRegex lam (fun a => (w a, (SemiringStr.one : NatInfty))) r).mapWeight Prod.fst).mapWeight liftAmbK =
      substRegex lam (fun a => (w a, (SemiringStr.one : NatInfty))) r := by
  induction r with
  | empty =>
    dsimp only [substRegex, WExp.mapWeight]
    exact congrArg WExp.const ((liftAmbK_eq_zero_iff (SemiringStr.zero : K)).mpr rfl)
  | eps =>
    dsimp only [substRegex, WExp.mapWeight]
    exact congrArg WExp.const (liftAmbK_one hne01)
  | atom a =>
    dsimp only [substRegex, WExp.mapWeight]
    refine congrArg (WExp.mul _) (congrArg WExp.const ?_)
    dsimp only [liftAmbK]; split
    . next hz => exact False.elim (hw a hz)
    . rfl
  | alt F G ihF ihG => dsimp only [substRegex, WExp.mapWeight]; rw [ihF, ihG]
  | cat F G ihF ihG => dsimp only [substRegex, WExp.mapWeight]; rw [ihF, ihG]
  | star F ihF => dsimp only [substRegex, WExp.mapWeight]; rw [ihF]

private def mapRunState {Q1 Q2 : Type} (f : Q1 -> Q2) : RunState Q1 -> RunState Q2
  | .start => .start
  | .atQ q => .atQ (f q)
  | .dead => .dead

private theorem list_map_id_pointwise {A B : Type} (f : A -> B) (g : B -> A)
    (hinv : forall x, g (f x) = x) (w : List A) : (w.map f).map g = w := by
  induction w with
  | nil => rfl
  | cons a w ih => dsimp only [List.map]; rw [hinv, ih]

private theorem automaton_edge_bij {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    (A1 A2 : WAutomaton K M) (toQ : A1.Q -> A2.Q) (ofQ : A2.Q -> A1.Q)
    (hql : forall q, ofQ (toQ q) = q) (hqr : forall q, toQ (ofQ q) = q)
    (hinit : forall q, A2.isInit (toQ q) = A1.isInit q)
    (hfin : forall q, A2.isFinal (toQ q) = A1.isFinal q)
    (toE : A1.E -> A2.E) (ofE : A2.E -> A1.E)
    (hel : forall e, ofE (toE e) = e) (her : forall e, toE (ofE e) = e)
    (hsrc : forall e, A2.src (toE e) = toQ (A1.src e))
    (hdst : forall e, A2.dst (toE e) = toQ (A1.dst e))
    (hlbl : forall e, A2.label (toE e) = A1.label e)
    (hwt : forall e, A2.weight (toE e) = A1.weight e)
    (m : M) (s : K) : A1.Sem m s <-> A2.Sem m s := by
  letI : CountableType A1.E := countableOfFinAlpha
  letI : CountableType A2.E := countableOfFinAlpha
  have hstep : forall rs e,
      A2.runDFA.step (mapRunState toQ rs) (toE e) = mapRunState toQ (A1.runDFA.step rs e) := by
    intro rs e; cases rs with
    | start =>
      dsimp only [WAutomaton.runDFA, mapRunState]; rw [hsrc, hinit]
      cases A1.isInit (A1.src e) <;> simp [hdst]
    | atQ q =>
      dsimp only [WAutomaton.runDFA, mapRunState]; rw [hsrc]
      letI := A1.decQ; letI := A2.decQ
      by_cases h : A1.src e = q
      . simp [h, hdst]
      . have h2 : Not (toQ (A1.src e) = toQ q) := fun he =>
          h (by have := congrArg ofQ he; rw [hql, hql] at this; exact this)
        simp [h, h2]
    | dead => rfl
  have hrun : forall (rs : RunState A1.Q) (w : List A1.E),
      A2.runDFA.run (mapRunState toQ rs) (w.map toE) = mapRunState toQ (A1.runDFA.run rs w) := by
    intro rs w; induction w generalizing rs with
    | nil => rfl
    | cons e es ih =>
      let step1 : RunState A1.Q := A1.runDFA.step rs e
      have hstep1 : A2.runDFA.step (mapRunState toQ rs) (toE e) = mapRunState toQ step1 := hstep rs e
      change A2.runDFA.run (A2.runDFA.step (mapRunState toQ rs) (toE e)) (List.map toE es) =
        mapRunState toQ (A1.runDFA.run step1 es)
      rw [hstep1]
      exact ih step1
  have hacc : forall rs, A2.runDFA.accept (mapRunState toQ rs) = A1.runDFA.accept rs := by
    intro rs; cases rs with
    | dead => rfl
    | atQ q => dsimp only [WAutomaton.runDFA, mapRunState]; rw [hfin]
    | start =>
      apply Bool.eq_iff_iff.mpr
      dsimp only [WAutomaton.runDFA, mapRunState]
      simp only [List.any_eq_true, Bool.and_eq_true]
      refine Iff.intro (fun hex => ?_) (fun hex => ?_)
      . cases hex with
        | intro q2 hq2 =>
          cases hq2 with
          | intro _ hq2 =>
            refine Exists.intro (ofQ q2) (And.intro (@FinAlpha.mem_univ A1.Q A1.finQ _) ?_)
            rw [<- hinit (ofQ q2), <- hfin (ofQ q2), hqr]; exact hq2
      . cases hex with
        | intro q1 hq1 =>
          cases hq1 with
          | intro _ hq1 =>
            refine Exists.intro (toQ q1) (And.intro (@FinAlpha.mem_univ A2.Q A2.finQ _) ?_)
            rw [hinit, hfin]; exact hq1
  have hacc_run : forall w, A2.AcceptsRun (w.map toE) <-> A1.AcceptsRun w := fun w => by
    unfold WAutomaton.AcceptsRun FinDFA.Accepts
    let s1 : RunState A1.Q := A1.runDFA.start
    change (A2.runDFA.accept (A2.runDFA.run (mapRunState toQ s1) (List.map toE w)) = true) <->
      (A1.runDFA.accept (A1.runDFA.run s1 w) = true)
    rw [hrun s1 w, hacc (A1.runDFA.run s1 w)]
  have hlbl_w : forall w, evalWord A2.label (w.map toE) = evalWord A1.label w := fun w => by
    induction w with | nil => rfl | cons e es ih => simp [evalWord, hlbl, ih]
  have hwt_w : forall w, evalWordMult A2.weight (w.map toE) = evalWordMult A1.weight w := fun w => by
    induction w with | nil => rfl | cons e es ih => simp [evalWordMult, hwt, ih]
  have hml : forall w : List A1.E, (w.map toE).map ofE = w := fun w =>
    list_map_id_pointwise toE ofE hel w
  have hmr : forall v : List A2.E, (v.map ofE).map toE = v := fun v =>
    list_map_id_pointwise ofE toE her v
  dsimp only [WAutomaton.Sem]
  refine sumOver_bijection (List.map toE) (List.map ofE) ?_ ?_ s
  . intro w hw
    exact And.intro (And.intro ((hacc_run w).mpr hw.1) ((hlbl_w w).trans hw.2))
      (And.intro (hml w) (hwt_w w))
  . intro v hv
    have hv' : (v.map ofE).map toE = v := hmr v
    have ha1 : A1.AcceptsRun (v.map ofE) := (hacc_run (v.map ofE)).mp (by rw [hv']; exact hv.1)
    have hl1 : evalWord A1.label (v.map ofE) = m :=
      (hlbl_w (v.map ofE)).symm.trans (by rw [hv']; exact hv.2)
    exact And.intro (And.intro ha1 hl1) (And.intro hv' (by rw [<- hwt_w (v.map ofE), hv']))

/-- **Repaired Theorem 19 (Baudru et al. 2022, Section 6, for all `k : Nat` including `k = 0`):**
over any pre-rational monoid `M` and nontrivial RAS `K`, expressions and zero-pruned automata
effectively translate in both directions while preserving exact semantics `s` and ambiguity `amb`
(hence bounded ambiguity `<= k` for every `k : Nat`, including `k = 0`). -/
theorem repaired_theorem19 {K M : Type} [RationallyAdditiveSemiring K] [DecidableEq K] [MonoidStr M]
    [CountableType M] [DecidableEq M] (hpre : PreRationalMonoid M)
    (hne01 : Not ((SemiringStr.one : K) = SemiringStr.zero)) :
    (forall W : WExp K M, Exists fun B : WAutomaton K M =>
      forall (s : M -> K) (amb : M -> NatInfty), W.AmbSem s amb <-> B.AmbSem s amb) /\
    (forall A : WAutomaton K M, Exists fun W : WExp K M =>
      forall (s : M -> K) (amb : M -> NatInfty), W.AmbSem s amb <-> A.AmbSem s amb) := by
  refine And.intro (fun W => ?_) (fun A => ?_)
  . let A0 : WAutomaton (Prod K NatInfty) M := wexpToAutomaton (W.mapWeight liftAmbK)
    let B : WAutomaton K M := (A0.mapWeight Prod.fst).pruneZero
    refine Exists.intro B (fun s amb => ?_)
    have hT16 := (kleeneTheorem_equivalence (K := Prod K NatInfty) hpre).1 (W.mapWeight liftAmbK)
      (fun m => (s m, amb m))
    have hed : forall e : A0.E, A0.weight e = liftAmbK (A0.weight e).1 := fun e => by
      dsimp only [A0, wexpToAutomaton, glushkovWAutomaton]
      exact (colPi_liftAmbK hne01 W e.val.2).symm
    have hnonzero : forall e : A0.E,
        Not ((A0.weight e).1 = SemiringStr.zero) <-> Not (A0.weight e = SemiringStr.zero) := fun e => by
      refine not_congr (Iff.intro (fun h1 => ?_) (fun h => congrArg Prod.fst h))
      rw [hed e, h1]; exact (liftAmbK_eq_zero_iff (SemiringStr.zero : K)).mpr rfl
    let B1 : WAutomaton (Prod K NatInfty) M :=
      B.pruneZero.mapWeight (fun k => (k, (SemiringStr.one : NatInfty)))
    have hbij : forall m : M, B1.Sem m (s m, amb m) <-> A0.pruneZero.Sem m (s m, amb m) := fun m => by
      let toE : B1.E -> A0.pruneZero.E := fun e =>
        Subtype.mk e.val.val (fun hz => e.val.property (congrArg Prod.fst hz))
      let ofE : A0.pruneZero.E -> B1.E := fun e =>
        let h1 : Not ((A0.weight e.val).1 = SemiringStr.zero) := (hnonzero e.val).mpr e.property
        Subtype.mk (Subtype.mk e.val h1) h1
      refine automaton_edge_bij B1 A0.pruneZero id id (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) toE ofE
        (fun e => by cases e with | mk e1 _ => cases e1 with | mk e0 _ => rfl)
        (fun e => by cases e with | mk e0 _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun e => ?_) m (s m, amb m)
      change A0.weight e.val.val = ((A0.weight e.val.val).1, (SemiringStr.one : NatInfty))
      rw [hed e.val.val]; dsimp only [liftAmbK]; split
      . next hz => exact False.elim (e.val.property hz)
      . rfl
    exact hT16.trans (forall_congr' (fun m => (A0.pruneZero_sem m (s m, amb m)).symm.trans (hbij m).symm))
  . let A1 : WAutomaton (Prod K NatInfty) M := A.pruneZero.mapWeight (fun k => (k, SemiringStr.one))
    let W : WExp K M := (automatonToWExp A1).mapWeight Prod.fst
    refine Exists.intro W (fun s amb => ?_)
    have hw_eq : W.mapWeight liftAmbK = automatonToWExp A1 := by
      dsimp only [W, automatonToWExp, A1, WAutomaton.mapWeight]
      exact subst_mapWeight_liftAmbK hne01 _ _ (fun e => e.property) _
    unfold WExp.AmbSem
    rw [hw_eq]
    exact (kleeneTheorem_equivalence (K := Prod K NatInfty) hpre).2 A1 (fun m => (s m, amb m))

/-- Explicit `k = 0` counterexample showing why naive `k |-> (k, 1)` fails at `k = 0`:
on `WExp.const (SemiringStr.zero : NatInfty)`, literal `Def 7` assigns ambiguity
`NatInfty.finite 1 > 0` at `0 : Nat`, whereas `liftAmbK` assigns ambiguity `NatInfty.finite 0`. -/
theorem amb_zero_counterexample :
    let naiveLift : NatInfty -> Prod NatInfty NatInfty := fun k => (k, SemiringStr.one)
    let W0 : WExp NatInfty Nat := .const SemiringStr.zero
    (exists s1 : Nat -> Prod NatInfty NatInfty,
      (W0.mapWeight naiveLift).IsSem s1 /\ (s1 0).2 = NatInfty.finite 1) /\
    (exists s2 : Nat -> Prod NatInfty NatInfty,
      (W0.mapWeight liftAmbK).IsSem s2 /\ (s2 0).2 = NatInfty.finite 0) := by
  refine And.intro
    (Exists.intro (fun m => if m = (0 : Nat) then (SemiringStr.zero, NatInfty.finite 1)
      else (SemiringStr.zero, SemiringStr.zero))
      (And.intro (WExp.IsSem.const _ _ (fun m => by
        change (if m = (0 : Nat) then (SemiringStr.zero, NatInfty.finite 1)
          else (SemiringStr.zero, SemiringStr.zero)) =
          (if m = (0 : Nat) then (SemiringStr.zero, SemiringStr.one) else SemiringStr.zero)
        by_cases hm : m = 0 <;> simp [hm] <;> rfl)) rfl))
    (Exists.intro (fun _ => (SemiringStr.zero, SemiringStr.zero))
      (And.intro (WExp.IsSem.const _ _ (fun m => by
        change (SemiringStr.zero, SemiringStr.zero) =
          (if m = (0 : Nat) then liftAmbK SemiringStr.zero else SemiringStr.zero)
        have h0 : liftAmbK (SemiringStr.zero : NatInfty) = (SemiringStr.zero, SemiringStr.zero) :=
          (liftAmbK_eq_zero_iff (SemiringStr.zero : NatInfty)).mpr rfl
        by_cases hm : m = 0 <;> simp [hm, h0] <;> rfl)) rfl))




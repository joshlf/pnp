/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LhoteMS19SemigroupCore
import PNP.LhoteMS19RamseyAndLettersCore

/-!
# Lhote-Michielini-Skrzypczak (MFCS 2019), Module 3: Counting, Ordering, Subsequences, and Polynomials

This module formalizes Sections 3.3 through 3.6 of Lhote, Michielini, and Skrzypczak
(*Uniformisation Gives the Full Strength of Regular Languages*, MFCS 2019, pp. 61:7-61:11)
in pure Lean 4 without Mathlib (`ml = 0, R = 0`):

- Section 3.3 (`Lemma 10`, `Claims 11-12`, `Corollary 13`): single-letter exact-1 test
  `[exists=1 a]_A in Rec V`, with explicit `[LhoteMS19-P2-5]` repair (`L_q^y` and symmetric case
  split for `L_1^x` / `L_1^y`).
- Section 3.4 (`Lemma 14`): disjoint ordered letter appearance `A^* a_0 A^* ... a_{p-1} A^* in Rec V`.
- Section 3.5 (`Lemma 15`, `Corollary 17`): general subsequences `[exists a_0 < ... < a_{p-1}]_A`
  via `Fact 16`, and disjoint star products `A_0^* ... A_{p-1}^* \ {eps} in Rec V`.
- Section 3.6 (`Lemma 18`, `Remark 19`): polynomials over finite sub-alphabets belong to `Rec V`
  and are closed under finite union and concatenation.
-/

namespace PNP.LhoteMS19

/-! ## Section 1: Counting Letters (`Lemma 10`, `Claims 11-12`, `Corollary 13`) -/

/-- Exact-1 occurrence language `[exists=1 a]_A` of nonempty words over `A` containing `a` once. -/
def exactOneLang (A : Type) [DecidableEq A] (a : A) : PosLang A where
  mem := fun w => Not (w = []) /\ (w.filter (fun x => decide (x = a))).length = 1
  nonempty := fun h => h.1

/-- Subset exact-1 occurrence language `[exists=1 P]_A` (`Corollary 13`). -/
def exactOneSubsetLang (A : Type) (P : A -> Prop) [DecidablePred P] : PosLang A where
  mem := fun w => Not (w = []) /\ (w.filter (fun x => decide (P x))).length = 1
  nonempty := fun h => h.1

/-- First-coordinate test alphabet `{x, y, z}` (`Fin 3`) for `Lemma 10`. -/
abbrev l10X : Fin 3 := (0 : Fin 3)

/-- Second letter `y` of `{x, y, z}` (`Fin 3`) for `Lemma 10`. -/
abbrev l10Y : Fin 3 := (1 : Fin 3)

/-- Third letter `z` of `{x, y, z}` (`Fin 3`) for `Lemma 10`. -/
abbrev l10Z : Fin 3 := (2 : Fin 3)

/-- Second-coordinate symbol `\otimes` (`0 : Fin 4`) for `Lemma 10`. -/
abbrev l10Otimes : Fin 4 := (0 : Fin 4)

/-- Second-coordinate symbol `\oplus` (`1 : Fin 4`) for `Lemma 10`. -/
abbrev l10Oplus : Fin 4 := (1 : Fin 4)

/-- Second-coordinate symbol `\ominus` (`2 : Fin 4`) for `Lemma 10`. -/
abbrev l10Ominus : Fin 4 := (2 : Fin 4)

/-- Second-coordinate symbol `\odot` (`3 : Fin 4`) for `Lemma 10`. -/
abbrev l10Odot : Fin 4 := (3 : Fin 4)

/-- Alphabet predicate for relation `R^x` in `Lemma 10`:
    `{(x, \oplus), (x, \ominus), (y, \otimes), (z, \odot)}`. -/
def l10PredRx (c : Prod (Fin 3) (Fin 4)) : Prop :=
  c = (l10X, l10Oplus) \/ c = (l10X, l10Ominus) \/ c = (l10Y, l10Otimes) \/ c = (l10Z, l10Odot)

/-- Decidable instance for `l10PredRx`. -/
instance instDecPredRx : DecidablePred l10PredRx := fun c =>
  inferInstanceAs (Decidable
    (c = (l10X, l10Oplus) \/ c = (l10X, l10Ominus) \/ c = (l10Y, l10Otimes) \/ c = (l10Z, l10Odot)))

/-- Alphabet predicate for relation `R^y` in `Lemma 10`:
    `{(x, \otimes), (y, \oplus), (y, \ominus), (z, \odot)}`. -/
def l10PredRy (c : Prod (Fin 3) (Fin 4)) : Prop :=
  c = (l10X, l10Otimes) \/ c = (l10Y, l10Oplus) \/ c = (l10Y, l10Ominus) \/ c = (l10Z, l10Odot)

/-- Decidable instance for `l10PredRy`. -/
instance instDecPredRy : DecidablePred l10PredRy := fun c =>
  inferInstanceAs (Decidable
    (c = (l10X, l10Otimes) \/ c = (l10Y, l10Oplus) \/ c = (l10Y, l10Ominus) \/ c = (l10Z, l10Odot)))

/-- Relation `R^x = {(x,\oplus), (x,\ominus), (y,\otimes), (z,\odot)}^\oplus`. -/
def l10Rx : PosLang (Prod (Fin 3) (Fin 4)) :=
  subsetAllLettersLang (Prod (Fin 3) (Fin 4)) l10PredRx

/-- Relation `R^y = {(x,\otimes), (y,\oplus), (y,\ominus), (z,\odot)}^\oplus`. -/
def l10Ry : PosLang (Prod (Fin 3) (Fin 4)) :=
  subsetAllLettersLang (Prod (Fin 3) (Fin 4)) l10PredRy

/-- Combined relation `R = R^x union R^y` in `Lemma 10`. -/
def l10R : PosLang (Prod (Fin 3) (Fin 4)) :=
  unionLang l10Rx l10Ry

/-- Membership of `l10R` in `Rec V` via `Corollary 9` and union closure (`Theorem 5`). -/
theorem l10R_in_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V)) :
    Rec V l10R :=
  rec_unionLang hPV
    (corollary9_subsetAllLetters_rec hPV hV hunif _ l10PredRx)
    (corollary9_subsetAllLetters_rec hPV hV hunif _ l10PredRy)

/-- Relation `L_p^x` over `{(x, \otimes), (z, \odot)}^+` where `(x, \otimes)` occurs `p` times. -/
def l10Lx (p : Nat) : PosLang (Prod (Fin 3) (Fin 4)) where
  mem := fun z => Not (z = []) /\
    (forall c, Membership.mem z c -> c = (l10X, l10Otimes) \/ c = (l10Z, l10Odot)) /\
    (z.filter (fun c => decide (c = (l10X, l10Otimes)))).length = p
  nonempty := fun h => h.1

/-- Relation `L_q^y` over `{(y, \otimes), (z, \odot)}^+` where `(y, \otimes)` occurs `q` times. -/
def l10Ly (q : Nat) : PosLang (Prod (Fin 3) (Fin 4)) where
  mem := fun z => Not (z = []) /\
    (forall c, Membership.mem z c -> c = (l10Y, l10Otimes) \/ c = (l10Z, l10Odot)) /\
    (z.filter (fun c => decide (c = (l10Y, l10Otimes)))).length = q
  nonempty := fun h => h.1

/-- Parameterized relation-alphabet predicate for `R^{x0}` with main letter `x0`,
    secondary letter `y0`, and inert `z`. -/
def l10PredSide (x0 y0 : Fin 3) (c : Prod (Fin 3) (Fin 4)) : Prop :=
  c = (x0, l10Oplus) \/ c = (x0, l10Ominus) \/ c = (y0, l10Otimes) \/ c = (l10Z, l10Odot)

/-- Parameterized alternating witness choosing `\oplus`, `\ominus` on `x0`, `\otimes` on `y0`,
    and `\odot` on `l10Z`. -/
def l10AltWitness (x0 y0 : Fin 3) : List (Fin 3) -> Bool -> List (Fin 4)
  | [], _ => []
  | a :: xs, flag =>
      if a = x0 then
        (if flag then l10Oplus else l10Ominus) :: l10AltWitness x0 y0 xs false
      else if a = y0 then l10Otimes :: l10AltWitness x0 y0 xs flag
      else l10Odot :: l10AltWitness x0 y0 xs flag

/-- Length invariant for `l10AltWitness`. -/
theorem l10AltWitness_length (x0 y0 : Fin 3) :
    forall (w : List (Fin 3)) (flag : Bool), (l10AltWitness x0 y0 w flag).length = w.length
  | [], _ => rfl
  | a :: xs, flag => by
      simp only [l10AltWitness]
      by_cases hx : a = x0
      . simp [hx, l10AltWitness_length x0 y0 xs]
      . by_cases hy : a = y0
        . have hne : Not (y0 = x0) := by rw [<- hy]; exact hx
          simp [hy, hne, l10AltWitness_length x0 y0 xs]
        . simp [hx, hy, l10AltWitness_length x0 y0 xs]

/-- Exhaustive case lemma for `Fin 3` into `l10X`, `l10Y`, `l10Z`. -/
theorem fin3_cases_l10 (a : Fin 3) : a = l10X \/ a = l10Y \/ a = l10Z :=
  match a with
  | Fin.mk 0 _ => Or.inl rfl
  | Fin.mk 1 _ => Or.inr (Or.inl rfl)
  | Fin.mk 2 _ => Or.inr (Or.inr rfl)

/-- Every pair produced by `l10AltWitness x0 y0` satisfies `l10PredSide x0 y0`. -/
theorem l10AltWitness_pred (x0 y0 : Fin 3)
    (hxz : Not (x0 = l10Z)) (hyz : Not (y0 = l10Z)) (hxy : Not (x0 = y0)) :
    forall (w : List (Fin 3)) (flag : Bool) c,
      Membership.mem (w.zip (l10AltWitness x0 y0 w flag)) c -> l10PredSide x0 y0 c
  | [], _, _, hc => absurd hc List.not_mem_nil
  | a :: xs, flag, c, hc => by
      simp only [l10AltWitness] at hc
      by_cases hx : a = x0
      . subst hx; simp only [ite_true, List.zip_cons_cons, List.mem_cons] at hc
        rcases hc with rfl | hc'
        . cases flag <;> simp [l10PredSide]
        . exact l10AltWitness_pred a y0 hxz hyz hxy xs false c hc'
      . by_cases hy : a = y0
        . subst hy; simp only [hx, ite_false, ite_true, List.zip_cons_cons, List.mem_cons] at hc
          rcases hc with rfl | hc'
          . simp [l10PredSide]
          . exact l10AltWitness_pred x0 a hxz hyz hxy xs flag c hc'
        . simp only [hx, hy, ite_false, List.zip_cons_cons, List.mem_cons] at hc
          rcases hc with rfl | hc'
          . have haZ : a = l10Z := by
              rcases fin3_cases_l10 a with rfl | rfl | rfl <;> rcases fin3_cases_l10 x0 with rfl | rfl | rfl <;>
                rcases fin3_cases_l10 y0 with rfl | rfl | rfl <;>
                first | rfl | exact absurd rfl hx | exact absurd rfl hy |
                  exact absurd rfl hxz | exact absurd rfl hyz | exact absurd rfl hxy
            rw [haZ]; simp [l10PredSide]
          . exact l10AltWitness_pred x0 y0 hxz hyz hxy xs flag c hc'

/-- If `x0` occurs at least twice in `w`, `l10AltWitness x0 y0 w true` places `oplus` and `ominus` on `x0`. -/
theorem l10AltWitness_x_tags (x0 y0 : Fin 3) : forall (w : List (Fin 3)),
    2 <= (w.filter (fun c => decide (c = x0))).length ->
      (forall flag, Membership.mem (w.zip (l10AltWitness x0 y0 w flag)) (x0, if flag then l10Oplus else l10Ominus)) /\
      Membership.mem (w.zip (l10AltWitness x0 y0 w false)) (x0, l10Ominus) /\
      Membership.mem (w.zip (l10AltWitness x0 y0 w true)) (x0, l10Ominus)
  | [], h2 => by simp at h2
  | a :: xs, h2 => by
      by_cases hax : a = x0
      . subst hax; simp only [List.filter_cons, decide_true, ite_true, List.length_cons] at h2
        have hxs : 1 <= (xs.filter (fun c => decide (c = a))).length := by omega
        have hmem_minus : Membership.mem (xs.zip (l10AltWitness a y0 xs false)) (a, l10Ominus) := by
          clear h2; induction xs with
          | nil => simp at hxs
          | cons b ys ih =>
              by_cases hbx : b = a
              . subst hbx; simp [l10AltWitness]
              . simp only [List.filter_cons, decide_eq_false hbx] at hxs
                simp only [l10AltWitness, hbx, ite_false]; by_cases hby : b = y0 <;> simp [hby, ih hxs]
        refine And.intro (fun flag => by simp [l10AltWitness]) (And.intro (by simp [l10AltWitness]) ?_)
        rw [show l10AltWitness a y0 (a :: xs) true = l10Oplus :: l10AltWitness a y0 xs false by simp [l10AltWitness],
          List.zip_cons_cons]; exact List.mem_cons_of_mem _ hmem_minus
      . simp only [List.filter_cons, decide_eq_false hax] at h2
        have ih := l10AltWitness_x_tags x0 y0 xs h2; simp only [l10AltWitness, hax, ite_false]
        by_cases hay : a = y0 <;> simp [hay, ih.1, ih.2.1, ih.2.2]

/-- If `w` contains `y0` and `l10Z`, `l10AltWitness x0 y0` places `(y0, otimes)` and `(l10Z, odot)`. -/
theorem l10AltWitness_yz_tags (x0 y0 : Fin 3) (hxy : Not (x0 = y0))
    (hxz : Not (x0 = l10Z)) (hyz : Not (y0 = l10Z)) :
    forall (w : List (Fin 3)) (flag : Bool),
      (Membership.mem w y0 -> Membership.mem (w.zip (l10AltWitness x0 y0 w flag)) (y0, l10Otimes)) /\
      (Membership.mem w l10Z -> Membership.mem (w.zip (l10AltWitness x0 y0 w flag)) (l10Z, l10Odot))
  | [], _ => And.intro (fun h => absurd h List.not_mem_nil) (fun h => absurd h List.not_mem_nil)
  | a :: xs, flag => by
      simp only [l10AltWitness]; by_cases hax : a = x0
      . subst hax; simp only [ite_true, List.zip_cons_cons]
        have ih := l10AltWitness_yz_tags a y0 hxy hxz hyz xs false
        refine And.intro (fun hm => (List.mem_cons.mp hm).elim (fun h => absurd h.symm hxy)
          (fun ht => List.mem_cons_of_mem _ (ih.1 ht))) (fun hm => (List.mem_cons.mp hm).elim
          (fun h => absurd h.symm hxz) (fun ht => List.mem_cons_of_mem _ (ih.2 ht)))
      . by_cases hay : a = y0
        . subst hay; simp only [hax, ite_false, ite_true, List.zip_cons_cons]
          refine And.intro (fun _ => List.mem_cons_self) (fun hm => (List.mem_cons.mp hm).elim
            (fun h => absurd h.symm hyz)
            (fun ht => List.mem_cons_of_mem _ ((l10AltWitness_yz_tags x0 a hxy hxz hyz xs flag).2 ht)))
        . refine And.intro (fun hm => (List.mem_cons.mp hm).elim (fun h => absurd h.symm hay) (fun ht => by
            simp only [hax, hay, ite_false, List.zip_cons_cons]
            exact List.mem_cons_of_mem _ ((l10AltWitness_yz_tags x0 y0 hxy hxz hyz xs flag).1 ht))) (fun hm => by
            have haZ : a = l10Z := by
              have hax' := hax; have hay' := hay; have hxz' := hxz; have hyz' := hyz; have hxy' := hxy
              dsimp only [l10X, l10Y, l10Z] at *; simp only [Fin.ext_iff] at hax' hay' hxz' hyz' hxy' |-; omega
            subst haZ; have hzx : Not (l10Z = x0) := fun he => hxz he.symm
            have hzy : Not (l10Z = y0) := fun he => hyz he.symm; simp [hzx, hzy])

/-- Splitting `(u ++ v).zip pi` along `u.length` when lengths match. -/
theorem list_zip_append_split {A B : Type} :
    forall (u v : List A) (pi : List B), pi.length = u.length + v.length ->
      (u ++ v).zip pi = u.zip (pi.take u.length) ++ v.zip (pi.drop u.length) /\
      (pi.take u.length).length = u.length /\ (pi.drop u.length).length = v.length
  | [], _, pi, hlen => by simp [hlen]
  | _ :: _, _, [], hlen => by simp only [List.length_nil, List.length_cons] at hlen; omega
  | _ :: us, v, _ :: bs, hlen => by
      simp only [List.length_cons, Nat.add_assoc] at hlen
      have ih := list_zip_append_split us v bs (by omega)
      refine And.intro ?_ (And.intro (by simp [ih.2.1]) (by simp [ih.2.2]))
      simp only [List.cons_append, List.zip_cons_cons, List.length_cons, List.take_succ_cons, List.drop_succ_cons, ih.1]

/-- Two pairs with identical first coordinate `a` and distinct second coordinates force count `>= 2`. -/
theorem filter_ge2_of_two_tags {A B : Type} [DecidableEq A] [DecidableEq B] :
    forall (w : List A) (pi : List B) (a : A) (b1 b2 : B), Not (b1 = b2) ->
      Membership.mem (w.zip pi) (a, b1) -> Membership.mem (w.zip pi) (a, b2) ->
      2 <= (w.filter (fun x => decide (x = a))).length
  | [], _, _, _, _, _, h1, _ => absurd h1 List.not_mem_nil
  | _ :: _, [], _, _, _, _, h1, _ => absurd h1 List.not_mem_nil
  | x :: xs, c :: cs, a, b1, b2, hne, h1, h2 => by
      simp only [List.zip_cons_cons, List.mem_cons] at h1 h2
      by_cases hxa : x = a
      . subst hxa; simp only [List.filter_cons, decide_true, ite_true, List.length_cons]
        have hmem_xs : Membership.mem (xs.zip cs) (x, b1) \/ Membership.mem (xs.zip cs) (x, b2) := by
          rcases h1 with he1 | h1'
          . rcases h2 with he2 | h2'
            . exact absurd ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm) hne
            . exact Or.inr h2'
          . exact Or.inl h1'
        have hmem_fst : Membership.mem xs x := by rcases hmem_xs with hm | hm <;> exact (List.of_mem_zip hm).1
        have hge1 : 1 <= (xs.filter (fun y => decide (y = x))).length := by
          rw [Nat.succ_le_iff, List.length_pos_iff]; intro hnil
          exact absurd (decide_eq_true_eq.mpr rfl) ((List.filter_eq_nil_iff.mp hnil) x hmem_fst)
        exact Nat.succ_le_succ hge1
      . simp only [List.filter_cons, decide_eq_false hxa]
        rcases h1 with he1 | h1'; exact absurd (Prod.mk.inj he1).1.symm hxa
        rcases h2 with he2 | h2'; exact absurd (Prod.mk.inj he2).1.symm hxa
        exact filter_ge2_of_two_tags xs cs a b1 b2 hne h1' h2'

/-- Relation between `l10PredSide l10X l10Y` and `l10PredRx`. -/
theorem l10_predSide_rx (c : Prod (Fin 3) (Fin 4)) : l10PredSide l10X l10Y c <-> l10PredRx c := Iff.rfl

/-- Relation between `l10PredSide l10Y l10X` and `l10PredRy`. -/
theorem l10_predSide_ry (c : Prod (Fin 3) (Fin 4)) : l10PredSide l10Y l10X c <-> l10PredRy c := by
  simp only [l10PredSide, l10PredRy]; constructor
  . intro h; rcases h with h1 | h2 | h3 | h4
    exact Or.inr (Or.inl h1); exact Or.inr (Or.inr (Or.inl h2)); exact Or.inl h3; exact Or.inr (Or.inr (Or.inr h4))
  . intro h; rcases h with h1 | h2 | h3 | h4
    exact Or.inr (Or.inr (Or.inl h1)); exact Or.inl h2; exact Or.inr (Or.inl h3); exact Or.inr (Or.inr (Or.inr h4))

/-- Under `l10PredSide x0 y0`, any pairing over `y0`/`l10Z` letters matches `(y0, otimes)` / `(l10Z, odot)`. -/
theorem l10_side_forces_pairs (x0 y0 : Fin 3)
    (hxy : Not (x0 = y0)) (hxz : Not (x0 = l10Z)) (hyz : Not (y0 = l10Z)) :
    forall (v : List (Prod (Fin 3) (Fin 4))) (pi : List (Fin 4)),
      (forall c, Membership.mem v c -> c = (y0, l10Otimes) \/ c = (l10Z, l10Odot)) -> pi.length = v.length ->
      (forall c, Membership.mem ((v.map Prod.fst).zip pi) c -> l10PredSide x0 y0 c) ->
      (v.map Prod.fst).zip pi = v
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | (a, b) :: vs, c :: cs, hv, hlen, hside => by
      have hhd := hside (a, c) (by simp)
      have hpair : (a, c) = (a, b) := by
        rcases hv (a, b) List.mem_cons_self with h1 | h2
        . have ha := (Prod.mk.inj h1).1; have hb := (Prod.mk.inj h1).2; subst ha hb
          rcases hhd with hr1 | hr2 | hr3 | hr4
          exact absurd (Prod.mk.inj hr1).1.symm hxy; exact absurd (Prod.mk.inj hr2).1.symm hxy
          exact hr3; exact absurd (Prod.mk.inj hr4).1 hyz
        . have ha := (Prod.mk.inj h2).1; have hb := (Prod.mk.inj h2).2; subst ha hb
          rcases hhd with hr1 | hr2 | hr3 | hr4
          exact absurd (Prod.mk.inj hr1).1.symm hxz; exact absurd (Prod.mk.inj hr2).1.symm hxz
          exact absurd (Prod.mk.inj hr3).1.symm hyz; exact hr4
      have htail := l10_side_forces_pairs x0 y0 hxy hxz hyz vs cs
        (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (Nat.succ_inj.mp hlen)
        (fun x hx => hside x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.zip_cons_cons]; rw [hpair, htail]

/-- Counting `(x0, otimes)` in a `{(x0, otimes), (l10Z, odot)}^+` list equals counting `x0` in first proj. -/
theorem l10_count_fst_side (x0 : Fin 3) (hxz : Not (x0 = l10Z)) :
    forall (z : List (Prod (Fin 3) (Fin 4))),
      (forall c, Membership.mem z c -> c = (x0, l10Otimes) \/ c = (l10Z, l10Odot)) ->
        ((z.map Prod.fst).filter (fun a => decide (a = x0))).length =
        (z.filter (fun c => decide (c = (x0, l10Otimes)))).length
  | [], _ => rfl
  | (a, b) :: zs, hz => by
      have ih := l10_count_fst_side x0 hxz zs (fun c hc => hz c (List.mem_cons_of_mem _ hc))
      rcases hz (a, b) List.mem_cons_self with h1 | h2
      . have ha := (Prod.mk.inj h1).1; have hb := (Prod.mk.inj h1).2; subst ha hb; simp [ih]
      . have hne1 : Not (a = x0) := fun he => hxz (he.symm.trans (Prod.mk.inj h2).1)
        have hne2 : Not ((a, b) = (x0, l10Otimes)) := fun he => hne1 (Prod.mk.inj he).1
        simp [hne1, hne2, ih]

/-- Shared witness constructor proving `w in projLang l10R` whenever `w` uses `x0 >= 2`, `y0 >= 1`, `l10Z >= 1`. -/
theorem l10_proj_witness_in_R (x0 y0 : Fin 3)
    (hxy : Not (x0 = y0)) (hxz : Not (x0 = l10Z)) (hyz : Not (y0 = l10Z)) (w : List (Fin 3))
    (hx2 : 2 <= (w.filter (fun a => decide (a = x0))).length)
    (hy1 : 1 <= (w.filter (fun a => decide (a = y0))).length)
    (hz1 : 1 <= (w.filter (fun a => decide (a = l10Z))).length)
    (hsub : (forall z, Not (z = []) /\ (forall c, Membership.mem z c -> l10PredSide x0 y0 c) /\
      (forall c, l10PredSide x0 y0 c -> Membership.mem z c) -> l10R.mem z)) :
    (projLang l10R).mem w := by
  have hmem_of_cnt : forall t : Fin 3, 1 <= (w.filter (fun a => decide (a = t))).length -> Membership.mem w t :=
    fun t ht => by
      rw [Nat.succ_le_iff, List.length_pos_iff] at ht
      match List.exists_mem_of_ne_nil _ ht with
      | Exists.intro b hb =>
        have hb' : Membership.mem (w.filter (fun a => decide (a = t))) b := hb
        rw [List.mem_filter] at hb'; rw [of_decide_eq_true hb'.2] at hb'; exact hb'.1
  rw [mem_projLang_iff_exists_zip]
  refine Exists.intro (l10AltWitness x0 y0 w true) (And.intro (l10AltWitness_length x0 y0 w true).symm ?_)
  apply hsub
  refine And.intro (fun hnil => ?_) (And.intro (l10AltWitness_pred x0 y0 hxz hyz hxy w true) ?_)
  . have hzl := congrArg List.length hnil
    simp only [List.length_zip, l10AltWitness_length, Nat.min_self] at hzl
    have hwnil : w = [] := List.length_eq_zero_iff.mp hzl; rw [hwnil] at hz1; simp at hz1
  . intro c hc; rcases hc with rfl | rfl | rfl | rfl
    exact (l10AltWitness_x_tags x0 y0 w hx2).1 true; exact (l10AltWitness_x_tags x0 y0 w hx2).2.2
    exact (l10AltWitness_yz_tags x0 y0 hxy hxz hyz w true).1 (hmem_of_cnt y0 hy1)
    exact (l10AltWitness_yz_tags x0 y0 hxy hxz hyz w true).2 (hmem_of_cnt l10Z hz1)

/-- Symmetric branch contradiction for `Claim 11`: given `(x0, y0)` with `w = pre ++ mid ++ post`
    having `1` occurrence of `x0` in `mid1` vs `>= 2` in `mid` and `>= 2` of `y0` across `pre ++ post`,
    an `alpha`-collision between `mid1` and `mid` contradicts `IsUniformisation F l10R`. -/
theorem l10_claim11_branch {S : FinSemigroup} {alpha : Prod (Fin 3) (Fin 4) -> S.carrier}
    {T : S.carrier -> Prop} {F : PosLang (Prod (Fin 3) (Fin 4))}
    (hF : IsUniformisation F l10R) (hrec : Recognises S alpha T F)
    (x0 y0 : Fin 3) (hxy : Not (x0 = y0)) (hxz : Not (x0 = l10Z)) (hyz : Not (y0 = l10Z))
    (hsideR_y : forall z, Not (z = []) /\ (forall c, Membership.mem z c -> l10PredSide y0 x0 c) /\
      (forall c, l10PredSide y0 x0 c -> Membership.mem z c) -> l10R.mem z)
    (hR_split : forall z, l10R.mem z ->
      ((forall c, Membership.mem z c -> l10PredSide x0 y0 c) /\
       Membership.mem z (x0, l10Oplus) /\ Membership.mem z (x0, l10Ominus)) \/
      (forall c, Membership.mem z c -> l10PredSide y0 x0 c))
    (pre mid1 mid post : List (Prod (Fin 3) (Fin 4)))
    (hmid1_ok : forall c, Membership.mem mid1 c -> c = (x0, l10Otimes) \/ c = (l10Z, l10Odot))
    (hmid1_c : (mid1.filter (fun c => decide (c = (x0, l10Otimes)))).length = 1)
    (hmid_c : 2 <= (mid.filter (fun c => decide (c = (x0, l10Otimes)))).length)
    (hpre_y_ok : forall c, Membership.mem pre c -> c = (y0, l10Otimes) \/ c = (l10Z, l10Odot))
    (hpost_y_ok : forall c, Membership.mem post c -> c = (y0, l10Otimes) \/ c = (l10Z, l10Odot))
    (hprepost_y2 : 2 <= ((pre ++ post).map Prod.fst |>.filter (fun a => decide (a = y0))).length)
    (hprepost_z1 : 1 <= ((pre ++ post).map Prod.fst |>.filter (fun a => decide (a = l10Z))).length)
    (hcol : evalOpt S alpha mid1 = evalOpt S alpha mid)
    (pi : List (Fin 4)) (hpi_len : ((pre ++ mid ++ post).map Prod.fst).length = pi.length)
    (hpi_F : F.mem ((pre ++ mid ++ post).map Prod.fst |>.zip pi))
    (hpi_side : forall c, Membership.mem ((pre ++ mid ++ post).map Prod.fst |>.zip pi) c -> l10PredSide x0 y0 c) :
    False := by
  let preF := pre.map Prod.fst; let mid1F := mid1.map Prod.fst; let postF := post.map Prod.fst
  let wF := preF ++ mid1F ++ postF
  have hm1_c : ((mid1.map Prod.fst).filter (fun a => decide (a = x0))).length = 1 := by
    rw [l10_count_fst_side x0 hxz mid1 hmid1_ok, hmid1_c]
  have hwF_y2 : 2 <= (wF.filter (fun a => decide (a = y0))).length := by
    simp only [wF, preF, mid1F, postF, List.append_assoc, List.filter_append, List.length_append]
    simp only [List.map_append, List.filter_append, List.length_append] at hprepost_y2; omega
  have hwF_x1 : 1 <= (wF.filter (fun a => decide (a = x0))).length := by
    simp only [wF, mid1F, List.append_assoc, List.filter_append, List.length_append, hm1_c]; omega
  have hwF_z1 : 1 <= (wF.filter (fun a => decide (a = l10Z))).length := by
    simp only [wF, preF, mid1F, postF, List.append_assoc, List.filter_append, List.length_append]
    simp only [List.map_append, List.filter_append, List.length_append] at hprepost_z1; omega
  have hwF_in_F : (projLang F).mem wF := by
    rw [hF.2.1]; exact l10_proj_witness_in_R y0 x0 (fun he => hxy he.symm) hyz hxz wF hwF_y2 hwF_x1 hwF_z1 hsideR_y
  rw [mem_projLang_iff_exists_zip] at hwF_in_F
  match hwF_in_F with
  | Exists.intro pi' (And.intro hpi'_len hpi'_F) =>
    have hno_x : forall L : List (Prod (Fin 3) (Fin 4)),
        (forall c, Membership.mem L c -> c = (y0, l10Otimes) \/ c = (l10Z, l10Odot)) ->
        ((L.map Prod.fst).filter (fun a => decide (a = x0))).length = 0 := fun L hL => by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha he
      match List.mem_map.mp ha with
      | Exists.intro p0 (And.intro hp0 hfst) =>
        rcases hL p0 hp0 with h | h <;> (rw [h] at hfst; subst hfst)
        . exact absurd (of_decide_eq_true he).symm hxy
        . exact absurd (of_decide_eq_true he).symm hxz
    have hpi'_y_side : forall c, Membership.mem (wF.zip pi') c -> l10PredSide y0 x0 c := by
      cases hR_split _ (hF.1 _ hpi'_F) with
      | inl hx_bad =>
        exfalso
        have h2x := filter_ge2_of_two_tags wF pi' x0 l10Oplus l10Ominus (by decide) hx_bad.2.1 hx_bad.2.2
        have hpre0 := hno_x pre hpre_y_ok; have hpost0 := hno_x post hpost_y_ok
        simp only [wF, preF, mid1F, postF, List.append_assoc, List.filter_append, List.length_append,
          hm1_c, hpre0, hpost0] at h2x; omega
      | inr hy_side => exact hy_side
    have hs1 := list_zip_append_split preF (mid1F ++ postF) pi'
      (by simp only [wF, List.append_assoc, List.length_append] at hpi'_len |-; exact hpi'_len.symm)
    let pi'_tail := pi'.drop preF.length
    have hs2 := list_zip_append_split mid1F postF pi'_tail (by simp only [pi'_tail, hs1.2.2, List.length_append])
    have hmid1_eq : mid1F.zip (pi'_tail.take mid1F.length) = mid1 := by
      apply l10_side_forces_pairs y0 x0 (fun he => hxy he.symm) hyz hxz mid1 _ hmid1_ok
        (by rw [hs2.2.1]; exact List.length_map _)
      intro c hc; apply hpi'_y_side
      rw [show wF = preF ++ (mid1F ++ postF) by simp [wF, List.append_assoc], hs1.1]
      apply List.mem_append_right; rw [hs2.1]; exact List.mem_append_left _ hc
    let pre' := preF.zip (pi'.take preF.length); let post' := postF.zip (pi'_tail.drop mid1F.length)
    have hmem_F_1 : F.mem (pre' ++ mid1 ++ post') := by
      rw [<- show wF.zip pi' = pre' ++ mid1 ++ post' by
        rw [show wF = preF ++ (mid1F ++ postF) by simp [wF, List.append_assoc], hs1.1, hs2.1, hmid1_eq,
          List.append_assoc]]
      exact hpi'_F
    have hmem_F_m : F.mem (pre' ++ mid ++ post') := by
      rw [hrec (pre' ++ mid ++ post'),
        show evalOpt S alpha (pre' ++ mid ++ post') = evalOpt S alpha (pre' ++ mid1 ++ post') by
          rw [List.append_assoc, List.append_assoc, evalOpt_append, evalOpt_append,
            evalOpt_append, evalOpt_append, hcol],
        <- hrec (pre' ++ mid1 ++ post')]; exact hmem_F_1
    have hfst_w : (pre' ++ mid ++ post').map Prod.fst = (pre ++ mid ++ post).map Prod.fst := by
      have h1 : pre'.map Prod.fst = preF := List.map_fst_zip (Nat.le_of_eq hs1.2.1.symm)
      have h2 : post'.map Prod.fst = postF := List.map_fst_zip (Nat.le_of_eq hs2.2.2.symm)
      simp [preF, postF, h1, h2, List.append_assoc]
    have hxot_mem : Membership.mem ((pre ++ mid ++ post).map Prod.fst |>.zip pi) (x0, l10Otimes) := by
      rw [<- hF.2.2 _ _ hmem_F_m hpi_F (by rw [hfst_w, List.map_fst_zip (Nat.le_of_eq hpi_len)])]
      apply List.mem_append_left; apply List.mem_append_right
      have hx1 : 1 <= (mid.filter (fun c => decide (c = (x0, l10Otimes)))).length := by omega
      rw [Nat.succ_le_iff, List.length_pos_iff] at hx1
      match List.exists_mem_of_ne_nil _ hx1 with
      | Exists.intro c hc =>
        have hc' : Membership.mem (mid.filter (fun c => decide (c = (x0, l10Otimes)))) c := hc
        rw [List.mem_filter] at hc'; rw [of_decide_eq_true hc'.2] at hc'; exact hc'.1
    rcases hpi_side (x0, l10Otimes) hxot_mem with hb | hb | hb | hb
    . exact absurd (Prod.mk.inj hb).2 (by decide)
    . exact absurd (Prod.mk.inj hb).2 (by decide)
    . exact absurd (Prod.mk.inj hb).1 hxy
    . exact absurd (Prod.mk.inj hb).1 hxz

/-- **Claim 11 (`LhoteMS19`, `[LhoteMS19-P2-5]`):** Either `alpha(L_1^x)` is disjoint from all `alpha(L_p^x)`
    (`p >= 2`), OR `alpha(L_1^y)` is disjoint from all `alpha(L_q^y)` (`q >= 2`). -/
theorem l10_claim11 {S : FinSemigroup} {alpha : Prod (Fin 3) (Fin 4) -> S.carrier}
    {T : S.carrier -> Prop} {F : PosLang (Prod (Fin 3) (Fin 4))}
    (hF : IsUniformisation F l10R) (hrec : Recognises S alpha T F) :
    (forall p, 2 <= p -> forall z1 zp, (l10Lx 1).mem z1 -> (l10Lx p).mem zp ->
      Not (evalOpt S alpha z1 = evalOpt S alpha zp)) \/
    (forall q, 2 <= q -> forall v1 vq, (l10Ly 1).mem v1 -> (l10Ly q).mem vq ->
      Not (evalOpt S alpha v1 = evalOpt S alpha vq)) := by
  by_cases h1 : forall p, 2 <= p -> forall z1 zp, (l10Lx 1).mem z1 -> (l10Lx p).mem zp ->
      Not (evalOpt S alpha z1 = evalOpt S alpha zp)
  . exact Or.inl h1
  . by_cases h2 : forall q, 2 <= q -> forall v1 vq, (l10Ly 1).mem v1 -> (l10Ly q).mem vq ->
        Not (evalOpt S alpha v1 = evalOpt S alpha vq)
    . exact Or.inr h2
    . exfalso
      have hEx1 : Exists fun p => Exists fun z1 => Exists fun zp =>
          2 <= p /\ (l10Lx 1).mem z1 /\ (l10Lx p).mem zp /\ evalOpt S alpha z1 = evalOpt S alpha zp :=
        Classical.byContradiction (fun hc => h1 (fun p hp z1 zp hz1 hzp heq =>
          hc (Exists.intro p (Exists.intro z1 (Exists.intro zp (And.intro hp (And.intro hz1 (And.intro hzp heq))))))))
      have hEx2 : Exists fun q => Exists fun v1 => Exists fun vq =>
          2 <= q /\ (l10Ly 1).mem v1 /\ (l10Ly q).mem vq /\ evalOpt S alpha v1 = evalOpt S alpha vq :=
        Classical.byContradiction (fun hc => h2 (fun q hq v1 vq hv1 hvq heq =>
          hc (Exists.intro q (Exists.intro v1 (Exists.intro vq (And.intro hq (And.intro hv1 (And.intro hvq heq))))))))
      match hEx1, hEx2 with
      | Exists.intro p (Exists.intro z1 (Exists.intro zp (And.intro hp (And.intro hz1 (And.intro hzp heqx))))),
        Exists.intro q (Exists.intro v1 (Exists.intro vq (And.intro hq (And.intro hv1 (And.intro hvq heqy))))) =>
        let zend : List (Prod (Fin 3) (Fin 4)) := [(l10Z, l10Odot)]
        let wL := ([] ++ zp ++ (vq ++ zend)).map Prod.fst
        have hw_x2 : 2 <= (wL.filter (fun a => decide (a = l10X))).length := by
          have hc := l10_count_fst_side l10X (by decide) zp hzp.2.1; rw [hzp.2.2] at hc
          simp only [wL, List.nil_append, List.map_append, List.filter_append, List.length_append, hc]; omega
        have hw_y1 : 1 <= (wL.filter (fun a => decide (a = l10Y))).length := by
          have hc := l10_count_fst_side l10Y (by decide) vq hvq.2.1; rw [hvq.2.2] at hc
          simp only [wL, List.nil_append, List.map_append, List.filter_append, List.length_append, hc]; omega
        have hw_z1 : 1 <= (wL.filter (fun a => decide (a = l10Z))).length := by
          simp only [wL, zend, List.nil_append, List.map_append, List.map_cons, List.map_nil,
            List.filter_append, List.length_append]
          have hz1_l : (([l10Z] : List (Fin 3)).filter (fun a => decide (a = l10Z))).length = 1 := rfl; omega
        have hsubRx : forall z, Not (z = []) /\ (forall c, Membership.mem z c -> l10PredSide l10X l10Y c) /\
            (forall c, l10PredSide l10X l10Y c -> Membership.mem z c) -> l10R.mem z := fun _ h => Or.inl h
        have hsubRy : forall z, Not (z = []) /\ (forall c, Membership.mem z c -> l10PredSide l10Y l10X c) /\
            (forall c, l10PredSide l10Y l10X c -> Membership.mem z c) -> l10R.mem z := fun _ h =>
          Or.inr (And.intro h.1 (And.intro (fun c hc => (l10_predSide_ry c).mp (h.2.1 c hc))
            (fun c hc => h.2.2 c ((l10_predSide_ry c).mpr hc))))
        have hw_in_F : (projLang F).mem wL := by
          rw [hF.2.1]; exact l10_proj_witness_in_R l10X l10Y (by decide) (by decide) (by decide)
            wL hw_x2 hw_y1 hw_z1 hsubRx
        rw [mem_projLang_iff_exists_zip] at hw_in_F
        match hw_in_F with
        | Exists.intro pi (And.intro hpi_len hpi_F) =>
          rcases hF.1 _ hpi_F with hRx | hRy
          . exact l10_claim11_branch hF hrec l10X l10Y (by decide) (by decide) (by decide) hsubRy
              (fun _ hz => hz.elim
                (fun hzx => Or.inl (And.intro hzx.2.1
                  (And.intro (hzx.2.2 _ (by simp [l10PredRx])) (hzx.2.2 _ (by simp [l10PredRx])))))
                (fun hzy => Or.inr (fun c hc => (l10_predSide_ry c).mpr (hzy.2.1 c hc))))
              [] z1 zp (vq ++ zend) hz1.2.1 hz1.2.2 (by rw [hzp.2.2]; exact hp) (fun _ h => absurd h List.not_mem_nil)
              (fun c hc => (List.mem_append.mp hc).elim (hvq.2.1 c)
                (fun h => by simp [zend] at h; exact Or.inr h))
              (by have hc := l10_count_fst_side l10Y (by decide) vq hvq.2.1; rw [hvq.2.2] at hc
                  simp [List.filter_append, hc]; omega)
              (by simp [zend, List.filter_append]) heqx pi hpi_len hpi_F hRx.2.1
          . have hweq : ((zp ++ vq ++ zend).map Prod.fst) = wL := by simp [wL, List.append_assoc]
            rw [<- hweq] at hpi_len hpi_F
            exact l10_claim11_branch hF hrec l10Y l10X (by decide) (by decide) (by decide) hsubRx
              (fun _ hz => hz.elim (fun hzx => Or.inr hzx.2.1)
                (fun hzy => Or.inl (And.intro (fun c hc => (l10_predSide_ry c).mpr (hzy.2.1 c hc))
                  (And.intro (hzy.2.2 _ (by simp [l10PredRy])) (hzy.2.2 _ (by simp [l10PredRy]))))))
              zp v1 vq zend hv1.2.1 hv1.2.2 (by rw [hvq.2.2]; exact hq) hzp.2.1
              (fun c hc => by simp [zend] at hc; exact Or.inr hc)
              (by have hc := l10_count_fst_side l10X (by decide) zp hzp.2.1; rw [hzp.2.2] at hc
                  simp [List.filter_append, hc]; omega)
              (by simp [zend, List.filter_append])
              heqy pi hpi_len hpi_F (fun c hc => (l10_predSide_ry c).mpr (hRy.2.1 c (by rw [<- hweq]; exact hc)))

/-- Shared separation helper for `Claim 12`: `alpha` separating count-1 from count >= 2 gives exact-1 in `Rec V`. -/
theorem l10_unique_image_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {B : Type} [DecidableEq B] [FinType B] {S : FinSemigroup} (hVS : V S) (alpha : B -> S.carrier)
    (cYes cNo : B) (hne : Not (cYes = cNo)) (Ltarget : PosLang B)
    (hTarget : forall z, Ltarget.mem z <-> Not (z = []) /\ (forall c, Membership.mem z c -> c = cYes \/ c = cNo) /\
      (z.filter (fun c => decide (c = cYes))).length = 1)
    (hSep : forall p, 2 <= p -> forall z1 zp, Ltarget.mem z1 ->
      (Not (zp = []) /\ (forall c, Membership.mem zp c -> c = cYes \/ c = cNo) /\
        (zp.filter (fun c => decide (c = cYes))).length = p) -> Not (evalOpt S alpha z1 = evalOpt S alpha zp)) :
    Rec V Ltarget := by
  let Lge1 := diffLang (subsetPlusLang (fun c : B => c = cYes \/ c = cNo)) (subsetPlusLang (fun c : B => c = cNo))
  have hLge1 : Rec V Lge1 := rec_diffLang hPV (lemma6_subsetPlus_in_rec hPV hV hunif _)
    (lemma6_subsetPlus_in_rec hPV hV hunif _)
  let S1 : S.carrier -> Prop := fun s => Exists fun z1 => Ltarget.mem z1 /\ evalOpt S alpha z1 = some s
  let Limg : PosLang B := { mem := fun z => Not (z = []) /\ optMem S1 (evalOpt S alpha z), nonempty := fun h => h.1 }
  have hLimg : Rec V Limg := Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro S1 (fun z => by
    cases hev : evalOpt S alpha z with
    | none => dsimp only [Limg]; rw [hev]; simp only [optMem]
              exact Iff.intro (fun h => absurd ((evalOpt_eq_none_iff S alpha z).mp hev) h.1) False.elim
    | some _ => dsimp only [Limg]; rw [hev]; simp only [optMem]
                exact Iff.intro (fun h => h.2) (fun hs => And.intro (fun hnil => by rw [hnil] at hev; cases hev) hs)))))
  refine rec_of_ext (fun z => ?_) (rec_interLang hPV hLimg hLge1); rw [hTarget z]; constructor
  . intro h; match h with
    | And.intro (And.intro hneW hs) (And.intro (And.intro _ hall) hn0) =>
      cases hev : evalOpt S alpha z with
      | none => exact absurd ((evalOpt_eq_none_iff S alpha z).mp hev) hneW
      | some _ => rw [hev] at hs; match hs with
        | Exists.intro z1 (And.intro hz1 hev1) =>
          let p := (z.filter (fun c => decide (c = cYes))).length
          by_cases hp0 : p = 0
          . exfalso; apply hn0; refine And.intro hneW (fun c hc => ?_)
            rcases hall c hc with hcy | hcn
            . have hnil := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hp0)
              rw [hcy] at hc; exact absurd (decide_eq_true_eq.mpr rfl) (hnil _ hc)
            . exact hcn
          . by_cases hp1 : p = 1; exact And.intro hneW (And.intro hall hp1)
            exact absurd (hev1.trans hev.symm) (hSep p (by omega) z1 z hz1 (And.intro hneW (And.intro hall rfl)))
  . intro h; refine And.intro (And.intro h.1 ?_) (And.intro (And.intro h.1 h.2.1) (fun h0 => ?_))
    . cases hev : evalOpt S alpha z with
      | none => exact absurd ((evalOpt_eq_none_iff S alpha z).mp hev) h.1
      | some _ => simp only [optMem]; exact Exists.intro z (And.intro ((hTarget z).mpr h) hev)
    . have hnil : z.filter (fun c => decide (c = cYes)) = [] := by
        rw [List.filter_eq_nil_iff]; intro c hc he; rw [of_decide_eq_true he] at hc; exact absurd (h0.2 cYes hc) hne
      have hlen0 : (z.filter (fun c => decide (c = cYes))).length = 0 := by simp [hnil]
      have h1 := h.2.2; omega

/-- **Claim 12 (`LhoteMS19`, `[LhoteMS19-P2-5]`):** Either `L_1^x in Rec V` or `L_1^y in Rec V`. -/
theorem l10_claim12 {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V)) :
    Rec V (l10Lx 1) \/ Rec V (l10Ly 1) := by
  match hunif l10R (l10R_in_rec hPV hV hunif) with
  | Exists.intro F (And.intro hF_rec hF) =>
    match hF_rec with
    | Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro T hrec))) =>
      rcases l10_claim11 hF hrec with hx | hy
      . refine Or.inl (l10_unique_image_rec hPV hV hunif hVS alpha (l10X, l10Otimes)
          (l10Z, l10Odot) (fun he => absurd (Prod.mk.inj he).1 (by decide)) (l10Lx 1)
          (fun _ => Iff.rfl) (fun p hp z1 zp hz1 hzp => hx p hp z1 zp hz1 hzp))
      . refine Or.inr (l10_unique_image_rec hPV hV hunif hVS alpha (l10Y, l10Otimes)
          (l10Z, l10Odot) (fun he => absurd (Prod.mk.inj he).1 (by decide)) (l10Ly 1)
          (fun _ => Iff.rfl) (fun q hq v1 vq hv1 hvq => hy q hq v1 vq hv1 hvq))

/-- Mapping a subset predicate `P` to two distinct constants preserves filtered count. -/
theorem filter_map_ite_length {A B : Type} [DecidableEq B] (P : A -> Prop) [DecidablePred P]
    (bYes bNo : B) (hne : Not (bNo = bYes)) :
    forall w : List A,
      ((w.map (fun a => if P a then bYes else bNo)).filter (fun c => decide (c = bYes))).length =
      (w.filter (fun a => decide (P a))).length
  | [] => rfl
  | x :: xs => by
      have ih := filter_map_ite_length P bYes bNo hne xs
      by_cases hPx : P x <;> simp [hPx, hne, ih]

/-- Letter-map pullback from any two-letter exact-1 language yields `[exists=1 P]_A in Rec V`. -/
theorem cor13_pullback {V : FinSemigroup -> Prop} {B : Type} [DecidableEq B] [FinType B]
    {A : Type} [DecidableEq A] [FinType A] (P : A -> Prop) [DecidablePred P]
    (cYes cNo : B) (hne : Not (cNo = cYes)) (L : PosLang B) (hLrec : Rec V L)
    (hLspec : forall z, L.mem z <-> Not (z = []) /\ (forall c, Membership.mem z c -> c = cYes \/ c = cNo) /\
      (z.filter (fun c => decide (c = cYes))).length = 1) : Rec V (exactOneSubsetLang A P) := by
  let f : A -> B := fun a => if P a then cYes else cNo
  have hlen := filter_map_ite_length P cYes cNo hne
  refine rec_of_ext (fun w => ?_) (rec_preimageLetterLang f hLrec)
  simp only [preimageLetterLang, exactOneSubsetLang, hLspec]; constructor
  . intro h; refine And.intro (fun hnil => by simp [hnil] at h) (by rw [<- hlen w]; exact h.2.2)
  . intro h; refine And.intro (fun hnil => h.1 (List.map_eq_nil_iff.mp hnil)) (And.intro (fun c hc => ?_) ?_)
    . match List.mem_map.mp hc with
      | Exists.intro a (And.intro _ ha) => rw [<- ha]; by_cases hPa : P a <;> simp [f, hPa]
    . rw [hlen w]; exact h.2

/-- **Corollary 13 (`LhoteMS19`):** `[exists=1 P]_A in Rec V` whenever `Rec V` is self-uniformisable. -/
theorem corollary13_exactOneSubset_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    (A : Type) [DecidableEq A] [FinType A] (P : A -> Prop) [DecidablePred P] :
    Rec V (exactOneSubsetLang A P) := by
  rcases l10_claim12 hPV hV hunif with hLx | hLy
  . exact cor13_pullback P (l10X, l10Otimes) (l10Z, l10Odot)
      (fun he => absurd (Prod.mk.inj he).1 (by decide)) (l10Lx 1) hLx (fun _ => Iff.rfl)
  . exact cor13_pullback P (l10Y, l10Otimes) (l10Z, l10Odot)
      (fun he => absurd (Prod.mk.inj he).1 (by decide)) (l10Ly 1) hLy (fun _ => Iff.rfl)

/-- **Lemma 10 (`LhoteMS19`):** `[exists=1 a]_A in Rec V` whenever `Rec V` is self-uniformisable. -/
theorem lemma10_exactOne_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    (A : Type) [DecidableEq A] [FinType A] (a : A) : Rec V (exactOneLang A a) :=
  rec_of_ext (fun _ => Iff.rfl) (corollary13_exactOneSubset_rec hPV hV hunif A (fun x => x = a))

/-! ## Section 2: Order on Letters (`Lemma 14`) -/

/-- Extract the ordered sequence of `Fin p` markers inside `List (Sum A (Fin p))`. -/
def extractOrd {A : Type} {p : Nat} (w : List (Sum A (Fin p))) : List (Fin p) :=
  w.filterMap (fun c => match c with | Sum.inl _ => none | Sum.inr i => some i)

/-- Append homomorphism for `extractOrd`. -/
theorem extractOrd_append {A : Type} {p : Nat} (u v : List (Sum A (Fin p))) :
    extractOrd (u ++ v) = extractOrd u ++ extractOrd v := by
  induction u with
  | nil => rfl
  | cons x xs ih => cases x with
    | inl _ => change (xs ++ v).filterMap _ = xs.filterMap _ ++ v.filterMap _; exact ih
    | inr i =>
      change i :: (xs ++ v).filterMap _ = i :: (xs.filterMap _ ++ v.filterMap _)
      exact congrArg (List.cons i) ih

/-- Disjoint ordered appearance language `A^* a_0 A^* ... a_{p-1} A^*` over `Sum A (Fin p)`. -/
def orderedDisjointLang (A : Type) (p : Nat) : PosLang (Sum A (Fin p)) where
  mem := fun w => Not (w = []) /\ extractOrd w = List.finRange p
  nonempty := fun h => h.1

/-- Membership in `extractOrd w` characterizes occurrence of `Sum.inr i` in `w`. -/
theorem mem_extractOrd_iff {A : Type} {p : Nat} :
    forall (w : List (Sum A (Fin p))) (i : Fin p),
      Membership.mem (extractOrd w) i <-> Membership.mem w (Sum.inr i)
  | [], _ => by simp [extractOrd]
  | Sum.inl _ :: xs, i => by
      change Membership.mem (extractOrd xs) i <-> Membership.mem (Sum.inl _ :: xs) (Sum.inr i)
      rw [mem_extractOrd_iff xs i]; simp
  | Sum.inr j :: xs, i => by
      change Membership.mem (j :: extractOrd xs) i <-> Membership.mem (Sum.inr j :: xs) (Sum.inr i)
      simp only [List.mem_cons]; rw [mem_extractOrd_iff xs i]
      exact Iff.intro (fun h => h.elim (fun h1 => Or.inl (by rw [h1])) Or.inr)
        (fun h => h.elim (fun h1 => Or.inl (Sum.inr.inj h1)) Or.inr)

/-- Length of filtered `Sum.inr i` in `w` equals count of `i` in `extractOrd w`. -/
theorem count_extractOrd_eq_filter {A : Type} [DecidableEq A] {p : Nat} :
    forall (w : List (Sum A (Fin p))) (i : Fin p),
      ((extractOrd w).filter (fun j => decide (j = i))).length =
      (w.filter (fun c => decide (c = Sum.inr i))).length
  | [], _ => rfl
  | Sum.inl a :: xs, i => by
      have ih := count_extractOrd_eq_filter xs i
      have hne : Not ((Sum.inl a : Sum A (Fin p)) = Sum.inr i) := by intro h; cases h
      change ((extractOrd xs).filter (fun j => decide (j = i))).length =
        ((Sum.inl a :: xs).filter (fun c => decide (c = Sum.inr i))).length
      simp [hne, ih]
  | Sum.inr j :: xs, i => by
      have ih := count_extractOrd_eq_filter xs i
      change ((j :: extractOrd xs).filter (fun k => decide (k = i))).length =
        ((Sum.inr j :: xs).filter (fun c => decide (c = Sum.inr i))).length
      by_cases hji : j = i
      . subst hji; simp [ih]
      . have hne : Not ((Sum.inr j : Sum A (Fin p)) = Sum.inr i) := fun he => hji (Sum.inr.inj he)
        simp [hji, hne, ih]

/-- Converse pigeonhole: if `L1` is `Nodup`, `L1 subset L2`, and `L2.length <= L1.length`,
    then `L2` is `Nodup`. -/
theorem subset_length_nodup_of_le {alpha : Type} [DecidableEq alpha] :
    forall {L1 L2 : List alpha}, L1.Nodup ->
      (forall x, Membership.mem L1 x -> Membership.mem L2 x) -> L2.length <= L1.length -> L2.Nodup
  | _, [], _, _, _ => List.nodup_nil
  | L1, a :: ys, hnd, hsub, hle => by
      by_cases hay : Membership.mem ys a
      . have hle' := nodup_length_le_of_subset hnd (fun x hx => by
          rcases List.mem_cons.mp (hsub x hx) with rfl | hxy; exact hay; exact hxy)
        simp only [List.length_cons] at hle; omega
      . refine List.nodup_cons.mpr (And.intro hay (subset_length_nodup_of_le (List.Nodup.erase a hnd) (fun x hx => by
          rcases List.mem_cons.mp (hsub x (List.mem_of_mem_erase hx)) with rfl | hxy
          . exact absurd hx (List.Nodup.not_mem_erase hnd)
          . exact hxy) (by
          by_cases haL1 : Membership.mem L1 a
          . have her := List.length_erase_of_mem haL1; simp only [List.length_cons] at hle; omega
          . rw [List.erase_of_not_mem haL1]; simp only [List.length_cons] at hle; omega)))

/-- Any surjective function `Fin p -> Fin p` is injective. -/
theorem fin_surj_inj {p : Nat} (f : Fin p -> Fin p)
    (hsurj : forall j : Fin p, Exists fun i : Fin p => f i = j) :
    forall i1 i2 : Fin p, f i1 = f i2 -> i1 = i2 := by
  have hnd2 := subset_length_nodup_of_le (List.nodup_finRange p) (fun j _ => by
    match hsurj j with
    | Exists.intro i hi => rw [<- hi]; exact List.mem_map_of_mem (List.mem_finRange i)) (by simp)
  intro i1 i2 heq
  exact Fin.ext (nodup_getElem_inj hnd2 (by simp) (by simp) (by simp [heq]))

/-- Helper predicate for the `Lemma 14` relation alphabet on `Bool x Option (Fin p)`. -/
def l14Pred (p : Nat) (c : Prod Bool (Option (Fin p))) : Prop :=
  (c.1 = false /\ c.2 = none) \/ (c.1 = true /\ Not (c.2 = none))

/-- Decidable predicate instance for `l14Pred p`. -/
instance instDecL14Pred (p : Nat) : DecidablePred (l14Pred p) := fun c =>
  inferInstanceAs (Decidable ((c.1 = false /\ c.2 = none) \/ (c.1 = true /\ Not (c.2 = none))))

/-- Witness list over `Bool x Option (Fin p)` indexed by a marker list `ks : List (Fin p)`. -/
def l14WitnessWord (p sh : Nat) (ks : List (Fin p)) : List (Prod Bool (Option (Fin p))) :=
  ks.flatMap (fun i => List.replicate sh (false, (none : Option (Fin p))) ++ [(true, some i)]) ++
    List.replicate sh (false, (none : Option (Fin p)))

/-- Extracting markers from `l14WitnessWord` recovers `ks` (proof of injectivity). -/
def l14ExtractSome {p : Nat} (z : List (Prod Bool (Option (Fin p)))) : List (Fin p) :=
  z.filterMap (fun c => c.2)

/-- `l14ExtractSome` splits over append. -/
theorem l14ExtractSome_append {p : Nat} (u v : List (Prod Bool (Option (Fin p)))) :
    l14ExtractSome (u ++ v) = l14ExtractSome u ++ l14ExtractSome v := by
  induction u with
  | nil => rfl
  | cons c xs ih => cases c with | mk _ o => cases o with
    | none => change l14ExtractSome (xs ++ v) = l14ExtractSome xs ++ l14ExtractSome v; exact ih
    | some i => exact congrArg (List.cons i) ih

/-- `l14ExtractSome` on `List.replicate n (a, none)` is empty. -/
theorem l14ExtractSome_replicate_none {p : Nat} (a : Bool) :
    forall n : Nat, l14ExtractSome (List.replicate n (a, (none : Option (Fin p)))) = []
  | 0 => rfl | n + 1 => l14ExtractSome_replicate_none a n

/-- `l14ExtractSome (l14WitnessWord p sh ks) = ks`. -/
theorem l14ExtractSome_witness {p sh : Nat} :
    forall ks : List (Fin p), l14ExtractSome (l14WitnessWord p sh ks) = ks
  | [] => by simp [l14WitnessWord, l14ExtractSome_replicate_none]
  | k :: ks => by
      have ih := @l14ExtractSome_witness p sh ks
      simp only [l14WitnessWord] at ih |-
      simp only [List.flatMap_cons, List.append_assoc, l14ExtractSome_append,
        l14ExtractSome_replicate_none, List.nil_append, List.append_nil] at ih |-
      rw [show l14ExtractSome ([(true, some k)]) = [k] by rfl, List.singleton_append]
      exact congrArg (List.cons k) ih

/-- First projection of `l14WitnessWord p sh ks` matches `repeatList`. -/
theorem l14WitnessWord_fst : forall {p sh : Nat} (ks : List (Fin p)),
    (l14WitnessWord p sh ks).map Prod.fst =
      repeatList ks.length (List.replicate sh false ++ [true]) ++ List.replicate sh false
  | _, _, [] => by simp [l14WitnessWord, repeatList, List.map_replicate]
  | p, sh, k :: ks => by
      have ih := l14WitnessWord_fst (p := p) (sh := sh) ks
      rw [show l14WitnessWord p sh (k :: ks) = (List.replicate sh (false, (none : Option (Fin p))) ++
        [(true, some k)]) ++ l14WitnessWord p sh ks by simp [l14WitnessWord, List.append_assoc], List.map_append, ih]
      simp [List.map_replicate, repeatList, List.append_assoc]

/-- Every pair in `l14WitnessWord` satisfies `l14Pred p`. -/
theorem l14WitnessWord_pred {p sh : Nat} :
    forall (ks : List (Fin p)) c, Membership.mem (l14WitnessWord p sh ks) c -> l14Pred p c
  | [], c, hc => by
      simp only [l14WitnessWord, List.flatMap_nil, List.nil_append, List.mem_replicate] at hc
      rw [hc.2]; simp [l14Pred]
  | _ :: ks, c, hc => by
      simp only [l14WitnessWord, List.flatMap_cons, List.append_assoc, List.mem_append] at hc
      rcases hc with h1 | hc2 | hc3
      . rw [(List.mem_replicate.mp h1).2]; simp [l14Pred]
      . rcases List.mem_cons.mp hc2 with rfl | h2'; simp [l14Pred]; exact absurd h2' List.not_mem_nil
      . exact @l14WitnessWord_pred p sh ks c (by simp only [l14WitnessWord]; exact List.mem_append.mpr hc3)

/-- Every marker `(true, some k)` with `k in ks` appears in `l14WitnessWord p sh ks`. -/
theorem l14WitnessWord_mem_marker {p sh : Nat} :
    forall (ks : List (Fin p)) k, Membership.mem ks k ->
      Membership.mem (l14WitnessWord p sh ks) (true, some k)
  | [], _, hk => absurd hk List.not_mem_nil
  | _ :: ks, k, hk => by
      simp only [l14WitnessWord, List.flatMap_cons, List.append_assoc, List.mem_append]
      rcases List.mem_cons.mp hk with rfl | hks
      . exact Or.inr (Or.inl List.mem_cons_self)
      . have ih := @l14WitnessWord_mem_marker p sh ks k hks
        simp only [l14WitnessWord, List.mem_append] at ih
        rcases ih with ih1 | ih2; exact Or.inr (Or.inr (Or.inl ih1)); exact Or.inr (Or.inr (Or.inr ih2))

/-- A word `z` whose elements all equal `x` equals `List.replicate z.length x`. -/
theorem eq_replicate_of_all_eq {alpha : Type} (x : alpha) :
    forall z : List alpha, (forall y, Membership.mem z y -> y = x) -> z = List.replicate z.length x
  | [], _ => rfl
  | a :: xs, h => by
      have ha := h a List.mem_cons_self; subst ha
      exact congrArg (List.cons a) (eq_replicate_of_all_eq a xs (fun y hy => h y (List.mem_cons_of_mem a hy)))

/-- Zipping two `List.replicate` lists of length `n` gives `List.replicate n (a, b)`. -/
theorem zip_replicate {A B : Type} (a : A) (b : B) :
    forall n : Nat, (List.replicate n a).zip (List.replicate n b) = List.replicate n (a, b)
  | 0 => rfl | n + 1 => by simp [List.replicate_succ, zip_replicate a b n]

/-- Element-index membership in `xs.zip ys`. -/
theorem mem_zip_at {A B : Type} :
    forall {xs : List A} {ys : List B} {i : Nat} (hx : i < xs.length) (hy : i < ys.length),
      Membership.mem (xs.zip ys) (xs[i]'hx, ys[i]'hy)
  | [], _, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | _, [], _, _, hy => absurd hy (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => List.mem_cons_self
  | _ :: xs, _ :: ys, n + 1, hx, hy =>
      List.mem_cons_of_mem _ (@mem_zip_at A B xs ys n (Nat.succ_lt_succ_iff.mp hx) (Nat.succ_lt_succ_iff.mp hy))

/-- A list whose every element has filtered count `<= 1` is `Nodup`. -/
theorem nodup_of_filter_le_one {alpha : Type} [DecidableEq alpha] :
    forall L : List alpha, (forall a, (L.filter (fun x => decide (x = a))).length <= 1) -> L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hle => by
      have hx_le := hle x
      simp only [List.filter_cons, decide_true, ite_true, List.length_cons] at hx_le
      have hx0 : (xs.filter (fun y => decide (y = x))).length = 0 := by omega
      have hx_nil := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hx0)
      refine List.nodup_cons.mpr (And.intro (fun hm => absurd (decide_eq_true_eq.mpr rfl) (hx_nil x hm))
        (nodup_of_filter_le_one xs (fun a => by
          have ha := hle a; simp only [List.filter_cons] at ha
          by_cases hxa : x = a
          . subst hxa; simp only [decide_true, ite_true, List.length_cons] at ha; omega
          . simp only [decide_eq_false hxa] at ha; exact ha)))

/-- In a `Nodup` list, any member appears with filtered count `1`. -/
theorem filter_eq_length_one_of_nodup_mem {alpha : Type} [DecidableEq alpha] :
    forall {L : List alpha} {a : alpha}, L.Nodup -> Membership.mem L a ->
      (L.filter (fun x => decide (x = a))).length = 1
  | [], _, _, hm => absurd hm List.not_mem_nil
  | x :: xs, a, hnd, hm => by
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hm with rfl | hxm
      . have hnil : xs.filter (fun y => decide (y = a)) = [] := by
          rw [List.filter_eq_nil_iff]; intro y hy he; exact hnd'.1 (by rw [of_decide_eq_true he] at hy; exact hy)
        simp [hnil]
      . have hne : Not (x = a) := fun he => by subst he; exact hnd'.1 hxm
        simp [hne, filter_eq_length_one_of_nodup_mem hnd'.2 hxm]

/-- Any pairing `pi` over `repeatList m (false^sh ++ [true]) ++ false^sh` matching `l14Pred p`
    has exact shape `l14WitnessWord p sh ms` with `ms.length = m`. -/
theorem l14_zip_shape {p sh : Nat} : forall (m : Nat) (pi : List (Option (Fin p))),
    pi.length = (repeatList m (List.replicate sh false ++ [true]) ++ List.replicate sh false).length ->
    (forall c, Membership.mem
      ((repeatList m (List.replicate sh false ++ [true]) ++ List.replicate sh false).zip pi) c ->
      l14Pred p c) ->
    Exists fun ms : List (Fin p) => ms.length = m /\
      (repeatList m (List.replicate sh false ++ [true]) ++ List.replicate sh false).zip pi = l14WitnessWord p sh ms
  | 0, pi, hlen, hpred => by
      simp only [repeatList, List.nil_append] at hlen hpred |-
      refine Exists.intro [] (And.intro rfl ?_)
      have hpi_eq := eq_replicate_of_all_eq none pi (by
        intro b hb; match List.getElem_of_mem hb with
        | Exists.intro idx (Exists.intro hi hget) =>
          have hhi : idx < (List.replicate sh false).length := by rw [<- hlen]; exact hi
          rcases hpred _ (mem_zip_at hhi hi) with h1 | h2
          . rw [<- hget]; exact h1.2
          . have hfst : (List.replicate sh false)[idx]'hhi = false := by simp
            rw [hfst] at h2; cases h2.1)
      simp only [List.length_replicate] at hlen; rw [hpi_eq, hlen, zip_replicate]; rfl
  | m + 1, pi, hlen, hpred => by
      let blk := List.replicate sh false ++ [true]
      let restU := repeatList m blk ++ List.replicate sh false
      have hU_eq : repeatList (m + 1) blk ++ List.replicate sh false =
          List.replicate sh false ++ ([true] ++ restU) := by simp only [repeatList, blk, restU, List.append_assoc]
      rw [hU_eq] at hlen hpred |-
      have hs1 := list_zip_append_split (List.replicate sh false) ([true] ++ restU) pi
        (by simp only [List.length_append] at hlen |-; exact hlen)
      have hs2 := list_zip_append_split [true] restU (pi.drop (List.replicate sh false).length)
        (by simp only [hs1.2.2, List.length_append])
      have hfalse_eq : (List.replicate sh false).zip (pi.take (List.replicate sh false).length) =
          List.replicate sh (false, (none : Option (Fin p))) := by
        have htk := eq_replicate_of_all_eq none (pi.take (List.replicate sh false).length) (by
          intro b hb; match List.getElem_of_mem hb with
          | Exists.intro idx (Exists.intro hi hget) =>
            have hhi : idx < (List.replicate sh false).length := by rw [<- hs1.2.1]; exact hi
            have hmem' : Membership.mem ((List.replicate sh false ++ ([true] ++ restU)).zip pi)
                ((List.replicate sh false)[idx]'hhi, b) := by
              rw [hs1.1]; apply List.mem_append_left; rw [<- hget]; exact mem_zip_at hhi hi
            rcases hpred _ hmem' with h1 | h2
            . exact h1.2
            . have hfst : (List.replicate sh false)[idx]'hhi = false := by simp
              rw [hfst] at h2; cases h2.1)
        rw [htk, hs1.2.1, List.length_replicate, zip_replicate]
      have hhd_len := hs2.2.1
      cases hhd : (pi.drop (List.replicate sh false).length).take ([true] : List Bool).length with
      | nil => rw [hhd] at hhd_len; cases hhd_len
      | cons b0 bs0 =>
        have hbs0 : bs0 = [] := List.length_eq_zero_iff.mp
          (by rw [hhd] at hhd_len; simp only [List.length_cons, List.length_nil] at hhd_len; omega)
        subst hbs0
        have hb0_mem : Membership.mem ((List.replicate sh false ++ ([true] ++ restU)).zip pi) (true, b0) := by
          rw [hs1.1]; apply List.mem_append_right; rw [hs2.1, hhd]; exact List.mem_append_left _ List.mem_cons_self
        cases b0 with
        | none => rcases hpred _ hb0_mem with h1 | h2; cases h1.1; exact absurd rfl h2.2
        | some j =>
          match l14_zip_shape m ((pi.drop (List.replicate sh false).length).drop ([true] : List Bool).length)
              hs2.2.2 (fun c hc => by
                apply hpred; rw [hs1.1]; apply List.mem_append_right; rw [hs2.1]; exact List.mem_append_right _ hc) with
          | Exists.intro ms (And.intro hms_len hms_eq) =>
            refine Exists.intro (j :: ms) (And.intro (by simp [hms_len]) ?_)
            rw [hs1.1, hs2.1, hhd, hfalse_eq, hms_eq]; simp [l14WitnessWord, List.append_assoc]

/-- Relating `evalOpt S alpha (List.replicate sh (false, none))` and `l14WitnessWord` under `beta`. -/
theorem l14_evalOpt_beta {A : Type} {p sh : Nat} (S : FinSemigroup)
    (alpha : Prod Bool (Option (Fin p)) -> S.carrier)
    (sigma : Fin p -> Fin p) (e : S.carrier) (he_idem : S.mul e e = e)
    (he_val : evalOpt S alpha (List.replicate sh (false, (none : Option (Fin p)))) = some e) :
    let beta : Sum A (Fin p) -> S.carrier := fun c => match c with
      | Sum.inl _ => e
      | Sum.inr i => S.mul e (S.mul (alpha (true, some (sigma i))) e)
    forall w : List (Sum A (Fin p)),
      (extractOrd w = [] -> Not (w = []) -> evalOpt S beta w = some e) /\
      (forall k ks, extractOrd w = k :: ks ->
        evalOpt S beta w = evalOpt S alpha (l14WitnessWord p sh ((k :: ks).map sigma))) := by
  intro beta w
  let rep0 := List.replicate sh (false, (none : Option (Fin p)))
  have hev_single : forall i : Fin p,
      evalOpt S alpha (rep0 ++ [(true, some (sigma i))] ++ rep0) = some (beta (Sum.inr i)) := by
    intro i; rw [List.append_assoc, evalOpt_append, evalOpt_append, he_val]; rfl
  induction w with
  | nil => exact And.intro (fun _ h => absurd rfl h) (fun _ _ h => by simp [extractOrd] at h)
  | cons c ws ih =>
      cases c with
      | inl a =>
        refine And.intro (fun hord _ => ?_) (fun k ks hord => ?_)
        . cases ws with
          | nil => rfl
          | cons d ds =>
              change optMul S (some e) (evalOpt S beta (d :: ds)) = some e
              rw [ih.1 hord (by simp)]; exact congrArg some he_idem
        . let tail := [(true, some (sigma k))] ++ l14WitnessWord p sh (ks.map sigma)
          change optMul S (some e) (evalOpt S beta ws) = _
          rw [ih.2 k ks hord, show l14WitnessWord p sh ((k :: ks).map sigma) = rep0 ++ tail by
            simp [tail, l14WitnessWord, rep0, List.append_assoc], evalOpt_append, he_val]
          cases hev_t : evalOpt S alpha tail with
          | none => exact absurd ((evalOpt_eq_none_iff S alpha tail).mp hev_t) (by simp [tail])
          | some st => simp only [optMul, <- S.mul_assoc, he_idem]
      | inr i =>
        refine And.intro (fun hord => by simp [extractOrd] at hord) (fun k ks hord => ?_)
        change i :: extractOrd ws = k :: ks at hord
        injection hord with hk hks; subst hk
        cases hws : extractOrd ws with
        | nil =>
          have hks_nil : ks = [] := hks.symm.trans hws; subst hks_nil
          rw [show l14WitnessWord p sh ([i].map sigma) = rep0 ++ [(true, some (sigma i))] ++ rep0 by
            simp [l14WitnessWord, rep0, List.append_assoc], hev_single i]
          cases ws with
          | nil => rfl
          | cons d ds =>
            change optMul S (some (beta (Sum.inr i))) (evalOpt S beta (d :: ds)) = some (beta (Sum.inr i))
            rw [ih.1 hws (by simp)]
            change some (S.mul (S.mul e (S.mul (alpha (true, some (sigma i))) e)) e) =
              some (S.mul e (S.mul (alpha (true, some (sigma i))) e))
            simp only [S.mul_assoc, he_idem]
        | cons j js =>
          have hks_eq : ks = j :: js := hks.symm.trans hws; subst hks_eq
          change optMul S (some (beta (Sum.inr i))) (evalOpt S beta ws) = _
          rw [ih.2 j js hws]
          let tail := [(true, some (sigma j))] ++ l14WitnessWord p sh (js.map sigma)
          rw [show l14WitnessWord p sh ((i :: j :: js).map sigma) = (rep0 ++ [(true, some (sigma i))]) ++
              l14WitnessWord p sh ((j :: js).map sigma) by simp [l14WitnessWord, rep0, List.append_assoc],
            evalOpt_append, show l14WitnessWord p sh ((j :: js).map sigma) = rep0 ++ tail by
              simp [tail, l14WitnessWord, rep0, List.append_assoc], evalOpt_append, he_val,
            show evalOpt S alpha (rep0 ++ [(true, some (sigma i))]) = some (S.mul e (alpha (true, some (sigma i)))) by
              rw [evalOpt_append, he_val]; rfl]
          cases hev_t : evalOpt S alpha tail with
          | none => exact absurd ((evalOpt_eq_none_iff S alpha tail).mp hev_t) (by simp [tail])
          | some st => simp only [optMul, Option.some.injEq, beta, S.mul_assoc]; rw [<- S.mul_assoc e e st, he_idem]

/-- **Lemma 14 (`LhoteMS19`):** For `p >= 1`, `orderedDisjointLang A p in Rec V` whenever
    `Rec V` is self-uniformisable. -/
theorem lemma14_orderedDisjoint_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    (A : Type) [DecidableEq A] [FinType A] {p : Nat} (hp : 1 <= p) :
    Rec V (orderedDisjointLang A p) := by
  let Lsingle := listInterLang (Sum A (Fin p))
    ((List.finRange p).map (fun i => exactOneLang (Sum A (Fin p)) (Sum.inr i)))
  have hLsingle : Rec V Lsingle := rec_listInterLang hPV hV _ (fun L hL => by
    match List.mem_map.mp hL with
    | Exists.intro i (And.intro _ hi) => rw [<- hi]; exact lemma10_exactOne_rec hPV hV hunif _ (Sum.inr i))
  let R := subsetAllLettersLang (Prod Bool (Option (Fin p))) (l14Pred p)
  match hunif R (corollary9_subsetAllLetters_rec hPV hV hunif _ (l14Pred p)) with
  | Exists.intro F (And.intro (Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro T hrec)))) hF) =>
    let u0 := List.replicate (thm3Bound S) (false, (none : Option (Fin p)))
    match thm3_ramsey_n2 S alpha u0 (by simp [u0]) with
    | Exists.intro _ (Exists.intro w0 (Exists.intro _ (Exists.intro _ (Exists.intro e
        (And.intro he_idem (And.intro hw0_ne (And.intro _ (And.intro he_val (And.intro _ hdecomp))))))))) =>
      have hw0_eq : w0 = List.replicate w0.length (false, (none : Option (Fin p))) :=
        eq_replicate_of_all_eq _ w0 (fun c hc => (List.mem_replicate.mp (show Membership.mem u0 c by
          rw [hdecomp]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))).2)
      let sh := w0.length
      have hsh_pos : 1 <= sh := by rw [Nat.succ_le_iff, List.length_pos_iff]; exact hw0_ne
      have he_rep : evalOpt S alpha (List.replicate sh (false, (none : Option (Fin p)))) = some e := by
        rw [<- hw0_eq]; exact he_val
      let baseU := repeatList p (List.replicate sh false ++ [true]) ++ List.replicate sh false
      have hbase_in_F : (projLang F).mem baseU := by
        rw [hF.2.1, mem_projLang_iff_exists_zip]
        have hfst := l14WitnessWord_fst (p := p) (sh := sh) (List.finRange p)
        simp only [List.length_finRange] at hfst
        have hbase_eq : baseU = (l14WitnessWord p sh (List.finRange p)).map Prod.fst := hfst.symm
        refine Exists.intro ((l14WitnessWord p sh (List.finRange p)).map Prod.snd) (And.intro (by simp [hbase_eq]) ?_)
        rw [hbase_eq, zip_map_fst_snd]
        refine And.intro (fun hnil => by
          have hlen := congrArg (fun l => (l14ExtractSome l).length) hnil; rw [l14ExtractSome_witness] at hlen
          simp only [l14ExtractSome, List.filterMap_nil, List.length_nil, List.length_finRange] at hlen; omega)
          (And.intro (l14WitnessWord_pred (List.finRange p)) (fun c hc => by
            rcases hc with h1 | h2
            . have hc_eq : c = (false, (none : Option (Fin p))) := Prod.ext h1.1 h1.2
              rw [hc_eq]; simp only [l14WitnessWord, List.mem_append]
              exact Or.inr (List.mem_replicate.mpr (And.intro (by omega) rfl))
            . cases hc2 : c.2 with
              | none => exact absurd hc2 h2.2
              | some k =>
                have hc_eq : c = (true, some k) := by cases c; simp only at h2 hc2; rw [h2.1, hc2]
                rw [hc_eq]; exact l14WitnessWord_mem_marker (List.finRange p) k (List.mem_finRange k)))
      rw [mem_projLang_iff_exists_zip] at hbase_in_F
      match hbase_in_F with
      | Exists.intro pi (And.intro hpi_len hpi_F) =>
        have hpi_R := hF.1 _ hpi_F
        match l14_zip_shape p pi hpi_len.symm hpi_R.2.1 with
        | Exists.intro ms (And.intro hms_len hms_eq) =>
          let sigma : Fin p -> Fin p := fun i => ms[i.val]'(by omega)
          have hsigma_inj := fin_surj_inj sigma (fun j => by
            have hj_mem : Membership.mem (baseU.zip pi) (true, some j) :=
              hpi_R.2.2 (true, some j) (Or.inr (And.intro rfl (fun h => by cases h)))
            rw [hms_eq] at hj_mem
            have hj_ms : Membership.mem ms j := by
              rw [<- l14ExtractSome_witness (p := p) (sh := sh) ms]
              exact List.mem_filterMap.mpr (Exists.intro (true, some j) (And.intro hj_mem rfl))
            match List.getElem_of_mem hj_ms with
            | Exists.intro idx (Exists.intro hidx hget) => exact Exists.intro (Fin.mk idx (by omega)) hget)
          have hms_eq_fin : ms = (List.finRange p).map sigma :=
            List.ext_getElem (by simp [hms_len]) (fun i _ _ => by simp [sigma])
          let beta : Sum A (Fin p) -> S.carrier := fun c => match c with
            | Sum.inl _ => e | Sum.inr i => S.mul e (S.mul (alpha (true, some (sigma i))) e)
          let Lord : PosLang (Sum A (Fin p)) :=
            { mem := fun w => Not (w = []) /\ optMem T (evalOpt S beta w), nonempty := fun h => h.1 }
          have hLord : Rec V Lord := Exists.intro S (And.intro hVS (Exists.intro beta (Exists.intro T (fun w => by
            cases hev : evalOpt S beta w with
            | none => dsimp only [Lord]; rw [hev]; simp only [optMem]
                      exact Iff.intro (fun h => absurd ((evalOpt_eq_none_iff S beta w).mp hev) h.1) False.elim
            | some _ => dsimp only [Lord]; rw [hev]; simp only [optMem]
                        exact Iff.intro (fun h => h.2)
                          (fun hs => And.intro (fun hnil => by rw [hnil] at hev; cases hev) hs)))))
          refine rec_of_ext (fun w => ?_) (rec_interLang hPV hLord hLsingle); constructor
          . intro h; match h with
            | And.intro (And.intro hneW hopt) hsing =>
            have hcount_i : forall i : Fin p,
                ((extractOrd w).filter (fun j => decide (j = i))).length = 1 := fun i => by
              rw [count_extractOrd_eq_filter w i, mem_listInterLang] at *
              exact (hsing.2 (exactOneLang (Sum A (Fin p)) (Sum.inr i))
                (List.mem_map_of_mem (List.mem_finRange i))).2
            have hord_mem : forall i : Fin p, Membership.mem (extractOrd w) i := fun i => by
              have hne_f : Not ((extractOrd w).filter (fun j => decide (j = i)) = []) :=
                fun hnil => by have hc := hcount_i i; simp [hnil] at hc
              match List.exists_mem_of_ne_nil _ hne_f with
              | Exists.intro j hj =>
                have hj' : Membership.mem ((extractOrd w).filter (fun j => decide (j = i))) j := hj
                rw [List.mem_filter] at hj'; rw [of_decide_eq_true hj'.2] at hj'; exact hj'.1
            cases hks : extractOrd w with
            | nil => have h0 := hord_mem (Fin.mk 0 hp); rw [hks] at h0; exact absurd h0 List.not_mem_nil
            | cons k ks =>
              have hlen_ks : (k :: ks).length = p := by
                have hnd_ord : (k :: ks).Nodup :=
                  nodup_of_filter_le_one (k :: ks) (fun i => by have hc := hcount_i i; rw [hks] at hc; omega)
                have hle1 := nodup_length_le_of_subset hnd_ord (fun i _ => List.mem_finRange i)
                have hle2 := nodup_length_le_of_subset (List.nodup_finRange p)
                  (fun i _ => show Membership.mem (k :: ks) i by rw [<- hks]; exact hord_mem i)
                simp only [List.length_finRange] at hle1 hle2; omega
              rw [(l14_evalOpt_beta S alpha sigma e he_idem he_rep w).2 k ks hks] at hopt
              let ks' := (k :: ks).map sigma
              have hks'_fst : (l14WitnessWord p sh ks').map Prod.fst = baseU := by
                have hmap_len : ks'.length = p := by dsimp only [ks']; rw [List.length_map, hlen_ks]
                rw [l14WitnessWord_fst]; dsimp only [baseU]
                change repeatList ks'.length (List.replicate sh false ++ [true]) ++ List.replicate sh false = _
                rw [hmap_len]
              have heq_wit := hF.2.2 (l14WitnessWord p sh ks') (baseU.zip pi)
                (by rw [hrec]; exact hopt) hpi_F (by rw [hks'_fst, List.map_fst_zip (Nat.le_of_eq hpi_len)])
              rw [hms_eq] at heq_wit
              have hex := congrArg l14ExtractSome heq_wit
              rw [l14ExtractSome_witness, l14ExtractSome_witness, hms_eq_fin] at hex
              exact And.intro hneW (hks.trans (list_map_inj hsigma_inj hex))
          . intro h; match h with
            | And.intro hneW hord =>
            refine And.intro (And.intro hneW ?_) (by
              rw [mem_listInterLang]; refine And.intro hneW (fun L hL => ?_)
              match List.mem_map.mp hL with
              | Exists.intro i (And.intro _ hi) =>
                rw [<- hi]; refine And.intro hneW ?_; rw [<- count_extractOrd_eq_filter w i, hord]
                exact filter_eq_length_one_of_nodup_mem (List.nodup_finRange p) (List.mem_finRange i))
            cases hfin : List.finRange p with
            | nil => have hlen := congrArg List.length hfin; simp at hlen; omega
            | cons k ks =>
              rw [(l14_evalOpt_beta S alpha sigma e he_idem he_rep w).2 k ks (hord.trans hfin),
                show (k :: ks).map sigma = ms by rw [<- hfin, hms_eq_fin], <- hms_eq, <- hrec]
              exact hpi_F

/-! ## Section 3: General Subsequences (`Lemma 15`) and Disjoint Star Products (`Corollary 17`) -/

/-- Subsequence containment `pat <= w` as an ordered list of letters (`Section 3.5`). -/
def hasSubseq {A : Type} : List A -> List A -> Prop
  | _, [] => True
  | [], _ :: _ => False
  | x :: xs, p :: ps => (x = p /\ hasSubseq xs ps) \/ hasSubseq xs (p :: ps)

/-- Length-1 subsequence `hasSubseq w [a]` coincides with membership `a in w`. -/
theorem hasSubseq_single_iff {A : Type} {a : A} :
    forall w : List A, hasSubseq w [a] <-> Membership.mem w a
  | [] => by simp [hasSubseq]
  | _ :: xs => by
      simp only [hasSubseq, hasSubseq_single_iff xs, List.mem_cons]
      exact Iff.intro (fun h => h.elim (fun h1 => Or.inl h1.1.symm) Or.inr)
        (fun h => h.elim (fun h1 => Or.inl (And.intro h1.symm trivial)) Or.inr)

/-- Prepending any prefix preserves `hasSubseq`. -/
theorem hasSubseq_append_left {A : Type} :
    forall (u : List A) {v pat : List A}, hasSubseq v pat -> hasSubseq (u ++ v) pat
  | [], _, _, h => h
  | _ :: xs, _, pat, h => by cases pat with | nil => trivial | cons _ _ => exact Or.inr (hasSubseq_append_left xs h)

/-- Splitting a length-2 subsequence `[b, a]` yields membership of both `b` and `a`. -/
theorem hasSubseq_pair_mem {A : Type} {b a : A} :
    forall w : List A, hasSubseq w [b, a] -> Membership.mem w b /\ Membership.mem w a
  | [], h => False.elim h
  | _ :: xs, Or.inl h1 =>
      And.intro (by rw [h1.1]; exact List.mem_cons_self) (List.mem_cons_of_mem _ ((hasSubseq_single_iff xs).mp h1.2))
  | _ :: xs, Or.inr h2 =>
      let r := hasSubseq_pair_mem xs h2
      And.intro (List.mem_cons_of_mem _ r.1) (List.mem_cons_of_mem _ r.2)

/-- Splitting a length-2 subsequence `[b, a]` across list concatenation `u ++ v`. -/
theorem hasSubseq_pair_append {A : Type} {b a : A} :
    forall (u v : List A), hasSubseq (u ++ v) [b, a] ->
      hasSubseq u [b, a] \/ (Membership.mem u b /\ Membership.mem v a) \/ hasSubseq v [b, a]
  | [], _, h => Or.inr (Or.inr h)
  | _ :: xs, v, Or.inl h1 => by
      have ha := h1.2; rw [hasSubseq_single_iff] at ha; change Membership.mem (xs ++ v) a at ha
      rw [List.mem_append] at ha
      cases ha with
      | inl hua => exact Or.inl (Or.inl (And.intro h1.1 ((hasSubseq_single_iff xs).mpr hua)))
      | inr hva => exact Or.inr (Or.inl (And.intro (by rw [h1.1]; exact List.mem_cons_self) hva))
  | _ :: xs, v, Or.inr htail => by
      rcases hasSubseq_pair_append xs v htail with h1 | h2 | h3
      . exact Or.inl (Or.inr h1)
      . exact Or.inr (Or.inl (And.intro (List.mem_cons_of_mem _ h2.1) h2.2))
      . exact Or.inr (Or.inr h3)

/-- `extractOrd` vanishes on `List.map Sum.inl`. -/
theorem extractOrd_map_inl {A : Type} {p : Nat} :
    forall w : List A, extractOrd (w.map (@Sum.inl A (Fin p))) = []
  | [] => rfl | _ :: xs => extractOrd_map_inl xs

/-- Words over `Sum A (Fin p)` with empty `extractOrd` are lifted from `List A` via `Sum.inl`. -/
theorem eq_map_inl_of_extractOrd_nil {A : Type} {p : Nat} :
    forall u : List (Sum A (Fin p)), extractOrd u = [] -> Exists fun v : List A => u = v.map Sum.inl
  | [], _ => Exists.intro [] rfl
  | Sum.inl x :: us, h =>
      match eq_map_inl_of_extractOrd_nil us h with | Exists.intro vs hvs => Exists.intro (x :: vs) (by simp [hvs])
  | Sum.inr _ :: _, h => by simp [extractOrd] at h

/-- Mapping `Sum.map id f` over `Sum A (Fin p)` commutes with `extractOrd`. -/
theorem extractOrd_map_sum {A : Type} {p q : Nat} (f : Fin p -> Fin q) :
    forall u : List (Sum A (Fin p)), extractOrd (u.map (Sum.map id f)) = (extractOrd u).map f
  | [] => rfl | Sum.inl _ :: us => extractOrd_map_sum f us
  | Sum.inr i :: us => congrArg (List.cons (f i)) (extractOrd_map_sum f us)

/-- Pulling back a mapped `extractOrd` along `f : Fin p -> Fin q`. -/
theorem extractOrd_pullback {A : Type} {p q : Nat} (f : Fin p -> Fin q) :
    forall (u : List (Sum A (Fin q))) (ks : List (Fin p)), extractOrd u = ks.map f ->
      Exists fun u0 : List (Sum A (Fin p)) => extractOrd u0 = ks /\ u = u0.map (Sum.map id f)
  | [], [], _ => Exists.intro [] (And.intro rfl rfl)
  | [], _ :: _, h => by simp [extractOrd] at h
  | Sum.inl x :: us, ks, h =>
      match extractOrd_pullback f us ks h with
      | Exists.intro u0 (And.intro he hm) => Exists.intro (Sum.inl x :: u0) (And.intro he (by simp [hm]))
  | Sum.inr _ :: _, [], h => by simp [extractOrd] at h
  | Sum.inr j :: us, k :: ks, h => by
      change j :: extractOrd us = f k :: ks.map f at h; injection h with h1 h2
      match extractOrd_pullback f us ks h2 with
      | Exists.intro u0 (And.intro he hm) =>
        refine Exists.intro (Sum.inr k :: u0) (And.intro ?_ (by simp [h1, hm]))
        change k :: extractOrd u0 = k :: ks; exact congrArg (List.cons k) he

/-- Splitting `u : List (Sum A (Fin p))` around an extracted marker `m`. -/
theorem extractOrd_split_at {A : Type} {p : Nat} (m : Fin p) :
    forall (u : List (Sum A (Fin p))) (ks1 ks2 : List (Fin p)), Not (Membership.mem ks1 m) ->
      extractOrd u = ks1 ++ [m] ++ ks2 -> Exists fun u1 => Exists fun u2 : List (Sum A (Fin p)) =>
        u = u1 ++ [Sum.inr m] ++ u2 /\ extractOrd u1 = ks1 /\ extractOrd u2 = ks2
  | [], ks1, _, _, h => by cases ks1 <;> simp [extractOrd] at h
  | Sum.inl x :: us, ks1, ks2, hnm, h =>
      match extractOrd_split_at m us ks1 ks2 hnm h with
      | Exists.intro u1 (Exists.intro u2 (And.intro hu (And.intro h1 h2))) =>
        Exists.intro (Sum.inl x :: u1) (Exists.intro u2 (And.intro (by simp [hu]) (And.intro h1 h2)))
  | Sum.inr j :: us, [], ks2, _, h => by
      change j :: extractOrd us = m :: ks2 at h; injection h with h1 h2
      exact Exists.intro [] (Exists.intro us (And.intro (by simp [h1]) (And.intro rfl h2)))
  | Sum.inr j :: us, k :: ks1, ks2, hnm, h => by
      change j :: extractOrd us = k :: (ks1 ++ [m] ++ ks2) at h; injection h with h1 h2
      match extractOrd_split_at m us ks1 ks2 (fun hm => hnm (List.mem_cons_of_mem _ hm)) h2 with
      | Exists.intro u1 (Exists.intro u2 (And.intro hu (And.intro ha hb))) =>
        refine Exists.intro (Sum.inr k :: u1) (Exists.intro u2 (And.intro (by simp [h1, hu]) (And.intro ?_ hb)))
        change k :: extractOrd u1 = k :: ks1; exact congrArg (List.cons k) ha

/-- `hasSubseq w (ks.map a)` coincides with projecting a word in `Sum A (Fin p)` with `extractOrd u = ks`. -/
theorem hasSubseq_iff_exists_extractOrd {A : Type} {p : Nat} (a : Fin p -> A) :
    forall (w : List A) (ks : List (Fin p)),
      hasSubseq w (ks.map a) <->
        Exists fun u : List (Sum A (Fin p)) =>
          extractOrd u = ks /\ u.map (fun c => match c with | Sum.inl x => x | Sum.inr i => a i) = w
  | [], [] => Iff.intro (fun _ => Exists.intro [] (And.intro rfl rfl)) (fun _ => trivial)
  | [], _ :: _ => Iff.intro False.elim (fun h => by
      match h with | Exists.intro u (And.intro hu hm) => cases u with | nil => cases hu | cons _ _ => cases hm)
  | x :: xs, [] =>
      Iff.intro (fun _ => Exists.intro ((x :: xs).map Sum.inl) (And.intro (extractOrd_map_inl _) (by
        have hm : forall l : List A, (l.map (@Sum.inl A (Fin p))).map
            (fun c => match c with | Sum.inl y => y | Sum.inr i => a i) = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg (List.cons _) ih
        exact hm (x :: xs)))) (fun _ => trivial)
  | x :: xs, i :: is => by
      have ih1 := hasSubseq_iff_exists_extractOrd a xs is
      have ih2 := hasSubseq_iff_exists_extractOrd a xs (i :: is)
      constructor
      . intro h; cases h with
        | inl h1 =>
          match ih1.mp h1.2 with
          | Exists.intro us (And.intro he hm) =>
            refine Exists.intro (Sum.inr i :: us) (And.intro ?_ ?_)
            . change i :: extractOrd us = i :: is; exact congrArg (List.cons i) he
            . change a i :: us.map _ = x :: xs; rw [<- h1.1, hm]
        | inr hsub =>
          match ih2.mp hsub with
          | Exists.intro us (And.intro he hm) =>
            refine Exists.intro (Sum.inl x :: us) (And.intro he ?_); change x :: us.map _ = x :: xs; rw [hm]
      . intro h; match h with
        | Exists.intro u (And.intro he hm) =>
          cases u with
          | nil => simp [extractOrd] at he
          | cons c us => cases c with
            | inl _ =>
              simp only [extractOrd] at he; simp only [List.map_cons, List.cons.injEq] at hm
              exact Or.inr (ih2.mpr (Exists.intro us (And.intro he hm.2)))
            | inr j =>
              change j :: extractOrd us = i :: is at he; injection he with he1 he2
              simp only [List.map_cons, List.cons.injEq] at hm; rw [he1] at hm
              exact Or.inl (And.intro hm.1.symm (ih1.mpr (Exists.intro us (And.intro he2 hm.2))))

/-- Subsequence language `[exists a_0 < ... < a_{p-1}]_A` (`Section 3.5`). -/
def subseqLang (A : Type) {p : Nat} (a : Fin p -> A) : PosLang A where
  mem := fun w => Not (w = []) /\ hasSubseq w ((List.finRange p).map a)
  nonempty := fun h => h.1

/-- Base alphabet embedding `Sum A (Fin p) -> A x Option (Fin p)` for `Lemma 15`. -/
def l15Iota {A : Type} {p : Nat} (a : Fin p -> A) : Sum A (Fin p) -> Prod A (Option (Fin p))
  | Sum.inl x => (x, none)
  | Sum.inr i => (a i, some i)

/-- Left-delimited embedding `Sum A (Fin (p + 1)) -> Option A x Option (Fin p)` for `Lemma 15`. -/
def l15Iota1 {A : Type} {p : Nat} (a : Fin p -> A) (hp : 1 <= p) :
    Sum A (Fin (p + 1)) -> Prod (Option A) (Option (Fin p))
  | Sum.inl x => (some x, none)
  | Sum.inr j =>
      if h : j.val < p then (some (a (Fin.mk j.val h)), some (Fin.mk j.val h))
      else (none, some (Fin.mk 0 hp))

/-- Right-delimited embedding `Sum A (Fin (p + 1)) -> Option A x Option (Fin p)` for `Lemma 15`. -/
def l15Iota2 {A : Type} {p : Nat} (a : Fin p -> A) (hp : 1 <= p) :
    Sum A (Fin (p + 1)) -> Prod (Option A) (Option (Fin p))
  | Sum.inl x => (some x, none)
  | Sum.inr j =>
      if h : j.val = 0 then (none, some (Fin.mk 0 hp))
      else (some (a (Fin.mk (j.val - 1) (by omega))), some (Fin.mk (j.val - 1) (by omega)))

/-- Injectivity of `l15Iota1` and `l15Iota2` for `Lemma 15`. -/
theorem l15Iota1_inj {A : Type} {p : Nat} (a : Fin p -> A) (hp : 1 <= p) :
    forall x y, l15Iota1 a hp x = l15Iota1 a hp y -> x = y := fun x y h => by
  cases x <;> cases y
  . simp [l15Iota1] at h; exact congrArg Sum.inl h
  . simp only [l15Iota1] at h; split at h <;> cases (Prod.mk.inj h).2
  . simp only [l15Iota1] at h; split at h <;> cases (Prod.mk.inj h).2
  . rename_i i j; simp only [l15Iota1] at h
    by_cases hi : i.val < p <;> by_cases hj : j.val < p <;> simp only [hi, hj, dite_true, dite_false] at h
    . have hval := congrArg Fin.val (Option.some.inj (Prod.mk.inj h).2)
      simp at hval; exact congrArg Sum.inr (Fin.ext hval)
    . cases (Prod.mk.inj h).1
    . cases (Prod.mk.inj h).1
    . exact congrArg Sum.inr (Fin.ext (by omega))

/-- Injectivity of `l15Iota2` for `Lemma 15`. -/
theorem l15Iota2_inj {A : Type} {p : Nat} (a : Fin p -> A) (hp : 1 <= p) :
    forall x y, l15Iota2 a hp x = l15Iota2 a hp y -> x = y := fun x y h => by
  cases x <;> cases y
  . simp [l15Iota2] at h; exact congrArg Sum.inl h
  . simp only [l15Iota2] at h; split at h <;> cases (Prod.mk.inj h).2
  . simp only [l15Iota2] at h; split at h <;> cases (Prod.mk.inj h).2
  . rename_i i j; simp only [l15Iota2] at h
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, dite_true, dite_false] at h
    . exact congrArg Sum.inr (Fin.ext (by omega))
    . cases (Prod.mk.inj h).1
    . cases (Prod.mk.inj h).1
    . have hval := congrArg Fin.val (Option.some.inj (Prod.mk.inj h).2); simp at hval
      exact congrArg Sum.inr (Fin.ext (by omega))

/-- **Lemma 15 (`LhoteMS19`):** For `p >= 1` and `a : Fin p -> A`, `subseqLang A a in Rec V`. -/
theorem lemma15_subseq_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    (A : Type) [DecidableEq A] [FinType A] {p : Nat} (hp : 1 <= p) (a : Fin p -> A) :
    Rec V (subseqLang A a) := by
  let bulletB : Option (Fin p) := some (Fin.mk 0 hp)
  let blankB : Option (Fin p) := none
  let R := embedLang (l15Iota a) (orderedDisjointLang A p)
  have hOrd1 : Rec V (orderedDisjointLang A (p + 1)) :=
    lemma14_orderedDisjoint_rec hPV hV hunif A (Nat.succ_le_succ (Nat.zero_le p))
  have hl1 : forall u0 : List (Sum A (Fin p)),
      u0.map (fun c => l15Iota1 a hp (Sum.map id Fin.castSucc c)) =
        liftWordSome (u0.map (l15Iota a)) := fun u0 => by
    simp only [liftWordSome, List.map_map]; apply List.map_congr_left; intro c _
    cases c with | inl _ => rfl | inr i => simp [l15Iota1, l15Iota, i.isLt]
  have hl3 : forall u0 : List (Sum A (Fin p)),
      u0.map (fun c => l15Iota2 a hp (Sum.map id Fin.succ c)) =
        liftWordSome (u0.map (l15Iota a)) := fun u0 => by
    simp only [liftWordSome, List.map_map]; apply List.map_congr_left; intro c _
    cases c with | inl _ => rfl | inr i => simp [l15Iota2, l15Iota]
  have hR1_eq : factR1 bulletB blankB R = embedLang (l15Iota1 a hp) (orderedDisjointLang A (p + 1)) := by
    apply PosLang.ext; intro z; constructor
    . intro h; match h with
      | Exists.intro _ (Exists.intro v (And.intro (Exists.intro u0 (And.intro hu hu0)) hz)) =>
      let u' := u0.map (Sum.map id Fin.castSucc) ++ [Sum.inr (Fin.last p)] ++ v.map Sum.inl
      refine Exists.intro u' (And.intro ?_ (And.intro (by simp [u']) ?_))
      . rw [hz, <- hu]; simp only [u', List.map_append, List.map_map]
        rw [show u0.map (Function.comp (l15Iota1 a hp) (Sum.map id Fin.castSucc)) =
            u0.map (fun c => l15Iota1 a hp (Sum.map id Fin.castSucc c)) by rfl, hl1 u0,
          show [Sum.inr (Fin.last p)].map (l15Iota1 a hp) = [(none, bulletB)] by simp [l15Iota1, bulletB],
          show v.map (Function.comp (l15Iota1 a hp) Sum.inl) = blankWord blankB v by rfl, List.append_assoc]
      . simp only [u', extractOrd_append, extractOrd_map_sum, hu0.2, extractOrd_map_inl, List.append_nil,
          show extractOrd [Sum.inr (Fin.last p)] = [Fin.last p] by rfl]; exact (@List.finRange_succ_last p).symm
    . intro h; match h with
      | Exists.intro u' (And.intro hz hu') =>
        match extractOrd_split_at (Fin.last p) u' ((List.finRange p).map Fin.castSucc) [] (fun hm => by
            match List.mem_map.mp hm with
            | Exists.intro _ (And.intro _ hk) => have hk' := congrArg Fin.val hk; simp at hk'; omega)
            (by rw [hu'.2, List.append_nil]; exact @List.finRange_succ_last p) with
        | Exists.intro u1 (Exists.intro u2 (And.intro hu_eq (And.intro h1 h2))) =>
          match extractOrd_pullback Fin.castSucc u1 (List.finRange p) h1,
              eq_map_inl_of_extractOrd_nil u2 h2 with
          | Exists.intro u0 (And.intro he0 hu1), Exists.intro v hu2 =>
            refine Exists.intro (u0.map (l15Iota a)) (Exists.intro v (And.intro (Exists.intro u0 (And.intro rfl
              (And.intro (fun hnil => by
                rw [hnil] at he0; have hl := congrArg List.length he0; simp [extractOrd] at hl; omega) he0))) ?_))
            rw [<- hz, hu_eq, hu1, hu2, List.map_append, List.map_append, List.map_map, List.map_map]
            rw [show u0.map (Function.comp (l15Iota1 a hp) (Sum.map id Fin.castSucc)) =
                u0.map (fun c => l15Iota1 a hp (Sum.map id Fin.castSucc c)) by rfl, hl1 u0,
              show [Sum.inr (Fin.last p)].map (l15Iota1 a hp) = [(none, bulletB)] by simp [l15Iota1, bulletB],
              show v.map (Function.comp (l15Iota1 a hp) Sum.inl) = blankWord blankB v by rfl, List.append_assoc]
  have hR2_eq : factR2 bulletB blankB R = embedLang (l15Iota2 a hp) (orderedDisjointLang A (p + 1)) := by
    apply PosLang.ext; intro z; constructor
    . intro h; match h with
      | Exists.intro v (Exists.intro _ (And.intro (Exists.intro u0 (And.intro hu hu0)) hz)) =>
      let z0 : Fin (p + 1) := Fin.mk 0 (Nat.zero_lt_succ p)
      let u' := v.map Sum.inl ++ [Sum.inr z0] ++ u0.map (Sum.map id Fin.succ)
      refine Exists.intro u' (And.intro ?_ (And.intro (by simp [u']) ?_))
      . rw [hz, <- hu]; simp only [u', List.map_append, List.map_map]
        rw [show u0.map (Function.comp (l15Iota2 a hp) (Sum.map id Fin.succ)) =
            u0.map (fun c => l15Iota2 a hp (Sum.map id Fin.succ c)) by rfl, hl3 u0,
          show [Sum.inr z0].map (l15Iota2 a hp) = [(none, bulletB)] by simp [l15Iota2, z0, bulletB],
          show v.map (Function.comp (l15Iota2 a hp) Sum.inl) = blankWord blankB v by rfl, List.append_assoc]
      . simp only [u', extractOrd_append, extractOrd_map_inl, extractOrd_map_sum, hu0.2,
          show extractOrd [Sum.inr z0] = [z0] by rfl, List.nil_append, List.singleton_append]
        exact (@List.finRange_succ p).symm
    . intro h; match h with
      | Exists.intro u' (And.intro hz hu') =>
        let z0 : Fin (p + 1) := Fin.mk 0 (Nat.zero_lt_succ p)
        match extractOrd_split_at z0 u' [] ((List.finRange p).map Fin.succ) List.not_mem_nil
            (by rw [hu'.2, List.nil_append, List.singleton_append]; exact @List.finRange_succ p) with
        | Exists.intro u1 (Exists.intro u2 (And.intro hu_eq (And.intro h1 h2))) =>
          match eq_map_inl_of_extractOrd_nil u1 h1, extractOrd_pullback Fin.succ u2 (List.finRange p) h2 with
          | Exists.intro v hu1, Exists.intro u0 (And.intro he0 hu2) =>
            refine Exists.intro v (Exists.intro (u0.map (l15Iota a)) (And.intro (Exists.intro u0 (And.intro rfl
              (And.intro (fun hnil => by
                rw [hnil] at he0; have hl := congrArg List.length he0; simp [extractOrd] at hl; omega) he0))) ?_))
            rw [<- hz, hu_eq, hu1, hu2, List.map_append, List.map_append, List.map_map, List.map_map]
            rw [show u0.map (Function.comp (l15Iota2 a hp) (Sum.map id Fin.succ)) =
                u0.map (fun c => l15Iota2 a hp (Sum.map id Fin.succ c)) by rfl, hl3 u0,
              show [Sum.inr z0].map (l15Iota2 a hp) = [(none, bulletB)] by simp [l15Iota2, z0, bulletB],
              show v.map (Function.comp (l15Iota2 a hp) Sum.inl) = blankWord blankB v by rfl, List.append_assoc]
  have hP : Rec V (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R)) := by
    rw [hR1_eq, hR2_eq]
    exact rec_unionLang hPV (lemma8_embed_rec hPV hV hunif (l15Iota1 a hp) (l15Iota1_inj a hp) hOrd1)
      (lemma8_embed_rec hPV hV hunif (l15Iota2 a hp) (l15Iota2_inj a hp) hOrd1)
  have hnonblank : forall z, R.mem z -> Not (z.map Prod.snd = List.replicate z.length blankB) := by
    intro z hz hrep; match hz with
    | Exists.intro u (And.intro hzu hu) =>
      have hinr := (mem_extractOrd_iff u (Fin.mk 0 hp)).mp (by rw [hu.2]; exact List.mem_finRange _)
      have hbul : Membership.mem (z.map Prod.snd) bulletB := by
        rw [<- hzu, List.map_map]; exact List.mem_map.mpr (Exists.intro _ (And.intro hinr rfl))
      rw [hrep] at hbul
      have hcontra := (List.mem_replicate.mp hbul).2
      dsimp only [bulletB, blankB] at hcontra; cases hcontra
  have hproj_eq : projLang R = subseqLang A a := by
    apply PosLang.ext; intro w; rw [mem_projLang_iff_exists_zip]; constructor
    . intro h; match h with
      | Exists.intro pi (And.intro hlen (Exists.intro u (And.intro hzu hu))) =>
        have hfst : u.map (fun c => match c with | Sum.inl x => x | Sum.inr i => a i) = w := by
          have hm := congrArg (List.map Prod.fst) hzu
          rw [List.map_fst_zip (Nat.le_of_eq hlen), List.map_map] at hm
          rw [<- hm]; apply List.map_congr_left; intro c _; cases c <;> rfl
        have hneW : Not (w = []) := fun hnil => by
          rw [hnil] at hfst
          have hlenu : u = [] := List.length_eq_zero_iff.mp (by simpa using congrArg List.length hfst)
          rw [hlenu] at hu; exact hu.1 rfl
        exact And.intro hneW
          ((hasSubseq_iff_exists_extractOrd a w (List.finRange p)).mpr (Exists.intro u (And.intro hu.2 hfst)))
    . intro h; match h with
      | And.intro hneW hsub =>
        match (hasSubseq_iff_exists_extractOrd a w (List.finRange p)).mp hsub with
        | Exists.intro u (And.intro he hm) =>
          refine Exists.intro ((u.map (l15Iota a)).map Prod.snd) (And.intro (by simp [<- hm])
            (Exists.intro u (And.intro ?_ (And.intro (fun hnil => by rw [hnil] at hm; exact hneW hm.symm) he))))
          have hfst : (u.map (l15Iota a)).map Prod.fst = w := by
            rw [<- hm, List.map_map]; apply List.map_congr_left; intro c _; cases c <;> rfl
          rw [<- hfst, zip_map_fst_snd]
  rw [<- hproj_eq]
  exact fact16_proj_in_rec hunif bulletB blankB R hnonblank hP

/-- Recursive disjoint star-product membership `A_0^* ... A_{n-1}^*` (`Corollary 17`). -/
def InDisjointStarProd {A : Type} : forall n : Nat, (Fin n -> A -> Prop) -> List A -> Prop
  | 0, _, w => w = []
  | n + 1, P, w => Exists fun u => Exists fun v : List A =>
      w = u ++ v /\ (forall x, Membership.mem u x -> P 0 x) /\
      InDisjointStarProd n (fun i => P i.succ) v

/-- Nonempty disjoint star-product language `A_0^* ... A_{n-1}^* \ {eps}` (`Corollary 17`). -/
def disjointStarProdLang {A : Type} {n : Nat} (P : Fin n -> A -> Prop) : PosLang A where
  mem := fun w => Not (w = []) /\ InDisjointStarProd n P w
  nonempty := fun h => h.1

/-- Splitting `w` at the first letter violating `Q`. -/
theorem split_first_not {A : Type} (Q : A -> Prop) [DecidablePred Q] :
    forall w : List A, Exists fun u => Exists fun v : List A =>
      w = u ++ v /\ (forall x, Membership.mem u x -> Q x) /\
      (v = [] \/ Exists fun y => Exists fun ys : List A => v = y :: ys /\ Not (Q y))
  | [] => Exists.intro [] (Exists.intro [] (And.intro rfl
      (And.intro (fun _ h => absurd h List.not_mem_nil) (Or.inl rfl))))
  | x :: xs => by
      by_cases hqx : Q x
      . match split_first_not Q xs with
        | Exists.intro u (Exists.intro v (And.intro heq (And.intro hu hv))) =>
          exact Exists.intro (x :: u) (Exists.intro v (And.intro (by simp [heq]) (And.intro (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'; exact hqx; exact hu z hz') hv)))
      . exact Exists.intro [] (Exists.intro (x :: xs) (And.intro rfl (And.intro (fun _ h => absurd h List.not_mem_nil)
          (Or.inr (Exists.intro x (Exists.intro xs (And.intro rfl hqx)))))))

/-- Exact characterisation of `InDisjointStarProd n P w` via forbidden `[b, a]` subsequences (`Corollary 17`). -/
theorem inDisjointStarProd_iff_no_bad_subseq {A : Type} :
    forall (n : Nat) (P : Fin n -> A -> Prop), [forall i, DecidablePred (P i)] ->
      (forall i j x, P i x -> P j x -> i = j) ->
      forall w : List A, InDisjointStarProd n P w <->
        ((forall x, Membership.mem w x -> Exists fun i => P i x) /\
         (forall (i j : Fin n), i.val < j.val -> forall a b, P i a -> P j b -> Not (hasSubseq w [b, a])))
  | 0, P, _, _, w => Iff.intro
      (fun h => by rw [h]; exact And.intro (fun _ hm => absurd hm List.not_mem_nil) (fun i => Fin.elim0 i))
      (fun h => by
        cases w with
        | nil => rfl
        | cons x _ => match h.1 x List.mem_cons_self with | Exists.intro i _ => exact Fin.elim0 i)
  | n + 1, P, decP, hdisj, w => by
      have ih := @inDisjointStarProd_iff_no_bad_subseq A n (fun i => P i.succ)
        (fun i => decP i.succ) (fun i j x hi hj => Fin.succ_inj.mp (hdisj i.succ j.succ x hi hj))
      constructor
      . intro h; match h with
        | Exists.intro u (Exists.intro v (And.intro hweq (And.intro hu hv))) =>
          have hv' := (ih v).mp hv
          refine And.intro (fun x hx => ?_) (fun i j hij a b hia hjb hsub => ?_)
          . rw [hweq, List.mem_append] at hx
            cases hx with
            | inl hux => exact Exists.intro 0 (hu x hux)
            | inr hvx => match hv'.1 x hvx with | Exists.intro k hk => exact Exists.intro k.succ hk
          . rw [hweq] at hsub
            have hj_ne0 : Not (j = 0) := fun hj0 => by rw [hj0] at hij; simp at hij
            rcases hasSubseq_pair_append u v hsub with hsu | hmid | hsv
            . exact absurd (hdisj 0 j b (hu b (hasSubseq_pair_mem u hsu).1) hjb).symm hj_ne0
            . exact absurd (hdisj 0 j b (hu b hmid.1) hjb).symm hj_ne0
            . cases i using Fin.cases with
              | zero => match hv'.1 a (hasSubseq_pair_mem v hsv).2 with
                | Exists.intro k hk => exact absurd (hdisj 0 k.succ a hia hk) (Fin.succ_ne_zero k).symm
              | succ i' => cases j using Fin.cases with
                | zero => simp at hij
                | succ j' => exact hv'.2 i' j' (Nat.succ_lt_succ_iff.mp hij) a b hia hjb hsv
      . intro h; match h with
        | And.intro hall hno =>
          match split_first_not (P 0) w with
          | Exists.intro u (Exists.intro v (And.intro hweq (And.intro hu hv))) =>
            refine Exists.intro u (Exists.intro v (And.intro hweq (And.intro hu ((ih v).mpr ?_))))
            have hv_no0 : forall z, Membership.mem v z -> Not (P 0 z) := by
              intro z hz hp0z
              cases hv with
              | inl hv_nil => rw [hv_nil] at hz; exact List.not_mem_nil hz
              | inr hv_cons => match hv_cons with
                | Exists.intro y (Exists.intro ys (And.intro hvy hny)) =>
                  rw [hvy] at hz; rcases List.mem_cons.mp hz with rfl | hzs
                  . exact hny hp0z
                  . match hall y (by rw [hweq, hvy]; simp) with
                    | Exists.intro j hjy =>
                      have hj_pos : (0 : Fin (n + 1)).val < j.val := by
                        by_cases hj0 : j = 0
                        . subst hj0; exact absurd hjy hny
                        . exact Nat.pos_of_ne_zero (by simpa [Fin.val_zero] using Fin.val_ne_of_ne hj0)
                      exact hno 0 j hj_pos z y hp0z hjy (by
                        rw [hweq, hvy]
                        exact hasSubseq_append_left u (Or.inl (And.intro rfl ((hasSubseq_single_iff ys).mpr hzs))))
            refine And.intro (fun x hx => ?_) (fun i' j' hij a b hia hjb hsv =>
              hno i'.succ j'.succ (Nat.succ_lt_succ hij) a b hia hjb (by rw [hweq]; exact hasSubseq_append_left u hsv))
            match hall x (by rw [hweq]; exact List.mem_append_right _ hx) with
            | Exists.intro k hk => cases k using Fin.cases with
              | zero => exact absurd hk (hv_no0 x hx) | succ k' => exact Exists.intro k' hk

/-- **Corollary 17 (`LhoteMS19`):** Disjoint star-products `A_0^* ... A_{p-1}^* \ {eps}` lie in `Rec V`. -/
theorem corollary17_disjointStarProd_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    (A : Type) [DecidableEq A] [FinType A] {p : Nat} (P : Fin p -> A -> Prop)
    [forall i, DecidablePred (P i)] (hdisj : forall i j x, P i x -> P j x -> i = j) :
    Rec V (disjointStarProdLang P) := by
  cases p with
  | zero =>
    refine rec_of_ext (fun w => ?_) (rec_emptyLang hV)
    dsimp only [disjointStarProdLang, InDisjointStarProd, emptyLang]
    exact Iff.intro False.elim (fun h => h.1 h.2)
  | succ m =>
    let allA := subsetPlusLang (fun x => Exists fun i : Fin (m + 1) => P i x)
    let badPairs := (FinType.elems : List (Prod (Prod (Fin (m + 1)) (Fin (m + 1))) (Prod A A))).filter
      (fun q => decide (q.1.1.val < q.1.2.val /\ P q.1.1 q.2.2 /\ P q.1.2 q.2.1))
    let badLangs := badPairs.map (fun q =>
      complLang (subseqLang A (fun k : Fin 2 => if k.val = 0 then q.2.1 else q.2.2)))
    have hmem_rec : forall L, Membership.mem (allA :: badLangs) L -> Rec V L := fun L hL => by
      rcases List.mem_cons.mp hL with rfl | hL'
      . exact lemma6_subsetPlus_in_rec hPV hV hunif _
      . match List.mem_map.mp hL' with
        | Exists.intro q (And.intro _ hq) =>
          rw [<- hq]; exact rec_complLang (lemma15_subseq_rec hPV hV hunif A (p := 2) (by omega) _)
    refine rec_of_ext (fun w => ?_) (rec_listInterLang hPV hV (allA :: badLangs) hmem_rec)
    rw [mem_listInterLang]; dsimp only [disjointStarProdLang]
    rw [inDisjointStarProd_iff_no_bad_subseq (m + 1) P hdisj w]
    constructor
    . intro h; match h with
      | And.intro hneW hmem =>
        refine And.intro hneW (And.intro (hmem allA List.mem_cons_self).2 (fun i j hij a b hia hjb hsub => ?_))
        let q : Prod (Prod (Fin (m + 1)) (Fin (m + 1))) (Prod A A) := ((i, j), (b, a))
        have hq : Membership.mem badPairs q :=
          List.mem_filter.mpr (And.intro (FinType.complete q) (decide_eq_true (And.intro hij (And.intro hia hjb))))
        apply (hmem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))).2
        refine And.intro hneW ?_; simpa [subseqLang, q, List.finRange_succ, hasSubseq] using hsub
    . intro h; match h with
      | And.intro hneW (And.intro hall hno) =>
        refine And.intro hneW (fun L hL => ?_)
        rcases List.mem_cons.mp hL with rfl | hL'
        . exact And.intro hneW hall
        . match List.mem_map.mp hL' with
          | Exists.intro q (And.intro hq hqL) =>
            rw [<- hqL]; have hqf := of_decide_eq_true (List.mem_filter.mp hq).2
            refine And.intro hneW (fun hsub => ?_)
            apply hno q.1.1 q.1.2 hqf.1 q.2.2 q.2.1 hqf.2.1 hqf.2.2
            simpa [subseqLang, List.finRange_succ, hasSubseq] using hsub.2

/-! ## Section 4: Polynomials over Sub-Alphabets (`Lemma 18`, `Remark 19`) -/

/-- A factor `A_i^*` (`single = false`) or `A_i^1` (`single = true`) in a monomial (`Section 3.6`). -/
structure MonomialFactor (A : Type) where
  pred : A -> Prop
  [dec : DecidablePred pred]
  single : Bool

/-- Factor membership of a segment `u : List A` in a `MonomialFactor`. -/
def factorMem {A : Type} (F : MonomialFactor A) (u : List A) : Prop :=
  if F.single then Exists fun a => F.pred a /\ u = [a] else forall x, Membership.mem u x -> F.pred x

/-- A monomial is a finite product of factors containing at least one singleton factor. -/
structure Monomial (A : Type) where
  factors : List (MonomialFactor A)
  hasSingle : Exists fun F => Membership.mem factors F /\ F.single = true

/-- Recursive factor-list membership `L_0 ... L_{p-1}`. -/
def InMonomial {A : Type} : List (MonomialFactor A) -> List A -> Prop
  | [], w => w = []
  | F :: Fs, w => Exists fun u => Exists fun v : List A => w = u ++ v /\ factorMem F u /\ InMonomial Fs v

/-- A monomial with a `single = true` factor contains only nonempty words. -/
theorem inMonomial_ne_nil {A : Type} :
    forall (Fs : List (MonomialFactor A)) (w : List A),
      (Exists fun F => Membership.mem Fs F /\ F.single = true) -> InMonomial Fs w -> Not (w = [])
  | [], _, hs, _ => by match hs with | Exists.intro _ (And.intro hm _) => exact absurd hm List.not_mem_nil
  | _ :: Fs, _, hs, hm => by
      match hm, hs with
      | Exists.intro u (Exists.intro v (And.intro hw (And.intro hu hv))),
        Exists.intro G (And.intro hGmem hGs) =>
        intro hnil; rw [hw, List.append_eq_nil_iff] at hnil
        rcases List.mem_cons.mp hGmem with rfl | hGtail
        . simp only [factorMem, hGs, ite_true] at hu
          match hu with | Exists.intro _ (And.intro _ hua) => rw [hnil.1] at hua; cases hua
        . exact inMonomial_ne_nil Fs v (Exists.intro G (And.intro hGtail hGs)) hv hnil.2

/-- Monomial language `M subset A^+`. -/
def monomialLang {A : Type} (M : Monomial A) : PosLang A where
  mem := fun w => InMonomial M.factors w
  nonempty := fun h => inMonomial_ne_nil M.factors _ M.hasSingle h

/-- A polynomial over `A` is a finite union (list) of monomials (`Section 3.6`). -/
abbrev Polynomial (A : Type) := List (Monomial A)

/-- Language denoted by a polynomial `P : Polynomial A`. -/
def polyLang {A : Type} (P : Polynomial A) : PosLang A :=
  listUnionLang A (P.map monomialLang)

/-- Positive language concatenation `L1 * L2`. -/
def concatLang {A : Type} (L1 L2 : PosLang A) : PosLang A where
  mem := fun w => Exists fun u => Exists fun v : List A => w = u ++ v /\ L1.mem u /\ L2.mem v
  nonempty := fun h hw => by
      match h with
      | Exists.intro _ (Exists.intro _ (And.intro he (And.intro hu _))) =>
        rw [he] at hw; exact L1.nonempty hu (List.append_eq_nil_iff.mp hw).1

/-- Union of two polynomials (`Remark 19`). -/
def unionPoly {A : Type} (P1 P2 : Polynomial A) : Polynomial A := P1 ++ P2

/-- `polyLang` commutes with `unionPoly`. -/
theorem polyLang_unionPoly {A : Type} (P1 P2 : Polynomial A) :
    polyLang (unionPoly P1 P2) = unionLang (polyLang P1) (polyLang P2) := by
  apply PosLang.ext; intro w
  simp only [polyLang, unionPoly, unionLang, List.map_append, mem_listUnionLang, List.mem_append]; constructor
  . intro h; match h with
    | Exists.intro L (And.intro hL hw) =>
      rcases hL with h1 | h2
      . exact Or.inl (Exists.intro L (And.intro h1 hw))
      . exact Or.inr (Exists.intro L (And.intro h2 hw))
  . intro h; rcases h with h1 | h2
    . match h1 with | Exists.intro L (And.intro hl hw) => exact Exists.intro L (And.intro (Or.inl hl) hw)
    . match h2 with | Exists.intro L (And.intro hl hw) => exact Exists.intro L (And.intro (Or.inr hl) hw)

/-- Concatenation of two monomials (`Remark 19`). -/
def concatMonomial {A : Type} (M1 M2 : Monomial A) : Monomial A where
  factors := M1.factors ++ M2.factors
  hasSingle := match M1.hasSingle with
    | Exists.intro F (And.intro hm hs) => Exists.intro F (And.intro (List.mem_append_left _ hm) hs)

/-- `InMonomial` splits over appended factor lists. -/
theorem inMonomial_append {A : Type} :
    forall (Fs1 Fs2 : List (MonomialFactor A)) (w : List A), InMonomial (Fs1 ++ Fs2) w <->
      Exists fun u => Exists fun v : List A => w = u ++ v /\ InMonomial Fs1 u /\ InMonomial Fs2 v
  | [], _, w => Iff.intro (fun hw => Exists.intro [] (Exists.intro w (And.intro rfl (And.intro rfl hw))))
      (fun h => by
        match h with
        | Exists.intro _ (Exists.intro _ (And.intro he (And.intro hu hv))) =>
          rw [hu, List.nil_append] at he; rw [he]; exact hv)
  | F :: Fs1, Fs2, w => by
      have ih := inMonomial_append Fs1 Fs2; constructor
      . intro h; match h with
        | Exists.intro u (Exists.intro v' (And.intro hw (And.intro hu hv'))) =>
          match (ih v').mp hv' with
          | Exists.intro u1 (Exists.intro v (And.intro hv (And.intro hu1 hv2))) =>
            exact Exists.intro (u ++ u1) (Exists.intro v (And.intro (by rw [hw, hv, List.append_assoc])
              (And.intro (Exists.intro u (Exists.intro u1 (And.intro rfl (And.intro hu hu1)))) hv2)))
      . intro h; match h with
        | Exists.intro _ (Exists.intro v (And.intro hw (And.intro h1 hv))) =>
          match h1 with
          | Exists.intro u (Exists.intro u1 (And.intro hu' (And.intro hu hu1))) =>
            exact Exists.intro u (Exists.intro (u1 ++ v) (And.intro (by rw [hw, hu', List.append_assoc])
              (And.intro hu ((ih (u1 ++ v)).mpr
                (Exists.intro u1 (Exists.intro v (And.intro rfl (And.intro hu1 hv))))))))

/-- `monomialLang (concatMonomial M1 M2) = concatLang (monomialLang M1) (monomialLang M2)`. -/
theorem monomialLang_concatMonomial {A : Type} (M1 M2 : Monomial A) :
    monomialLang (concatMonomial M1 M2) = concatLang (monomialLang M1) (monomialLang M2) :=
  PosLang.ext (fun w => inMonomial_append M1.factors M2.factors w)

/-- Concatenation of two polynomials (`Remark 19`). -/
def concatPoly {A : Type} (P1 P2 : Polynomial A) : Polynomial A :=
  P1.flatMap (fun M1 => P2.map (concatMonomial M1))

/-- `polyLang` commutes with `concatPoly`. -/
theorem polyLang_concatPoly {A : Type} (P1 P2 : Polynomial A) :
    polyLang (concatPoly P1 P2) = concatLang (polyLang P1) (polyLang P2) := by
  apply PosLang.ext; intro w
  simp only [polyLang, concatPoly, concatLang, mem_listUnionLang, List.mem_map, List.mem_flatMap]; constructor
  . intro h; match h with
    | Exists.intro _ (And.intro (Exists.intro _ (And.intro (Exists.intro M1 (And.intro hM1
        (Exists.intro M2 (And.intro hM2 hMc)))) hML)) hw) =>
      rw [<- hML, <- hMc, monomialLang_concatMonomial] at hw
      match hw with
      | Exists.intro u (Exists.intro v (And.intro he (And.intro hu hv))) =>
        exact Exists.intro u (Exists.intro v (And.intro he (And.intro
          (Exists.intro (monomialLang M1) (And.intro (Exists.intro M1 (And.intro hM1 rfl)) hu))
          (Exists.intro (monomialLang M2) (And.intro (Exists.intro M2 (And.intro hM2 rfl)) hv)))))
  . intro h; match h with
    | Exists.intro u (Exists.intro v (And.intro he (And.intro
        (Exists.intro _ (And.intro (Exists.intro M1 (And.intro hM1 hL1)) hu))
        (Exists.intro _ (And.intro (Exists.intro M2 (And.intro hM2 hL2)) hv))))) =>
      rw [<- hL1] at hu; rw [<- hL2] at hv
      refine Exists.intro (monomialLang (concatMonomial M1 M2)) (And.intro (Exists.intro (concatMonomial M1 M2)
        (And.intro (Exists.intro M1 (And.intro hM1 (Exists.intro M2 (And.intro hM2 rfl)))) rfl)) ?_)
      rw [monomialLang_concatMonomial]; exact Exists.intro u (Exists.intro v (And.intro he (And.intro hu hv)))

/-- Mapping `getElem` over `List.finRange L.length` recovers `L`. -/
theorem list_map_finRange_getElem {alpha : Type} :
    forall L : List alpha, (List.finRange L.length).map (fun i => L[i.val]'i.isLt) = L
  | [] => rfl
  | x :: xs => by simp [List.finRange_succ, Function.comp_def, list_map_finRange_getElem xs]

/-- Splitting the last component off `InDisjointStarProd (p + 1)`. -/
theorem inDisjointStarProd_snoc {X : Type} :
    forall (p : Nat) (P : Fin (p + 1) -> X -> Prop) (z : List X),
      InDisjointStarProd (p + 1) P z <-> Exists fun u => Exists fun v : List X =>
        z = u ++ v /\ InDisjointStarProd p (fun i => P i.castSucc) u /\
          (forall x, Membership.mem v x -> P (Fin.last p) x)
  | 0, _, z => Iff.intro
      (fun h => by
        match h with
        | Exists.intro _ (Exists.intro v (And.intro hw (And.intro hu hv))) =>
          rw [hv, List.append_nil] at hw
          exact Exists.intro [] (Exists.intro z (And.intro rfl (And.intro rfl
            (fun x hx => by rw [hw] at hx; exact hu x hx)))))
      (fun h => by
        match h with
        | Exists.intro u (Exists.intro _ (And.intro hw (And.intro hu hv))) =>
          rw [hu, List.nil_append] at hw
          exact Exists.intro z (Exists.intro [] (And.intro (List.append_nil z).symm
            (And.intro (fun x hx => by rw [hw] at hx; exact hv x hx) rfl))))
  | p + 1, P, z => by
      have ih := inDisjointStarProd_snoc p (fun i => P i.succ)
      have hcast : (fun i : Fin p => P i.castSucc.succ) = (fun i : Fin p => P i.succ.castSucc) :=
        funext (fun _ => congrArg P (Fin.ext rfl))
      have hlast : P (Fin.last p).succ = P (Fin.last (p + 1)) := congrArg P (Fin.ext rfl)
      constructor
      . intro h
        match h with
        | Exists.intro z0 (Exists.intro zrest (And.intro hw (And.intro hz0 hzrest))) =>
          match (ih zrest).mp hzrest with
          | Exists.intro u (Exists.intro v (And.intro hr (And.intro hu hv))) =>
            rw [hcast] at hu; rw [hlast] at hv
            exact Exists.intro (z0 ++ u) (Exists.intro v (And.intro (by rw [hw, hr, List.append_assoc])
              (And.intro (Exists.intro z0 (Exists.intro u (And.intro rfl (And.intro hz0 hu)))) hv)))
      . intro h
        match h with
        | Exists.intro _ (Exists.intro v (And.intro hw (And.intro hinner hv))) =>
          match hinner with
          | Exists.intro z0 (Exists.intro u (And.intro hu0 (And.intro hz0 hu))) =>
            rw [<- hcast] at hu; rw [<- hlast] at hv
            exact Exists.intro z0 (Exists.intro (u ++ v) (And.intro (by rw [hw, hu0, List.append_assoc])
              (And.intro hz0 ((ih (u ++ v)).mpr (Exists.intro u (Exists.intro v (And.intro rfl (And.intro hu hv))))))))

/-- Lifting `InDisjointStarProd` along `liftWordSome : List (A x B) -> List (Option A x B)`. -/
theorem liftWordSome_inDisjointStarProd_iff {A B : Type} :
    forall (n : Nat) (P : Fin n -> A -> Prop) (tag : Fin n -> B) (z : List (Prod (Option A) B)),
      InDisjointStarProd n (fun i c => match c.1 with | some a => c.2 = tag i /\ P i a | none => False) z <->
        Exists fun u : List (Prod A B) => z = liftWordSome u /\
          InDisjointStarProd n (fun i c => c.2 = tag i /\ P i c.1) u
  | 0, _, _, z => Iff.intro (fun h => by rw [h]; exact Exists.intro [] (And.intro rfl rfl))
      (fun h => match h with | Exists.intro u (And.intro hz hu) => by rw [hu] at hz; exact hz)
  | n + 1, P, tag, z => by
      have ih := liftWordSome_inDisjointStarProd_iff n (fun i => P i.succ) (fun i => tag i.succ); constructor
      . intro h
        match h with
        | Exists.intro u (Exists.intro v (And.intro hw (And.intro hu hv))) =>
          have hall : Exists fun u0 : List (Prod A B) => u = liftWordSome u0 /\
              forall c, Membership.mem u0 c -> c.2 = tag 0 /\ P 0 c.1 := by
            clear hw hv; induction u with
            | nil => exact Exists.intro [] (And.intro rfl (fun _ h => absurd h List.not_mem_nil))
            | cons x xs ihu =>
              match ihu (fun y hy => hu y (List.mem_cons_of_mem _ hy)) with
              | Exists.intro u0 (And.intro hx0 h0) =>
                have hx := hu x List.mem_cons_self
                cases x with | mk x1 x2 =>
                  cases x1 with
                  | none => exact False.elim hx
                  | some a =>
                    simp only at hx
                    refine Exists.intro ((a, x2) :: u0) (And.intro (by rw [hx0]; rfl) (fun c hc => ?_))
                    rcases List.mem_cons.mp hc with rfl | hc'; exact hx; exact h0 c hc'
          match hall, (ih v).mp hv with
          | Exists.intro u0 (And.intro hu0 hpu0), Exists.intro v0 (And.intro hv0 hpv0) =>
            exact Exists.intro (u0 ++ v0) (And.intro (by rw [hw, hu0, hv0]; simp [liftWordSome, List.map_append])
              (Exists.intro u0 (Exists.intro v0 (And.intro rfl (And.intro hpu0 hpv0)))))
      . intro h
        match h with
        | Exists.intro _ (And.intro hz hrest) =>
          match hrest with
          | Exists.intro u0 (Exists.intro v0 (And.intro hu (And.intro hu0 hv0))) =>
            refine Exists.intro (liftWordSome u0) (Exists.intro (liftWordSome v0) (And.intro
              (by rw [hz, hu]; simp [liftWordSome, List.map_append])
              (And.intro (fun c hc => ?_) ((ih _).mpr (Exists.intro v0 (And.intro rfl hv0))))))
            dsimp only [liftWordSome] at hc
            match List.mem_map.mp hc with | Exists.intro x (And.intro hx hxc) => rw [<- hxc]; exact hu0 x hx

/-- Every element in a tagged disjoint star product carries one of the tags `tag i`. -/
theorem inDisjointStarProd_tags_mem {A B : Type} :
    forall (n : Nat) (P : Fin n -> A -> Prop) (tag : Fin n -> B) (z : List (Prod A B)),
      InDisjointStarProd n (fun i c => c.2 = tag i /\ P i c.1) z ->
        forall c, Membership.mem z c -> Exists fun i : Fin n => c.2 = tag i
  | 0, _, _, z, h, _, hc => by rw [h] at hc; exact absurd hc List.not_mem_nil
  | n + 1, P, tag, z, h, c, hc => by
      match h with
      | Exists.intro u (Exists.intro v (And.intro hw (And.intro hu hv))) =>
        rw [hw, List.mem_append] at hc; rcases hc with huc | hvc
        . exact Exists.intro 0 (hu c huc).1
        . match inDisjointStarProd_tags_mem n (fun i => P i.succ) (fun i => tag i.succ) v hv c hvc with
          | Exists.intro k hk => exact Exists.intro k.succ hk

/-- Equivalence between `InMonomial` and tagged `InDisjointStarProd` with singleton count constraints. -/
theorem inMonomial_iff_taggedStar {A B : Type} [DecidableEq B] :
    forall (n : Nat) (Fs : Fin n -> MonomialFactor A) (tag : Fin n -> B), (forall i j, tag i = tag j -> i = j) ->
      (forall (z : List (Prod A B)), InDisjointStarProd n (fun i c => c.2 = tag i /\ (Fs i).pred c.1) z ->
        (forall i : Fin n, (Fs i).single = true -> (z.filter (fun c => decide (c.2 = tag i))).length = 1) ->
        InMonomial ((List.finRange n).map Fs) (z.map Prod.fst)) /\
      (forall (w : List A), InMonomial ((List.finRange n).map Fs) w ->
        Exists fun z : List (Prod A B) => z.map Prod.fst = w /\
          InDisjointStarProd n (fun i c => c.2 = tag i /\ (Fs i).pred c.1) z /\
          (forall i : Fin n, (Fs i).single = true -> (z.filter (fun c => decide (c.2 = tag i))).length = 1))
  | 0, _, _, _ => And.intro (fun z h _ => by rw [h]; rfl) (fun w hw => by
      simp only [List.finRange_zero, List.map_nil, InMonomial] at hw; subst hw
      exact Exists.intro [] (And.intro rfl (And.intro rfl (fun i => Fin.elim0 i))))
  | n + 1, Fs, tag, htag => by
      have ih := inMonomial_iff_taggedStar n (fun i => Fs i.succ) (fun i => tag i.succ)
        (fun i j h => Fin.succ_inj.mp (htag i.succ j.succ h)); constructor
      . intro z h hz1
        match h with
        | Exists.intro u (Exists.intro v (And.intro hw (And.intro hu hv))) =>
          have hv0 : v.filter (fun c => decide (c.2 = tag 0)) = [] := by
            rw [List.filter_eq_nil_iff]; intro c hc he
            match inDisjointStarProd_tags_mem n (fun i => (Fs i.succ).pred) (fun i => tag i.succ) v hv c hc with
            | Exists.intro k hk =>
              exact absurd (htag 0 k.succ ((of_decide_eq_true he).symm.trans hk)) (Fin.succ_ne_zero k).symm
          have hu_filt : u.filter (fun c => decide (c.2 = tag 0)) = u :=
            List.filter_eq_self.mpr (fun c hc => decide_eq_true (hu c hc).1)
          have hfm0 : factorMem (Fs 0) (u.map Prod.fst) := by
            cases hs0 : (Fs 0).single
            . simp only [factorMem, hs0]; intro x hx
              match List.mem_map.mp hx with | Exists.intro c (And.intro hc hcx) => rw [<- hcx]; exact (hu c hc).2
            . have hc1 := hz1 0 hs0; rw [hw, List.filter_append, hv0, hu_filt, List.append_nil] at hc1
              cases u with | nil => cases hc1 | cons c cs => cases cs with
                | nil => simp only [factorMem, hs0, ite_true, List.map_cons, List.map_nil]
                         exact Exists.intro c.1 (And.intro (hu c List.mem_cons_self).2 rfl)
                | cons _ _ => simp at hc1
          have hv1 : forall i : Fin n, (Fs i.succ).single = true ->
              (v.filter (fun c => decide (c.2 = tag i.succ))).length = 1 := fun i hsi => by
            have hu_nil : u.filter (fun c => decide (c.2 = tag i.succ)) = [] := by
              rw [List.filter_eq_nil_iff]; intro c hc he
              exact absurd (htag 0 i.succ ((hu c hc).1.symm.trans (of_decide_eq_true he))) (Fin.succ_ne_zero i).symm
            have hc := hz1 i.succ hsi; rw [hw, List.filter_append, hu_nil, List.nil_append] at hc; exact hc
          simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def, InMonomial]
          exact Exists.intro (u.map Prod.fst) (Exists.intro (v.map Prod.fst)
            (And.intro (by rw [hw, List.map_append]) (And.intro hfm0 (ih.1 v hv hv1))))
      . intro w hm
        simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def, InMonomial] at hm
        match hm with
        | Exists.intro u (Exists.intro v (And.intro hw (And.intro hfm hv))) =>
          match ih.2 v hv with
          | Exists.intro zv (And.intro hzf (And.intro hzv hzs)) =>
            let zu := u.map (fun a => (a, tag 0))
            refine Exists.intro (zu ++ zv) (And.intro (by simp [zu, hzf, hw, Function.comp_def]) (And.intro
              (Exists.intro zu (Exists.intro zv (And.intro rfl (And.intro (fun c hc => ?_) hzv)))) (fun i hsi => ?_)))
            . match List.mem_map.mp hc with
              | Exists.intro a (And.intro ha hca) =>
                rw [<- hca]; refine And.intro rfl ?_; cases hs0 : (Fs 0).single
                . simp only [factorMem, hs0] at hfm; exact hfm a ha
                . simp only [factorMem, hs0, ite_true] at hfm
                  match hfm with
                  | Exists.intro a0 (And.intro ha0 hua) =>
                    rw [hua] at ha; rcases List.mem_cons.mp ha with rfl | hc'
                    . exact ha0
                    . exact absurd hc' List.not_mem_nil
            . cases i using Fin.cases with
              | zero =>
                have hzv0 : zv.filter (fun c => decide (c.2 = tag 0)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro c hc he
                  match inDisjointStarProd_tags_mem n (fun k => (Fs k.succ).pred) (fun k => tag k.succ) zv hzv c hc with
                  | Exists.intro k hk =>
                    exact absurd (htag 0 k.succ ((of_decide_eq_true he).symm.trans hk)) (Fin.succ_ne_zero k).symm
                have hzu0 : zu.filter (fun c => decide (c.2 = tag 0)) = zu := List.filter_eq_self.mpr (fun c hc => by
                  match List.mem_map.mp hc with
                  | Exists.intro _ (And.intro _ hca) => rw [<- hca]; exact decide_eq_true rfl)
                rw [List.filter_append, hzv0, hzu0, List.append_nil]; simp only [factorMem, hsi, ite_true] at hfm
                match hfm with | Exists.intro _ (And.intro _ hu1) => simp [zu, hu1]
              | succ j =>
                have hzu0 : zu.filter (fun c => decide (c.2 = tag j.succ)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro c hc he
                  match List.mem_map.mp hc with
                  | Exists.intro _ (And.intro _ hca) =>
                    rw [<- hca] at he; exact absurd (htag 0 j.succ (of_decide_eq_true he)) (Fin.succ_ne_zero j).symm
                rw [List.filter_append, hzu0, List.nil_append]; exact hzs j hsi

/-- Filtering `liftWordSome u` by second coordinate preserves filtered length. -/
theorem filter_liftWordSome_snd_length {A B : Type} [DecidableEq B] (b : B) :
    forall u : List (Prod A B), ((liftWordSome u).filter (fun c => decide (c.2 = b))).length =
      (u.filter (fun c => decide (c.2 = b))).length
  | [] => rfl
  | (a, x) :: xs => by
      change (((some a, x) :: liftWordSome xs).filter (fun c => decide (c.2 = b))).length = _
      by_cases h : x = b <;> simp [h, filter_liftWordSome_snd_length b xs]

/-- Filtering `z.map Prod.snd` for `= b` preserves the count of pairs with `c.2 = b`. -/
theorem filter_map_snd_length {X B : Type} [DecidableEq B] (b : B) :
    forall z : List (Prod X B), ((z.map Prod.snd).filter (fun x => decide (x = b))).length =
      (z.filter (fun c => decide (c.2 = b))).length
  | [] => rfl
  | c :: cs => by by_cases h : c.2 = b <;> simp [h, filter_map_snd_length b cs]

/-- Empty filter when every element's second coordinate differs from `b`. -/
theorem filter_snd_eq_nil {X B : Type} [DecidableEq B] (b : B) (z : List (Prod X B))
    (h : forall c, Membership.mem z c -> Not (c.2 = b)) : z.filter (fun c => decide (c.2 = b)) = [] :=
  List.filter_eq_nil_iff.mpr (fun c hc he => absurd (of_decide_eq_true he) (h c hc))

/-- Self filter when every element's second coordinate equals `b`. -/
theorem filter_snd_eq_self {X B : Type} [DecidableEq B] (b : B) (z : List (Prod X B))
    (h : forall c, Membership.mem z c -> c.2 = b) : z.filter (fun c => decide (c.2 = b)) = z :=
  List.filter_eq_self.mpr (fun c hc => decide_eq_true (h c hc))

/-- A list of copies of `b` of length `1` equals `[b]`. -/
theorem all_eq_of_length_eq_one {X : Type} (b : X) :
    forall z : List X, (forall c, Membership.mem z c -> c = b) -> z.length = 1 -> z = [b]
  | [x], h, _ => by rw [h x List.mem_cons_self]
  | [], _, h => by cases h
  | _ :: _ :: _, _, h => by cases h

/-- Option-tagged predicate lifting `P : A -> Prop` to `Prod (Option A) B` with fixed tag `b`. -/
def optPred {A B : Type} (b : B) (P : A -> Prop) (c : Prod (Option A) B) : Prop :=
  match c.1 with | some a => c.2 = b /\ P a | none => False

/-- Decidable instance for `optPred`. -/
instance instDecidableOptPred {A B : Type} [DecidableEq B] (b : B) (P : A -> Prop) [DecidablePred P] :
    DecidablePred (optPred b P) := fun c => match hc : c.1 with
  | none => decidable_of_iff False (by simp [optPred, hc])
  | some a => decidable_of_iff (c.2 = b /\ P a) (by simp [optPred, hc])

/-- Second coordinate projection for `optPred`. -/
theorem optPred_snd {A B : Type} {b : B} {P : A -> Prop} {c : Prod (Option A) B}
    (h : optPred b P c) : c.2 = b := by
  cases hc : c.1 with | none => simp [optPred, hc] at h | some _ => simp [optPred, hc] at h; exact h.1

/-- Non-`none` first coordinate for `optPred`. -/
theorem optPred_fst_ne_none {A B : Type} {b : B} {P : A -> Prop} {c : Prod (Option A) B}
    (h : optPred b P c) : Not (c.1 = none) := fun hn => by simp [optPred, hn] at h

/-- Membership property propagates across `InDisjointStarProd`. -/
theorem inDisjointStarProd_forall {X : Type} {Q : X -> Prop} :
    forall (n : Nat) (P : Fin n -> X -> Prop) (z : List X),
      (forall i x, P i x -> Q x) -> InDisjointStarProd n P z -> forall x, Membership.mem z x -> Q x
  | 0, _, z, _, h, _, hx => by rw [h] at hx; exact absurd hx List.not_mem_nil
  | n + 1, P, z, hQ, h, x, hx => by
      match h with
      | Exists.intro u (Exists.intro v (And.intro hw (And.intro hu hv))) =>
        rw [hw, List.mem_append] at hx
        rcases hx with hxu | hxv
        . exact hQ 0 x (hu x hxu)
        . exact inDisjointStarProd_forall n (fun i => P i.succ) v (fun i => hQ i.succ) hv x hxv

/-- Any word over `Option A x B` satisfying `optPred blankB (fun _ => True)` equals `blankWord blankB v`. -/
theorem m18_all_blankWord {A B : Type} (blankB : B) :
    forall z : List (Prod (Option A) B), (forall c, Membership.mem z c -> optPred blankB (fun _ => True) c) ->
      Exists fun v : List A => z = blankWord blankB v
  | [], _ => Exists.intro [] rfl
  | c :: cs, h => by
      match m18_all_blankWord blankB cs (fun x hx => h x (List.mem_cons_of_mem _ hx)) with
      | Exists.intro vs hvs =>
        have hc := h c List.mem_cons_self
        cases c with | mk c1 c2 =>
          cases c1 with
          | none => exact False.elim hc
          | some a => simp only [optPred] at hc; exact Exists.intro (a :: vs) (by simp [blankWord, hvs, hc.1])

/-- Every element of `blankWord blankB v` satisfies `optPred blankB (fun _ => True)`. -/
theorem m18_blankWord_mem {A B : Type} (blankB : B) (v : List A) :
    forall c, Membership.mem (blankWord blankB v) c -> optPred blankB (fun _ => True) c := fun c hc => by
  match List.mem_map.mp hc with | Exists.intro a (And.intro _ hca) => rw [<- hca]; exact And.intro rfl True.intro

/-- Characterization of lifted `R0` segments via `InDisjointStarProd p` and singleton tag counts. -/
theorem m18_R0_lift_equiv {A B : Type} [DecidableEq B] {p : Nat} (Fs : Fin p -> MonomialFactor A)
    (tag : Fin p -> B) (i0 : Fin p) (hs0 : (Fs i0).single = true) (z0 : List (Prod (Option A) B)) :
    (InDisjointStarProd p (fun i => optPred (tag i) (Fs i).pred) z0 /\
      (forall i : Fin p, (Fs i).single = true -> (z0.filter (fun c => decide (c.2 = tag i))).length = 1)) <->
      Exists fun u0 : List (Prod A B) => z0 = liftWordSome u0 /\
        Not (u0 = []) /\ InDisjointStarProd p (fun i c => c.2 = tag i /\ (Fs i).pred c.1) u0 /\
        (forall i : Fin p, (Fs i).single = true -> (u0.filter (fun c => decide (c.2 = tag i))).length = 1) := by
  have hl := liftWordSome_inDisjointStarProd_iff p (fun i => (Fs i).pred) tag z0; constructor
  . intro h
    have hz0 : InDisjointStarProd p
        (fun i c => match c.1 with | some a => c.2 = tag i /\ (Fs i).pred a | none => False) z0 := h.1
    match hl.mp hz0 with
    | Exists.intro u0 (And.intro hzu hu0) =>
      refine Exists.intro u0 (And.intro hzu (And.intro (fun hnil => ?_) (And.intro hu0 (fun i hsi => ?_))))
      . have hc := h.2 i0 hs0; rw [hzu, hnil] at hc; cases hc
      . have hc := h.2 i hsi; rw [hzu, filter_liftWordSome_snd_length] at hc; exact hc
  . intro h
    match h with
    | Exists.intro u0 (And.intro hzu (And.intro _ (And.intro hu0 hcnt))) =>
      refine And.intro (hl.mpr (Exists.intro u0 (And.intro hzu hu0))) (fun i hsi => ?_)
      rw [hzu, filter_liftWordSome_snd_length]; exact hcnt i hsi

/-- Left delimiter-alphabet factor predicates (`Section 3.6`, `Lemma 18`). -/
def m18LeftPred {A : Type} (M : Monomial A) (i : Fin (M.factors.length + 2))
    (c : Prod (Option A) (Sum (Option (Fin M.factors.length)) Unit)) : Prop :=
  if h : i.val < M.factors.length then
    optPred (Sum.inl (some (Fin.mk i.val h))) (M.factors[i.val]'h).pred c
  else if i.val = M.factors.length then c = (none, Sum.inr ())
  else optPred (Sum.inl none) (fun _ => True) c

/-- Right delimiter-alphabet factor predicates (`Section 3.6`, `Lemma 18`). -/
def m18RightPred {A : Type} (M : Monomial A) (i : Fin (M.factors.length + 2))
    (c : Prod (Option A) (Sum (Option (Fin M.factors.length)) Unit)) : Prop :=
  if i.val = 0 then optPred (Sum.inl none) (fun _ => True) c
  else if i.val = 1 then c = (none, Sum.inr ())
  else if h : i.val - 2 < M.factors.length then
    optPred (Sum.inl (some (Fin.mk (i.val - 2) h))) (M.factors[i.val - 2]'h).pred c
  else False

/-- **Lemma 18 (`LhoteMS19`, Monomial Case):** Every monomial over finite sub-alphabets lies in `Rec V`. -/
theorem lemma18_monomial_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A : Type} [DecidableEq A] [FinType A] (M : Monomial A) : Rec V (monomialLang M) := by
  let p := M.factors.length
  let B := Sum (Option (Fin p)) Unit
  let bulletB : B := Sum.inr ()
  let blankB : B := Sum.inl none
  let tag : Fin p -> B := fun i => Sum.inl (some i)
  let Fs : Fin p -> MonomialFactor A := fun i => M.factors[i.val]'i.isLt
  have htag : forall i j, tag i = tag j -> i = j := fun _ _ h => Option.some.inj (Sum.inl.inj h)
  have hsingleIdx : Exists fun i0 : Fin p => (Fs i0).single = true := by
    match M.hasSingle with
    | Exists.intro F (And.intro hFm hFs) =>
      match List.getElem_of_mem hFm with
      | Exists.intro idx (Exists.intro hidx hget) =>
        exact Exists.intro (Fin.mk idx hidx) (by simp only [Fs, hget, hFs])
  cases hsingleIdx with | intro i0 hs0 =>
  let R0 : PosLang (Prod A B) :=
    { mem := fun z => Not (z = []) /\
        InDisjointStarProd p (fun i c => c.2 = tag i /\ (Fs i).pred c.1) z /\
        (forall i : Fin p, (Fs i).single = true -> (z.filter (fun c => decide (c.2 = tag i))).length = 1),
      nonempty := fun h => h.1 }
  have hnonblank : forall u, R0.mem u -> Not (u.map Prod.snd = List.replicate u.length blankB) := by
    intro u hu hrep; have hcnt := hu.2.2 i0 hs0
    cases hf : u.filter (fun c => decide (c.2 = tag i0)) with
    | nil => rw [hf] at hcnt; cases hcnt
    | cons c _ =>
      have hcm : Membership.mem (u.filter (fun c => decide (c.2 = tag i0))) c := by rw [hf]; exact List.mem_cons_self
      have hin : Membership.mem (u.map Prod.snd) c.2 :=
        List.mem_map.mpr (Exists.intro c (And.intro (List.mem_filter.mp hcm).1 rfl))
      rw [hrep] at hin
      have heq : blankB = tag i0 :=
        (List.mem_replicate.mp hin).2.symm.trans (of_decide_eq_true (List.mem_filter.mp hcm).2)
      dsimp only [blankB, tag] at heq; cases heq
  letI : forall i, DecidablePred (m18LeftPred M i) := fun i c => by
    by_cases h1 : i.val < M.factors.length
    . haveI := (M.factors[i.val]'h1).dec
      exact decidable_of_iff (optPred (Sum.inl (some (Fin.mk i.val h1))) (M.factors[i.val]'h1).pred c)
        (by simp [m18LeftPred, h1])
    . by_cases h2 : i.val = M.factors.length
      . exact decidable_of_iff (c = (none, Sum.inr ())) (by simp [m18LeftPred, h2])
      . exact decidable_of_iff (optPred (Sum.inl none) (fun _ => True) c) (by simp [m18LeftPred, h1, h2])
  letI : forall i, DecidablePred (m18RightPred M i) := fun i c => by
    by_cases h0 : i.val = 0
    . exact decidable_of_iff (optPred (Sum.inl none) (fun _ => True) c) (by simp [m18RightPred, h0])
    . by_cases h1 : i.val = 1
      . exact decidable_of_iff (c = (none, Sum.inr ())) (by simp [m18RightPred, h1])
      . have h2 : i.val - 2 < M.factors.length := by omega
        haveI := (M.factors[i.val - 2]'h2).dec
        exact decidable_of_iff (optPred (Sum.inl (some (Fin.mk (i.val - 2) h2))) (M.factors[i.val - 2]'h2).pred c)
          (by simp [m18RightPred, h0, h1, h2])
  have hdisjL : forall i j c, m18LeftPred M i c -> m18LeftPred M j c -> i = j := by
    intro i j c hi hj; dsimp only [m18LeftPred] at hi hj
    by_cases hi1 : i.val < M.factors.length <;> by_cases hj1 : j.val < M.factors.length
    . simp [hi1] at hi; simp [hj1] at hj
      have hv := congrArg Fin.val (htag _ _ ((optPred_snd hi).symm.trans (optPred_snd hj)))
      simp at hv; exact Fin.ext hv
    . simp [hi1] at hi; simp [hj1] at hj
      by_cases hj2 : j.val = M.factors.length
      . simp [hj2] at hj; exact absurd (congrArg Prod.fst hj) (optPred_fst_ne_none hi)
      . simp [hj2] at hj; cases (optPred_snd hi).symm.trans (optPred_snd hj)
    . simp [hi1] at hi; simp [hj1] at hj
      by_cases hi2 : i.val = M.factors.length
      . simp [hi2] at hi; exact absurd (congrArg Prod.fst hi) (optPred_fst_ne_none hj)
      . simp [hi2] at hi; cases (optPred_snd hi).symm.trans (optPred_snd hj)
    . simp [hi1] at hi; simp [hj1] at hj
      by_cases hi2 : i.val = M.factors.length <;> by_cases hj2 : j.val = M.factors.length <;> simp [hi2, hj2] at hi hj
      . exact Fin.ext (by omega)
      . exact absurd (congrArg Prod.fst hi) (optPred_fst_ne_none hj)
      . exact absurd (congrArg Prod.fst hj) (optPred_fst_ne_none hi)
      . exact Fin.ext (by omega)
  have hdisjR : forall i j c, m18RightPred M i c -> m18RightPred M j c -> i = j := by
    intro i j c hi hj; dsimp only [m18RightPred] at hi hj
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    . exact Fin.ext (by omega)
    . simp [hi0] at hi; simp [hj0] at hj
      by_cases hj1 : j.val = 1
      . simp [hj1] at hj; exact absurd (congrArg Prod.fst hj) (optPred_fst_ne_none hi)
      . simp [hj1] at hj; have hj2 : j.val - 2 < M.factors.length := by omega
        simp [hj2] at hj; cases (optPred_snd hi).symm.trans (optPred_snd hj)
    . simp [hi0] at hi; simp [hj0] at hj
      by_cases hi1 : i.val = 1
      . simp [hi1] at hi; exact absurd (congrArg Prod.fst hi) (optPred_fst_ne_none hj)
      . simp [hi1] at hi; have hi2 : i.val - 2 < M.factors.length := by omega
        simp [hi2] at hi; cases (optPred_snd hi).symm.trans (optPred_snd hj)
    . simp [hi0] at hi; simp [hj0] at hj
      by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
      . exact Fin.ext (by omega)
      . simp [hi1] at hi; simp [hj1] at hj; have hj2 : j.val - 2 < M.factors.length := by omega
        simp [hj2] at hj; exact absurd (congrArg Prod.fst hi) (optPred_fst_ne_none hj)
      . simp [hi1] at hi; simp [hj1] at hj; have hi2 : i.val - 2 < M.factors.length := by omega
        simp [hi2] at hi; exact absurd (congrArg Prod.fst hj) (optPred_fst_ne_none hi)
      . simp [hi1] at hi; simp [hj1] at hj
        have hi2 : i.val - 2 < M.factors.length := by omega
        have hj2 : j.val - 2 < M.factors.length := by omega
        simp [hi2] at hi; simp [hj2] at hj
        have hv := congrArg Fin.val (htag _ _ ((optPred_snd hi).symm.trans (optPred_snd hj)))
        simp at hv; exact Fin.ext (by omega)
  let tagExact (b : B) : PosLang (Prod (Option A) B) :=
    { mem := fun z => Not (z = []) /\ (z.filter (fun c => decide (c.2 = b))).length = 1,
      nonempty := fun h => h.1 }
  have htagExact_rec : forall b : B, Rec V (tagExact b) := fun b => by
    refine rec_of_ext (fun z => ?_) (rec_preimageLetterLang Prod.snd (lemma10_exactOne_rec hPV hV hunif B b))
    simp only [preimageLetterLang, exactOneLang, tagExact, filter_map_snd_length]
    exact Iff.intro (fun h => And.intro (fun hn => h.1 (by simp [hn])) h.2)
      (fun h => And.intro (fun hn => h.1 (List.map_eq_nil_iff.mp hn)) h.2)
  let singleLangs : List (PosLang (Prod (Option A) B)) :=
    ((List.finRange p).filter (fun i => (Fs i).single)).map (fun i => tagExact (tag i))
  have hs_rec : forall L, Membership.mem (tagExact bulletB :: singleLangs) L -> Rec V L := fun L hL => by
    rcases List.mem_cons.mp hL with rfl | hL'
    . exact htagExact_rec bulletB
    . match List.mem_map.mp hL' with
      | Exists.intro i (And.intro _ hi) => rw [<- hi]; exact htagExact_rec (tag i)
  have hsingle_iff : forall z : List (Prod (Option A) B), Not (z = []) ->
      ((forall L, Membership.mem singleLangs L -> L.mem z) <->
        forall i : Fin p, (Fs i).single = true -> (z.filter (fun c => decide (c.2 = tag i))).length = 1) :=
    fun z hne => Iff.intro
      (fun h i hsi => (h (tagExact (tag i)) (List.mem_map.mpr
        (Exists.intro i (And.intro (List.mem_filter.mpr (And.intro (List.mem_finRange i) hsi)) rfl)))).2)
      (fun h L hL => by
        match List.mem_map.mp hL with
        | Exists.intro i (And.intro hi hLi) =>
          rw [<- hLi]; exact And.intro hne (h i (List.mem_filter.mp hi).2))
  let L1 := listInterLang _ (disjointStarProdLang (m18LeftPred M) :: tagExact bulletB :: singleLangs)
  let L2 := listInterLang _ (disjointStarProdLang (m18RightPred M) :: tagExact bulletB :: singleLangs)
  have hL1_rec : Rec V L1 := rec_listInterLang hPV hV _ (fun L hL => by
    rcases List.mem_cons.mp hL with rfl | hL'
    . exact corollary17_disjointStarProd_rec hPV hV hunif _ (m18LeftPred M) hdisjL
    . exact hs_rec L hL')
  have hL2_rec : Rec V L2 := rec_listInterLang hPV hV _ (fun L hL => by
    rcases List.mem_cons.mp hL with rfl | hL'
    . exact corollary17_disjointStarProd_rec hPV hV hunif _ (m18RightPred M) hdisjR
    . exact hs_rec L hL')
  have hR0_lift := m18_R0_lift_equiv Fs tag i0 hs0
  have hfac_props : forall z0, InDisjointStarProd p (fun i => optPred (tag i) (Fs i).pred) z0 ->
      (forall c, Membership.mem z0 c -> Not (c.2 = bulletB)) /\
      (forall c, Membership.mem z0 c -> Not (c.2 = blankB)) := fun z0 hz0 =>
    And.intro
      (inDisjointStarProd_forall p _ z0
        (fun i c hc => by rw [optPred_snd hc]; intro h; dsimp only [tag, bulletB] at h; cases h) hz0)
      (inDisjointStarProd_forall p _ z0
        (fun i c hc => by rw [optPred_snd hc]; intro h; dsimp only [tag, blankB] at h; cases h) hz0)
  have hL_blank : forall c, m18LeftPred M (Fin.last (p + 1)) c <-> optPred blankB (fun _ => True) c := fun c => by
    dsimp only [m18LeftPred]; simp only [Fin.val_last, p]
    by_cases h1 : M.factors.length + 1 < M.factors.length
    . omega
    . by_cases h2 : M.factors.length + 1 = M.factors.length
      . omega
      . simp [h1, blankB]
  have hL_bul : forall c, m18LeftPred M (Fin.last p).castSucc c <-> c = (none, bulletB) := fun c => by
    dsimp only [m18LeftPred]; simp [p, bulletB]
  have hL_fac : (fun i : Fin p => m18LeftPred M i.castSucc.castSucc) = (fun i => optPred (tag i) (Fs i).pred) :=
    funext (fun i => funext (fun c => propext (by
      dsimp only [m18LeftPred]; simp [p, tag, Fs, i.isLt])))
  have hR1_eq : L1 = factR1 bulletB blankB R0 := by
    apply PosLang.ext; intro z; simp only [L1, mem_listInterLang, factR1]; constructor
    . intro h
      cases h with | intro hneZ hmem =>
      have hdisj := (hmem _ List.mem_cons_self).2
      have hbul := (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
      have hsgl := (hsingle_iff z hneZ).mp (fun L hL => hmem L (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL)))
      match (inDisjointStarProd_snoc (p + 1) (m18LeftPred M) z).mp hdisj with
      | Exists.intro zfront (Exists.intro zsq (And.intro hz1 (And.intro hzfront hsq))) =>
        match (inDisjointStarProd_snoc p _ zfront).mp hzfront with
        | Exists.intro zfac (Exists.intro zbul (And.intro hz2 (And.intro hzfac hbul_all))) =>
          rw [hL_fac] at hzfac
          have hsq' := m18_all_blankWord blankB zsq (fun c hc => (hL_blank c).mp (hsq c hc))
          have hbul_sub : forall c, Membership.mem zbul c -> c = (none, bulletB) :=
            fun c hc => (hL_bul c).mp (hbul_all c hc)
          have hfp := hfac_props zfac hzfac
          have hno_fac := filter_snd_eq_nil bulletB zfac hfp.1
          have hno_sq := filter_snd_eq_nil bulletB zsq (fun c hc => by
            rw [optPred_snd ((hL_blank c).mp (hsq c hc))]; intro h; dsimp only [blankB, bulletB] at h; cases h)
          have hself_bul := filter_snd_eq_self bulletB zbul (fun c hc => by rw [hbul_sub c hc])
          rw [hz1, hz2, List.filter_append, List.filter_append, hno_fac, hno_sq, hself_bul,
            List.nil_append, List.append_nil] at hbul
          have hbul_eq := all_eq_of_length_eq_one (none, bulletB) zbul hbul_sub hbul
          have hzfac_cnt : forall i : Fin p, (Fs i).single = true ->
              (zfac.filter (fun c => decide (c.2 = tag i))).length = 1 := fun i hsi => by
            have hnb := filter_snd_eq_nil (tag i) zbul (fun c hc => by
              rw [hbul_sub c hc]; intro h; dsimp only [bulletB, tag] at h; cases h)
            have hns := filter_snd_eq_nil (tag i) zsq (fun c hc => by
              rw [optPred_snd ((hL_blank c).mp (hsq c hc))]; intro h; dsimp only [blankB, tag] at h; cases h)
            have hc := hsgl i hsi
            rw [hz1, hz2, List.filter_append, List.filter_append, hnb, hns, List.append_nil, List.append_nil] at hc
            exact hc
          match hsq', (hR0_lift zfac).mp (And.intro hzfac hzfac_cnt) with
          | Exists.intro v hv, Exists.intro u0 (And.intro hu0 hR0u0) =>
            exact Exists.intro u0 (Exists.intro v (And.intro hR0u0 (by rw [hz1, hz2, hu0, hbul_eq, hv])))
    . intro h
      cases h with | intro u0 hrest =>
      cases hrest with | intro v hrest2 =>
      cases hrest2 with | intro hR0u0 hz =>
      let zfac := liftWordSome u0
      let zbul : List (Prod (Option A) B) := [(none, bulletB)]
      let zsq := blankWord blankB v
      have hzfac_eq : InDisjointStarProd p (fun i => optPred (tag i) (Fs i).pred) zfac /\
          forall i : Fin p, (Fs i).single = true -> (zfac.filter (fun c => decide (c.2 = tag i))).length = 1 :=
        (hR0_lift zfac).mpr (Exists.intro u0 (And.intro rfl hR0u0))
      have hneZ : Not (z = []) := by rw [hz]; simp
      have hfp := hfac_props zfac hzfac_eq.1
      refine And.intro hneZ (fun L hL => ?_)
      rcases List.mem_cons.mp hL with rfl | hL'
      . refine And.intro hneZ ((inDisjointStarProd_snoc (p + 1) (m18LeftPred M) z).mpr
          (Exists.intro (zfac ++ zbul) (Exists.intro zsq (And.intro (by rw [hz]) (And.intro ?_ (fun c hc =>
            (hL_blank c).mpr (m18_blankWord_mem blankB v c hc)))))))
        exact (inDisjointStarProd_snoc p _ (zfac ++ zbul)).mpr (Exists.intro zfac (Exists.intro zbul (And.intro rfl
          (And.intro (by rw [hL_fac]; exact hzfac_eq.1) (fun c hc => (hL_bul c).mpr (List.mem_singleton.mp hc))))))
      . rcases List.mem_cons.mp hL' with rfl | hL''
        . refine And.intro hneZ ?_
          have hns := filter_snd_eq_nil bulletB zsq (fun c hc => by
            rw [optPred_snd (m18_blankWord_mem blankB v c hc)]; intro h; dsimp only [blankB, bulletB] at h; cases h)
          rw [hz]; change ((zfac ++ zbul ++ zsq).filter (fun c => decide (c.2 = bulletB))).length = 1
          rw [List.filter_append, List.filter_append, filter_snd_eq_nil bulletB zfac hfp.1, hns]
          simp [zbul, bulletB]
        . refine ((hsingle_iff z hneZ).mpr (fun i hsi => ?_)) L hL''
          have hnb : zbul.filter (fun c => decide (c.2 = tag i)) = [] := by simp [zbul, bulletB, tag]
          have hns := filter_snd_eq_nil (tag i) zsq (fun c hc => by
            rw [optPred_snd (m18_blankWord_mem blankB v c hc)]; intro h; dsimp only [blankB, tag] at h; cases h)
          rw [hz]; change ((zfac ++ zbul ++ zsq).filter (fun c => decide (c.2 = tag i))).length = 1
          rw [List.filter_append, List.filter_append, hnb, hns, List.append_nil, List.append_nil]
          exact hzfac_eq.2 i hsi
  have hR_blank : forall c, m18RightPred M 0 c <-> optPred blankB (fun _ => True) c := fun c => by
    dsimp only [m18RightPred]; simp [blankB]
  have hR_bul : forall c, m18RightPred M 1 c <-> c = (none, bulletB) := fun c => by
    dsimp only [m18RightPred]; simp [bulletB]
  have hR_fac : (fun i : Fin p => m18RightPred M i.succ.succ) = (fun i => optPred (tag i) (Fs i).pred) :=
    funext (fun i => funext (fun c => propext (by
      dsimp only [m18RightPred]; simp [p, tag, Fs, i.isLt])))
  have hR2_eq : L2 = factR2 bulletB blankB R0 := by
    apply PosLang.ext; intro z; simp only [L2, mem_listInterLang, factR2]; constructor
    . intro h
      cases h with | intro hneZ hmem =>
      have hdisj := (hmem _ List.mem_cons_self).2
      have hbul := (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
      have hsgl := (hsingle_iff z hneZ).mp (fun L hL => hmem L (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL)))
      match hdisj with
      | Exists.intro zsq (Exists.intro zrest (And.intro hz1 (And.intro hsq hrest))) =>
        match hrest with
        | Exists.intro zbul (Exists.intro zfac (And.intro hz2 (And.intro hbul_all hzfac))) =>
          rw [hR_fac] at hzfac
          have hsq' := m18_all_blankWord blankB zsq (fun c hc => (hR_blank c).mp (hsq c hc))
          have hbul_sub : forall c, Membership.mem zbul c -> c = (none, bulletB) :=
            fun c hc => (hR_bul c).mp (hbul_all c hc)
          have hfp := hfac_props zfac hzfac
          have hno_fac := filter_snd_eq_nil bulletB zfac hfp.1
          have hno_sq := filter_snd_eq_nil bulletB zsq (fun c hc => by
            rw [optPred_snd ((hR_blank c).mp (hsq c hc))]; intro h; dsimp only [blankB, bulletB] at h; cases h)
          have hself_bul := filter_snd_eq_self bulletB zbul (fun c hc => by rw [hbul_sub c hc])
          rw [hz1, hz2, List.filter_append, List.filter_append, hno_sq, hself_bul, hno_fac,
            List.nil_append, List.append_nil] at hbul
          have hbul_eq := all_eq_of_length_eq_one (none, bulletB) zbul hbul_sub hbul
          have hzfac_cnt : forall i : Fin p, (Fs i).single = true ->
              (zfac.filter (fun c => decide (c.2 = tag i))).length = 1 := fun i hsi => by
            have hnb := filter_snd_eq_nil (tag i) zbul (fun c hc => by
              rw [hbul_sub c hc]; intro h; dsimp only [bulletB, tag] at h; cases h)
            have hns := filter_snd_eq_nil (tag i) zsq (fun c hc => by
              rw [optPred_snd ((hR_blank c).mp (hsq c hc))]; intro h; dsimp only [blankB, tag] at h; cases h)
            have hc := hsgl i hsi
            rw [hz1, hz2, List.filter_append, List.filter_append, hns, hnb, List.nil_append, List.nil_append] at hc
            exact hc
          match hsq', (hR0_lift zfac).mp (And.intro hzfac hzfac_cnt) with
          | Exists.intro v hv, Exists.intro u0 (And.intro hu0 hR0u0) =>
            exact Exists.intro v (Exists.intro u0 (And.intro hR0u0
              (by rw [hz1, hz2, hv, hbul_eq, hu0, List.append_assoc])))
    . intro h
      cases h with | intro v hrest =>
      cases hrest with | intro u0 hrest2 =>
      cases hrest2 with | intro hR0u0 hz =>
      let zsq := blankWord blankB v
      let zbul : List (Prod (Option A) B) := [(none, bulletB)]
      let zfac := liftWordSome u0
      have hzfac_eq : InDisjointStarProd p (fun i => optPred (tag i) (Fs i).pred) zfac /\
          forall i : Fin p, (Fs i).single = true -> (zfac.filter (fun c => decide (c.2 = tag i))).length = 1 :=
        (hR0_lift zfac).mpr (Exists.intro u0 (And.intro rfl hR0u0))
      have hneZ : Not (z = []) := by rw [hz]; simp
      have hfp := hfac_props zfac hzfac_eq.1
      refine And.intro hneZ (fun L hL => ?_)
      rcases List.mem_cons.mp hL with rfl | hL'
      . refine And.intro hneZ (Exists.intro zsq (Exists.intro (zbul ++ zfac) (And.intro (by rw [hz, List.append_assoc])
          (And.intro (fun c hc => (hR_blank c).mpr (m18_blankWord_mem blankB v c hc))
            (Exists.intro zbul (Exists.intro zfac (And.intro rfl
              (And.intro (fun c hc => (hR_bul c).mpr (List.mem_singleton.mp hc))
                (by rw [hR_fac]; exact hzfac_eq.1)))))))))
      . rcases List.mem_cons.mp hL' with rfl | hL''
        . refine And.intro hneZ ?_
          have hns := filter_snd_eq_nil bulletB zsq (fun c hc => by
            rw [optPred_snd (m18_blankWord_mem blankB v c hc)]; intro h; dsimp only [blankB, bulletB] at h; cases h)
          rw [hz]; change ((zsq ++ zbul ++ zfac).filter (fun c => decide (c.2 = bulletB))).length = 1
          rw [List.filter_append, List.filter_append, hns, filter_snd_eq_nil bulletB zfac hfp.1]
          simp [zbul, bulletB]
        . refine ((hsingle_iff z hneZ).mpr (fun i hsi => ?_)) L hL''
          have hnb : zbul.filter (fun c => decide (c.2 = tag i)) = [] := by simp [zbul, bulletB, tag]
          have hns := filter_snd_eq_nil (tag i) zsq (fun c hc => by
            rw [optPred_snd (m18_blankWord_mem blankB v c hc)]; intro h; dsimp only [blankB, tag] at h; cases h)
          rw [hz]; change ((zsq ++ zbul ++ zfac).filter (fun c => decide (c.2 = tag i))).length = 1
          rw [List.filter_append, List.filter_append, hns, hnb, List.nil_append, List.nil_append]
          exact hzfac_eq.2 i hsi
  have hP : Rec V (unionLang (factR1 bulletB blankB R0) (factR2 bulletB blankB R0)) := by
    rw [<- hR1_eq, <- hR2_eq]; exact rec_unionLang hPV hL1_rec hL2_rec
  refine rec_of_ext (fun w => ?_) (fact16_proj_in_rec hunif bulletB blankB R0 hnonblank hP)
  have hFs_eq : (List.finRange p).map Fs = M.factors := list_map_finRange_getElem M.factors
  have hequiv := inMonomial_iff_taggedStar p Fs tag htag
  simp only [projLang, monomialLang]; constructor
  . intro h; match h with
    | Exists.intro z (And.intro hz hw) =>
      rw [<- hw, <- hFs_eq]; exact hequiv.1 z hz.2.1 hz.2.2
  . intro hw; rw [<- hFs_eq] at hw
    match hequiv.2 w hw with
    | Exists.intro z (And.intro hzw (And.intro hzd hzc)) =>
      have hzne : Not (z = []) := fun hn => by have hc := hzc i0 hs0; rw [hn] at hc; cases hc
      exact Exists.intro z (And.intro (And.intro hzne (And.intro hzd hzc)) hzw)

/-- **Lemma 18 (`LhoteMS19`, Polynomial Case):** Every polynomial over finite sub-alphabets lies in `Rec V`. -/
theorem lemma18_poly_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A : Type} [DecidableEq A] [FinType A] (P : Polynomial A) : Rec V (polyLang P) :=
  rec_listUnionLang hPV hV (P.map monomialLang) (fun L hL => by
    match List.mem_map.mp hL with
    | Exists.intro M (And.intro _ hML) => rw [<- hML]; exact lemma18_monomial_rec hPV hV hunif M)

/-- **Remark 19 (Union):** Union of two polynomials stays inside `Rec V`. -/
theorem remark19_unionPoly_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A : Type} [DecidableEq A] [FinType A] (P1 P2 : Polynomial A) :
    Rec V (unionLang (polyLang P1) (polyLang P2)) := by
  rw [<- polyLang_unionPoly]; exact lemma18_poly_rec hPV hV hunif (unionPoly P1 P2)

/-- **Remark 19 (Concatenation):** Concatenation of two polynomials lies in `Rec V`. -/
theorem remark19_concatPoly_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A : Type} [DecidableEq A] [FinType A] (P1 P2 : Polynomial A) :
    Rec V (concatLang (polyLang P1) (polyLang P2)) := by
  rw [<- polyLang_concatPoly]; exact lemma18_poly_rec hPV hV hunif (concatPoly P1 P2)

end PNP.LhoteMS19

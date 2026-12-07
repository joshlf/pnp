/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dershowitz82TermOrderCore
import PNP.Dershowitz82KruskalAndSimplCore
import Mathlib.Data.Multiset.DershowitzManna

/-!
# Recursive Path Orderings (`LPO`/`MPO`), Ackermann & Distributivity Termination, and Sharpness

This module formalizes the Recursive Path Ordering (`MPO`) and Lexicographic Path Ordering
(`LPO`) from Nachum Dershowitz, *"Orderings for term-rewriting systems"*, *Theoretical
Computer Science* **17**(3):279–301 (March 1982), `doi:10.1016/0304-3975(82)90026-3` (with the
lexicographic status extension of Kamin & Lévy 1980), together with classic termination
applications and the self-embedding sharpness counterexample.

## Main Results

1. **Lexicographic Path Ordering (`LPO`, `lpoBool`, `lpoReductionOrdering`):**
   - Parameterized by a strict partial precedence `StrictPrec F` on function symbols `F`.
   - Proved to satisfy: (1) strict partial order (`LPO.irrefl`, `LPO.trans`),
     (2) monotonicity / context closure (`LPO.mono_arg`, `LPO.ctxt_closed`),
     (3) stability / substitution closure (`LPO.subst_closed`),
     (4) subterm property (`LPO.subterm`, yielding `lpoFixedAritySimplificationOrdering`), and
     (5) unconditional well-foundedness (`lpo_wf` via direct `Acc` induction for arbitrary
     well-founded precedences, plus `lpo_wf_via_dershowitz` via Dershowitz's Theorem 1 on
     finite fixed-arity signatures).
   - Pure structural computable decision procedure `lpoBool` proved sound and complete
     (`lpoBool_eq_true_iff`), supporting kernel-checked `decide` / `rfl` comparisons.
2. **Multiset Recursive Path Ordering (`MPO`, `mpoSimplificationOrdering`,
   `mpoReductionOrdering`):**
   - Dershowitz's original multiset-status RPO using the Dershowitz–Manna multiset extension
     `MultisetExt`.
   - Proved to satisfy irreflexivity, transitivity, monotonicity, stability, subterm, AND
     varyadic deletion (`MPO.deletion`), yielding a full varyadic `SimplificationOrdering F V`
     whose well-foundedness follows both via Dershowitz's Theorem 1 (`mpo_wf_via_dershowitz`)
     and via direct `Multiset.wellFounded_isDershowitzMannaLT` (`mpo_wf`).
3. **Flagship Theorem 2 — Classic `LPO`/`RPO` Termination Applications:**
   - **(a) Ackermann's Function TRS (`ackTRS`, `ackTRS_terminates`):** Non-primitive-recursive
     3-rule TRS (`ack(0, y) → s(y)`, `ack(s(x), 0) → ack(x, s(0))`,
     `ack(s(x), s(y)) → ack(x, ack(s(x), y))`) oriented by `LPO` with `ack ≻ s ≻ 0` and
     proved strongly normalizing (`SN`), plus a concrete multi-step evaluation trace
     `ack(s(0), s(0)) →* s(s(s(0)))`.
   - **(b) Distributivity & Associativity TRS (`distTRS`, `distAssocTRS`,
     `distTRS_terminates`, `distAssocTRS_terminates`):** Left and right distributivity
     (`x * (y + z) → (x * y) + (x * z)`, `(x + y) * z → (x * z) + (y * z)`) oriented by both
     `LPO` and `MPO` with `* ≻ +`, plus associativity oriented by `LPO`.
4. **Flagship Theorem 3 — Non-Simplification Sharpness Counterexample & Kernel Witnesses:**
   - **`selfEmbTRS` (`f(f(x)) → f(g(f(x)))`):** Proved strongly normalizing
     (`selfEmbTRS_terminates` via adjacent `f(f(-))`-pair counting), yet `f(f(x)) ⊴_emb
     f(g(f(x)))` (`selfEmb_rule_embeds`), so NO varyadic or fixed-arity simplification ordering
     (and hence neither `LPO` nor `MPO` for any precedence) can orient it!
   - **Concrete `rfl` / `decide` Witnesses (`lpo_concrete_decide_witnesses`):** Kernel-checked
     `lpoBool` evaluations on Ackermann, Distributivity, self-embedding rejection, and
     irreflexivity.

## Prior Art and References

* Nachum Dershowitz (1982), *"Orderings for term-rewriting systems"*, *TCS* 17(3):279–301,
  `doi:10.1016/0304-3975(82)90026-3`.
* Samuel Kamin and Jean-Jacques Lévy (1980), *"Two generalizations of the recursive path
  ordering"*, University of Illinois note.
* Nachum Dershowitz and Zohar Manna (1979), *"Proving termination with multiset orderings"*,
  *CACM* 22(8):465–476.
* Franz Baader and Tobias Nipkow (1998), *Term Rewriting and All That*.
* Prior mechanizations include `IsaFoR`/CeTA, `CoLoR`, and Mathlib's
  `Mathlib.Data.Multiset.DershowitzManna`.
-/

namespace PNP.Dershowitz82RPOTerminationTheorem

open PNP.Dershowitz82TermOrderCore
open PNP.Dershowitz82KruskalAndSimplCore

/-! ## Section 1: Strict Precedence and Same-Length Lexicographic Extension -/

/-- A strict partial precedence `gt` on function symbols `F`. -/
structure StrictPrec (F : Type) where
  -- Strict precedence relation `f ≻ g`.
  gt : F → F → Prop
  -- Irreflexivity of precedence.
  irrefl : ∀ f, ¬ gt f f
  -- Transitivity of precedence.
  trans : ∀ {f g h}, gt f g → gt g h → gt f h

/-- Same-length lexicographic extension of a strict relation `R` on lists:
`xs` and `ys` have equal length and `R` holds at the first differing index. -/
inductive SameLenLex {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  -- First element strictly decreases while tails have equal length.
  | head {a b : α} {xs ys : List α} : R a b → xs.length = ys.length →
      SameLenLex R (a :: xs) (b :: ys)
  -- Head elements coincide and tails satisfy `SameLenLex R`.
  | tail {a : α} {xs ys : List α} : SameLenLex R xs ys → SameLenLex R (a :: xs) (a :: ys)

namespace SameLenLex

variable {α : Type} {R S : α → α → Prop}

/-- Lists related by `SameLenLex R` have equal length. -/
theorem length_eq {xs ys : List α} (h : SameLenLex R xs ys) : xs.length = ys.length := by
  induction h with
  | head _ hlen => simp [hlen]
  | tail _ ih => simp [ih]

/-- Equivalence between `SameLenLex R` and the explicit first-difference index characterization. -/
theorem iff_exists_idx (xs ys : List α) :
    SameLenLex R xs ys ↔
      xs.length = ys.length ∧
        ∃ (i : Nat) (his : i < xs.length) (hit : i < ys.length),
          (∀ j (hjs : j < xs.length) (hjt : j < ys.length), j < i → xs[j] = ys[j]) ∧
          R xs[i] ys[i] := by
  constructor
  · intro h
    induction h with
    | @head a b xs' ys' hab hlen =>
      refine ⟨by simp [hlen], 0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, ?_, hab⟩
      intro j _ _ hj
      exact absurd hj (Nat.not_lt_zero _)
    | @tail a xs' ys' _ ih =>
      rcases ih with ⟨hlen, i, his, hit, hpref, hR⟩
      refine ⟨by simp [hlen], i + 1, Nat.succ_lt_succ his, Nat.succ_lt_succ hit, ?_, hR⟩
      intro j hjs hjt hj
      cases j with
      | zero => rfl
      | succ k =>
        exact hpref k (Nat.lt_of_succ_lt_succ hjs) (Nat.lt_of_succ_lt_succ hjt)
          (Nat.lt_of_succ_lt_succ hj)
  · rintro ⟨hlen, i, his, hit, hpref, hR⟩
    induction xs generalizing ys i with
    | nil => exact absurd his (Nat.not_lt_zero _)
    | cons a as ih =>
      cases ys with
      | nil => exact absurd hit (Nat.not_lt_zero _)
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases i with
        | zero => exact .head hR hlen
        | succ k =>
          have hab : a = b := hpref 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ k)
          subst hab
          refine .tail (ih bs hlen k (Nat.lt_of_succ_lt_succ his) (Nat.lt_of_succ_lt_succ hit)
            ?_ hR)
          intro j hjs hjt hj
          exact hpref (j + 1) (Nat.succ_lt_succ hjs) (Nat.succ_lt_succ hjt) (Nat.succ_lt_succ hj)

/-- Irreflexivity of `SameLenLex R` on lists whose elements are irreflexive for `R`. -/
theorem irrefl_mem {xs : List α} (hirr : ∀ a ∈ xs, ¬ R a a) : ¬ SameLenLex R xs xs := by
  induction xs with
  | nil => intro h; cases h
  | cons a as ih =>
    intro h
    cases h with
    | head haa _ => exact hirr a (List.mem_cons_self ..) haa
    | tail h' => exact ih (fun x hx => hirr x (List.mem_cons_of_mem _ hx)) h'

/-- Membership-scoped transitivity of `SameLenLex R`. -/
theorem trans_mem {xs ys zs : List α} (h1 : SameLenLex R xs ys) (h2 : SameLenLex R ys zs)
    (htr : ∀ {a b c}, a ∈ xs → b ∈ ys → c ∈ zs → R a b → R b c → R a c) :
    SameLenLex R xs zs := by
  induction h1 generalizing zs with
  | head hab hlen =>
    cases h2 with
    | head hbc hlen2 =>
      exact .head (htr (List.mem_cons_self ..) (List.mem_cons_self ..)
        (List.mem_cons_self ..) hab hbc) (hlen.trans hlen2)
    | tail h2' =>
      exact .head hab (hlen.trans h2'.length_eq)
  | tail h1' ih =>
    cases h2 with
    | head hbc hlen2 =>
      exact .head hbc (h1'.length_eq.trans hlen2)
    | tail h2' =>
      exact .tail (ih h2' (fun ha hb hc =>
        htr (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hc)))

/-- Single-argument replacement induces `SameLenLex R`. -/
theorem mono_arg (l : List α) {a b : α} (r : List α) (hab : R a b) :
    SameLenLex R (l ++ a :: r) (l ++ b :: r) := by
  induction l with
  | nil => exact .head hab rfl
  | cons x xs ih => exact .tail ih

/-- Mapping a function preserving `R` on list members preserves `SameLenLex`. -/
theorem map_mem {β : Type} {R' : β → β → Prop} (f : α → β) {xs ys : List α}
    (h : SameLenLex R xs ys)
    (hf : ∀ {a b}, a ∈ xs → b ∈ ys → R a b → R' (f a) (f b)) :
    SameLenLex R' (xs.map f) (ys.map f) := by
  induction h with
  | head hab hlen =>
    exact .head (hf (List.mem_cons_self ..) (List.mem_cons_self ..) hab) (by simp [hlen])
  | tail _ ih =>
    exact .tail (ih (fun ha hb => hf (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)))

/-- Accessibility for `flip (SameLenLex R)` whenever every element is accessible for `flip R`,
captured on lists whose elements are accessible. -/
theorem acc_of_all_acc {xs : List α} (hxs : ∀ a ∈ xs, Acc (flip R) a) :
    Acc (fun ys xs => SameLenLex R xs ys ∧ ∀ b ∈ ys, Acc (flip R) b) xs := by
  suffices hgen : ∀ n (xs : List α), xs.length = n →
      (∀ a ∈ xs, Acc (flip R) a) →
      Acc (fun ys xs => SameLenLex R xs ys ∧ ∀ b ∈ ys, Acc (flip R) b) xs by
    exact hgen xs.length xs rfl hxs
  intro n
  induction n with
  | zero =>
    intro xs hlen _
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    exact Acc.intro [] (fun _ h => nomatch h.1)
  | succ m ihm =>
    intro xs hlen hxs
    cases xs with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ha : Acc (flip R) a := hxs a (List.mem_cons_self ..)
      have has : Acc (fun ys xs => SameLenLex R xs ys ∧ ∀ b ∈ ys, Acc (flip R) b) as :=
        ihm as hlen (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      suffices hstep : ∀ x, Acc (flip R) x →
          ∀ ys, ys.length = m →
          Acc (fun zs ws => SameLenLex R ws zs ∧ ∀ d ∈ zs, Acc (flip R) d) ys →
          Acc (fun zs ws => SameLenLex R ws zs ∧ ∀ d ∈ zs, Acc (flip R) d) (x :: ys) by
        exact hstep a ha as hlen has
      intro x hx
      induction hx with
      | intro x _ ihx =>
        intro ys hylen hys
        induction hys with
        | intro ys _ ihys =>
          refine Acc.intro (x :: ys) (fun zs hzs => ?_)
          rcases hzs with ⟨hlex, hall⟩
          cases hlex with
          | @head _ b _ bs hxb hlen' =>
            have hblen : bs.length = m := hlen'.symm.trans hylen
            have hbs_acc := ihm bs hblen (fun d hd => hall d (List.mem_cons_of_mem _ hd))
            exact ihx b hxb bs hblen hbs_acc
          | @tail _ _ bs hlex' =>
            exact ihys bs ⟨hlex', fun d hd => hall d (List.mem_cons_of_mem _ hd)⟩
              (hlex'.length_eq.symm.trans hylen)

end SameLenLex

/-! ## Section 2: Lexicographic Path Ordering (`LPO`) -/

/-- **Lexicographic Path Ordering (`LPO`)** parameterized by a precedence `prec : F → F → Prop`:
- Variables are never strictly greater than any term.
- `app f ss >_lpo t` iff either:
  1. (Subterm) `∃ u ∈ ss, u = t ∨ LPO prec u t`, or
  2. (Precedence / Lexicographic) `t = app g ts`, `∀ v ∈ ts, LPO prec (app f ss) v`, and either
     `prec f g` or (`f = g` and `SameLenLex (LPO prec) ss ts`). -/
def LPO {F V : Type} (prec : F → F → Prop) : FTerm F V → FTerm F V → Prop
  | .var _, _ => False
  | .app _ ss, .var y => ∃ u, ∃ (_ : u ∈ ss), u = .var y ∨ LPO prec u (.var y)
  | .app f ss, .app g ts =>
      (∃ u, ∃ (_ : u ∈ ss), u = .app g ts ∨ LPO prec u (.app g ts)) ∨
      ((∀ v, ∀ (_ : v ∈ ts), LPO prec (.app f ss) v) ∧
        (prec f g ∨
          (f = g ∧ ss.length = ts.length ∧
            ∃ (i : Nat) (his : i < ss.length) (hit : i < ts.length),
              (∀ j (hjs : j < ss.length) (hjt : j < ts.length), j < i → ss[j] = ts[j]) ∧
              LPO prec ss[i] ts[i])))
termination_by s t => s.size + t.size
decreasing_by
  all_goals
    simp_wf
    first
    | (have := FTerm.size_le_listSize ‹_ ∈ ss›; simp only [FTerm.size]; omega)
    | (have := FTerm.size_le_listSize ‹_ ∈ ts›; simp only [FTerm.size]; omega)
    | (have h1 := FTerm.size_le_listSize (List.getElem_mem ‹_ < ss.length›);
       have h2 := FTerm.size_le_listSize (List.getElem_mem ‹_ < ts.length›);
       simp only [FTerm.size]; omega)

/-- Unfolding lemma for `LPO` on `.var x`. -/
@[simp] theorem LPO_var_left {F V : Type} (prec : F → F → Prop) (x : V) (t : FTerm F V) :
    LPO prec (.var x) t ↔ False := by
  rw [LPO]

/-- Unfolding lemma for `LPO` comparing `app f ss` with `.var y`. -/
theorem LPO_app_var_iff {F V : Type} (prec : F → F → Prop) (f : F) (ss : List (FTerm F V))
    (y : V) :
    LPO prec (.app f ss) (.var y) ↔ ∃ u ∈ ss, u = .var y ∨ LPO prec u (.var y) := by
  rw [LPO]
  simp only [exists_prop]

/-- Textbook unfolding lemma for `LPO` comparing two application terms `app f ss` and `app g ts`. -/
theorem LPO_app_app_iff {F V : Type} (prec : F → F → Prop) (f g : F)
    (ss ts : List (FTerm F V)) :
    LPO prec (.app f ss) (.app g ts) ↔
      (∃ u ∈ ss, u = .app g ts ∨ LPO prec u (.app g ts)) ∨
      ((∀ v ∈ ts, LPO prec (.app f ss) v) ∧
        (prec f g ∨ (f = g ∧ SameLenLex (LPO prec) ss ts))) := by
  rw [LPO]
  simp only [SameLenLex.iff_exists_idx, exists_prop]

/-- Subterm property of `LPO`: every immediate argument `u ∈ args` satisfies
`LPO prec (app f args) u`. -/
theorem LPO.subterm {F V : Type} (prec : F → F → Prop) (f : F) (args : List (FTerm F V))
    {u : FTerm F V} (hu : u ∈ args) : LPO prec (.app f args) u := by
  cases u with
  | var y =>
    rw [LPO_app_var_iff]
    exact ⟨.var y, hu, Or.inl rfl⟩
  | app g ts =>
    rw [LPO_app_app_iff]
    exact Or.inl ⟨.app g ts, hu, Or.inl rfl⟩

/-- Subterm-closure rule of `LPO`: if `u ∈ args` and `LPO prec u t`, then
`LPO prec (app f args) t`. -/
theorem LPO.of_subterm_gt {F V : Type} (prec : F → F → Prop) (f : F) (args : List (FTerm F V))
    {u t : FTerm F V} (hu : u ∈ args) (hut : LPO prec u t) : LPO prec (.app f args) t := by
  cases t with
  | var y =>
    rw [LPO_app_var_iff]
    exact ⟨u, hu, Or.inr hut⟩
  | app g ts =>
    rw [LPO_app_app_iff]
    exact Or.inl ⟨u, hu, Or.inr hut⟩

/-- Transitivity of `LPO` for any strict partial precedence `prec`. -/
theorem LPO.trans {F V : Type} (prec : StrictPrec F) {s t u : FTerm F V}
    (h1 : LPO prec.gt s t) (h2 : LPO prec.gt t u) : LPO prec.gt s u := by
  suffices hmain : ∀ n (s t u : FTerm F V), s.size + t.size + u.size ≤ n →
      LPO prec.gt s t → LPO prec.gt t u → LPO prec.gt s u by
    exact hmain (s.size + t.size + u.size) s t u (Nat.le_refl _) h1 h2
  intro n
  induction n with
  | zero =>
    intro s _ _ hle _ _
    have hs := FTerm.size_pos s
    omega
  | succ n ih =>
    intro s t u hle h1 h2
    cases s with
    | var x => rw [LPO_var_left] at h1; exact False.elim h1
    | app f ss =>
      cases t with
      | var y => rw [LPO_var_left] at h2; exact False.elim h2
      | app g ts =>
        rw [LPO_app_app_iff] at h1
        rcases h1 with ⟨s', hs', rfl | hs't⟩ | ⟨hsts, hfg⟩
        · exact LPO.of_subterm_gt prec.gt f ss hs' h2
        · have hs'sz := FTerm.size_lt_app (f := f) hs'
          exact LPO.of_subterm_gt prec.gt f ss hs' (ih s' (.app g ts) u (by omega) hs't h2)
        · -- `app f ss >_lpo app g ts` via precedence or lex
          cases u with
          | var z =>
            rw [LPO_app_var_iff] at h2
            rcases h2 with ⟨t', ht', rfl | ht'z⟩
            · exact hsts (.var z) ht'
            · have ht'sz := FTerm.size_lt_app (f := g) ht'
              exact ih (.app f ss) t' (.var z) (by omega) (hsts t' ht') ht'z
          | app h us =>
            rw [LPO_app_app_iff] at h2
            rcases h2 with ⟨t', ht', rfl | ht'u⟩ | ⟨htus, hgh⟩
            · exact hsts (.app h us) ht'
            · have ht'sz := FTerm.size_lt_app (f := g) ht'
              exact ih (.app f ss) t' (.app h us) (by omega) (hsts t' ht') ht'u
            · rw [LPO_app_app_iff]
              refine Or.inr ⟨?_, ?_⟩
              · intro w hw
                have hwsz := FTerm.size_lt_app (f := h) hw
                exact ih (.app f ss) (.app g ts) w (by omega)
                  ((LPO_app_app_iff prec.gt f g ss ts).mpr (Or.inr ⟨hsts, hfg⟩)) (htus w hw)
              · rcases hfg with hfg' | ⟨rfl, hlex1⟩
                · rcases hgh with hgh' | ⟨rfl, _⟩
                  · exact Or.inl (prec.trans hfg' hgh')
                  · exact Or.inl hfg'
                · rcases hgh with hgh' | ⟨rfl, hlex2⟩
                  · exact Or.inl hgh'
                  · refine Or.inr ⟨rfl, SameLenLex.trans_mem hlex1 hlex2 ?_⟩
                    intro a b c ha hb hc hab hbc
                    have hasz := FTerm.size_lt_app (f := f) ha
                    have hbsz := FTerm.size_lt_app (f := f) hb
                    have hcsz := FTerm.size_lt_app (f := f) hc
                    exact ih a b c (by omega) hab hbc

/-- Irreflexivity of `LPO` for any strict partial precedence `prec`. -/
theorem LPO.irrefl {F V : Type} (prec : StrictPrec F) (t : FTerm F V) :
    ¬ LPO prec.gt t t := by
  induction t using FTerm.ind with
  | hvar x => rw [LPO_var_left]; exact id
  | happ f args ih =>
    intro h
    rw [LPO_app_app_iff] at h
    rcases h with ⟨u, hu, heq | hut⟩ | ⟨_, hff | ⟨_, hlex⟩⟩
    · have hlt := FTerm.size_lt_app (f := f) hu
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    · exact ih u hu (LPO.trans prec hut (LPO.subterm prec.gt f args hu))
    · exact prec.irrefl f hff
    · exact SameLenLex.irrefl_mem ih hlex

/-- Single-argument monotonicity of `LPO`. -/
theorem LPO.mono_arg {F V : Type} (prec : F → F → Prop) (f : F) (l : List (FTerm F V))
    {s t : FTerm F V} (r : List (FTerm F V)) (hst : LPO prec s t) :
    LPO prec (.app f (l ++ s :: r)) (.app f (l ++ t :: r)) := by
  rw [LPO_app_app_iff]
  refine Or.inr ⟨?_, Or.inr ⟨rfl, SameLenLex.mono_arg l r hst⟩⟩
  intro v hv
  simp only [List.mem_append, List.mem_cons] at hv
  rcases hv with hvl | rfl | hvr
  · exact LPO.subterm prec f _ (by simp [hvl])
  · exact LPO.of_subterm_gt prec f _ (by simp) hst
  · exact LPO.subterm prec f _ (by simp [hvr])

/-- Context closure of `LPO`. -/
theorem LPO.ctxt_closed {F V : Type} (prec : F → F → Prop) (C : Ctxt F V)
    {s t : FTerm F V} (hst : LPO prec s t) : LPO prec (C.fill s) (C.fill t) :=
  ctxt_closed_iff_mono_arg.mpr (LPO.mono_arg prec) C hst

/-- Stability (substitution closure) of `LPO`. -/
theorem LPO.subst_closed {F V : Type} (prec : F → F → Prop) (σ : Subst F V)
    {s t : FTerm F V} (hst : LPO prec s t) : LPO prec (applySubst σ s) (applySubst σ t) := by
  suffices hmain : ∀ n (s t : FTerm F V), s.size + t.size ≤ n →
      LPO prec s t → LPO prec (applySubst σ s) (applySubst σ t) by
    exact hmain (s.size + t.size) s t (Nat.le_refl _) hst
  intro n
  induction n with
  | zero =>
    intro s _ hle _
    have hs := FTerm.size_pos s
    omega
  | succ n ih =>
    intro s t hle hst
    cases s with
    | var x => rw [LPO_var_left] at hst; exact False.elim hst
    | app f ss =>
      cases t with
      | var y =>
        rw [LPO_app_var_iff] at hst
        rw [applySubst_app]
        rcases hst with ⟨u, hu, rfl | huy⟩
        · exact LPO.subterm prec f _ (List.mem_map.mpr ⟨.var y, hu, rfl⟩)
        · have husz := FTerm.size_lt_app (f := f) hu
          exact LPO.of_subterm_gt prec f _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
            (ih u (.var y) (by omega) huy)
      | app g ts =>
        rw [LPO_app_app_iff] at hst
        rcases hst with ⟨u, hu, rfl | hut⟩ | ⟨hsts, hfg⟩
        · rw [applySubst_app]
          exact LPO.subterm prec f _ (List.mem_map.mpr ⟨.app g ts, hu, rfl⟩)
        · have husz := FTerm.size_lt_app (f := f) hu
          rw [applySubst_app]
          exact LPO.of_subterm_gt prec f _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
            (ih u (.app g ts) (by omega) hut)
        · rw [applySubst_app, applySubst_app, LPO_app_app_iff]
          refine Or.inr ⟨?_, ?_⟩
          · intro v hv
            rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
            have hwsz := FTerm.size_lt_app (f := g) hw
            simpa only [applySubst_app] using ih (.app f ss) w (by omega) (hsts w hw)
          · rcases hfg with hfg' | ⟨rfl, hlex⟩
            · exact Or.inl hfg'
            · refine Or.inr ⟨rfl, SameLenLex.map_mem (applySubst σ) hlex ?_⟩
              intro a b ha hb hab
              have hasz := FTerm.size_lt_app (f := f) ha
              have hbsz := FTerm.size_lt_app (f := f) hb
              exact ih a b (by omega) hab

/-- `LPO` is a `FixedAritySimplificationOrdering` for every arity function `ar : F → Nat`. -/
def lpoFixedAritySimplificationOrdering {F V : Type} (ar : F → Nat) (prec : StrictPrec F) :
    FixedAritySimplificationOrdering ar V where
  gt := LPO prec.gt
  irrefl := LPO.irrefl prec
  trans := LPO.trans prec
  mono_arg := LPO.mono_arg prec.gt
  subterm := LPO.subterm prec.gt

/-- **Well-Foundedness of `LPO` via Dershowitz's Theorem 1 (Finite Fixed-Arity Signature):**
Whenever `F` is finite with a well-arity ground term `c`, `LPO` is well-founded on all
`WellArity ar` terms directly from Kruskal's Tree Theorem and Dershowitz's Theorem 1. -/
theorem lpo_wf_via_dershowitz {F V : Type} [Finite F] {ar : F → Nat}
    (c : FTerm F Empty) (hc : FTerm.WellArity ar c) (prec : StrictPrec F) :
    WellFounded (fun (t s : {u : FTerm F V // FTerm.WellArity ar u}) => LPO prec.gt s.1 t.1) :=
  dershowitz_fixedArity_simplification_wf_stable c hc
    (lpoFixedAritySimplificationOrdering ar prec) (LPO.subst_closed prec.gt)

/-- **Unconditional Well-Foundedness of `LPO` (Direct Structural `Acc` Proof):**
For ANY signature `F` (finite or infinite) with well-founded precedence `WellFounded (flip prec)`
and ANY variable type `V`, `LPO prec` is well-founded on all of `FTerm F V`. -/
theorem lpo_wf {F V : Type} {prec : F → F → Prop} (hwf : WellFounded (flip prec)) :
    WellFounded (flip (@LPO F V prec)) := by
  -- Main lemma: if `f` is `prec`-accessible and every `u ∈ args` is `LPO`-accessible,
  -- then `app f args` is `LPO`-accessible.
  have hacc_app : ∀ f, Acc (flip prec) f →
      ∀ args : List (FTerm F V), (∀ u ∈ args, Acc (flip (LPO prec)) u) →
      Acc (flip (LPO prec)) (.app f args) := by
    intro f hf
    induction hf with
    | intro f _ ihf =>
      intro args hargs
      have hargs_lex := SameLenLex.acc_of_all_acc hargs
      induction hargs_lex with
      | intro args _ ihargs =>
        refine Acc.intro (FTerm.app f args) (fun t ht => ?_)
        induction t using FTerm.ind with
        | hvar y =>
          exact Acc.intro (FTerm.var y) (fun _ h => by
            dsimp only [flip] at h; rw [LPO_var_left] at h; exact False.elim h)
        | happ g ts ihts =>
          dsimp only [flip] at ht
          rw [LPO_app_app_iff] at ht
          rcases ht with ⟨u, hu, heq | hut⟩ | ⟨hft, hfg⟩
          · rw [← heq]; exact hargs u hu
          · exact (hargs u hu).inv hut
          · have hts_acc : ∀ v ∈ ts, Acc (flip (LPO prec)) v := fun v hv =>
              ihts v hv (hft v hv)
            rcases hfg with hfg' | ⟨rfl, hlex⟩
            · exact ihf g hfg' ts hts_acc
            · exact ihargs ts ⟨hlex, hts_acc⟩ hts_acc
  refine ⟨fun t => ?_⟩
  induction t using FTerm.ind with
  | hvar x =>
    exact Acc.intro (FTerm.var x) (fun _ h => by
      dsimp only [flip] at h; rw [LPO_var_left] at h; exact False.elim h)
  | happ f args ih => exact hacc_app f (hwf.apply f) args ih

/-- Bundle `LPO` for any well-founded strict precedence into a `ReductionOrdering F V`. -/
def lpoReductionOrdering {F V : Type} (prec : StrictPrec F)
    (hwf : WellFounded (flip prec.gt)) : ReductionOrdering F V :=
  ReductionOrdering.ofMonoArg (LPO prec.gt) (LPO.irrefl prec) (LPO.trans prec)
    (lpo_wf hwf) (LPO.mono_arg prec.gt) (LPO.subst_closed prec.gt)

/-! ## Section 3: Pure Structural Computable `lpoBool` and Soundness/Completeness -/

/-- Inner pure structural recursion on the right-hand term `t` for computable `lpoBool`. -/
def lpoAppGo {F V : Type} [DecidableEq F] [DecidableEq V] (precB : F → F → Bool)
    (f : F) (subRel : FTerm F V → Bool) (lexRel : List (FTerm F V) → Bool) :
    FTerm F V → Bool
  | .var y => subRel (.var y)
  | .app g ts =>
      subRel (.app g ts) ||
        (allGo ts && (precB f g || (decide (f = g) && lexRel ts)))
where
  -- Check `lpoAppGo` across every argument `v ∈ ts`.
  allGo : List (FTerm F V) → Bool
    | [] => true
    | v :: vs => lpoAppGo precB f subRel lexRel v && allGo vs

/-- Pure structural computable Boolean evaluator for `LPO` (reduces directly by `rfl`/`decide`
in the Lean 4 kernel). -/
def lpoBool {F V : Type} [DecidableEq F] [DecidableEq V] (precB : F → F → Bool) :
    FTerm F V → FTerm F V → Bool
  | .var _, _ => false
  | .app f ss, t => lpoAppGo precB f (subCheck ss) (lexCheck ss) t
where
  -- Check whether any `u ∈ ss` satisfies `u = target` or `lpoBool precB u target`.
  subCheck : List (FTerm F V) → FTerm F V → Bool
    | [], _ => false
    | u :: us, target => FTerm.beq u target || lpoBool precB u target || subCheck us target
  -- Check same-length lexicographic `lpoBool` comparison on argument lists.
  lexCheck : List (FTerm F V) → List (FTerm F V) → Bool
    | [], [] => false
    | u :: us, v :: vs =>
        (lpoBool precB u v && decide (us.length = vs.length)) ||
          (FTerm.beq u v && lexCheck us vs)
    | _, _ => false

/-- Soundness and completeness of `lpoBool` with respect to `LPO (fun f g => precB f g = true)`. -/
theorem lpoBool_eq_true_iff {F V : Type} [DecidableEq F] [DecidableEq V]
    (precB : F → F → Bool) (s t : FTerm F V) :
    lpoBool precB s t = true ↔ LPO (fun f g => precB f g = true) s t := by
  induction s using FTerm.ind generalizing t with
  | hvar x => simp [lpoBool]
  | happ f ss ihs =>
    have hsub : ∀ target : FTerm F V,
        lpoBool.subCheck precB ss target = true ↔
          ∃ u ∈ ss, u = target ∨ LPO (fun a b => precB a b = true) u target := by
      intro target
      induction ss with
      | nil => simp [lpoBool.subCheck]
      | cons u us ihu =>
        simp only [lpoBool.subCheck, Bool.or_eq_true, FTerm.beq_eq_true_iff,
          List.mem_cons, exists_eq_or_imp]
        rw [ihs u (List.mem_cons_self ..), ihu (fun w hw => ihs w (List.mem_cons_of_mem _ hw))]
    have hlex : ∀ ts : List (FTerm F V),
        lpoBool.lexCheck precB ss ts = true ↔
          SameLenLex (LPO (fun a b => precB a b = true)) ss ts := by
      intro ts
      clear hsub
      induction ss generalizing ts with
      | nil =>
        cases ts with
        | nil =>
          simp only [lpoBool.lexCheck, Bool.false_eq_true, false_iff]
          intro h; cases h
        | cons _ _ =>
          simp only [lpoBool.lexCheck, Bool.false_eq_true, false_iff]
          intro h; cases h
      | cons u us ihu =>
        cases ts with
        | nil =>
          simp only [lpoBool.lexCheck, Bool.false_eq_true, false_iff]
          intro h; cases h
        | cons v vs =>
          simp only [lpoBool.lexCheck, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, FTerm.beq_eq_true_iff]
          rw [ihs u (List.mem_cons_self ..),
            ihu (fun w hw => ihs w (List.mem_cons_of_mem _ hw)) vs]
          constructor
          · rintro (⟨huv, hlen⟩ | ⟨rfl, htail⟩)
            · exact .head huv hlen
            · exact .tail htail
          · intro h
            cases h with
            | head huv hlen => exact Or.inl ⟨huv, hlen⟩
            | tail htail => exact Or.inr ⟨rfl, htail⟩
    induction t using FTerm.ind with
    | hvar y =>
      simp only [lpoBool, lpoAppGo, LPO_app_var_iff]
      exact hsub (.var y)
    | happ g ts iht =>
      have hall : lpoAppGo.allGo precB f (lpoBool.subCheck precB ss)
          (lpoBool.lexCheck precB ss) ts = true ↔
          ∀ v ∈ ts, LPO (fun a b => precB a b = true) (.app f ss) v := by
        induction ts with
        | nil => simp [lpoAppGo.allGo]
        | cons v vs ihv =>
          simp only [lpoAppGo.allGo, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
          exact and_congr (iht v (List.mem_cons_self ..))
            (ihv (fun w hw => iht w (List.mem_cons_of_mem _ hw)))
      simp only [lpoBool, lpoAppGo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        LPO_app_app_iff]
      rw [hsub (.app g ts), hall, hlex ts]

/-- Decidability of `LPO` for any computable Boolean precedence `precB`. -/
instance lpoDecidable {F V : Type} [DecidableEq F] [DecidableEq V]
    (precB : F → F → Bool) (s t : FTerm F V) :
    Decidable (LPO (fun f g => precB f g = true) s t) :=
  decidable_of_iff (lpoBool precB s t = true) (lpoBool_eq_true_iff precB s t)

/-! ## Section 4: Multiset Recursive Path Ordering (`MPO`, Dershowitz 1982) -/

/-- Unbundled Dershowitz–Manna multiset extension: `MultisetExt gt M N` means `M >_mul N`,
i.e., `N` is obtained from `M` by replacing a nonempty submultiset `Z` with a multiset `Y`
each of whose elements is strictly dominated by some `z ∈ Z`. -/
def MultisetExt {α : Type} (gt : α → α → Prop) (M N : Multiset α) : Prop :=
  ∃ X Y Z : Multiset α, Z ≠ 0 ∧ M = X + Z ∧ N = X + Y ∧ ∀ y ∈ Y, ∃ z ∈ Z, gt z y

namespace MultisetExt

variable {α : Type} {gt : α → α → Prop}

/-- Deleting a single element strictly decreases a multiset under `MultisetExt gt`. -/
theorem deletion (M : Multiset α) (t : α) : MultisetExt gt (t ::ₘ M) M :=
  ⟨M, 0, {t}, Multiset.singleton_ne_zero t, by rw [add_comm, Multiset.singleton_add],
    by simp, fun _ hy => nomatch hy⟩

/-- Replacing one element `s` by a smaller element `t` (`gt s t`) strictly decreases the
multiset under `MultisetExt gt`. -/
theorem mono_one (M : Multiset α) {s t : α} (hst : gt s t) :
    MultisetExt gt (s ::ₘ M) (t ::ₘ M) :=
  ⟨M, {t}, {s}, Multiset.singleton_ne_zero s, by rw [add_comm, Multiset.singleton_add],
    by rw [add_comm, Multiset.singleton_add],
    fun y hy => ⟨s, Multiset.mem_singleton_self s, (Multiset.mem_singleton.mp hy).symm ▸ hst⟩⟩

/-- Membership-scoped transitivity of `MultisetExt gt` (Dershowitz–Manna 1979). -/
theorem trans_mem {M N P : Multiset α}
    (h1 : MultisetExt gt M N) (h2 : MultisetExt gt N P)
    (htr : ∀ {a b c}, a ∈ M → b ∈ N → c ∈ P → gt a b → gt b c → gt a c) :
    MultisetExt gt M P := by
  classical
  rcases h1 with ⟨X₁, Y₁, Z₁, hZ₁, hM, hN₁, hYZ₁⟩
  rcases h2 with ⟨X₂, Y₂, Z₂, hZ₂, hN₂, hP, hYZ₂⟩
  have hXY : Y₁ + X₁ = Z₂ + X₂ := by
    rw [add_comm Y₁, add_comm Z₂, ← hN₁, ← hN₂]
  refine ⟨X₁ ∩ X₂, Y₂ + (Y₁ - Z₂), Z₁ + (Z₂ - Y₁), ?_, ?_, ?_, ?_⟩
  · intro h0
    have := add_eq_zero.mp h0
    exact hZ₁ this.1
  · rw [hM, ← add_assoc, add_right_comm, Multiset.inter_add_sub_of_add_eq_add hXY]
  · rw [hP, ← add_assoc, add_right_comm, Multiset.inter_comm,
      Multiset.inter_add_sub_of_add_eq_add hXY.symm]
  · intro y hy
    simp only [Multiset.mem_add] at hy
    rcases hy with hy₂ | hy₁
    · rcases hYZ₂ y hy₂ with ⟨z, hz, hzy⟩
      by_cases hz₁ : z ∈ Y₁
      · rcases hYZ₁ z hz₁ with ⟨w, hw, hwz⟩
        have hwM : w ∈ M := by rw [hM]; exact Multiset.mem_add.mpr (Or.inr hw)
        have hzN : z ∈ N := by rw [hN₁]; exact Multiset.mem_add.mpr (Or.inr hz₁)
        have hyP : y ∈ P := by rw [hP]; exact Multiset.mem_add.mpr (Or.inr hy₂)
        exact ⟨w, Multiset.mem_add.mpr (Or.inl hw), htr hwM hzN hyP hwz hzy⟩
      · have hzsub : z ∈ Z₂ - Y₁ := by
          rw [Multiset.mem_sub, Multiset.count_eq_zero_of_notMem hz₁]
          exact Multiset.count_pos.mpr hz
        exact ⟨z, Multiset.mem_add.mpr (Or.inr hzsub), hzy⟩
    · have hy₁' : y ∈ Y₁ := Multiset.mem_of_le (Multiset.sub_le_self Y₁ Z₂) hy₁
      rcases hYZ₁ y hy₁' with ⟨z, hz, hzy⟩
      exact ⟨z, Multiset.mem_add.mpr (Or.inl hz), hzy⟩

/-- Membership-scoped irreflexivity of `MultisetExt gt` when `gt` is irreflexive and transitive
on members of `M`. -/
theorem irrefl_mem {M : Multiset α}
    (hirr : ∀ a ∈ M, ¬ gt a a)
    (htr : ∀ {a b c}, a ∈ M → b ∈ M → c ∈ M → gt a b → gt b c → gt a c) :
    ¬ MultisetExt gt M M := by
  classical
  rintro ⟨X, Y, Z, hZ, hM1, hM2, hYZ⟩
  have hZY : Z = Y := by
    have hEq : X + Z = X + Y := hM1.symm.trans hM2
    exact add_left_cancel hEq
  subst hZY
  -- Every element of nonempty finite `Z` has a strictly greater element in `Z`, impossible
  have hfin : ∀ (S : Finset α), (∀ a ∈ S, a ∈ M) → (∀ y ∈ S, ∃ z ∈ S, gt z y) → S = ∅ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _; rfl
    | @insert a S ha ih =>
      intro hSM hdom
      have haM : a ∈ M := hSM a (Finset.mem_insert_self a S)
      -- Every element of `S` has a strictly greater element in `S` (or via `a` -> some `b ∈ S`)
      have hdomS : ∀ y ∈ S, ∃ z ∈ S, gt z y := by
        intro y hy
        rcases hdom y (Finset.mem_insert_of_mem hy) with ⟨z, hz, hzy⟩
        rcases Finset.mem_insert.mp hz with hza | hzS
        · subst hza
          rcases hdom z (Finset.mem_insert_self z S) with ⟨w, hw, hwz⟩
          rcases Finset.mem_insert.mp hw with hwz' | hwS
          · subst hwz'
            exact absurd hwz (hirr w haM)
          · exact ⟨w, hwS, htr (hSM w (Finset.mem_insert_of_mem hwS)) haM
              (hSM y (Finset.mem_insert_of_mem hy)) hwz hzy⟩
        · exact ⟨z, hzS, hzy⟩
      have hSempty : S = ∅ := ih (fun x hx => hSM x (Finset.mem_insert_of_mem hx)) hdomS
      subst hSempty
      rcases hdom a (Finset.mem_insert_self a ∅) with ⟨z, hz, hza⟩
      have hza' : z = a := by simpa using hz
      subst hza'
      exact absurd hza (hirr z haM)
  have hZsub : ∀ a ∈ Z.toFinset, a ∈ M := fun a ha => by
    rw [hM1]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp ha))
  have hZdom : ∀ y ∈ Z.toFinset, ∃ z ∈ Z.toFinset, gt z y := fun y hy => by
    rcases hYZ y (Multiset.mem_toFinset.mp hy) with ⟨z, hz, hzy⟩
    exact ⟨z, Multiset.mem_toFinset.mpr hz, hzy⟩
  have hEmpty : Z.toFinset = ∅ := hfin Z.toFinset hZsub hZdom
  rcases Multiset.exists_mem_of_ne_zero hZ with ⟨z, hz⟩
  have : z ∈ Z.toFinset := Multiset.mem_toFinset.mpr hz
  rw [hEmpty] at this
  exact Finset.notMem_empty z this

/-- Mapping a relation-preserving function preserves `MultisetExt`. -/
theorem map_mem {β : Type} {gt' : β → β → Prop} (f : α → β) {M N : Multiset α}
    (h : MultisetExt gt M N)
    (hf : ∀ {a b}, a ∈ M → b ∈ N → gt a b → gt' (f a) (f b)) :
    MultisetExt gt' (M.map f) (N.map f) := by
  rcases h with ⟨X, Y, Z, hZ, hM, hN, hYZ⟩
  refine ⟨X.map f, Y.map f, Z.map f, ?_, ?_, ?_, ?_⟩
  · intro h0
    rcases Multiset.exists_mem_of_ne_zero hZ with ⟨z, hz⟩
    have : f z ∈ Z.map f := Multiset.mem_map_of_mem f hz
    rw [h0] at this
    exact Multiset.notMem_zero _ this
  · rw [hM, Multiset.map_add]
  · rw [hN, Multiset.map_add]
  · intro y hy
    rcases Multiset.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
    rcases hYZ y₀ hy₀ with ⟨z₀, hz₀, hzy⟩
    have hzM : z₀ ∈ M := by rw [hM]; exact Multiset.mem_add.mpr (Or.inr hz₀)
    have hyN : y₀ ∈ N := by rw [hN]; exact Multiset.mem_add.mpr (Or.inr hy₀)
    exact ⟨f z₀, Multiset.mem_map_of_mem f hz₀, hf hzM hyN hzy⟩

end MultisetExt

/-- **Multiset Recursive Path Ordering (`MPO`, Dershowitz 1982):**
The original varyadic recursive path ordering of Dershowitz (1982) comparing argument lists as
multisets under the Dershowitz–Manna extension `MultisetExt`. -/
def MPO {F V : Type} (prec : F → F → Prop) : FTerm F V → FTerm F V → Prop
  | .var _, _ => False
  | .app _ ss, .var y => ∃ u, ∃ (_ : u ∈ ss), u = .var y ∨ MPO prec u (.var y)
  | .app f ss, .app g ts =>
      (∃ u, ∃ (_ : u ∈ ss), u = .app g ts ∨ MPO prec u (.app g ts)) ∨
      ((∀ v, ∀ (_ : v ∈ ts), MPO prec (.app f ss) v) ∧
        (prec f g ∨
          (f = g ∧ ∃ X Y Z : Multiset (FTerm F V),
            Z ≠ 0 ∧ (ss : Multiset (FTerm F V)) = X + Z ∧
              (ts : Multiset (FTerm F V)) = X + Y ∧
              ∀ y, y ∈ Y → ∃ z, z ∈ Z ∧ ∃ (_ : z ∈ ss) (_ : y ∈ ts), MPO prec z y)))
termination_by s t => s.size + t.size
decreasing_by
  all_goals
    simp_wf
    first
    | (have := FTerm.size_le_listSize ‹_ ∈ ss›; simp only [FTerm.size]; omega)
    | (have := FTerm.size_le_listSize ‹_ ∈ ts›; simp only [FTerm.size]; omega)
    | (have h1 := FTerm.size_le_listSize ‹_ ∈ ss›;
       have h2 := FTerm.size_le_listSize ‹_ ∈ ts›;
       simp only [FTerm.size]; omega)

/-- Unfolding lemma for `MPO` on `.var x`. -/
@[simp] theorem MPO_var_left {F V : Type} (prec : F → F → Prop) (x : V) (t : FTerm F V) :
    MPO prec (.var x) t ↔ False := by
  rw [MPO]

/-- Unfolding lemma for `MPO` comparing `app f ss` with `.var y`. -/
theorem MPO_app_var_iff {F V : Type} (prec : F → F → Prop) (f : F) (ss : List (FTerm F V))
    (y : V) :
    MPO prec (.app f ss) (.var y) ↔ ∃ u ∈ ss, u = .var y ∨ MPO prec u (.var y) := by
  rw [MPO]
  simp only [exists_prop]

/-- Textbook unfolding lemma for `MPO` comparing two application terms `app f ss` and `app g ts`. -/
theorem MPO_app_app_iff {F V : Type} (prec : F → F → Prop) (f g : F)
    (ss ts : List (FTerm F V)) :
    MPO prec (.app f ss) (.app g ts) ↔
      (∃ u ∈ ss, u = .app g ts ∨ MPO prec u (.app g ts)) ∨
      ((∀ v ∈ ts, MPO prec (.app f ss) v) ∧
        (prec f g ∨
          (f = g ∧ MultisetExt (MPO prec) (ss : Multiset (FTerm F V))
            (ts : Multiset (FTerm F V))))) := by
  rw [MPO]
  simp only [exists_prop]
  refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ?_)))
  constructor
  · rintro ⟨X, Y, Z, hZ, hss, hts, hYZ⟩
    refine ⟨X, Y, Z, hZ, hss, hts, fun y hy => ?_⟩
    rcases hYZ y hy with ⟨z, hz, _, _, hzy⟩
    exact ⟨z, hz, hzy⟩
  · rintro ⟨X, Y, Z, hZ, hss, hts, hYZ⟩
    refine ⟨X, Y, Z, hZ, hss, hts, fun y hy => ?_⟩
    rcases hYZ y hy with ⟨z, hz, hzy⟩
    have hzs : z ∈ ss := Multiset.mem_coe.mp (hss ▸ Multiset.mem_add.mpr (Or.inr hz))
    have hyt : y ∈ ts := Multiset.mem_coe.mp (hts ▸ Multiset.mem_add.mpr (Or.inr hy))
    exact ⟨z, hz, hzs, hyt, hzy⟩

/-- Subterm property of `MPO`. -/
theorem MPO.subterm {F V : Type} (prec : F → F → Prop) (f : F) (args : List (FTerm F V))
    {u : FTerm F V} (hu : u ∈ args) : MPO prec (.app f args) u := by
  cases u with
  | var y => rw [MPO_app_var_iff]; exact ⟨.var y, hu, Or.inl rfl⟩
  | app g ts => rw [MPO_app_app_iff]; exact Or.inl ⟨.app g ts, hu, Or.inl rfl⟩

/-- Subterm-closure rule of `MPO`. -/
theorem MPO.of_subterm_gt {F V : Type} (prec : F → F → Prop) (f : F) (args : List (FTerm F V))
    {u t : FTerm F V} (hu : u ∈ args) (hut : MPO prec u t) : MPO prec (.app f args) t := by
  cases t with
  | var y => rw [MPO_app_var_iff]; exact ⟨u, hu, Or.inr hut⟩
  | app g ts => rw [MPO_app_app_iff]; exact Or.inl ⟨u, hu, Or.inr hut⟩

/-- Varyadic deletion property of `MPO`: deleting any argument strictly decreases the term. -/
theorem MPO.deletion {F V : Type} (prec : F → F → Prop) (f : F) (l : List (FTerm F V))
    (t : FTerm F V) (r : List (FTerm F V)) :
    MPO prec (.app f (l ++ t :: r)) (.app f (l ++ r)) := by
  rw [MPO_app_app_iff]
  refine Or.inr ⟨?_, Or.inr ⟨rfl, ?_⟩⟩
  · intro v hv
    simp only [List.mem_append] at hv
    rcases hv with hvl | hvr
    · exact MPO.subterm prec f _ (by simp [hvl])
    · exact MPO.subterm prec f _ (by simp [hvr])
  · have hcoe : ((l ++ t :: r : List (FTerm F V)) : Multiset (FTerm F V)) =
        t ::ₘ ((l ++ r : List (FTerm F V)) : Multiset (FTerm F V)) := by
      simp
    rw [hcoe]
    exact MultisetExt.deletion _ t

/-- Single-argument monotonicity of `MPO`. -/
theorem MPO.mono_arg {F V : Type} (prec : F → F → Prop) (f : F) (l : List (FTerm F V))
    {s t : FTerm F V} (r : List (FTerm F V)) (hst : MPO prec s t) :
    MPO prec (.app f (l ++ s :: r)) (.app f (l ++ t :: r)) := by
  rw [MPO_app_app_iff]
  refine Or.inr ⟨?_, Or.inr ⟨rfl, ?_⟩⟩
  · intro v hv
    simp only [List.mem_append, List.mem_cons] at hv
    rcases hv with hvl | rfl | hvr
    · exact MPO.subterm prec f _ (by simp [hvl])
    · exact MPO.of_subterm_gt prec f _ (by simp) hst
    · exact MPO.subterm prec f _ (by simp [hvr])
  · have hs : ((l ++ s :: r : List (FTerm F V)) : Multiset (FTerm F V)) =
        s ::ₘ ((l ++ r : List (FTerm F V)) : Multiset (FTerm F V)) := by
      simp
    have ht : ((l ++ t :: r : List (FTerm F V)) : Multiset (FTerm F V)) =
        t ::ₘ ((l ++ r : List (FTerm F V)) : Multiset (FTerm F V)) := by
      simp
    rw [hs, ht]
    exact MultisetExt.mono_one _ hst

/-- Transitivity of `MPO` for any strict partial precedence `prec`. -/
theorem MPO.trans {F V : Type} (prec : StrictPrec F) {s t u : FTerm F V}
    (h1 : MPO prec.gt s t) (h2 : MPO prec.gt t u) : MPO prec.gt s u := by
  suffices hmain : ∀ n (s t u : FTerm F V), s.size + t.size + u.size ≤ n →
      MPO prec.gt s t → MPO prec.gt t u → MPO prec.gt s u by
    exact hmain (s.size + t.size + u.size) s t u (Nat.le_refl _) h1 h2
  intro n
  induction n with
  | zero =>
    intro s _ _ hle _ _
    have hs := FTerm.size_pos s
    omega
  | succ n ih =>
    intro s t u hle h1 h2
    cases s with
    | var x => rw [MPO_var_left] at h1; exact False.elim h1
    | app f ss =>
      cases t with
      | var y => rw [MPO_var_left] at h2; exact False.elim h2
      | app g ts =>
        rw [MPO_app_app_iff] at h1
        rcases h1 with ⟨s', hs', rfl | hs't⟩ | ⟨hsts, hfg⟩
        · exact MPO.of_subterm_gt prec.gt f ss hs' h2
        · have hs'sz := FTerm.size_lt_app (f := f) hs'
          exact MPO.of_subterm_gt prec.gt f ss hs' (ih s' (.app g ts) u (by omega) hs't h2)
        · cases u with
          | var z =>
            rw [MPO_app_var_iff] at h2
            rcases h2 with ⟨t', ht', rfl | ht'z⟩
            · exact hsts (.var z) ht'
            · have ht'sz := FTerm.size_lt_app (f := g) ht'
              exact ih (.app f ss) t' (.var z) (by omega) (hsts t' ht') ht'z
          | app h us =>
            rw [MPO_app_app_iff] at h2
            rcases h2 with ⟨t', ht', rfl | ht'u⟩ | ⟨htus, hgh⟩
            · exact hsts (.app h us) ht'
            · have ht'sz := FTerm.size_lt_app (f := g) ht'
              exact ih (.app f ss) t' (.app h us) (by omega) (hsts t' ht') ht'u
            · rw [MPO_app_app_iff]
              refine Or.inr ⟨?_, ?_⟩
              · intro w hw
                have hwsz := FTerm.size_lt_app (f := h) hw
                exact ih (.app f ss) (.app g ts) w (by omega)
                  ((MPO_app_app_iff prec.gt f g ss ts).mpr (Or.inr ⟨hsts, hfg⟩)) (htus w hw)
              · rcases hfg with hfg' | ⟨rfl, hmul1⟩
                · rcases hgh with hgh' | ⟨rfl, _⟩
                  · exact Or.inl (prec.trans hfg' hgh')
                  · exact Or.inl hfg'
                · rcases hgh with hgh' | ⟨rfl, hmul2⟩
                  · exact Or.inl hgh'
                  · refine Or.inr ⟨rfl, MultisetExt.trans_mem hmul1 hmul2 ?_⟩
                    intro a b c ha hb hc hab hbc
                    have hasz := FTerm.size_lt_app (f := f) (Multiset.mem_coe.mp ha)
                    have hbsz := FTerm.size_lt_app (f := f) (Multiset.mem_coe.mp hb)
                    have hcsz := FTerm.size_lt_app (f := f) (Multiset.mem_coe.mp hc)
                    exact ih a b c (by omega) hab hbc

/-- Irreflexivity of `MPO` for any strict partial precedence `prec`. -/
theorem MPO.irrefl {F V : Type} (prec : StrictPrec F) (t : FTerm F V) :
    ¬ MPO prec.gt t t := by
  induction t using FTerm.ind with
  | hvar x => rw [MPO_var_left]; exact id
  | happ f args ih =>
    intro h
    rw [MPO_app_app_iff] at h
    rcases h with ⟨u, hu, heq | hut⟩ | ⟨_, hff | ⟨_, hmul⟩⟩
    · have hlt := FTerm.size_lt_app (f := f) hu
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    · exact ih u hu (MPO.trans prec hut (MPO.subterm prec.gt f args hu))
    · exact prec.irrefl f hff
    · exact MultisetExt.irrefl_mem (fun a ha => ih a (Multiset.mem_coe.mp ha))
        (fun _ _ _ h1 h2 => MPO.trans prec h1 h2) hmul

/-- Stability (substitution closure) of `MPO`. -/
theorem MPO.subst_closed {F V : Type} (prec : F → F → Prop) (σ : Subst F V)
    {s t : FTerm F V} (hst : MPO prec s t) : MPO prec (applySubst σ s) (applySubst σ t) := by
  suffices hmain : ∀ n (s t : FTerm F V), s.size + t.size ≤ n →
      MPO prec s t → MPO prec (applySubst σ s) (applySubst σ t) by
    exact hmain (s.size + t.size) s t (Nat.le_refl _) hst
  intro n
  induction n with
  | zero =>
    intro s _ hle _
    have hs := FTerm.size_pos s
    omega
  | succ n ih =>
    intro s t hle hst
    cases s with
    | var x => rw [MPO_var_left] at hst; exact False.elim hst
    | app f ss =>
      cases t with
      | var y =>
        rw [MPO_app_var_iff] at hst
        rw [applySubst_app]
        rcases hst with ⟨u, hu, rfl | huy⟩
        · exact MPO.subterm prec f _ (List.mem_map.mpr ⟨.var y, hu, rfl⟩)
        · have husz := FTerm.size_lt_app (f := f) hu
          exact MPO.of_subterm_gt prec f _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
            (ih u (.var y) (by omega) huy)
      | app g ts =>
        rw [MPO_app_app_iff] at hst
        rcases hst with ⟨u, hu, rfl | hut⟩ | ⟨hsts, hfg⟩
        · rw [applySubst_app]
          exact MPO.subterm prec f _ (List.mem_map.mpr ⟨.app g ts, hu, rfl⟩)
        · have husz := FTerm.size_lt_app (f := f) hu
          rw [applySubst_app]
          exact MPO.of_subterm_gt prec f _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
            (ih u (.app g ts) (by omega) hut)
        · rw [applySubst_app, applySubst_app, MPO_app_app_iff]
          refine Or.inr ⟨?_, ?_⟩
          · intro v hv
            rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
            have hwsz := FTerm.size_lt_app (f := g) hw
            simpa only [applySubst_app] using ih (.app f ss) w (by omega) (hsts w hw)
          · rcases hfg with hfg' | ⟨rfl, hmul⟩
            · exact Or.inl hfg'
            · refine Or.inr ⟨rfl, ?_⟩
              have hmap := MultisetExt.map_mem (applySubst σ) hmul fun {a b} ha hb hab => by
                have hasz := FTerm.size_lt_app (f := f) (Multiset.mem_coe.mp ha)
                have hbsz := FTerm.size_lt_app (f := f) (Multiset.mem_coe.mp hb)
                exact ih a b (by omega) hab
              simpa [Multiset.map_coe] using hmap

/-- **Dershowitz (1982) Multiset RPO is a full varyadic `SimplificationOrdering F V`!** -/
def mpoSimplificationOrdering {F V : Type} (prec : StrictPrec F) :
    SimplificationOrdering F V where
  gt := MPO prec.gt
  irrefl := MPO.irrefl prec
  trans := MPO.trans prec
  mono_arg := MPO.mono_arg prec.gt
  subterm := MPO.subterm prec.gt
  deletion := MPO.deletion prec.gt

/-- **Well-Foundedness of `MPO` via Dershowitz's Theorem 1 (Finite Nonempty Signature):**
Because `MPO` is a substitution-closed varyadic `SimplificationOrdering`, Dershowitz's
Theorem 1 (`dershowitz_simplification_wf_stable`) immediately proves `WellFounded (flip (MPO prec.gt))`
with zero separate well-foundedness argument! -/
theorem mpo_wf_via_dershowitz {F V : Type} [Finite F] [Nonempty F] (prec : StrictPrec F) :
    WellFounded (flip (@MPO F V prec.gt)) :=
  dershowitz_simplification_wf_stable (mpoSimplificationOrdering prec) (MPO.subst_closed prec.gt)

/-- Bundle `MPO` over any finite nonempty signature into a `ReductionOrdering F V` via
Dershowitz's Simplification-Ordering Theorem. -/
noncomputable def mpoReductionOrdering {F V : Type} [Finite F] [Nonempty F]
    (prec : StrictPrec F) : ReductionOrdering F V :=
  dershowitz_simplification_to_reductionOrdering (mpoSimplificationOrdering prec)
    (MPO.subst_closed prec.gt)

/-! ## Section 5: Flagship Theorem 2 — Ackermann's Function TRS & Distributivity TRS -/

/-- Function symbols for Ackermann's function TRS: `0`, `s`, `ack`. -/
inductive AckSym : Type where
  -- Constant `0` (arity 0).
  | zero : AckSym
  -- Successor `s` (arity 1).
  | succ : AckSym
  -- Ackermann binary function `ack` (arity 2).
  | ack : AckSym
  deriving DecidableEq, Repr

/-- `AckSym` is finite (3 symbols). -/
instance : Finite AckSym :=
  Finite.of_equiv (Fin 3)
    { toFun := fun i => match i.1 with | 0 => .zero | 1 => .succ | _ => .ack
      invFun := fun s =>
        match s with
        | .zero => ⟨0, by omega⟩
        | .succ => ⟨1, by omega⟩
        | .ack => ⟨2, by omega⟩
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | n + 3, hi => omega
      right_inv := fun s => by cases s <;> rfl }

/-- Fixed arity function for `AckSym`. -/
def ackArity : AckSym → Nat
  | .zero => 0
  | .succ => 1
  | .ack => 2

/-- Computable rank for `AckSym`: `zero = 0 < succ = 1 < ack = 2`. -/
def ackRank : AckSym → Nat
  | .zero => 0
  | .succ => 1
  | .ack => 2

/-- Computable Boolean precedence for Ackermann: `ack ≻ succ ≻ zero`. -/
def ackPrecB (f g : AckSym) : Bool := decide (ackRank g < ackRank f)

/-- Strict partial precedence for Ackermann: `ack ≻ succ ≻ zero`. -/
def ackPrec : StrictPrec AckSym where
  gt f g := ackPrecB f g = true
  irrefl f := by simp [ackPrecB]
  trans {f g h} h1 h2 := by
    simp only [ackPrecB, decide_eq_true_eq] at h1 h2 ⊢
    exact Nat.lt_trans h2 h1

/-- `ackPrec` is well-founded (descending `ackRank`). -/
theorem ackPrec_wf : WellFounded (flip ackPrec.gt) :=
  Subrelation.wf (r := InvImage (· < ·) ackRank)
    (fun {a b} h => by show ackRank a < ackRank b; simpa [flip, ackPrec, ackPrecB] using h)
    (InvImage.wf ackRank Nat.lt_wfRel.wf)

/-- Term constructor helper for Ackermann constant `0`. -/
abbrev ackZero {V : Type} : FTerm AckSym V := .app .zero []
/-- Term constructor helper for Ackermann successor `s(t)`. -/
abbrev ackSucc {V : Type} (t : FTerm AckSym V) : FTerm AckSym V := .app .succ [t]
/-- Term constructor helper for Ackermann call `ack(s, t)`. -/
abbrev ackApp {V : Type} (s t : FTerm AckSym V) : FTerm AckSym V := .app .ack [s, t]

/-- The 3-rule Ackermann TRS over variables `Nat` (`x = 0, y = 1`):
1. `ack(0, y) → s(y)`
2. `ack(s(x), 0) → ack(x, s(0))`
3. `ack(s(x), s(y)) → ack(x, ack(s(x), y))`. -/
def ackRules : List (Rule AckSym Nat) :=
  [ ⟨ackApp ackZero (.var 1), ackSucc (.var 1)⟩,
    ⟨ackApp (ackSucc (.var 0)) ackZero, ackApp (.var 0) (ackSucc ackZero)⟩,
    ⟨ackApp (ackSucc (.var 0)) (ackSucc (.var 1)),
      ackApp (.var 0) (ackApp (ackSucc (.var 0)) (.var 1))⟩ ]

/-- Every rule of `ackRules` is strictly oriented by `LPO ackPrec.gt` (kernel-verified via
`lpoBool`). -/
theorem ackRules_oriented_lpo : ∀ r ∈ ackRules, LPO ackPrec.gt r.lhs r.rhs := by
  intro r hr
  simp only [ackRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (lpoBool_eq_true_iff ackPrecB _ _).mp rfl
  · exact (lpoBool_eq_true_iff ackPrecB _ _).mp rfl
  · exact (lpoBool_eq_true_iff ackPrecB _ _).mp rfl

/-- **Flagship Theorem 2(a) — Termination of Ackermann's Function TRS:**
The non-primitive-recursive Ackermann TRS is strongly normalizing (`SNList ackRules`), proved
by `LPO` with precedence `ack ≻ succ ≻ zero`. -/
theorem ackTRS_terminates : SNList ackRules :=
  manna_ness_termination (lpoReductionOrdering ackPrec ackPrec_wf) (· ∈ ackRules)
    ackRules_oriented_lpo

/-- Concrete 4-step Ackermann reduction witness: `ack(s(0), s(0)) →* s(s(s(0)))` (`A(1, 1) = 3`). -/
theorem ack_one_one_reduces_to_three :
    Relation.ReflTransGen (TRSStepList ackRules)
      (ackApp (ackSucc ackZero) (ackSucc ackZero))
      (ackSucc (ackSucc (ackSucc ackZero))) := by
  let r1 : Rule AckSym Nat := ⟨ackApp ackZero (.var 1), ackSucc (.var 1)⟩
  let r2 : Rule AckSym Nat :=
    ⟨ackApp (ackSucc (.var 0)) ackZero, ackApp (.var 0) (ackSucc ackZero)⟩
  let r3 : Rule AckSym Nat :=
    ⟨ackApp (ackSucc (.var 0)) (ackSucc (.var 1)),
      ackApp (.var 0) (ackApp (ackSucc (.var 0)) (.var 1))⟩
  have hr1 : r1 ∈ ackRules := by simp [ackRules, r1]
  have hr2 : r2 ∈ ackRules := by simp [ackRules, r2]
  have hr3 : r3 ∈ ackRules := by simp [ackRules, r3]
  -- Step 1: ack(s(0), s(0)) → ack(0, ack(s(0), 0))
  have s1 : TRSStepList ackRules
      (ackApp (ackSucc ackZero) (ackSucc ackZero))
      (ackApp ackZero (ackApp (ackSucc ackZero) ackZero)) := by
    simpa [r3, ackApp, ackSucc, ackZero] using
      TRSStep.root (R := (· ∈ ackRules)) hr3 (fun _ => ackZero)
  -- Step 2: ack(0, ack(s(0), 0)) → ack(0, ack(0, s(0)))
  have s2 : TRSStepList ackRules
      (ackApp ackZero (ackApp (ackSucc ackZero) ackZero))
      (ackApp ackZero (ackApp ackZero (ackSucc ackZero))) := by
    have hinner : TRSStepList ackRules
        (ackApp (ackSucc ackZero) ackZero) (ackApp ackZero (ackSucc ackZero)) := by
      simpa [r2, ackApp, ackSucc, ackZero] using
        TRSStep.root (R := (· ∈ ackRules)) hr2 (fun _ => ackZero)
    exact hinner.app_arg .ack [ackZero] []
  -- Step 3: ack(0, ack(0, s(0))) → ack(0, s(s(0)))
  have s3 : TRSStepList ackRules
      (ackApp ackZero (ackApp ackZero (ackSucc ackZero)))
      (ackApp ackZero (ackSucc (ackSucc ackZero))) := by
    have hinner : TRSStepList ackRules
        (ackApp ackZero (ackSucc ackZero)) (ackSucc (ackSucc ackZero)) := by
      simpa [r1, ackApp, ackSucc, ackZero] using
        TRSStep.root (R := (· ∈ ackRules)) hr1 (fun _ => ackSucc ackZero)
    exact hinner.app_arg .ack [ackZero] []
  -- Step 4: ack(0, s(s(0))) → s(s(s(0)))
  have s4 : TRSStepList ackRules
      (ackApp ackZero (ackSucc (ackSucc ackZero)))
      (ackSucc (ackSucc (ackSucc ackZero))) := by
    simpa [r1, ackApp, ackSucc, ackZero] using
      TRSStep.root (R := (· ∈ ackRules)) hr1 (fun _ => ackSucc (ackSucc ackZero))
  exact Relation.ReflTransGen.head s1
    (Relation.ReflTransGen.head s2
      (Relation.ReflTransGen.head s3
        (Relation.ReflTransGen.single s4)))

/-- Function symbols for the Distributivity & Associativity arithmetic TRS: `+` and `*`. -/
inductive ArithSym : Type where
  -- Addition `+` (arity 2).
  | add : ArithSym
  -- Multiplication `*` (arity 2).
  | mul : ArithSym
  deriving DecidableEq, Repr

/-- `ArithSym` is finite (2 symbols). -/
instance : Finite ArithSym :=
  Finite.of_equiv Bool
    { toFun := fun b => if b then .mul else .add
      invFun := fun s => match s with | .add => false | .mul => true
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- `ArithSym` is nonempty. -/
instance : Nonempty ArithSym := ⟨.add⟩

/-- Computable rank for `ArithSym`: `add = 0 < mul = 1`. -/
def arithRank : ArithSym → Nat
  | .add => 0
  | .mul => 1

/-- Computable Boolean precedence `* ≻ +`. -/
def arithPrecB (f g : ArithSym) : Bool := decide (arithRank g < arithRank f)

/-- Strict partial precedence `* ≻ +`. -/
def arithPrec : StrictPrec ArithSym where
  gt f g := arithPrecB f g = true
  irrefl f := by simp [arithPrecB]
  trans {f g h} h1 h2 := by
    simp only [arithPrecB, decide_eq_true_eq] at h1 h2 ⊢
    exact Nat.lt_trans h2 h1

/-- `arithPrec` is well-founded. -/
theorem arithPrec_wf : WellFounded (flip arithPrec.gt) :=
  Subrelation.wf (r := InvImage (· < ·) arithRank)
    (fun {a b} h => by show arithRank a < arithRank b; simpa [flip, arithPrec, arithPrecB] using h)
    (InvImage.wf arithRank Nat.lt_wfRel.wf)

/-- Term constructor helper for `s + t`. -/
abbrev arithAdd {V : Type} (s t : FTerm ArithSym V) : FTerm ArithSym V := .app .add [s, t]
/-- Term constructor helper for `s * t`. -/
abbrev arithMul {V : Type} (s t : FTerm ArithSym V) : FTerm ArithSym V := .app .mul [s, t]

/-- Left and right distributivity TRS over variables `Nat` (`x = 0, y = 1, z = 2`):
1. `x * (y + z) → (x * y) + (x * z)`
2. `(x + y) * z → (x * z) + (y * z)`. -/
def distRules : List (Rule ArithSym Nat) :=
  [ ⟨arithMul (.var 0) (arithAdd (.var 1) (.var 2)),
      arithAdd (arithMul (.var 0) (.var 1)) (arithMul (.var 0) (.var 2))⟩,
    ⟨arithMul (arithAdd (.var 0) (.var 1)) (.var 2),
      arithAdd (arithMul (.var 0) (.var 2)) (arithMul (.var 1) (.var 2))⟩ ]

/-- Extended distributivity + right-associating `+` and `*` TRS. -/
def distAssocRules : List (Rule ArithSym Nat) :=
  distRules ++
  [ ⟨arithAdd (arithAdd (.var 0) (.var 1)) (.var 2),
      arithAdd (.var 0) (arithAdd (.var 1) (.var 2))⟩,
    ⟨arithMul (arithMul (.var 0) (.var 1)) (.var 2),
      arithMul (.var 0) (arithMul (.var 1) (.var 2))⟩ ]

/-- Every rule of `distRules` is strictly oriented by `LPO arithPrec.gt` (kernel-verified). -/
theorem distRules_oriented_lpo : ∀ r ∈ distRules, LPO arithPrec.gt r.lhs r.rhs := by
  intro r hr
  simp only [distRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (lpoBool_eq_true_iff arithPrecB _ _).mp rfl
  · exact (lpoBool_eq_true_iff arithPrecB _ _).mp rfl

/-- Every rule of `distRules` is also strictly oriented by Dershowitz's multiset `MPO`! -/
theorem distRules_oriented_mpo : ∀ r ∈ distRules, MPO arithPrec.gt r.lhs r.rhs := by
  intro r hr
  simp only [distRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · -- `x * (y + z) >_mpo (x * y) + (x * z)`
    rw [MPO_app_app_iff]
    refine Or.inr ⟨?_, Or.inl rfl⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact MPO.mono_arg arithPrec.gt .mul [.var 0] []
        (MPO.subterm arithPrec.gt .add [.var 1, .var 2] (by simp))
    · exact MPO.mono_arg arithPrec.gt .mul [.var 0] []
        (MPO.subterm arithPrec.gt .add [.var 1, .var 2] (by simp))
  · -- `(x + y) * z >_mpo (x * z) + (y * z)`
    rw [MPO_app_app_iff]
    refine Or.inr ⟨?_, Or.inl rfl⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact MPO.mono_arg arithPrec.gt .mul [] [.var 2]
        (MPO.subterm arithPrec.gt .add [.var 0, .var 1] (by simp))
    · exact MPO.mono_arg arithPrec.gt .mul [] [.var 2]
        (MPO.subterm arithPrec.gt .add [.var 0, .var 1] (by simp))

/-- Every rule of `distAssocRules` is strictly oriented by `LPO arithPrec.gt` (kernel-verified). -/
theorem distAssocRules_oriented_lpo : ∀ r ∈ distAssocRules, LPO arithPrec.gt r.lhs r.rhs := by
  intro r hr
  simp only [distAssocRules, distRules, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (lpoBool_eq_true_iff arithPrecB _ _).mp rfl
  · exact (lpoBool_eq_true_iff arithPrecB _ _).mp rfl
  · exact (lpoBool_eq_true_iff arithPrecB _ _).mp rfl
  · exact (lpoBool_eq_true_iff arithPrecB _ _).mp rfl

/-- **Flagship Theorem 2(b) — Termination of Distributivity TRS via `MPO` & Dershowitz Thm 1:**
Left and right distributivity is strongly normalizing (`SNList distRules`). -/
theorem distTRS_terminates : SNList distRules :=
  manna_ness_termination (mpoReductionOrdering arithPrec) (· ∈ distRules) distRules_oriented_mpo

/-- **Flagship Theorem 2(b') — Termination of Distributivity + Associativity TRS via `LPO`:**
Distributivity together with right-associating `+` and `*` is strongly normalizing. -/
theorem distAssocTRS_terminates : SNList distAssocRules :=
  manna_ness_termination (lpoReductionOrdering arithPrec arithPrec_wf) (· ∈ distAssocRules)
    distAssocRules_oriented_lpo

/-- **Bundled Flagship Theorem 2:** Termination of Ackermann, Distributivity, and
Distributivity+Associativity TRSs. -/
theorem dershowitz82_flagship_theorem2 :
    SNList ackRules ∧ SNList distRules ∧ SNList distAssocRules :=
  ⟨ackTRS_terminates, distTRS_terminates, distAssocTRS_terminates⟩

/-! ## Section 6: Flagship Theorem 3 — Non-Simplification Sharpness Counterexample & Witnesses -/

/-- Unary signature `{f, g}` for the classic self-embedding sharpness counterexample
`f(f(x)) → f(g(f(x)))`. -/
inductive SelfEmbSym : Type where
  -- Unary symbol `f`.
  | f : SelfEmbSym
  -- Unary symbol `g`.
  | g : SelfEmbSym
  deriving DecidableEq, Repr

/-- `SelfEmbSym` is finite (2 symbols). -/
instance : Finite SelfEmbSym :=
  Finite.of_equiv Bool
    { toFun := fun b => if b then .g else .f
      invFun := fun s => match s with | .f => false | .g => true
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Fixed unary arity for `SelfEmbSym`. -/
def selfEmbArity : SelfEmbSym → Nat
  | .f => 1
  | .g => 1

/-- Term helper `f(t)`. -/
abbrev symF {V : Type} (t : FTerm SelfEmbSym V) : FTerm SelfEmbSym V := .app .f [t]
/-- Term helper `g(t)`. -/
abbrev symG {V : Type} (t : FTerm SelfEmbSym V) : FTerm SelfEmbSym V := .app .g [t]

/-- The single self-embedding rule `f(f(x)) → f(g(f(x)))`. -/
def selfEmbRule : Rule SelfEmbSym Nat :=
  ⟨symF (symF (.var 0)), symF (symG (symF (.var 0)))⟩

/-- The single-rule self-embedding TRS `{ f(f(x)) → f(g(f(x))) }`. -/
def selfEmbRules : List (Rule SelfEmbSym Nat) := [selfEmbRule]

/-- Both sides of `selfEmbRule` are well-arity under `selfEmbArity`. -/
theorem selfEmbRule_wellArity :
    FTerm.WellArity selfEmbArity selfEmbRule.lhs ∧
      FTerm.WellArity selfEmbArity selfEmbRule.rhs := by
  simp [selfEmbRule, symF, symG, FTerm.WellArity, FTerm.WellArity.listWellArity, selfEmbArity]

/-- The LHS `f(f(x))` homeomorphically embeds into the RHS `f(g(f(x)))`! -/
theorem selfEmb_rule_embeds : TreeEmb SelfEmbSym Nat selfEmbRule.lhs selfEmbRule.rhs := by
  refine HomeoEmb.couple rfl (ListEmb.cons ?_ ListEmb.nil)
  exact HomeoEmb.sub (List.mem_cons_self ..) (HomeoEmb.treeEmb_refl _)

/-- No varyadic `SimplificationOrdering` can orient `selfEmbRule`. -/
theorem selfEmb_no_simplificationOrdering (ord : SimplificationOrdering SelfEmbSym Nat) :
    ¬ ord.gt selfEmbRule.lhs selfEmbRule.rhs :=
  no_simplification_ordering_of_treeEmb selfEmb_rule_embeds ord

/-- No fixed-arity `FixedAritySimplificationOrdering` (and hence no `LPO` or `MPO` for any
precedence) can orient `selfEmbRule`. -/
theorem selfEmb_no_fixedAritySimplificationOrdering
    (ord : FixedAritySimplificationOrdering selfEmbArity Nat) :
    ¬ ord.gt selfEmbRule.lhs selfEmbRule.rhs :=
  no_fixedArity_simplification_ordering_of_treeEmb
    selfEmbRule_wellArity.1 selfEmbRule_wellArity.2 selfEmb_rule_embeds ord

/-- Predicate testing whether the root of a `SelfEmbSym` term is `f`. -/
def isRootF {V : Type} : FTerm SelfEmbSym V → Bool
  | .app .f _ => true
  | _ => false

/-- Counts the number of adjacent `f(f(-))` parent-child edges in a `SelfEmbSym` term. -/
def ffCount {V : Type} : FTerm SelfEmbSym V → Nat
  | .var _ => 0
  | .app .f args => (args.filter isRootF).length + listFFCount args
  | .app .g args => listFFCount args
where
  -- Sum of `ffCount` over a list of argument terms.
  listFFCount : List (FTerm SelfEmbSym V) → Nat
    | [] => 0
    | t :: ts => ffCount t + listFFCount ts

/-- `ffCount.listFFCount` distributes over list append. -/
@[simp] theorem listFFCount_append {V : Type} (xs ys : List (FTerm SelfEmbSym V)) :
    ffCount.listFFCount (xs ++ ys) = ffCount.listFFCount xs + ffCount.listFFCount ys := by
  induction xs with
  | nil => simp [ffCount.listFFCount]
  | cons a as ih => simp [ffCount.listFFCount, ih, Nat.add_assoc]

/-- Replacing `s` by `t` inside any context `C` preserves the `ffCount` drop whenever `s` and
`t` have the same `isRootF` value and `ffCount t + 1 = ffCount s`. -/
theorem ffCount_fill_drop {V : Type} (C : Ctxt SelfEmbSym V) {s t : FTerm SelfEmbSym V}
    (hroot : isRootF s = isRootF t) (hdrop : ffCount t + 1 = ffCount s) :
    ffCount (C.fill t) + 1 = ffCount (C.fill s) := by
  induction C with
  | hole => exact hdrop
  | app sym l mid r ih =>
    have hmid_root : isRootF (mid.fill s) = isRootF (mid.fill t) := by
      cases mid with
      | hole => exact hroot
      | app sym' _ _ _ => cases sym' <;> rfl
    cases sym with
    | f =>
      simp only [Ctxt.fill, ffCount, List.filter_append, List.length_append,
        List.filter_cons, listFFCount_append, ffCount.listFFCount]
      rw [hmid_root]
      cases isRootF (mid.fill t) <;> simp <;> omega
    | g =>
      simp only [Ctxt.fill, ffCount, listFFCount_append, ffCount.listFFCount]
      omega

/-- Every rewrite step of `selfEmbRules` strictly decreases `ffCount` by exactly `1`. -/
theorem selfEmb_step_ffCount_lt {s t : FTerm SelfEmbSym Nat} (h : TRSStepList selfEmbRules s t) :
    ffCount t < ffCount s := by
  cases h with
  | mk r hr C σ =>
    simp only [selfEmbRules, List.mem_singleton] at hr
    subst hr
    have hroot : isRootF (applySubst σ selfEmbRule.lhs) =
        isRootF (applySubst σ selfEmbRule.rhs) := rfl
    have hdrop : ffCount (applySubst σ selfEmbRule.rhs) + 1 =
        ffCount (applySubst σ selfEmbRule.lhs) := by
      simp [selfEmbRule, symF, symG, applySubst_app, ffCount, ffCount.listFFCount, isRootF,
        List.filter]
      omega
    have hfill := ffCount_fill_drop C hroot hdrop
    omega

/-- **Strong Normalization of `selfEmbRules` (`f(f(x)) → f(g(f(x)))`):**
Despite embedding its LHS into its RHS, `selfEmbRules` terminates on all terms because every
rewrite step eliminates one adjacent `f(f(-))` pair. -/
theorem selfEmbTRS_terminates : SNList selfEmbRules :=
  Subrelation.wf (fun h => selfEmb_step_ffCount_lt h) (InvImage.wf ffCount Nat.lt_wfRel.wf)

/-- Boolean precedence `f ≻ g` on `SelfEmbSym`. -/
def selfEmbPrecFG : SelfEmbSym → SelfEmbSym → Bool
  | .f, .g => true
  | _, _ => false

/-- Boolean precedence `g ≻ f` on `SelfEmbSym`. -/
def selfEmbPrecGF : SelfEmbSym → SelfEmbSym → Bool
  | .g, .f => true
  | _, _ => false

/-- **Kernel-Checked `decide`/`rfl` `LPO` Comparison Witnesses:**
1. All 3 Ackermann rules pass `lpoBool ackPrecB`.
2. All 4 Distributivity + Associativity rules pass `lpoBool arithPrecB`.
3. `f(f(x)) → f(g(f(x)))` fails `lpoBool` under BOTH `f ≻ g` and `g ≻ f`.
4. Reflexive comparison `ack(0, y) >_lpo ack(0, y)` evaluates to `false`. -/
theorem lpo_concrete_decide_witnesses :
    (ackRules.all fun r => lpoBool ackPrecB r.lhs r.rhs) = true ∧
    (distAssocRules.all fun r => lpoBool arithPrecB r.lhs r.rhs) = true ∧
    lpoBool selfEmbPrecFG selfEmbRule.lhs selfEmbRule.rhs = false ∧
    lpoBool selfEmbPrecGF selfEmbRule.lhs selfEmbRule.rhs = false ∧
    lpoBool ackPrecB (ackApp ackZero (.var 1)) (ackApp ackZero (.var 1)) = false := by
  decide

/-- **Flagship Theorem 3 — Non-Simplification Sharpness Counterexample & Concrete Witnesses:**
1. `selfEmbRules` (`f(f(x)) → f(g(f(x)))`) is strongly normalizing (`SNList selfEmbRules`),
2. Its LHS homeomorphically embeds into its RHS (`TreeEmb`),
3. No varyadic or fixed-arity simplification ordering can orient it (in particular, no `LPO` or
   `MPO` for any strict partial precedence `prec`), and
4. All concrete `lpoBool` witnesses evaluate cleanly by kernel `decide`. -/
theorem dershowitz82_flagship_theorem3 :
    SNList selfEmbRules ∧
    TreeEmb SelfEmbSym Nat selfEmbRule.lhs selfEmbRule.rhs ∧
    (∀ ord : SimplificationOrdering SelfEmbSym Nat, ¬ ord.gt selfEmbRule.lhs selfEmbRule.rhs) ∧
    (∀ ord : FixedAritySimplificationOrdering selfEmbArity Nat,
      ¬ ord.gt selfEmbRule.lhs selfEmbRule.rhs) ∧
    (∀ prec : StrictPrec SelfEmbSym, ¬ LPO prec.gt selfEmbRule.lhs selfEmbRule.rhs) ∧
    (∀ prec : StrictPrec SelfEmbSym, ¬ MPO prec.gt selfEmbRule.lhs selfEmbRule.rhs) :=
  ⟨selfEmbTRS_terminates,
   selfEmb_rule_embeds,
   selfEmb_no_simplificationOrdering,
   selfEmb_no_fixedAritySimplificationOrdering,
   fun prec => selfEmb_no_fixedAritySimplificationOrdering
     (lpoFixedAritySimplificationOrdering selfEmbArity prec),
   fun prec => selfEmb_no_simplificationOrdering (mpoSimplificationOrdering prec)⟩

end PNP.Dershowitz82RPOTerminationTheorem

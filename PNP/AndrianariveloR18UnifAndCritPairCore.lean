/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AndrianariveloR18DFAPrefixCore

/-!
# Andrianarivelo and Rety (2018): First-Order Unification, Critical Pairs, Theorem 17, and CS-TRSs

Zero-Mathlib formalization of Section 3 (critical pairs, **Lemmas 14–15**, **Theorem 17**,
**Example 12**, **Example 26**, and the context-sensitive specialization **Lucas 1996 Theorem 4.9**)
of Nirina Andrianarivelo and Pierre Rety, *"Confluence of Prefix-Constrained Rewrite Systems"*,
*3rd FSCD 2018*, LIPIcs Vol. 108, Article 6, pp. 6:1–6:15 (`doi:10.4230/LIPIcs.FSCD.2018.6`).

## Main Components

1. **Constructive First-Order Unification (`unifyEqs`, `unifyPair`, Section 1):**
   - Pure Lean Core Martelli–Montanari unification over `Term F` terminating lexicographically on
     `(eqsVarCount eqs, eqsSize eqs)`, with kernel-checked soundness, completeness, strong MGU
     factorization (`theta = compSubst theta sigma`), and idempotence (`compSubst sigma sigma = sigma`).
2. **Disjoint Rule Renaming & Extended Critical Pairs (`Def 13`, `Lemmas 14–15`, Section 2):**
   - Variable-disjoint rule renaming (`renameRuleDisjoint`) preserving `PRule.WellFormed`, extended
     critical pairs (`CriticalPair`, `IsCriticalPair`), **Lemma 14** (non-variable peak
     factorization), and **Lemma 15** (prefix-context witness construction via `buildContextForPath`).
3. **Extended Knuth–Bendix Theorem (`Theorem 17`, `[AR18-E3]`, Section 3):**
   - Full `WCR (PStep R) <-> AllCriticalPairsConvergent R` for well-formed prefix-preserving pCTRSs,
     repaired via fresh bijective context variable shifting (`termShiftVars`) and uniform `p1 <= p2`
     root-overlap handling.
4. **Examples 12 & 26 and Context-Sensitive Specialization (`Lucas 1996 Thm 4.9`, Section 4):**
   - Kernel-checked **Example 12** (empty critical-pair language yields `WCR`), **Example 26**
     (CS-TRS critical pairs noting the paper's `h(a, b)`/`h(a, a)` typo), and **Lucas 1996
     Theorem 4.9** via `csToPCTRS` and `csStep_iff_pStep`.
-/

set_option autoImplicit false

namespace PNP.AndrianariveloR18

open PNP.Huet80AbstractRewritingCore
open PNP.Gmeiner17

/-! ## Section 1: Constructive First-Order Martelli–Montanari Unification -/

mutual
  /-- Structural node size of a first-order term (`>= 1`). -/
  def termSize {F : Type} : Term F -> Nat
    | .var _ => 1
    | .app _ args => 1 + termListSize args

  /-- Total structural size of a list of first-order terms. -/
  def termListSize {F : Type} : List (Term F) -> Nat
    | [] => 0
    | t :: ts => termSize t + termListSize ts
end

/-- `termSize` is always at least `1`. -/
theorem termSize_pos {F : Type} (t : Term F) : 1 <= termSize t := by
  cases t with
  | var _ => simp [termSize]
  | app _ _ => simp [termSize]

/-- Substituting variables strictly increases size whenever a variable occurs in a compound term. -/
theorem termSize_lt_subst_of_mem_vars {F : Type} (theta : Nat -> Term F) :
    forall (t : Term F) {x : Nat}, t.isVar = false -> x ∈ t.vars -> termSize (theta x) < termSize (t.subst theta) := by
  intro t
  refine Term.ind (P := fun t => forall {x : Nat}, t.isVar = false -> x ∈ t.vars ->
      termSize (theta x) < termSize (t.subst theta)) ?_ ?_ t
  · intro _ _ hnv _; cases hnv
  · intro f args ih x _ hx
    rw [Term.subst_app, termSize]
    rcases Term.mem_vars_app.mp hx with ⟨a, ha, hxa⟩
    have hle : forall (xs : List (Term F)) {b : Term F}, b ∈ xs -> termSize b <= termListSize xs := by
      intro xs; induction xs with
      | nil => intro _ hb; cases hb
      | cons y ys ihy =>
        intro b hb; simp only [termListSize]
        rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · have := ihy hb'; omega
    have hsub : termSize (theta x) <= termSize (a.subst theta) := by
      cases ha_v : a.isVar with
      | true =>
        cases a with
        | app _ _ => cases ha_v
        | var z =>
          simp only [Term.vars, List.mem_singleton] at hxa; subst hxa
          exact Nat.le_refl _
      | false => exact Nat.le_of_lt (ih a ha ha_v hxa)
    have hmem : a.subst theta ∈ (args.map (Term.subst theta)) := List.mem_map_of_mem ha
    have hsum := hle (args.map (Term.subst theta)) hmem
    omega

/-- A list of term equations to unify. -/
abbrev EqList (F : Type) : Type := List (Term F × Term F)

/-- Total structural size of all terms in an equation list. -/
def eqsSize {F : Type} : EqList F -> Nat
  | [] => 0
  | (s, t) :: rest => termSize s + termSize t + eqsSize rest

/-- Collects all variable occurrences appearing across an equation list. -/
def eqsVars {F : Type} : EqList F -> List Nat
  | [] => []
  | (s, t) :: rest => s.vars ++ t.vars ++ eqsVars rest

/-- Number of distinct variables in an equation list (primary termination measure). -/
def eqsVarCount {F : Type} (eqs : EqList F) : Nat := (dedup (eqsVars eqs)).length

/-- Pointwise substitution applied to every equation in `eqs`. -/
def applySubstEqs {F : Type} (sub : Nat -> Term F) (eqs : EqList F) : EqList F :=
  eqs.map (fun p => (p.1.subst sub, p.2.subst sub))

/-- Pairs two argument lists into an equation list when their lengths match. -/
def zipEqs? {F : Type} : List (Term F) -> List (Term F) -> Option (EqList F)
  | [], [] => some []
  | s :: ss, t :: ts => (zipEqs? ss ts).map (fun rest => (s, t) :: rest)
  | _, _ => none

private theorem eqsSize_append {F : Type} (xs ys : EqList F) :
    eqsSize (xs ++ ys) = eqsSize xs + eqsSize ys := by
  induction xs with
  | nil => simp [eqsSize]
  | cons p xs ih => rcases p with ⟨s, t⟩; simp [eqsSize, ih]; omega

private theorem eqsVars_append {F : Type} (xs ys : EqList F) :
    eqsVars (xs ++ ys) = eqsVars xs ++ eqsVars ys := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨s, t⟩; simp [eqsVars, ih, List.append_assoc]

private theorem eqsSize_zipEqs? {F : Type} :
    forall {ss ts : List (Term F)} {pairs : EqList F},
      zipEqs? ss ts = some pairs -> eqsSize pairs = termListSize ss + termListSize ts
  | [], [], _, h => by cases h; rfl
  | [], _ :: _, _, h => by simp [zipEqs?] at h
  | _ :: _, [], _, h => by simp [zipEqs?] at h
  | s :: ss, t :: ts, pairs, h => by
    simp only [zipEqs?, Option.map_eq_some_iff] at h
    rcases h with ⟨rest, hr, rfl⟩
    have ih := eqsSize_zipEqs? hr
    simp only [eqsSize, termListSize]; omega

private theorem mem_eqsVars_zipEqs? {F : Type} :
    forall {ss ts : List (Term F)} {pairs : EqList F} {x : Nat},
      zipEqs? ss ts = some pairs -> x ∈ eqsVars pairs -> x ∈ Term.varsList ss \/ x ∈ Term.varsList ts
  | [], [], _, _, h, hx => by cases h; cases hx
  | [], _ :: _, _, _, h, _ => by simp [zipEqs?] at h
  | _ :: _, [], _, _, h, _ => by simp [zipEqs?] at h
  | s :: ss, t :: ts, pairs, x, h, hx => by
    simp only [zipEqs?, Option.map_eq_some_iff] at h
    rcases h with ⟨rest, hr, rfl⟩
    simp only [eqsVars, List.mem_append] at hx
    simp only [Term.varsList, List.mem_append]
    rcases hx with (hs | ht) | hrest
    · exact Or.inl (Or.inl hs)
    · exact Or.inr (Or.inl ht)
    · exact (mem_eqsVars_zipEqs? hr hrest).elim (fun h1 => Or.inl (Or.inr h1)) (fun h2 => Or.inr (Or.inr h2))

private theorem nodup_length_le_of_subset :
    forall {xs ys : List Nat}, NoDup xs -> (forall x, x ∈ xs -> x ∈ ys) -> xs.length <= ys.length
  | [], ys, _, _ => Nat.zero_le ys.length
  | x :: xs, ys, NoDup.cons hnot hnd, hsub => by
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hsplit : Exists fun pre : List Nat => Exists fun post : List Nat => ys = pre ++ x :: post := by
      clear hnot hnd hsub; induction ys with
      | nil => exact nomatch hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hy
        · exact ⟨[], ys, rfl⟩
        · rcases ih hy with ⟨pre, post, rfl⟩; exact ⟨y :: pre, post, rfl⟩
    rcases hsplit with ⟨pre, post, rfl⟩
    have hle := nodup_length_le_of_subset (ys := pre ++ post) hnd fun z hz => by
      rcases List.mem_append.mp (hsub z (List.mem_cons_of_mem _ hz)) with hp | hxp
      · exact List.mem_append_left post hp
      · exact (List.mem_cons.mp hxp).elim (fun e => False.elim (hnot (e ▸ hz))) (List.mem_append_right pre)
    simp only [List.length_append, List.length_cons] at hle ⊢; omega

private theorem eqsVarCount_le_of_subset {F : Type} {xs ys : EqList F}
    (hsub : forall x, x ∈ eqsVars xs -> x ∈ eqsVars ys) : eqsVarCount xs <= eqsVarCount ys :=
  nodup_length_le_of_subset (noDup_dedup _) (fun x hx => mem_dedup.mpr (hsub x (mem_dedup.mp hx)))

private theorem eqsVarCount_lt_of_ssubset {F : Type} {xs ys : EqList F} {x0 : Nat}
    (hsub : forall x, x ∈ eqsVars xs -> x ∈ eqsVars ys)
    (hx0_in : x0 ∈ eqsVars ys) (hx0_not : Not (x0 ∈ eqsVars xs)) : eqsVarCount xs < eqsVarCount ys := by
  have hnd : NoDup (x0 :: dedup (eqsVars xs)) := NoDup.cons (fun hm => hx0_not (mem_dedup.mp hm)) (noDup_dedup _)
  have hle := nodup_length_le_of_subset hnd fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact mem_dedup.mpr hx0_in
    · exact mem_dedup.mpr (hsub z (mem_dedup.mp hz'))
  simp only [List.length_cons] at hle
  exact hle

private theorem mem_eqsVars_applySubstEqs {F : Type} (x : Nat) (t : Term F) (hxnot : Not (x ∈ t.vars)) :
    forall (rest : EqList F) {y : Nat}, y ∈ eqsVars (applySubstEqs (singleSubst x t) rest) ->
      Not (y = x) /\ (y ∈ eqsVars rest \/ y ∈ t.vars)
  | [], _, hy => by simp [applySubstEqs, eqsVars] at hy
  | (a, b) :: rest, y, hy => by
    simp only [applySubstEqs, List.map_cons, eqsVars, List.mem_append] at hy
    rcases hy with (ha | hb) | hrest
    · rcases (mem_vars_subst_iff (singleSubst x t) a).mp ha with ⟨w, hwa, hyw⟩
      by_cases hwx : w = x
      · subst hwx; simp only [singleSubst] at hyw
        exact ⟨fun heq => hxnot (heq ▸ hyw), Or.inr hyw⟩
      · simp only [singleSubst, ite_of_false hwx, Term.vars, List.mem_singleton] at hyw
        subst hyw; exact ⟨hwx, Or.inl (by simp [eqsVars, hwa])⟩
    · rcases (mem_vars_subst_iff (singleSubst x t) b).mp hb with ⟨w, hwb, hyw⟩
      by_cases hwx : w = x
      · subst hwx; simp only [singleSubst] at hyw
        exact ⟨fun heq => hxnot (heq ▸ hyw), Or.inr hyw⟩
      · simp only [singleSubst, ite_of_false hwx, Term.vars, List.mem_singleton] at hyw
        subst hyw; exact ⟨hwx, Or.inl (by simp [eqsVars, hwb])⟩
    · rcases mem_eqsVars_applySubstEqs x t hxnot rest hrest with ⟨hne, hor⟩
      exact ⟨hne, hor.elim (fun hr => Or.inl (by simp [eqsVars, hr])) Or.inr⟩

private theorem lex_of_le_lt {a1 b1 a2 b2 : Nat} (ha : a1 <= a2) (hb : b1 < b2) :
    Prod.Lex (· < ·) (· < ·) (a1, b1) (a2, b2) :=
  (Nat.eq_or_lt_of_le ha).elim (fun e => e ▸ Prod.Lex.right _ hb) (fun hlt => Prod.Lex.left _ _ hlt)

private theorem hdec_elim_gen {F : Type} {x : Nat} {s t u : Term F} {rest : EqList F}
    (hx_in : x ∈ s.vars ++ t.vars)
    (hu_sub : forall z, z ∈ u.vars -> z ∈ s.vars ++ t.vars)
    (hxnot : Not (x ∈ u.vars)) :
    Prod.Lex (· < ·) (· < ·)
      (eqsVarCount (applySubstEqs (singleSubst x u) rest),
        eqsSize (applySubstEqs (singleSubst x u) rest))
      (eqsVarCount ((s, t) :: rest), eqsSize ((s, t) :: rest)) := by
  refine Prod.Lex.left _ _ (eqsVarCount_lt_of_ssubset (x0 := x) ?_ ?_ ?_)
  · intro z hz
    rcases mem_eqsVars_applySubstEqs x u hxnot rest hz with ⟨_, hor⟩
    rw [eqsVars, List.mem_append]
    rcases hor with hr | hu
    · exact Or.inr hr
    · exact Or.inl (hu_sub z hu)
  · rw [eqsVars, List.mem_append]; exact Or.inl hx_in
  · intro hx; exact (mem_eqsVars_applySubstEqs x u hxnot rest hx).1 rfl

private theorem hdec_elim_left {F : Type} (x : Nat) (u : Term F) (rest : EqList F)
    (hxnot : Not (x ∈ u.vars)) :
    Prod.Lex (· < ·) (· < ·)
      (eqsVarCount (applySubstEqs (singleSubst x u) rest),
        eqsSize (applySubstEqs (singleSubst x u) rest))
      (eqsVarCount ((.var x, u) :: rest), eqsSize ((.var x, u) :: rest)) :=
  hdec_elim_gen (List.mem_append_left _ (by simp [Term.vars])) (fun _ hz => List.mem_append_right _ hz) hxnot

private theorem hdec_elim_right {F : Type} (u : Term F) (x : Nat) (rest : EqList F)
    (hxnot : Not (x ∈ u.vars)) :
    Prod.Lex (· < ·) (· < ·)
      (eqsVarCount (applySubstEqs (singleSubst x u) rest),
        eqsSize (applySubstEqs (singleSubst x u) rest))
      (eqsVarCount ((u, .var x) :: rest), eqsSize ((u, .var x) :: rest)) :=
  hdec_elim_gen (List.mem_append_right _ (by simp [Term.vars])) (fun _ hz => List.mem_append_left _ hz) hxnot

private theorem hdec_zip {F : Type} {f g : F} {ss ts : List (Term F)} {pairs rest : EqList F}
    (hzip : zipEqs? ss ts = some pairs) :
    Prod.Lex (· < ·) (· < ·) (eqsVarCount (pairs ++ rest), eqsSize (pairs ++ rest))
      (eqsVarCount ((.app f ss, .app g ts) :: rest), eqsSize ((.app f ss, .app g ts) :: rest)) := by
  refine lex_of_le_lt (eqsVarCount_le_of_subset fun z hz => ?_) ?_
  · rw [eqsVars_append] at hz; rcases List.mem_append.mp hz with hp | hr
    · rcases mem_eqsVars_zipEqs? hzip hp with h1 | h2
      · simp [eqsVars, Term.vars, h1]
      · simp [eqsVars, Term.vars, h2]
    · simp [eqsVars, hr]
  · rw [eqsSize_append, eqsSize_zipEqs? hzip]; simp only [eqsSize, termSize]; omega

/-- Constructive Martelli–Montanari first-order unification over an equation list `eqs`,
terminating lexicographically on `(eqsVarCount eqs, eqsSize eqs)`. -/
def unifyEqs {F : Type} [DecidableEq F] : EqList F -> Option (Nat -> Term F)
  | [] => some idSubst
  | (.var x, .var y) :: rest =>
    if x = y then unifyEqs rest
    else
      let sub := singleSubst x (.var y)
      (unifyEqs (applySubstEqs sub rest)).map (fun tau => compSubst tau sub)
  | (.var x, .app f args) :: rest =>
    if x ∈ (Term.app f args).vars then none
    else
      let sub := singleSubst x (.app f args)
      (unifyEqs (applySubstEqs sub rest)).map (fun tau => compSubst tau sub)
  | (.app f args, .var x) :: rest =>
    if x ∈ (Term.app f args).vars then none
    else
      let sub := singleSubst x (.app f args)
      (unifyEqs (applySubstEqs sub rest)).map (fun tau => compSubst tau sub)
  | (.app f ss, .app g ts) :: rest =>
    if f = g then
      match _hzip : zipEqs? ss ts with
      | some pairs => unifyEqs (pairs ++ rest)
      | none => none
    else none
termination_by eqs => (eqsVarCount eqs, eqsSize eqs)
decreasing_by
  · refine lex_of_le_lt (eqsVarCount_le_of_subset fun z hz => by simp [eqsVars, hz]) ?_
    simp only [eqsSize, termSize]; omega
  · exact hdec_elim_left x (.var y) rest (by simp [Term.vars]; exact ‹x ≠ y›)
  · exact hdec_elim_left x (.app f args) rest ‹Not (x ∈ (Term.app f args).vars)›
  · exact hdec_elim_right (.app f args) x rest ‹Not (x ∈ (Term.app f args).vars)›
  · exact hdec_zip ‹zipEqs? ss ts = some _›

private theorem unifyEqs_app_app {F : Type} [DecidableEq F] {f g : F} {ss ts : List (Term F)}
    {rest : EqList F} (hfg : f = g) {pairs : EqList F} (hzip : zipEqs? ss ts = some pairs) :
    unifyEqs ((.app f ss, .app g ts) :: rest) = unifyEqs (pairs ++ rest) := by
  rw [unifyEqs]; simp only [ite_of_true hfg]; split
  · next heq => rw [hzip] at heq; cases heq; rfl
  · next heq => rw [hzip] at heq; cases heq

/-- Single-pair unification convenience wrapper `mgu(s, t)`. -/
def unifyPair {F : Type} [DecidableEq F] (s t : Term F) : Option (Nat -> Term F) :=
  unifyEqs [(s, t)]

/-- A substitution `theta` unifies `eqs` iff `s.subst theta = t.subst theta` for every pair `(s, t)` in `eqs`. -/
def Unifies {F : Type} (theta : Nat -> Term F) (eqs : EqList F) : Prop :=
  forall p, p ∈ eqs -> p.1.subst theta = p.2.subst theta

private theorem unifies_cons_iff {F : Type} {theta : Nat -> Term F} {s t : Term F} {rest : EqList F} :
    Unifies theta ((s, t) :: rest) <-> s.subst theta = t.subst theta /\ Unifies theta rest := by
  simp only [Unifies, List.mem_cons]; constructor
  · intro h; exact ⟨h (s, t) (Or.inl rfl), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨hst, hrest⟩ p hp; rcases hp with rfl | hp'; exact hst; exact hrest p hp'

private theorem unifies_append_iff {F : Type} {theta : Nat -> Term F} {xs ys : EqList F} :
    Unifies theta (xs ++ ys) <-> Unifies theta xs /\ Unifies theta ys := by
  simp only [Unifies, List.mem_append]; constructor
  · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨hx, hy⟩ p hp; rcases hp with hp' | hp'; exact hx p hp'; exact hy p hp'

private theorem unifies_zipEqs?_iff {F : Type} (theta : Nat -> Term F) :
    forall {ss ts : List (Term F)} {pairs : EqList F},
      zipEqs? ss ts = some pairs ->
      (Unifies theta pairs <-> ss.map (Term.subst theta) = ts.map (Term.subst theta))
  | [], [], _, h => by cases h; simp [Unifies]
  | [], _ :: _, _, h => by simp [zipEqs?] at h
  | _ :: _, [], _, h => by simp [zipEqs?] at h
  | s :: ss, t :: ts, pairs, h => by
    simp only [zipEqs?, Option.map_eq_some_iff] at h
    rcases h with ⟨rest, hr, rfl⟩
    rw [unifies_cons_iff, unifies_zipEqs?_iff theta hr]
    simp only [List.map_cons, List.cons.injEq]

private theorem zipEqs?_of_map_eq {F : Type} (theta : Nat -> Term F) :
    forall {ss ts : List (Term F)},
      ss.map (Term.subst theta) = ts.map (Term.subst theta) -> Exists fun pairs => zipEqs? ss ts = some pairs
  | [], [], _ => ⟨[], rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, t :: ts, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases zipEqs?_of_map_eq theta h.2 with ⟨rest, hrest⟩
    exact ⟨(s, t) :: rest, by simp [zipEqs?, hrest]⟩

private theorem subst_singleSubst_id_of_not_mem {F : Type} (x : Nat) (t : Term F) (hx : Not (x ∈ t.vars)) :
    t.subst (singleSubst x t) = t := by
  refine (Term.subst_eq_of_agree (σ₁ := singleSubst x t) (σ₂ := idSubst) fun y hy => ?_).trans
    (termSubst_idSubst t)
  have hne : Not (y = x) := fun e => hx (e ▸ hy)
  simp [singleSubst, ite_of_false hne, idSubst]

private theorem subst_comp_singleSubst_of_eq {F : Type} {theta : Nat -> Term F} {x : Nat} {t : Term F}
    (ht : theta x = t.subst theta) (u : Term F) :
    (u.subst (singleSubst x t)).subst theta = u.subst theta := by
  rw [← termSubst_compSubst]
  refine Term.subst_eq_of_agree fun y _ => ?_
  by_cases hy : y = x
  · subst hy; simp [compSubst, singleSubst, ht]
  · simp [compSubst, singleSubst, ite_of_false hy, Term.subst]

private theorem unifies_applySubstEqs_iff {F : Type} {theta : Nat -> Term F} {x : Nat} {t : Term F}
    (ht : theta x = t.subst theta) (rest : EqList F) :
    Unifies theta (applySubstEqs (singleSubst x t) rest) <-> Unifies theta rest := by
  simp only [Unifies, applySubstEqs, List.mem_map]; constructor
  · intro h p hp
    have := h (p.1.subst (singleSubst x t), p.2.subst (singleSubst x t)) ⟨p, hp, rfl⟩
    simpa [subst_comp_singleSubst_of_eq ht] using this
  · rintro h _ ⟨p, hp, rfl⟩
    simpa [subst_comp_singleSubst_of_eq ht] using h p hp

private theorem unifyEqs_wf {F : Type} :
    WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) (fun eqs : EqList F => (eqsVarCount eqs, eqsSize eqs))) :=
  InvImage.wf _ (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- Soundness of `unifyEqs`: every returned substitution unifies all equations in `eqs`. -/
theorem unifyEqs_sound {F : Type} [DecidableEq F] :
    forall (eqs : EqList F) {sigma : Nat -> Term F}, unifyEqs eqs = some sigma -> Unifies sigma eqs := by
  intro eqs
  refine WellFounded.induction
    (C := fun eqs => forall {sigma : Nat -> Term F}, unifyEqs eqs = some sigma -> Unifies sigma eqs)
    unifyEqs_wf eqs ?_
  intro eqs ih sigma hres
  cases eqs with
  | nil => simp [Unifies]
  | cons p rest =>
    rcases p with ⟨s, t⟩
    cases s with
    | var x =>
      cases t with
      | var y =>
        simp only [unifyEqs] at hres
        by_cases hxy : x = y
        · subst hxy; rw [ite_of_true rfl] at hres
          have hdec : Prod.Lex (· < ·) (· < ·) (eqsVarCount rest, eqsSize rest)
              (eqsVarCount ((.var x, .var x) :: rest), eqsSize ((.var x, .var x) :: rest)) :=
            lex_of_le_lt (eqsVarCount_le_of_subset fun z hz => by simp [eqsVars, hz])
              (by simp only [eqsSize, termSize]; omega)
          exact unifies_cons_iff.mpr ⟨rfl, ih rest hdec hres⟩
        · rw [ite_of_false hxy] at hres
          simp only [Option.map_eq_some_iff] at hres
          rcases hres with ⟨tau, htau, rfl⟩
          have hrest := ih _ (hdec_elim_left x (.var y) rest (by simp [Term.vars, hxy])) htau
          apply unifies_cons_iff.mpr; constructor
          · simp [Term.subst, compSubst, singleSubst, Ne.symm hxy]
          · intro q hq
            have hq' := hrest _ (List.mem_map_of_mem hq)
            simpa [← termSubst_compSubst] using hq'
      | app f args =>
        simp only [unifyEqs] at hres
        by_cases hx : x ∈ (Term.app f args).vars
        · rw [ite_of_true hx] at hres; cases hres
        · rw [ite_of_false hx] at hres
          simp only [Option.map_eq_some_iff] at hres
          rcases hres with ⟨tau, htau, rfl⟩
          have hrest := ih _ (hdec_elim_left x (.app f args) rest hx) htau
          apply unifies_cons_iff.mpr; constructor
          · rw [termSubst_compSubst, termSubst_compSubst, subst_singleSubst_id_of_not_mem x (.app f args) hx]
            simp [Term.subst, singleSubst]
          · intro q hq
            have hq' := hrest _ (List.mem_map_of_mem hq)
            simpa [← termSubst_compSubst] using hq'
    | app f args =>
      cases t with
      | var x =>
        simp only [unifyEqs] at hres
        by_cases hx : x ∈ (Term.app f args).vars
        · rw [ite_of_true hx] at hres; cases hres
        · rw [ite_of_false hx] at hres
          simp only [Option.map_eq_some_iff] at hres
          rcases hres with ⟨tau, htau, rfl⟩
          have hrest := ih _ (hdec_elim_right (.app f args) x rest hx) htau
          apply unifies_cons_iff.mpr; constructor
          · rw [termSubst_compSubst, termSubst_compSubst, subst_singleSubst_id_of_not_mem x (.app f args) hx]
            simp [Term.subst, singleSubst]
          · intro q hq
            have hq' := hrest _ (List.mem_map_of_mem hq)
            simpa [← termSubst_compSubst] using hq'
      | app g ts =>
        simp only [unifyEqs] at hres
        by_cases hfg : f = g
        · subst hfg; rw [ite_of_true rfl] at hres
          cases hzip : zipEqs? args ts with
          | none => rw [hzip] at hres; cases hres
          | some pairs =>
            rw [hzip] at hres
            rcases unifies_append_iff.mp (ih _ (hdec_zip hzip) hres) with ⟨hpairs, hrest⟩
            refine unifies_cons_iff.mpr ⟨?_, hrest⟩
            rw [Term.subst_app, Term.subst_app]
            exact congrArg (Term.app f) ((unifies_zipEqs?_iff sigma hzip).mp hpairs)
        · rw [ite_of_false hfg] at hres; cases hres

private theorem mgu_elim_step {F : Type} {theta tau : Nat -> Term F} {x : Nat} {t : Term F}
    (ht : theta x = t.subst theta) (htau : forall z, theta z = compSubst theta tau z) :
    forall z, theta z = compSubst theta (compSubst tau (singleSubst x t)) z := by
  intro z
  have h1 : compSubst theta (compSubst tau (singleSubst x t)) z =
      (singleSubst x t z).subst (compSubst theta tau) := by
    simp only [compSubst]; rw [← termSubst_compSubst]
  rw [h1, Term.subst_eq_of_agree (fun w _ => (htau w).symm)]
  by_cases hz : z = x
  · subst hz; simp [singleSubst, ht]
  · simp [singleSubst, ite_of_false hz, Term.subst]

/-- Completeness and strong MGU factorization for `unifyEqs`: every unifier `theta` guarantees
existence of `sigma` with `theta = compSubst theta sigma`. -/
theorem unifyEqs_complete_and_mgu {F : Type} [DecidableEq F] :
    forall (eqs : EqList F) (theta : Nat -> Term F), Unifies theta eqs ->
      Exists fun sigma => unifyEqs eqs = some sigma /\ forall x, theta x = compSubst theta sigma x := by
  intro eqs
  refine WellFounded.induction
    (C := fun eqs => forall (theta : Nat -> Term F), Unifies theta eqs ->
      Exists fun sigma => unifyEqs eqs = some sigma /\ forall x, theta x = compSubst theta sigma x)
    unifyEqs_wf eqs ?_
  intro eqs ih theta hun
  cases eqs with
  | nil => exact ⟨idSubst, by rw [unifyEqs], fun _ => rfl⟩
  | cons p rest =>
    rcases p with ⟨s, t⟩; rcases unifies_cons_iff.mp hun with ⟨hst, hrest⟩
    cases s with
    | var x =>
      cases t with
      | var y =>
        by_cases hxy : x = y
        · subst hxy
          rcases ih rest (lex_of_le_lt (eqsVarCount_le_of_subset fun z hz => by simp [eqsVars, hz])
              (by simp only [eqsSize, termSize]; omega)) theta hrest with ⟨sigma, hsig, hmgu⟩
          exact ⟨sigma, by simp [unifyEqs, hsig], hmgu⟩
        · have hsub := (unifies_applySubstEqs_iff (x := x) (t := .var y) hst rest).mpr hrest
          have hdec := hdec_elim_left x (.var y) rest (by simp [Term.vars, hxy])
          rcases ih _ hdec theta hsub with ⟨tau, htau, hmgu⟩
          exact ⟨compSubst tau (singleSubst x (.var y)), by simp [unifyEqs, ite_of_false hxy, htau],
            mgu_elim_step hst hmgu⟩
      | app f args =>
        have hx : Not (x ∈ (Term.app f args).vars) := fun hm => by
          have hlt := termSize_lt_subst_of_mem_vars theta (.app f args) rfl hm
          have heq : theta x = (Term.app f args).subst theta := hst
          rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
        have hsub := (unifies_applySubstEqs_iff (x := x) (t := .app f args) hst rest).mpr hrest
        have hdec := hdec_elim_left x (.app f args) rest hx
        rcases ih _ hdec theta hsub with ⟨tau, htau, hmgu⟩
        exact ⟨compSubst tau (singleSubst x (.app f args)), by simp [unifyEqs, ite_of_false hx, htau],
          mgu_elim_step hst hmgu⟩
    | app f args =>
      cases t with
      | var x =>
        have hx : Not (x ∈ (Term.app f args).vars) := fun hm => by
          have hlt := termSize_lt_subst_of_mem_vars theta (.app f args) rfl hm
          have heq : theta x = (Term.app f args).subst theta := hst.symm
          rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
        have hsub := (unifies_applySubstEqs_iff (x := x) (t := .app f args) hst.symm rest).mpr hrest
        have hdec := hdec_elim_right (.app f args) x rest hx
        rcases ih _ hdec theta hsub with ⟨tau, htau, hmgu⟩
        exact ⟨compSubst tau (singleSubst x (.app f args)), by simp [unifyEqs, ite_of_false hx, htau],
          mgu_elim_step hst.symm hmgu⟩
      | app g ts =>
        rw [Term.subst_app, Term.subst_app] at hst
        have hfg : f = g := (Term.app.inj hst).1
        subst hfg
        have hargs := (Term.app.inj hst).2
        rcases zipEqs?_of_map_eq theta hargs with ⟨pairs, hzip⟩
        have hpr := unifies_append_iff.mpr ⟨(unifies_zipEqs?_iff theta hzip).mpr hargs, hrest⟩
        rcases ih _ (hdec_zip hzip) theta hpr with ⟨sigma, hsig, hmgu⟩
        exact ⟨sigma, by rw [unifyEqs_app_app rfl hzip, hsig], hmgu⟩

/-- Every unifier factors through the computed MGU via `theta = compSubst theta sigma`. -/
theorem unifyEqs_mgu {F : Type} [DecidableEq F] {eqs : EqList F} {sigma theta : Nat -> Term F}
    (hsig : unifyEqs eqs = some sigma) (hun : Unifies theta eqs) :
    forall x, theta x = compSubst theta sigma x := by
  rcases unifyEqs_complete_and_mgu eqs theta hun with ⟨sigma', hsig', hmgu⟩
  rw [hsig] at hsig'; cases hsig'; exact hmgu

/-- Every substitution produced by `unifyEqs` is idempotent: `compSubst sigma sigma = sigma`. -/
theorem unifyEqs_idempotent {F : Type} [DecidableEq F] {eqs : EqList F} {sigma : Nat -> Term F}
    (hsig : unifyEqs eqs = some sigma) : forall x, sigma x = compSubst sigma sigma x :=
  unifyEqs_mgu hsig (unifyEqs_sound eqs hsig)

/-- Soundness of `unifyPair`: if `unifyPair s t = some sigma`, then `s.subst sigma = t.subst sigma`. -/
theorem unifyPair_sound {F : Type} [DecidableEq F] {s t : Term F} {sigma : Nat -> Term F}
    (h : unifyPair s t = some sigma) : s.subst sigma = t.subst sigma :=
  unifyEqs_sound [(s, t)] h (s, t) (List.mem_cons_self ..)

/-- Completeness and strong MGU factorization for `unifyPair`. -/
theorem unifyPair_complete {F : Type} [DecidableEq F] {s t : Term F} {theta : Nat -> Term F}
    (h : s.subst theta = t.subst theta) :
    Exists fun sigma => unifyPair s t = some sigma /\ forall x, theta x = compSubst theta sigma x :=
  unifyEqs_complete_and_mgu [(s, t)] theta (fun _ hp => by simp only [List.mem_singleton] at hp; subst hp; exact h)

/-- Strong MGU factorization for a given `unifyPair` result. -/
theorem unifyPair_mgu {F : Type} [DecidableEq F] {s t : Term F} {sigma theta : Nat -> Term F}
    (hsig : unifyPair s t = some sigma) (hun : s.subst theta = t.subst theta) :
    forall x, theta x = compSubst theta sigma x :=
  unifyEqs_mgu hsig (fun _ hp => by simp only [List.mem_singleton] at hp; subst hp; exact hun)

/-- Idempotence of `unifyPair`. -/
theorem unifyPair_idempotent {F : Type} [DecidableEq F] {s t : Term F} {sigma : Nat -> Term F}
    (hsig : unifyPair s t = some sigma) : forall x, sigma x = compSubst sigma sigma x :=
  unifyEqs_idempotent hsig

/-! ## Section 2: Disjoint Rule Renaming and Extended Critical Pairs (`Def 13`, `Lemmas 14–15`) -/

/-- Shifts all variable identifiers in a `PRule` upward by `offset`, leaving the prefix language
unchanged. -/
def renameRuleDisjoint {F : Type} (rl : PRule F) (offset : Nat) : PRule F :=
  PRule.mk rl.lang (termShiftVars offset rl.lhs) (termShiftVars offset rl.rhs)

/-- Shifting variables preserves `Term.isVar`. -/
theorem isVar_termShiftVars {F : Type} (offset : Nat) (t : Term F) :
    (termShiftVars offset t).isVar = t.isVar := by
  cases t <;> rfl

/-- Variables of `termShiftVars offset t` are exact `+ offset` shifts of variables in `t`. -/
theorem mem_vars_termShiftVars {F : Type} (offset : Nat) (t : Term F) (y : Nat) :
    y ∈ (termShiftVars offset t).vars <-> Exists fun x => x ∈ t.vars /\ y = x + offset := by
  rw [termShiftVars, mem_vars_subst_iff]; constructor
  · rintro ⟨x, hx, hy⟩; simp only [Term.vars, List.mem_singleton] at hy; exact ⟨x, hx, hy⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [Term.vars]⟩

/-- Disjoint variable renaming preserves `PRule.WellFormed`. -/
theorem renameRuleDisjoint_wellFormed {F : Type} {rl : PRule F} (offset : Nat)
    (hwf : rl.WellFormed) : (renameRuleDisjoint rl offset).WellFormed := by
  refine ⟨by rw [renameRuleDisjoint, isVar_termShiftVars]; exact hwf.1, fun y hy => ?_⟩
  rcases (mem_vars_termShiftVars offset rl.rhs y).mp hy with ⟨x, hx, rfl⟩
  exact (mem_vars_termShiftVars offset rl.lhs _).mpr ⟨x, hwf.2 x hx, rfl⟩

/-- Variables in `termShiftVars (termVarBound t1) t2` are disjoint from `t1.vars`. -/
theorem disjoint_vars_termShiftVars_bound {F : Type} (t1 t2 : Term F) {x y : Nat}
    (hx : x ∈ t1.vars) (hy : y ∈ (termShiftVars (termVarBound t1) t2).vars) : Not (x = y) := by
  rcases (mem_vars_termShiftVars (termVarBound t1) t2 y).mp hy with ⟨_, _, rfl⟩
  have hlt := lt_termVarBound_of_mem_vars t1 hx
  omega

/-- Every variable occurring in a subterm `t.subterm? p = some s` also belongs to `t.vars`. -/
theorem mem_vars_of_subterm?_subset {F : Type} :
    forall {t s : Term F} {p : Pos}, t.subterm? p = some s -> forall x, x ∈ s.vars -> x ∈ t.vars
  | _, _, [], h, x, hx => by cases h; exact hx
  | .var _, _, _ :: _, h, _, _ => by simp [Term.subterm?] at h
  | .app _ args, _, i :: p, h, x, hx => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => simp [hi] at h
    | some a =>
      simp [hi] at h
      exact Term.mem_vars_app.mpr ⟨a, List.mem_of_getElem? hi, mem_vars_of_subterm?_subset h x hx⟩

/-- Merged substitution agreeing with `sigma1` below `off` and `sigma2 (· - off)` at/above `off`. -/
def mergeSubst {F : Type} (off : Nat) (sigma1 sigma2 : Nat -> Term F) : Nat -> Term F :=
  fun x => if x < off then sigma1 x else sigma2 (x - off)

/-- Applying `mergeSubst off sigma1 sigma2` to any term with variables `< off` agrees with `sigma1`. -/
theorem subst_mergeSubst_below {F : Type} {off : Nat} (sigma1 sigma2 : Nat -> Term F)
    {t : Term F} (hb : forall x, x ∈ t.vars -> x < off) :
    t.subst (mergeSubst off sigma1 sigma2) = t.subst sigma1 :=
  Term.subst_eq_of_agree fun x hx => by simp [mergeSubst, ite_of_true (hb x hx)]

/-- Applying `mergeSubst off sigma1 sigma2` to `termShiftVars off u` recovers `u.subst sigma2`. -/
theorem subst_mergeSubst_shift {F : Type} (off : Nat) (sigma1 sigma2 : Nat -> Term F) (u : Term F) :
    (termShiftVars off u).subst (mergeSubst off sigma1 sigma2) = u.subst sigma2 := by
  rw [termShiftVars, ← termSubst_compSubst]
  refine Term.subst_eq_of_agree fun x _ => ?_
  simp only [compSubst, Term.subst, mergeSubst]
  rw [ite_of_false (Nat.not_lt_of_le (Nat.le_add_left off x)), Nat.add_sub_cancel]

/-- **Definition 13 (Extended Critical Pair, p. 6:6):**
A triple `(s1, s2, L)` pairing the two peak reducts with the prefix language `L subset Dir(F)*`. -/
structure CriticalPair (F : Type) : Type where
  -- First reduct side `sigma(r1)`.
  lhs : Term F
  -- Second reduct side `sigma(l1)[sigma(r2)]_v`.
  rhs : Term F
  -- Intersection prefix constraint `{ u in L1 | u ++ path(l1, v) in L2 }`.
  lang : List (Dir F) -> Prop

/-- Witnessed critical-pair relation specifying the generating rules `(rl1, rl2)`, non-variable
overlap position `v`, MGU `sigma`, and resulting `CriticalPair F`. -/
def IsCriticalPairFrom {F : Type} [DecidableEq F] (R : PCTRS F)
    (rl1 rl2 : PRule F) (v : Pos) (sigma : Nat -> Term F) (cp : CriticalPair F) : Prop :=
  rl1 ∈ R /\ rl2 ∈ R /\
  Exists fun l1v => rl1.lhs.subterm? v = some l1v /\ l1v.isVar = false /\
  Not (v = [] /\ rl1.lhs = rl2.lhs /\ rl1.rhs = rl2.rhs) /\
  let rl2' := renameRuleDisjoint rl2 (termVarBound rl1.lhs)
  unifyPair l1v rl2'.lhs = some sigma /\
  (Exists fun u => rl1.lang u /\ rl2.lang (u ++ termPath rl1.lhs v)) /\
  cp.lhs = rl1.rhs.subst sigma /\
  cp.rhs = (rl1.lhs.replace v rl2'.rhs).subst sigma /\
  (forall u, cp.lang u <-> rl1.lang u /\ rl2.lang (u ++ termPath rl1.lhs v))

/-- Unwitnessed critical-pair predicate: `cp` arises from some non-trivial non-variable overlap
of two rules in `R` with nonempty intersection language `cp.lang`. -/
def IsCriticalPair {F : Type} [DecidableEq F] (R : PCTRS F) (cp : CriticalPair F) : Prop :=
  Exists fun rl1 => Exists fun rl2 => Exists fun v => Exists fun sigma =>
    IsCriticalPairFrom R rl1 rl2 v sigma cp

/-- Trivial root overlaps between rules sharing `(lhs, rhs)` always produce identical reducts. -/
theorem lemma14_root_same_rule_eq {F : Type} {R : PCTRS F}
    {p1 : Pos} {rl1 rl2 : PRule F} {sigma1 sigma2 : Nat -> Term F} {t t1 t2 : Term F}
    (hwf : rl1.WellFormed) (hl : rl1.lhs = rl2.lhs) (hr : rl1.rhs = rl2.rhs)
    (h1 : PStepAt R p1 rl1 sigma1 t t1) (h2 : PStepAt R p1 rl2 sigma2 t t2) : t1 = t2 := by
  rcases h1 with ⟨_, hsub1, _, rfl⟩; rcases h2 with ⟨_, hsub2, _, rfl⟩
  rw [hsub1, Option.some.injEq, ← hl] at hsub2
  have hag : forall x, x ∈ rl1.rhs.vars -> sigma1 x = sigma2 x :=
    fun x hx => termEqOnVars_of_subst_eq rl1.lhs hsub2 x (hwf.2 x hx)
  rw [← hr, Term.subst_eq_of_agree hag]

/-- **Lemma 14 (Extended Critical Pair Lemma, p. 6:6–6:7):**
Any non-variable non-trivial overlap `t ,->[p1, rl1, sigma1] t1` and `t ,->[p1 ++ v, rl2, sigma2] t2`
factors through an extended critical pair `(cp, gamma)` with `cp.lang (termPath t p1)`,
`t1 = t[gamma(cp.lhs)]_{p1}`, and `t2 = t[gamma(cp.rhs)]_{p1}`. -/
theorem lemma14_extended_critical_pair {F : Type} [DecidableEq F] {R : PCTRS F}
    {p1 p2 v : Pos} {rl1 rl2 : PRule F} {sigma1 sigma2 : Nat -> Term F} {t t1 t2 : Term F}
    {l1v : Term F} (hwf1 : rl1.WellFormed)
    (h1 : PStepAt R p1 rl1 sigma1 t t1) (h2 : PStepAt R p2 rl2 sigma2 t t2)
    (hp2 : p2 = p1 ++ v) (hv : rl1.lhs.subterm? v = some l1v) (hnv : l1v.isVar = false)
    (hnt : Not (v = [] /\ rl1.lhs = rl2.lhs /\ rl1.rhs = rl2.rhs)) :
    Exists fun cp => Exists fun gamma : Nat -> Term F =>
      IsCriticalPair R cp /\ cp.lang (termPath t p1) /\
      t1 = t.replace p1 (cp.lhs.subst gamma) /\ t2 = t.replace p1 (cp.rhs.subst gamma) := by
  subst hp2; rcases h1 with ⟨hrl1, hsub1, hlang1, rfl⟩; rcases h2 with ⟨hrl2, hsub2, hlang2, rfl⟩
  let off := termVarBound rl1.lhs
  let rl2' := renameRuleDisjoint rl2 off
  let theta := mergeSubst off sigma1 sigma2
  have hsub_v : (rl1.lhs.subst sigma1).subterm? v = some (rl2.lhs.subst sigma2) := by
    rw [Term.subterm?_append, hsub1] at hsub2; exact hsub2
  rw [Term.subterm?_subst sigma1 hv, Option.some.injEq] at hsub_v
  have hl1v_th : l1v.subst theta = l1v.subst sigma1 :=
    subst_mergeSubst_below sigma1 sigma2 (fun x hx =>
      lt_termVarBound_of_mem_vars rl1.lhs (mem_vars_of_subterm?_subset hv x hx))
  have hrl2'_th : rl2'.lhs.subst theta = rl2.lhs.subst sigma2 :=
    subst_mergeSubst_shift off sigma1 sigma2 rl2.lhs
  have hun : l1v.subst theta = rl2'.lhs.subst theta := by rw [hl1v_th, hrl2'_th, hsub_v]
  rcases unifyPair_complete hun with ⟨sigma, hsig, hmgu⟩
  have hpath2 : termPath t (p1 ++ v) = termPath t p1 ++ termPath rl1.lhs v := by
    rw [termPath_append v hsub1, termPath_subst sigma1 hv]
  rw [hpath2] at hlang2
  let L : List (Dir F) -> Prop := fun u => rl1.lang u /\ rl2.lang (u ++ termPath rl1.lhs v)
  let cp : CriticalPair F := CriticalPair.mk (rl1.rhs.subst sigma) ((rl1.lhs.replace v rl2'.rhs).subst sigma) L
  have hmgu_subst : forall u : Term F, (u.subst sigma).subst theta = u.subst theta := fun u => by
    rw [← termSubst_compSubst]; exact Term.subst_eq_of_agree (fun x _ => (hmgu x).symm)
  have ht1 : t.replace p1 (rl1.rhs.subst sigma1) = t.replace p1 (cp.lhs.subst theta) := by
    dsimp only [cp]; rw [hmgu_subst rl1.rhs]
    rw [subst_mergeSubst_below sigma1 sigma2 (fun x hx => lt_termVarBound_of_mem_vars rl1.lhs (hwf1.2 x hx))]
  have ht2 : t.replace (p1 ++ v) (rl2.rhs.subst sigma2) = t.replace p1 (cp.rhs.subst theta) := by
    have hrep := Term.replace_replace_below (t := t) (p := p1) (r := v)
      (rl1.lhs.subst sigma1) (rl2.rhs.subst sigma2) hsub1
    rw [Term.replace_self hsub1] at hrep; rw [hrep]
    dsimp only [cp]; rw [hmgu_subst (rl1.lhs.replace v rl2'.rhs)]
    rw [termReplace_subst_of_subterm? theta rl2'.rhs hv]
    rw [subst_mergeSubst_below sigma1 sigma2 (fun x hx => lt_termVarBound_of_mem_vars rl1.lhs hx)]
    dsimp only [rl2', renameRuleDisjoint]
    rw [subst_mergeSubst_shift off sigma1 sigma2 rl2.rhs]
  exact ⟨cp, theta, ⟨rl1, rl2, v, sigma, hrl1, hrl2, l1v, hv, hnv, hnt, hsig,
    ⟨termPath t p1, hlang1, hlang2⟩, rfl, rfl, fun _ => Iff.rfl⟩, ⟨hlang1, hlang2⟩, ht1, ht2⟩

/-- **Lemma 15 (Critical Pair Peak Realization, p. 6:7):**
For any critical pair `(cp, rl1, rl2, v, sigma)`, every context `(t, p1)` matching `sigma(l1)`
at `p1` with `cp.lang (termPath t p1)` produces a concrete one-step peak `t ,-> t[cp.lhs]_{p1}`
and `t ,-> t[cp.rhs]_{p1}`. -/
theorem lemma15_critical_pair_peak {F : Type} [DecidableEq F] {R : PCTRS F}
    {rl1 rl2 : PRule F} {v : Pos} {sigma : Nat -> Term F} {cp : CriticalPair F}
    (hcp : IsCriticalPairFrom R rl1 rl2 v sigma cp) {t : Term F} {p1 : Pos}
    (hsub : t.subterm? p1 = some (rl1.lhs.subst sigma)) (hlang : cp.lang (termPath t p1)) :
    PStepAt R p1 rl1 sigma t (t.replace p1 cp.lhs) /\
    PStepAt R (p1 ++ v) rl2 (fun x => sigma (x + termVarBound rl1.lhs)) t (t.replace p1 cp.rhs) := by
  rcases hcp with ⟨hrl1, hrl2, l1v, hv, _, _, hsig, _, hcpl, hcpr, hcplang⟩
  have hl := (hcplang (termPath t p1)).mp hlang
  refine ⟨⟨hrl1, hsub, hl.1, by rw [hcpl]⟩, ?_⟩
  have hpath : termPath t (p1 ++ v) = termPath t p1 ++ termPath rl1.lhs v := by
    rw [termPath_append v hsub, termPath_subst sigma hv]
  have hsub2 : t.subterm? (p1 ++ v) = some (rl2.lhs.subst (fun x => sigma (x + termVarBound rl1.lhs))) := by
    rw [Term.subterm?_append, hsub]; dsimp only [Option.bind]; rw [Term.subterm?_subst sigma hv]
    congr 1; rw [unifyPair_sound hsig]
    dsimp only [renameRuleDisjoint]; rw [termShiftVars, ← termSubst_compSubst]; rfl
  have hrep2 : t.replace p1 cp.rhs =
      t.replace (p1 ++ v) (rl2.rhs.subst (fun x => sigma (x + termVarBound rl1.lhs))) := by
    have hbel := Term.replace_replace_below (t := t) (p := p1) (r := v)
      (rl1.lhs.subst sigma) (rl2.rhs.subst (fun x => sigma (x + termVarBound rl1.lhs))) hsub
    rw [Term.replace_self hsub] at hbel; rw [hbel, hcpr, termReplace_subst_of_subterm? sigma _ hv]
    congr 1; dsimp only [renameRuleDisjoint]; rw [termShiftVars, ← termSubst_compSubst]; rfl
  exact ⟨hrl2, hsub2, by rw [hpath]; exact hl.2, hrep2⟩

/-- Every critical pair admits at least one witnessing term and position via `buildContextForPath`. -/
theorem lemma15_exists_witness {F : Type} [DecidableEq F] {R : PCTRS F} {cp : CriticalPair F}
    (hcp : IsCriticalPair R cp) :
    Exists fun t : Term F => Exists fun p : Pos =>
      (Exists fun s => t.subterm? p = some s) /\ cp.lang (termPath t p) /\
      PStep R t (t.replace p cp.lhs) /\ PStep R t (t.replace p cp.rhs) := by
  rcases hcp with ⟨rl1, rl2, v, sigma, hfrom⟩
  have hfrom' := hfrom
  rcases hfrom with ⟨_, _, _, _, _, _, _, ⟨u, hu1, hu2⟩, _, _, hlang⟩
  let body := rl1.lhs.subst sigma
  let tp := buildContextForPath u body
  have hspec := buildContextForPath_spec u body
  have hcp_lang : cp.lang (termPath tp.1 tp.2) := by rw [hspec.2]; exact (hlang u).mpr ⟨hu1, hu2⟩
  have hpeak := lemma15_critical_pair_peak hfrom' hspec.1 hcp_lang
  exact ⟨tp.1, tp.2, ⟨body, hspec.1⟩, hcp_lang,
    ⟨tp.2, rl1, sigma, hpeak.1⟩, ⟨tp.2 ++ v, rl2, _, hpeak.2⟩⟩

/-! ## Section 3: Extended Knuth–Bendix Theorem (`Def 16`, `Theorem 17`, `[AR18-E3]`) -/

/-- **Definition 16 (Convergent Critical Pair, p. 6:7):**
A critical pair `cp` is convergent if in every valid context `(t, p)` with `path(t, p) in cp.lang`,
`t[cp.lhs]_p` and `t[cp.rhs]_p` are joinable under `PStep R`. -/
def ConvergentCP {F : Type} (R : PCTRS F) (cp : CriticalPair F) : Prop :=
  forall (t : Term F) (p : Pos) (sub : Term F),
    t.subterm? p = some sub -> cp.lang (termPath t p) ->
    Joinable (PStep R) (t.replace p cp.lhs) (t.replace p cp.rhs)

/-- Every critical pair of `R` is convergent. -/
def AllCriticalPairsConvergent {F : Type} [DecidableEq F] (R : PCTRS F) : Prop :=
  forall cp, IsCriticalPair R cp -> ConvergentCP R cp

private theorem thm17_prefix_joinable {F : Type} [DecidableEq F] {R : PCTRS F}
    (hwf : R.WellFormed) (hpp : PrefixPreserving R) (hconv : AllCriticalPairsConvergent R)
    {p1 p2 : Pos} {rl1 rl2 : PRule F} {sigma1 sigma2 : Nat -> Term F} {t t1 t2 : Term F}
    (h1 : PStepAt R p1 rl1 sigma1 t t1) (h2 : PStepAt R p2 rl2 sigma2 t t2)
    (hpre : Pos.Prefix p1 p2) : Joinable (PStep R) t1 t2 := by
  rcases hpre with ⟨q, hp2⟩
  have h1' := h1; have h2' := h2
  rcases h1 with ⟨hrl1, hsub1, _, rfl⟩; rcases h2 with ⟨_, hsub2, _, rfl⟩
  have hq : (rl1.lhs.subst sigma1).subterm? q = some (rl2.lhs.subst sigma2) := by
    rw [hp2, Term.subterm?_append, hsub1] at hsub2; exact hsub2
  rcases Term.subterm?_subst_decompose sigma1 rl1.lhs hq with ⟨l1q, hqv, hnv, _⟩ | ⟨v, w, x, rfl, hv, _⟩
  · by_cases htriv : q = [] /\ rl1.lhs = rl2.lhs /\ rl1.rhs = rl2.rhs
    · rcases htriv with ⟨rfl, hl, hr⟩
      have heq := lemma14_root_same_rule_eq (hwf rl1 hrl1) hl hr h1' (by simpa [hp2] using h2')
      rw [heq, hp2, List.append_nil]; exact Joinable.refl _
    · rcases lemma14_extended_critical_pair (hwf rl1 hrl1) h1' h2' hp2 hqv hnv htriv with
        ⟨cp, gamma, hcp, hlang, ht1, ht2⟩
      let off := Nat.max (termVarBound cp.lhs) (termVarBound cp.rhs)
      let tShifted := termShiftVars off t
      have hsub_sh : tShifted.subterm? p1 = some (termShiftVars off (rl1.lhs.subst sigma1)) := by
        dsimp only [tShifted]; rw [subterm?_termShiftVars off t p1, hsub1]; rfl
      have hlang_sh : cp.lang (termPath tShifted p1) := by
        dsimp only [tShifted]; rw [termPath_termShiftVars off hsub1]; exact hlang
      have hjoin_sh := hconv cp hcp tShifted p1 _ hsub_sh hlang_sh
      let gamma' : Nat -> Term F := fun y => if y < off then gamma y else .var (y - off)
      have hjoin := joinable_pStep_subst gamma' hjoin_sh
      have hcancel : tShifted.subst gamma' = t :=
        subst_termShiftVars_cancel off (fun y hy => ite_of_false (Nat.not_lt_of_le hy)) t
      have hcpl : cp.lhs.subst gamma' = cp.lhs.subst gamma :=
        Term.subst_eq_of_agree fun y hy =>
          ite_of_true (Nat.lt_of_lt_of_le (lt_termVarBound_of_mem_vars cp.lhs hy) (Nat.le_max_left ..))
      have hcpr : cp.rhs.subst gamma' = cp.rhs.subst gamma :=
        Term.subst_eq_of_agree fun y hy =>
          ite_of_true (Nat.lt_of_lt_of_le (lt_termVarBound_of_mem_vars cp.rhs hy) (Nat.le_max_right ..))
      rw [termReplace_subst_of_subterm? gamma' cp.lhs hsub_sh, hcancel, hcpl, ← ht1] at hjoin
      rw [termReplace_subst_of_subterm? gamma' cp.rhs hsub_sh, hcancel, hcpr, ← ht2] at hjoin
      exact hjoin
  · have hp2' : p2 = p1 ++ v ++ w := by rw [hp2, List.append_assoc]
    rcases lemma10_var_overlap hpp h1' h2' hp2' hv with ⟨t3, t4, sigma1', h14, h23, h34⟩
    exact ⟨t4, h14, RedStar.tail h23 ⟨p1, rl1, sigma1', h34⟩⟩

/-- **Theorem 17 (Extended Knuth–Bendix Theorem, p. 6:7, repaired `[AR18-E3]`):**
A well-formed prefix-preserving pCTRS `R` is locally confluent (`WCR`) iff every critical pair of
`R` is convergent (`ConvergentCP`). -/
theorem thm17_wcr_iff_convergentCP {F : Type} [DecidableEq F] {R : PCTRS F}
    (hwf : R.WellFormed) (hpp : PrefixPreserving R) :
    WCR (PStep R) <-> AllCriticalPairsConvergent R := by
  constructor
  · intro hwcr cp ⟨rl1, rl2, v, sigma, hfrom⟩ t p sub hsub hlang
    have hfrom' := hfrom
    rcases hfrom with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    let t0 := t.replace p (rl1.lhs.subst sigma)
    have hsub0 : t0.subterm? p = some (rl1.lhs.subst sigma) := Term.subterm?_replace_same _ hsub
    have hlang0 : cp.lang (termPath t0 p) := by dsimp only [t0]; rw [termPath_replace_self _ hsub]; exact hlang
    have hpeak := lemma15_critical_pair_peak hfrom' hsub0 hlang0
    have hjoin := hwcr t0 (t0.replace p cp.lhs) (t0.replace p cp.rhs)
      ⟨p, rl1, sigma, hpeak.1⟩ ⟨p ++ v, rl2, _, hpeak.2⟩
    dsimp only [t0] at hjoin
    rwa [Term.replace_replace_same _ _ hsub, Term.replace_replace_same _ _ hsub] at hjoin
  · intro hconv t t1 t2 ⟨p1, rl1, sigma1, h1⟩ ⟨p2, rl2, sigma2, h2⟩
    rcases Pos.trichotomy p1 p2 with hpre | hstrict | hpar
    · exact thm17_prefix_joinable hwf hpp hconv h1 h2 hpre
    · exact (thm17_prefix_joinable hwf hpp hconv h2 h1 (Pos.strictPrefix_implies_prefix hstrict)).symm
    · rcases lemma6_parallel_peak h1 h2 hpar with ⟨t3, h13, h23⟩
      exact ⟨t3, RedStar.single ⟨p2, rl2, sigma2, h13⟩, RedStar.single ⟨p1, rl1, sigma1, h23⟩⟩

/-! ## Section 4: Examples 12 & 26 and Context-Sensitive Specialization (`Lucas 1996 Thm 4.9`) -/

private theorem unifyEqs_nil {F : Type} [DecidableEq F] :
    (unifyEqs ([] : EqList F) : Option (Nat -> Term F)) = some idSubst := by
  rw [unifyEqs]

private theorem unifyEqs_var_app {F : Type} [DecidableEq F] (x : Nat) (f : F) (args : List (Term F))
    (rest : EqList F) (hx : Not (x ∈ (Term.app f args).vars)) :
    unifyEqs ((.var x, .app f args) :: rest) =
      (unifyEqs (applySubstEqs (singleSubst x (.app f args)) rest)).map
        (fun tau => compSubst tau (singleSubst x (.app f args))) := by
  rw [unifyEqs]; simp only [ite_of_false hx]

private theorem unifyEqs_app_var {F : Type} [DecidableEq F] (f : F) (args : List (Term F)) (x : Nat)
    (rest : EqList F) (hx : Not (x ∈ (Term.app f args).vars)) :
    unifyEqs ((.app f args, .var x) :: rest) =
      (unifyEqs (applySubstEqs (singleSubst x (.app f args)) rest)).map
        (fun tau => compSubst tau (singleSubst x (.app f args))) := by
  rw [unifyEqs]; simp only [ite_of_false hx]

private def ex12F (x : Term Ex1Sym) : Term Ex1Sym := .app .f [x]
private def ex12A : Term Ex1Sym := .app .a []
private def ex12B : Term Ex1Sym := .app .b []
private def ex12C : Term Ex1Sym := .app .c []

/-- **Example 12 (p. 6:7):**
The unrestricted TRS `{ f(a) -> c, a -> b }` is not locally confluent (`f(a) -> c` and
`f(a) -> f(b)` are irreducible), whereas restricting both rules to `{eps}` yields an empty
critical-pair language, no critical pairs, and `WCR` via Theorem 17. -/
theorem example12_no_pctrs_critical_pair_and_wcr :
    let rTrs1 : PRule Ex1Sym := PRule.mk (fun _ => True) (ex12F ex12A) ex12C
    let rTrs2 : PRule Ex1Sym := PRule.mk (fun _ => True) ex12A ex12B
    let Rtrs : PCTRS Ex1Sym := [rTrs1, rTrs2]
    let r01 : PRule Ex1Sym := PRule.mk (fun w => w = []) (ex12F ex12A) ex12C
    let r02 : PRule Ex1Sym := PRule.mk (fun w => w = []) ex12A ex12B
    let R0 : PCTRS Ex1Sym := [r01, r02]
    Not (WCR (PStep Rtrs)) /\ R0.WellFormed /\ PrefixPreserving R0 /\
    (forall cp, Not (IsCriticalPair R0 cp)) /\ WCR (PStep R0) := by
  intro rTrs1 rTrs2 Rtrs r01 r02 R0
  have hnwcr : Not (WCR (PStep Rtrs)) := by
    intro hwcr
    have hs1 : PStep Rtrs (ex12F ex12A) ex12C :=
      ⟨[], rTrs1, idSubst, List.mem_cons_self .., rfl, trivial, rfl⟩
    have hs2 : PStep Rtrs (ex12F ex12A) (ex12F ex12B) :=
      ⟨[0], rTrs2, idSubst, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, trivial, rfl⟩
    rcases hwcr _ _ _ hs1 hs2 with ⟨z, hz1, hz2⟩
    have hnf_c : IsNormalForm (PStep Rtrs) ex12C := fun w ⟨p, rl, _, hrl, hsub, _, _⟩ => by
      rcases List.mem_cons.mp hrl with rfl | hrl'
      · cases p with | nil => cases hsub | cons _ _ => simp [Term.subterm?, ex12C] at hsub
      · simp only [List.mem_singleton] at hrl'; subst hrl'
        cases p with | nil => cases hsub | cons _ _ => simp [Term.subterm?, ex12C] at hsub
    have hnf_fb : IsNormalForm (PStep Rtrs) (ex12F ex12B) := fun w ⟨p, rl, _, hrl, hsub, _, _⟩ => by
      rcases List.mem_cons.mp hrl with rfl | hrl'
      · cases p with | nil => cases hsub | cons i p' => cases i with
          | zero => cases p' with | nil => cases hsub | cons _ _ => simp [Term.subterm?, ex12F, ex12B] at hsub
          | succ _ => simp [Term.subterm?, ex12F] at hsub
      · simp only [List.mem_singleton] at hrl'; subst hrl'
        cases p with | nil => cases hsub | cons i p' => cases i with
          | zero => cases p' with | nil => cases hsub | cons _ _ => simp [Term.subterm?, ex12F, ex12B] at hsub
          | succ _ => simp [Term.subterm?, ex12F] at hsub
    have hzc := hnf_c.redStar_eq hz1; have hzfb := hnf_fb.redStar_eq hz2
    rw [← hzc] at hzfb; cases hzfb
  have hwf : R0.WellFormed := fun rl hrl => by
    rcases List.mem_cons.mp hrl with rfl | hrl'
    · exact ⟨rfl, fun _ hx => by simp [r01, ex12C, Term.vars, Term.varsList] at hx⟩
    · simp only [List.mem_singleton] at hrl'; subst hrl'
      exact ⟨rfl, fun _ hx => by simp [r02, ex12B, Term.vars, Term.varsList] at hx⟩
  have hpp : PrefixPreserving R0 :=
    ⟨fun rl1 h1 _ _ _ hx => by
      rcases List.mem_cons.mp h1 with rfl | h1'
      · simp [r01, ex12F, ex12A, Term.vars, Term.varsList] at hx
      · simp only [List.mem_singleton] at h1'; subst h1'; simp [r02, ex12A, Term.vars, Term.varsList] at hx,
     fun rl1 h1 _ _ _ hx => by
      rcases List.mem_cons.mp h1 with rfl | h1'
      · simp [r01, ex12F, ex12A, Term.vars, Term.varsList] at hx
      · simp only [List.mem_singleton] at h1'; subst h1'; simp [r02, ex12A, Term.vars, Term.varsList] at hx⟩
  have hnocp : forall cp, Not (IsCriticalPair R0 cp) := by
    rintro cp ⟨rl1, rl2, v, sigma, hrl1, hrl2, l1v, hv, hnv, hnt, hsig, ⟨u, hu1, hu2⟩, _⟩
    have hun := unifyPair_sound hsig
    rcases List.mem_cons.mp hrl1 with rfl | hrl1' <;>
      (try (simp only [List.mem_singleton] at hrl1'; subst hrl1')) <;>
      rcases List.mem_cons.mp hrl2 with rfl | hrl2' <;>
      (try (simp only [List.mem_singleton] at hrl2'; subst hrl2'))
    · cases v with
      | nil => exact hnt ⟨rfl, rfl, rfl⟩
      | cons i v' => cases i with
        | zero => cases v' with
          | nil =>
            dsimp only [r01, ex12F, ex12A] at hv; simp only [Term.subterm?, List.getElem?_cons_zero] at hv
            cases hv; cases hun
          | cons _ _ => simp [r01, ex12F, ex12A, Term.subterm?] at hv
        | succ _ => simp [r01, ex12F, Term.subterm?] at hv
    · cases v with
      | nil => dsimp only [r01, ex12F] at hv; cases hv; cases hun
      | cons i v' => cases i with
        | zero => cases v' with
          | nil =>
            dsimp only [r01] at hu1; subst hu1
            dsimp only [r01, r02, ex12F, ex12A, termPath] at hu2; cases hu2
          | cons _ _ => simp [r01, ex12F, ex12A, Term.subterm?] at hv
        | succ _ => simp [r01, ex12F, Term.subterm?] at hv
    · cases v with
      | nil => dsimp only [r02] at hv; cases hv; cases hun
      | cons _ _ => simp [r02, ex12A, Term.subterm?] at hv
    · cases v with
      | nil => exact hnt ⟨rfl, rfl, rfl⟩
      | cons _ _ => simp [r02, ex12A, Term.subterm?] at hv
  exact ⟨hnwcr, hwf, hpp, hnocp, (thm17_wcr_iff_convergentCP hwf hpp).mpr (fun cp hcp => False.elim (hnocp cp hcp))⟩

/-- Function symbols for **Example 26** (p. 6:10): `f, h, g, i, a, b`. -/
inductive Ex26Sym : Type where
  | f : Ex26Sym | h : Ex26Sym | g : Ex26Sym | i : Ex26Sym | a : Ex26Sym | b : Ex26Sym
  deriving DecidableEq, Repr

/-- **Example 26 (p. 6:10, noting `h(a, b) -> i(a)` vs `h(a, a) -> i(a)` typo):**
With `mu(f) = {0}` and `mu(h) = {0}`, the CS-TRS `{f(h(x, y), y) -> g(x, y), h(a, a) -> i(a),
a -> b}` translated to a pCTRS has well-formed rules and both critical pairs
`(g(a, a), f(i(a), a), L_mu)` and `(i(a), h(b, a), L_mu)`. -/
theorem example26_cst_critical_pairs :
    let mu26 : CSMap Ex26Sym := fun sym idx => (sym = .f /\ idx = 0) \/ (sym = .h /\ idx = 0)
    let fT : Term Ex26Sym -> Term Ex26Sym -> Term Ex26Sym := fun x y => .app .f [x, y]
    let hT : Term Ex26Sym -> Term Ex26Sym -> Term Ex26Sym := fun x y => .app .h [x, y]
    let gT : Term Ex26Sym -> Term Ex26Sym -> Term Ex26Sym := fun x y => .app .g [x, y]
    let iT : Term Ex26Sym -> Term Ex26Sym := fun x => .app .i [x]
    let aT : Term Ex26Sym := .app .a []
    let bT : Term Ex26Sym := .app .b []
    let tr1 : TRSRule Ex26Sym := TRSRule.mk (fT (hT (.var 0) (.var 1)) (.var 1)) (gT (.var 0) (.var 1))
    let tr2 : TRSRule Ex26Sym := TRSRule.mk (hT aT aT) (iT aT)
    let tr3 : TRSRule Ex26Sym := TRSRule.mk aT bT
    let R26 : PCTRS Ex26Sym := csToPCTRS [tr1, tr2, tr3] mu26
    R26.WellFormed /\
    IsCriticalPair R26 (CriticalPair.mk (gT aT aT) (fT (iT aT) aT) (csLang mu26)) /\
    IsCriticalPair R26 (CriticalPair.mk (iT aT) (hT bT aT) (csLang mu26)) := by
  intro mu26 fT hT gT iT aT bT tr1 tr2 tr3 R26
  let pr1 : PRule Ex26Sym := PRule.mk (csLang mu26) tr1.lhs tr1.rhs
  let pr2 : PRule Ex26Sym := PRule.mk (csLang mu26) tr2.lhs tr2.rhs
  let pr3 : PRule Ex26Sym := PRule.mk (csLang mu26) tr3.lhs tr3.rhs
  have hwf : R26.WellFormed := by
    intro rl hrl; dsimp only [R26, csToPCTRS, List.map] at hrl
    rcases List.mem_cons.mp hrl with rfl | h1
    · refine ⟨rfl, fun x hx => ?_⟩
      simp only [tr1, gT, fT, hT, Term.vars, Term.varsList] at hx ⊢
      simpa using hx
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨rfl, fun _ hx => by simp [tr2, iT, aT, Term.vars, Term.varsList] at hx⟩
      · simp only [List.mem_singleton] at h2; subst h2
        exact ⟨rfl, fun _ hx => by simp [tr3, bT, Term.vars, Term.varsList] at hx⟩
  have hcp1 : IsCriticalPair R26 (CriticalPair.mk (gT aT aT) (fT (iT aT) aT) (csLang mu26)) := by
    let off := termVarBound pr1.lhs
    let rl2' := renameRuleDisjoint pr2 off
    have hlhs2 : rl2'.lhs = hT aT aT := by rfl
    have hrhs2 : rl2'.rhs = iT aT := by rfl
    let s1 := hT (.var 0) (.var 1)
    have hzip : zipEqs? [.var 0, .var 1] [aT, aT] = some [(.var 0, aT), (.var 1, aT)] := rfl
    have hunif : unifyPair s1 rl2'.lhs =
        some (compSubst (compSubst idSubst (singleSubst 1 aT)) (singleSubst 0 aT)) := by
      rw [unifyPair, hlhs2]
      dsimp only [s1, hT, aT]
      rw [unifyEqs_app_app rfl hzip, List.append_nil]
      rw [unifyEqs_var_app 0 Ex26Sym.a [] _ (by simp [Term.vars, Term.varsList])]
      have hsub1 : applySubstEqs (singleSubst 0 aT) [(.var 1, aT)] = [(.var 1, aT)] := by
        simp [applySubstEqs, singleSubst, Term.subst, Term.substList, aT]
      rw [hsub1]; dsimp only [aT]; rw [unifyEqs_var_app 1 Ex26Sym.a [] [] (by simp [Term.vars, Term.varsList])]
      simp [applySubstEqs, unifyEqs_nil]
    refine ⟨pr1, pr2, [0], _, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
      s1, rfl, rfl, (fun ⟨h, _⟩ => by cases h), hunif, ?_, ?_, ?_, ?_⟩
    · refine ⟨[], fun _ h => absurd h List.not_mem_nil, fun d hd => ?_⟩
      simp only [List.nil_append, pr1, tr1, fT, termPath, List.getElem?_cons_zero, List.mem_singleton] at hd
      subst hd; exact Or.inl ⟨rfl, rfl⟩
    · simp [pr1, tr1, gT, compSubst, singleSubst, Term.subst, Term.substList, aT]
    · simp [pr1, tr1, fT, renameRuleDisjoint, termShiftVars, pr2, tr2, Term.replace, compSubst,
        singleSubst, Term.subst, Term.substList, aT, iT]
    · intro u; constructor
      · intro hu; refine ⟨hu, fun d hd => ?_⟩
        rcases List.mem_append.mp hd with hdu | hdp
        · exact hu d hdu
        · simp only [pr1, tr1, fT, termPath, List.getElem?_cons_zero, List.mem_singleton] at hdp
          subst hdp; exact Or.inl ⟨rfl, rfl⟩
      · exact fun ⟨hu, _⟩ => hu
  have hcp2 : IsCriticalPair R26 (CriticalPair.mk (iT aT) (hT bT aT) (csLang mu26)) := by
    let off := termVarBound pr2.lhs
    let rl2' := renameRuleDisjoint pr3 off
    have hlhs2 : rl2'.lhs = aT := by rfl
    have hrhs2 : rl2'.rhs = bT := by rfl
    have hunif : unifyPair aT rl2'.lhs = some idSubst := by
      rw [unifyPair, hlhs2]
      exact (unifyEqs_app_app rfl (rfl : zipEqs? ([] : List (Term Ex26Sym)) [] = some [])).trans unifyEqs_nil
    refine ⟨pr2, pr3, [0], idSubst, List.mem_cons_of_mem _ (List.mem_cons_self ..),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      aT, rfl, rfl, (fun ⟨h, _⟩ => by cases h), hunif, ?_, ?_, ?_, ?_⟩
    · refine ⟨[], fun _ h => absurd h List.not_mem_nil, fun d hd => ?_⟩
      simp only [List.nil_append, pr2, tr2, hT, termPath, List.getElem?_cons_zero, List.mem_singleton] at hd
      subst hd; exact Or.inr ⟨rfl, rfl⟩
    · simp [pr2, tr2, iT, aT, Term.subst, Term.substList]
    · simp [pr2, tr2, hT, renameRuleDisjoint, termShiftVars, pr3, tr3, Term.replace, idSubst,
        Term.subst, Term.substList, aT, bT]
    · intro u; constructor
      · intro hu; refine ⟨hu, fun d hd => ?_⟩
        rcases List.mem_append.mp hd with hdu | hdp
        · exact hu d hdu
        · simp only [pr2, tr2, hT, termPath, List.getElem?_cons_zero, List.mem_singleton] at hdp
          subst hdp; exact Or.inr ⟨rfl, rfl⟩
      · exact fun ⟨hu, _⟩ => hu
  exact ⟨hwf, hcp1, hcp2⟩

private theorem csLang_append_iff {F : Type} (mu : CSMap F) (u v : List (Dir F)) :
    csLang mu (u ++ v) <-> csLang mu u /\ csLang mu v := by
  simp only [csLang, List.mem_append]; constructor
  · intro h; exact ⟨fun d hd => h d (Or.inl hd), fun d hd => h d (Or.inr hd)⟩
  · rintro ⟨hu, hv⟩ d hd; rcases hd with h | h; exact hu d h; exact hv d h

/-- Left-homogeneous replacing variables condition for a CS-TRS (Lucas 1996, Definition 4.4). -/
def CSLeftHomogeneous {F : Type} (R : List (TRSRule F)) (mu : CSMap F) : Prop :=
  (forall rl, rl ∈ R -> forall x, x ∈ rl.lhs.vars -> forall p p' : Pos,
    rl.lhs.subterm? p = some (.var x) -> rl.lhs.subterm? p' = some (.var x) ->
    InPosMu mu rl.lhs p -> InPosMu mu rl.lhs p') /\
  (forall rl, rl ∈ R -> forall x, x ∈ rl.lhs.vars -> forall p p'' : Pos,
    rl.lhs.subterm? p = some (.var x) -> rl.rhs.subterm? p'' = some (.var x) ->
    InPosMu mu rl.lhs p -> InPosMu mu rl.rhs p'')

/-- Equivalence between pCTRS `PrefixPreserving` on `csToPCTRS R mu` and CS-TRS left-homogeneity
(p. 6:9). -/
theorem cs_prefixPreserving_iff_leftHomogeneous {F : Type} (R : List (TRSRule F)) (mu : CSMap F) :
    PrefixPreserving (csToPCTRS R mu) <-> CSLeftHomogeneous R mu := by
  constructor
  · rintro ⟨hpp1, hpp2⟩; refine ⟨?_, ?_⟩
    · intro rl hrl x hx p p' hp hp' hmu
      let rl' := PRule.mk (csLang mu) rl.lhs rl.rhs
      have hmem : rl' ∈ csToPCTRS R mu := List.mem_map_of_mem hrl
      have hp_lang : csLang mu (termPath rl.lhs p) := (inPosMu_iff_csLang_path mu hp).mp hmu
      have hres := hpp1 rl' hmem rl' hmem x hx p p' hp hp' [] []
        (fun _ h => absurd h List.not_mem_nil) (by simpa using hp_lang)
      exact (inPosMu_iff_csLang_path mu hp').mpr (by simpa using hres)
    · intro rl hrl x hx p p'' hp hp'' hmu
      let rl' := PRule.mk (csLang mu) rl.lhs rl.rhs
      have hmem : rl' ∈ csToPCTRS R mu := List.mem_map_of_mem hrl
      have hp_lang : csLang mu (termPath rl.lhs p) := (inPosMu_iff_csLang_path mu hp).mp hmu
      have hres := hpp2 rl' hmem rl' hmem x hx p p'' hp hp'' [] []
        (fun _ h => absurd h List.not_mem_nil) (by simpa using hp_lang)
      exact (inPosMu_iff_csLang_path mu hp'').mpr (by simpa using hres)
  · rintro ⟨hcs1, hcs2⟩; refine ⟨?_, ?_⟩
    · intro rl1 h1 rl2 h2 x hx p p' hp hp' u w hu hlang
      rcases List.mem_map.mp h1 with ⟨r1, hr1, rfl⟩; rcases List.mem_map.mp h2 with ⟨r2, _, rfl⟩
      rcases (csLang_append_iff mu _ w).mp hlang with ⟨hup, hw⟩
      rcases (csLang_append_iff mu u _).mp hup with ⟨_, hp_lang⟩
      have hp'mu := hcs1 r1 hr1 x hx p p' hp hp' ((inPosMu_iff_csLang_path mu hp).mpr hp_lang)
      exact (csLang_append_iff mu _ w).mpr
        ⟨(csLang_append_iff mu u _).mpr ⟨hu, (inPosMu_iff_csLang_path mu hp').mp hp'mu⟩, hw⟩
    · intro rl1 h1 rl2 h2 x hx p p'' hp hp'' u w hu hlang
      rcases List.mem_map.mp h1 with ⟨r1, hr1, rfl⟩; rcases List.mem_map.mp h2 with ⟨r2, _, rfl⟩
      rcases (csLang_append_iff mu _ w).mp hlang with ⟨hup, hw⟩
      rcases (csLang_append_iff mu u _).mp hup with ⟨_, hp_lang⟩
      have hp''mu := hcs2 r1 hr1 x hx p p'' hp hp'' ((inPosMu_iff_csLang_path mu hp).mpr hp_lang)
      exact (csLang_append_iff mu _ w).mpr
        ⟨(csLang_append_iff mu u _).mpr ⟨hu, (inPosMu_iff_csLang_path mu hp'').mp hp''mu⟩, hw⟩

/-- Context-sensitive `mu`-critical pair `(s1, s2)` (Lucas 1996, Definition 4.7; p. 6:9). -/
def IsMuCriticalPair {F : Type} [DecidableEq F] (R : List (TRSRule F)) (mu : CSMap F)
    (s1 s2 : Term F) : Prop :=
  Exists fun rl1 => Exists fun rl2 => Exists fun v => Exists fun sigma => Exists fun l1v =>
    rl1 ∈ R /\ rl2 ∈ R /\ rl1.lhs.subterm? v = some l1v /\ l1v.isVar = false /\
    InPosMu mu rl1.lhs v /\ Not (v = [] /\ rl1.lhs = rl2.lhs /\ rl1.rhs = rl2.rhs) /\
    let rl2' := PRule.mk (csLang mu) (termShiftVars (termVarBound rl1.lhs) rl2.lhs)
      (termShiftVars (termVarBound rl1.lhs) rl2.rhs)
    unifyPair l1v rl2'.lhs = some sigma /\
    s1 = rl1.rhs.subst sigma /\ s2 = (rl1.lhs.replace v rl2'.rhs).subst sigma

private theorem csStep_context {F : Type} {R : List (TRSRule F)} {mu : CSMap F}
    {t sub s s' : Term F} {p : Pos}
    (hsub : t.subterm? p = some sub) (hmu : InPosMu mu t p) (hs : CSStep R mu s s') :
    CSStep R mu (t.replace p s) (t.replace p s') := by
  rw [csStep_iff_pStep] at hs ⊢
  rcases hs with ⟨q, rl, sigma, hrl, hsq, hlang, rfl⟩
  have hsub_ps : (t.replace p s).subterm? p = some s := Term.subterm?_replace_same s hsub
  have hlang_p : csLang mu (termPath (t.replace p s) p) := by
    rw [termPath_replace_self s hsub]; exact (inPosMu_iff_csLang_path mu hsub).mp hmu
  rcases List.mem_map.mp hrl with ⟨r0, _, rfl⟩
  have hstep : PStepAt (csToPCTRS R mu) (p ++ q) (PRule.mk (csLang mu) r0.lhs r0.rhs) sigma
      (t.replace p s) (t.replace p (s.replace q (r0.rhs.subst sigma))) := by
    refine ⟨hrl, ?_, ?_, ?_⟩
    · rw [Term.subterm?_append, hsub_ps]; exact hsq
    · rw [termPath_append q hsub_ps]; exact (csLang_append_iff mu _ _).mpr ⟨hlang_p, hlang⟩
    · exact (Term.replace_replace_below (t := t) (p := p) (r := q) s (r0.rhs.subst sigma) hsub).symm
  exact ⟨p ++ q, _, sigma, hstep⟩

private theorem redStar_csStep_context {F : Type} {R : List (TRSRule F)} {mu : CSMap F}
    {t sub : Term F} {p : Pos} (hsub : t.subterm? p = some sub) (hmu : InPosMu mu t p) :
    forall {u w : Term F}, RedStar (CSStep R mu) u w ->
      RedStar (CSStep R mu) (t.replace p u) (t.replace p w) := by
  intro u w hu; induction hu with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (csStep_context hsub hmu hstep)

private theorem joinable_csStep_context {F : Type} {R : List (TRSRule F)} {mu : CSMap F}
    {t sub s1 s2 : Term F} {p : Pos}
    (hsub : t.subterm? p = some sub) (hmu : InPosMu mu t p) (hj : Joinable (CSStep R mu) s1 s2) :
    Joinable (CSStep R mu) (t.replace p s1) (t.replace p s2) :=
  let ⟨w, hw1, hw2⟩ := hj
  ⟨t.replace p w, redStar_csStep_context hsub hmu hw1, redStar_csStep_context hsub hmu hw2⟩

/-- **Lucas (1996) Theorem 4.9 via Theorem 17 (p. 6:9):**
A well-formed, left-homogeneous replacing CS-TRS `(R, mu)` is locally confluent (`WCR`) iff every
`mu`-critical pair of `(R, mu)` is root-joinable under `CSStep R mu`. -/
theorem lucas96_thm4_9_cs_wcr_iff_mu_cp_joinable {F : Type} [DecidableEq F]
    {R : List (TRSRule F)} {mu : CSMap F}
    (hwf : (csToPCTRS R mu).WellFormed) (hlh : CSLeftHomogeneous R mu) :
    WCR (CSStep R mu) <->
      (forall s1 s2, IsMuCriticalPair R mu s1 s2 -> Joinable (CSStep R mu) s1 s2) := by
  have hwcr_eq : WCR (CSStep R mu) <-> WCR (PStep (csToPCTRS R mu)) := by
    simp only [WCR, Joinable]; constructor
    · intro h t y z hy hz
      rcases h t y z ((csStep_iff_pStep R mu t y).mpr hy) ((csStep_iff_pStep R mu t z).mpr hz) with ⟨w, hw1, hw2⟩
      exact ⟨w, RedStar.mono (fun a b => (csStep_iff_pStep R mu a b).mp) hw1,
        RedStar.mono (fun a b => (csStep_iff_pStep R mu a b).mp) hw2⟩
    · intro h t y z hy hz
      rcases h t y z ((csStep_iff_pStep R mu t y).mp hy) ((csStep_iff_pStep R mu t z).mp hz) with ⟨w, hw1, hw2⟩
      exact ⟨w, RedStar.mono (fun a b => (csStep_iff_pStep R mu a b).mpr) hw1,
        RedStar.mono (fun a b => (csStep_iff_pStep R mu a b).mpr) hw2⟩
  rw [hwcr_eq, thm17_wcr_iff_convergentCP hwf ((cs_prefixPreserving_iff_leftHomogeneous R mu).mpr hlh)]
  constructor
  · intro hconv s1 s2 ⟨rl1, rl2, v, sigma, l1v, h1, h2, hv, hnv, hmu, hnt, hsig, hs1, hs2⟩
    let pr1 := PRule.mk (csLang mu) rl1.lhs rl1.rhs
    let pr2 := PRule.mk (csLang mu) rl2.lhs rl2.rhs
    let cp := CriticalPair.mk s1 s2 (csLang mu)
    have hcp : IsCriticalPair (csToPCTRS R mu) cp :=
      ⟨pr1, pr2, v, sigma, List.mem_map_of_mem h1, List.mem_map_of_mem h2, l1v, hv, hnv, hnt, hsig,
        ⟨[], fun _ h => absurd h List.not_mem_nil, by simpa using (inPosMu_iff_csLang_path mu hv).mp hmu⟩,
        hs1, hs2, fun u => ⟨fun hu => ⟨hu, (csLang_append_iff mu u _).mpr
          ⟨hu, (inPosMu_iff_csLang_path mu hv).mp hmu⟩⟩, fun ⟨hu, _⟩ => hu⟩⟩
    have hj := hconv cp hcp (.var 0) [] (.var 0) rfl (fun _ h => absurd h List.not_mem_nil)
    rcases hj with ⟨w, hw1, hw2⟩
    exact ⟨w, RedStar.mono (fun a b => (csStep_iff_pStep R mu a b).mpr) hw1,
      RedStar.mono (fun a b => (csStep_iff_pStep R mu a b).mpr) hw2⟩
  · intro hmu cp ⟨pr1, pr2, v, sigma, hpr1, hpr2, l1v, hv, hnv, hnt, hsig, ⟨u, hu1, hu2⟩, hs1, hs2, hlang⟩
      t p sub hsub hpt
    rcases List.mem_map.mp hpr1 with ⟨rl1, hr1, rfl⟩
    rcases List.mem_map.mp hpr2 with ⟨rl2, hr2, rfl⟩
    have hv_lang : csLang mu (termPath rl1.lhs v) := ((csLang_append_iff mu u _).mp hu2).2
    have hcp_mu : IsMuCriticalPair R mu cp.lhs cp.rhs :=
      ⟨rl1, rl2, v, sigma, l1v, hr1, hr2, hv, hnv, (inPosMu_iff_csLang_path mu hv).mpr hv_lang,
        hnt, hsig, hs1, hs2⟩
    have hj_cs := joinable_csStep_context hsub
      ((inPosMu_iff_csLang_path mu hsub).mpr ((hlang (termPath t p)).mp hpt).1) (hmu _ _ hcp_mu)
    rcases hj_cs with ⟨w, hw1, hw2⟩
    exact ⟨w, RedStar.mono (fun a b => (csStep_iff_pStep R mu a b).mp) hw1,
      RedStar.mono (fun a b => (csStep_iff_pStep R mu a b).mp) hw2⟩

end PNP.AndrianariveloR18

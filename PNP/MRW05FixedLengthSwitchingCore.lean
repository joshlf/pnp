/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hastad14CommonDecisionTreeCore
import PNP.PigeonholeTreeResolution
import PNP.RS17MonotoneApproxMajCircuitCore
import Mathlib.Data.Finset.Sort

/-!
# Fixed-Length Switching Core, Hypergeometric Clause-Killing, and Wegener Prime-Clause Bounds

This module provides the discrete combinatorial core for the tight `2^{n - Θ(n / log n)}` CNF-to-DNF
conversion theorems of Miltersen, Radhakrishnan, and Wegener (*ECCC TR03-017*, *Theoretical
Computer Science* 347(1–2):325–335, 2005, `https://doi.org/10.1016/j.tcs.2005.07.029`):

1. **CNF/DNF Bridges & Restriction Algebra (`Section 1`):**
   - Bidirectional translation between `PigeonholeTreeResolution.{Lit, Clause, CNF}` and
     `Hastad14CommonDecisionTreeCore.{Lit, Clause, CNF}` preserving evaluation and unsatisfiability.
   - Clause restriction `Clause.restrict`, tautology elimination (`CNF.dropTautologies`), `DT` to
     `DNF` size bound `(dtToDNF T).length ≤ 2 ^ T.depth`, and computable sublist index recovery
     (`extractSublistPos`).
2. **Prefix-Free Beame Witness Code `BeameCode` (`Section 2`):**
   - Defines inductive `BeameCode r rem` over `Finset (Fin r)` literal-position sets and
     non-all-true branch masks, proving `3 * Fintype.card (BeameCode r rem) ≤ (3 * r) ^ rem`.
3. **Truncated Razborov Trace, Encoding, and Decoding (`Section 3`):**
   - Extracts fixed-length (`d`-variable) witness traces `BeameTrace` from deep paths of
     `canonDT F ρ` and proves exact round-trip decoding `decodeBeame_encodeBeame`.
4. **Beame's Fixed-`l`-Star Switching Lemma (`Section 4`):**
   - Counts `RestrOfStars n l` (`C(n, l) * 2 ^ (n - l)`), proves the exact binomial step ratio, and
     establishes `beame_switching_lemma_dnf` and `beame_switching_lemma_cnf`:
     `Pr_{ρ ~ R_l}[DT_depth(f|_ρ) > d] < (7 r l / n)^d`.
5. **Exact Hypergeometric Clause-Killing, Free-Set Averaging, and Wegener `Lemma 2.2` (`Section 5`):**
   - Proves the exact Pascal recurrence `8^t * badFixedCount n f t ≤ 7^t * (C(n, f) * 2^f)`
     for `n ≤ 4 * (f - t)` and connects it to `RestrOfStars n s` (`card_restrOfStars_avoiding_lits_le`,
     with complementary-literal protection), pairs it with a
     `RS17MonotoneApproxMajCircuitCore.chernoff_lower_fin` concentration bridge, proves free-set
     averaging `exists_good_freeSet_of_star_bound`, and formalizes Wegener's (1987, Chapter 2,
     `Lemma 2.2`) essential prime clause and prime term lower bounds.
-/

set_option autoImplicit false

namespace PNP.MRW05FixedLengthSwitchingCore

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore

/-! ## Section 1: `PigeonholeTreeResolution` Bridge, Clause Restriction, and `extractSublistPos` -/

/-- Translate a `PigeonholeTreeResolution.Lit n` (`sign = true` positive) to a
`Hastad14CommonDecisionTreeCore.Lit n` (`neg = false` positive). -/
def ptrLitToHastad {n : Nat} (l : PNP.PigeonholeTreeResolution.Lit n) : Lit n :=
  ⟨l.var, !l.sign⟩

/-- Translate a `Hastad14CommonDecisionTreeCore.Lit n` to a `PigeonholeTreeResolution.Lit n`. -/
def hastadLitToPtr {n : Nat} (l : Lit n) : PNP.PigeonholeTreeResolution.Lit n :=
  ⟨l.var, !l.neg⟩

/-- Exact literal evaluation agreement under `ptrLitToHastad`. -/
@[simp] theorem eval_ptrLitToHastad {n : Nat} (l : PNP.PigeonholeTreeResolution.Lit n)
    (a : Fin n → Bool) : (ptrLitToHastad l).eval a = l.eval a := by
  simp only [ptrLitToHastad, Lit.eval, PNP.PigeonholeTreeResolution.Lit.eval]
  cases a l.var <;> cases l.sign <;> rfl

/-- Exact literal evaluation agreement under `hastadLitToPtr`. -/
@[simp] theorem eval_hastadLitToPtr {n : Nat} (l : Lit n) (a : Fin n → Bool) :
    (hastadLitToPtr l).eval a = l.eval a := by
  simp only [hastadLitToPtr, Lit.eval, PNP.PigeonholeTreeResolution.Lit.eval]
  cases a l.var <;> cases l.neg <;> rfl

/-- Translate a `PigeonholeTreeResolution.Clause n` to a `Hastad14CommonDecisionTreeCore.Clause n`. -/
def ptrClauseToHastad {n : Nat} (c : PNP.PigeonholeTreeResolution.Clause n) : Clause n :=
  c.map ptrLitToHastad

/-- Translate a `PigeonholeTreeResolution.CNF n` to a `Hastad14CommonDecisionTreeCore.CNF n`. -/
def ptrCNFToHastad {n : Nat} (cnf : PNP.PigeonholeTreeResolution.CNF n) : CNF n :=
  cnf.map ptrClauseToHastad

/-- Exact clause evaluation agreement between `PigeonholeTreeResolution` and `Hastad14`. -/
theorem eval_ptrClauseToHastad {n : Nat} (c : PNP.PigeonholeTreeResolution.Clause n)
    (a : Fin n → Bool) :
    Clause.eval (ptrClauseToHastad c) a = PNP.PigeonholeTreeResolution.Clause.eval c a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [ptrClauseToHastad, List.map_cons, Clause.eval,
        PNP.PigeonholeTreeResolution.Clause.eval, List.any_cons, eval_ptrLitToHastad]
      exact congrArg (l.eval a || ·) ih

/-- Exact CNF evaluation agreement between `PigeonholeTreeResolution` and `Hastad14`. -/
theorem eval_ptrCNFToHastad {n : Nat} (cnf : PNP.PigeonholeTreeResolution.CNF n)
    (a : Fin n → Bool) :
    CNF.eval (ptrCNFToHastad cnf) a = PNP.PigeonholeTreeResolution.CNF.eval cnf a := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      simp only [ptrCNFToHastad, List.map_cons, CNF.eval,
        PNP.PigeonholeTreeResolution.CNF.eval, List.all_cons, eval_ptrClauseToHastad]
      exact congrArg (PNP.PigeonholeTreeResolution.Clause.eval c a && ·) ih

/-- Unsatisfiability equivalence between `PigeonholeTreeResolution.CNF.Unsatisfiable` and the
translated `Hastad14CommonDecisionTreeCore.CNF`. -/
theorem ptrCNF_unsat_iff {n : Nat} (cnf : PNP.PigeonholeTreeResolution.CNF n) :
    cnf.Unsatisfiable ↔ ∀ a : Fin n → Bool, CNF.eval (ptrCNFToHastad cnf) a = false := by
  refine ⟨fun h a => by rw [eval_ptrCNFToHastad]; exact h a, fun h a => by
    rw [← eval_ptrCNFToHastad]; exact h a⟩

/-- Upper bound on the number of terms in `dtToDNF T`: at most `2 ^ T.depth`. -/
theorem dtToDNF_length_le {n : Nat} (T : DT n Bool) :
    (dtToDNF T).length ≤ 2 ^ T.depth := by
  induction T with
  | leaf b => cases b <;> simp [dtToDNF, DT.depth]
  | branch v lo hi ihlo ihhi =>
      simp only [dtToDNF, List.length_append, List.length_map, DT.depth]
      have hlo : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hhi : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      rw [Nat.add_comm 1, Nat.pow_succ']
      omega

/-- Compile a decision tree `T` computing `f` into a DNF of size `≤ 2 ^ T.depth`. -/
theorem exists_dnf_of_dt {n : Nat} (T : DT n Bool) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, T.eval x = f x) :
    ∃ D : DNF n, D.length ≤ 2 ^ T.depth ∧ (∀ x, DNF.eval D x = f x) ∧
      (∀ t ∈ D, t.length ≤ T.depth) :=
  ⟨dtToDNF T, dtToDNF_length_le T, fun x => by rw [dtToDNF_eval, hf x], dtToDNF_width T⟩

/-- Negating the canonical decision tree of the normalized De Morgan DNF of a CNF `C` computes
`C.eval (applyRestr ρ x)` with depth `(canonDT C.negateToDNF.normalize ρ).depth`. -/
theorem cnf_eval_applyRestr_eq_negCanonDT {n : Nat} (C : CNF n) (ρ : Restr n) (x : Fin n → Bool) :
    ((canonDT C.negateToDNF.normalize ρ).map (!·)).eval x = C.eval (applyRestr ρ x) := by
  rw [DT.eval_map, canonDT_eval, DNF.eval_normalize, CNF.eval_negateToDNF]
  cases C.eval (applyRestr ρ x) <;> rfl

/-- Restrict a clause under `ρ`: returns `none` if some literal of `c` is satisfied by `ρ`
(the clause is killed), or `some live` containing the remaining live literals of `c`. -/
def Clause.restrict {n : Nat} : Clause n → Restr n → Option (Clause n)
  | [], _ => some []
  | l :: ls, ρ =>
      match l.restrict ρ with
      | some true => none
      | some false => Clause.restrict ls ρ
      | none => (Clause.restrict ls ρ).map (l :: ·)

/-- `Clause.restrict c ρ = none` iff some literal of `c` is satisfied by `ρ`. -/
theorem Clause.restrict_none_iff {n : Nat} (c : Clause n) (ρ : Restr n) :
    Clause.restrict c ρ = none ↔ ∃ l ∈ c, l.restrict ρ = some true := by
  induction c with
  | nil => simp [Clause.restrict]
  | cons l ls ih =>
      simp only [Clause.restrict]
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · simp only [ih, List.mem_cons, exists_eq_or_imp, hl, Option.some.injEq,
              Bool.false_eq_true, false_or]
          · simp [hl]
      | none =>
          simp only [Option.map_eq_none_iff, ih, List.mem_cons, exists_eq_or_imp, hl,
            reduceCtorEq, false_or]

/-- Specification of `Clause.restrict c ρ = some live`. -/
theorem Clause.restrict_some_spec {n : Nat} (c : Clause n) (ρ : Restr n) (live : Clause n)
    (h : Clause.restrict c ρ = some live) :
    (∀ l ∈ live, l ∈ c ∧ ρ l.var = none) ∧
    (∀ l ∈ c, l.restrict ρ ≠ some true) ∧
    live.length ≤ c.length := by
  induction c generalizing live with
  | nil =>
      simp only [Clause.restrict, Option.some.injEq] at h
      subst h
      exact ⟨fun _ hm => (by cases hm), fun _ hm => (by cases hm), le_rfl⟩
  | cons l ls ih =>
      simp only [Clause.restrict] at h
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · rw [hl] at h
            rcases ih live h with ⟨hmem, hns, hlen⟩
            refine ⟨fun l' hl' => ⟨List.mem_cons_of_mem _ (hmem l' hl').1, (hmem l' hl').2⟩,
              ?_, Nat.le_trans hlen (Nat.le_succ _)⟩
            intro l' hl'
            rcases List.mem_cons.mp hl' with rfl | hrest
            · rw [hl]; intro hbad; cases hbad
            · exact hns l' hrest
          · rw [hl] at h; cases h
      | none =>
          rw [hl] at h
          cases hrest : Clause.restrict ls ρ with
          | none => rw [hrest] at h; cases h
          | some ls' =>
              rw [hrest, Option.map_some, Option.some.injEq] at h
              subst h
              rcases ih ls' hrest with ⟨hmem, hns, hlen⟩
              have hl_none : ρ l.var = none := by
                simp only [Lit.restrict] at hl
                cases hρv : ρ l.var with
                | none => rfl
                | some b => rw [hρv] at hl; cases hl
              refine ⟨?_, ?_, ?_⟩
              · intro l' hl'
                rcases List.mem_cons.mp hl' with rfl | h'
                · exact ⟨List.mem_cons_self, hl_none⟩
                · exact ⟨List.mem_cons_of_mem _ (hmem l' h').1, (hmem l' h').2⟩
              · intro l' hl'
                rcases List.mem_cons.mp hl' with rfl | h'
                · rw [hl]; intro hbad; cases hbad
                · exact hns l' h'
              · simp only [List.length_cons]; omega

/-- Evaluating a killed clause (`Clause.restrict c ρ = none`) under `applyRestr ρ x` gives `true`. -/
theorem Clause.eval_applyRestr_of_restrict_none {n : Nat} (c : Clause n) (ρ : Restr n)
    (h : Clause.restrict c ρ = none) (x : Fin n → Bool) :
    Clause.eval c (applyRestr ρ x) = true := by
  rcases (Clause.restrict_none_iff c ρ).mp h with ⟨l, hlmem, hlt⟩
  have hev : l.eval (applyRestr ρ x) = true := by
    simp only [Lit.restrict] at hlt
    cases hρ : ρ l.var with
    | none => rw [hρ] at hlt; cases hlt
    | some b =>
        rw [hρ, Option.some.injEq] at hlt
        simp only [Lit.eval, applyRestr, hρ, Option.getD_some, hlt]
  unfold Clause.eval
  exact List.any_eq_true.mpr ⟨l, hlmem, hev⟩

/-- Evaluating a non-killed clause under `applyRestr ρ x` equals evaluating its live literals. -/
theorem Clause.eval_applyRestr_of_restrict_some {n : Nat} (c : Clause n) (ρ : Restr n)
    (live : Clause n) (h : Clause.restrict c ρ = some live) (x : Fin n → Bool) :
    Clause.eval c (applyRestr ρ x) = Clause.eval live x := by
  induction c generalizing live with
  | nil => simp only [Clause.restrict, Option.some.injEq] at h; subst h; rfl
  | cons l ls ih =>
      simp only [Clause.restrict] at h
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · rw [hl] at h
            have hle : l.eval (applyRestr ρ x) = false := by
              simp only [Lit.restrict] at hl
              cases hρ : ρ l.var with
              | none => rw [hρ] at hl; cases hl
              | some c =>
                  rw [hρ, Option.some.injEq] at hl
                  simp only [Lit.eval, applyRestr, hρ, Option.getD_some, hl]
            simp only [Clause.eval, List.any_cons, hle, Bool.false_or]
            exact ih live h
          · rw [hl] at h; cases h
      | none =>
          rw [hl] at h
          cases hrest : Clause.restrict ls ρ with
          | none => rw [hrest] at h; cases h
          | some ls' =>
              rw [hrest, Option.map_some, Option.some.injEq] at h
              subst h
              have hρ : ρ l.var = none := by
                simp only [Lit.restrict] at hl
                cases hρv : ρ l.var with
                | none => rfl
                | some c => rw [hρv] at hl; cases hl
              have hle : l.eval (applyRestr ρ x) = l.eval x := by
                simp only [Lit.eval, applyRestr, hρ, Option.getD_none]
              simp only [Clause.eval, List.any_cons, hle]
              exact congrArg (l.eval x || ·) (ih ls' hrest)

/-- Restrict a CNF formula under `ρ` by keeping and simplifying all non-killed clauses. -/
def CNF.restrict {n : Nat} (C : CNF n) (ρ : Restr n) : CNF n :=
  C.filterMap (fun c => Clause.restrict c ρ)

/-- Evaluating `CNF.restrict C ρ` on `x` equals evaluating `C` on `applyRestr ρ x`. -/
theorem CNF.eval_restrict {n : Nat} (C : CNF n) (ρ : Restr n) (x : Fin n → Bool) :
    CNF.eval (CNF.restrict C ρ) x = CNF.eval C (applyRestr ρ x) := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
      unfold CNF.restrict
      rw [List.filterMap_cons,
        show CNF.eval (c :: cs) (applyRestr ρ x) =
          (Clause.eval c (applyRestr ρ x) && CNF.eval cs (applyRestr ρ x)) from rfl]
      cases hres : Clause.restrict c ρ with
      | none =>
          simp only [Clause.eval_applyRestr_of_restrict_none c ρ hres x, Bool.true_and]
          exact ih
      | some live =>
          rw [show CNF.eval (live :: List.filterMap (fun c => Clause.restrict c ρ) cs) x =
              (Clause.eval live x && CNF.eval (CNF.restrict cs ρ) x) from rfl,
            Clause.eval_applyRestr_of_restrict_some c ρ live hres x]
          exact congrArg (Clause.eval live x && ·) ih

/-- Boolean check whether a clause contains complementary literals `l` and `l.negate`. -/
def Clause.hasCompLits {n : Nat} (c : Clause n) : Bool :=
  c.any (fun l => c.any (fun l' => decide (l' = l.negate)))

/-- A clause containing complementary literals evaluates to `true` under every assignment. -/
theorem Clause.eval_eq_true_of_hasCompLits {n : Nat} {c : Clause n}
    (hc : Clause.hasCompLits c = true) (x : Fin n → Bool) : Clause.eval c x = true := by
  rcases List.any_eq_true.mp hc with ⟨l, hl, h2⟩
  rcases List.any_eq_true.mp h2 with ⟨l', hl', heq⟩
  have hln : l' = l.negate := of_decide_eq_true heq
  subst hln
  unfold Clause.eval
  apply List.any_eq_true.mpr
  cases hv : l.eval x
  · exact ⟨l.negate, hl', by simp [hv]⟩
  · exact ⟨l, hl, hv⟩

/-- Drop tautological clauses containing complementary literals from a CNF. -/
def CNF.dropTautologies {n : Nat} (C : CNF n) : CNF n :=
  C.filter (fun c => !(Clause.hasCompLits c))

/-- `CNF.dropTautologies C` preserves evaluation, length upper bound, and non-tautologicality. -/
theorem CNF.dropTautologies_spec {n : Nat} (C : CNF n) :
    (∀ x, CNF.eval (CNF.dropTautologies C) x = CNF.eval C x) ∧
    (CNF.dropTautologies C).length ≤ C.length ∧
    (∀ c ∈ CNF.dropTautologies C, Clause.hasCompLits c = false ∧ c ∈ C) := by
  refine ⟨fun x => ?_, List.length_filter_le _ _, fun c hc => ?_⟩
  · induction C with
    | nil => rfl
    | cons c cs ih =>
        dsimp only [CNF.dropTautologies]
        rw [List.filter_cons,
          show CNF.eval (c :: cs) x = (Clause.eval c x && CNF.eval cs x) from rfl]
        cases hcc : Clause.hasCompLits c
        · simp only [Bool.not_false, ↓reduceIte]
          rw [show CNF.eval (c :: List.filter (fun c => !(Clause.hasCompLits c)) cs) x =
              (Clause.eval c x && CNF.eval (CNF.dropTautologies cs) x) from rfl]
          exact congrArg (Clause.eval c x && ·) ih
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Clause.eval_eq_true_of_hasCompLits hcc x, Bool.true_and]
          exact ih
  · simp only [CNF.dropTautologies, List.mem_filter, Bool.not_eq_true'] at hc
    exact ⟨hc.2, hc.1⟩

/-- If `Term.restrict t ρ = some lits`, then `List.Sublist lits t`. -/
theorem Term.sublist_of_restrict_some {n : Nat} {t : Term n} {ρ : Restr n} {lits : Term n}
    (h : Term.restrict t ρ = some lits) : List.Sublist lits t := by
  induction t generalizing lits with
  | nil =>
      simp only [Term.restrict, Option.some.injEq] at h
      subst h; exact List.Sublist.slnil
  | cons l ls ih =>
      simp only [Term.restrict] at h
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · rw [hl] at h; cases h
          · rw [hl] at h; exact List.Sublist.cons l (ih h)
      | none =>
          rw [hl] at h
          cases hrest : Term.restrict ls ρ with
          | none => rw [hrest] at h; cases h
          | some ls' =>
              rw [hrest, Option.map_some, Option.some.injEq] at h
              subst h; exact List.Sublist.cons_cons l (ih hrest)

/-- Computable extraction of sorted 0-based position indices of `l` inside `t`. -/
def extractSublistPos {α : Type*} [DecidableEq α] : List α → List α → Nat → Option (List Nat)
  | [], _, _ => some []
  | _ :: _, [], _ => none
  | a :: as, b :: bs, idx =>
      if a = b then
        (extractSublistPos as bs (idx + 1)).map (idx :: ·)
      else
        extractSublistPos (a :: as) bs (idx + 1)

/-- If `List.Sublist l t`, then `extractSublistPos l t idx` succeeds with length `l.length`,
strictly increasing indices in `[idx, idx + t.length)`, and exact `filterMap` recovery. -/
theorem extractSublistPos_spec {α : Type*} [DecidableEq α] :
    ∀ {l t : List α} (idx : Nat), List.Sublist l t →
      ∃ ps : List Nat, extractSublistPos l t idx = some ps ∧
        ps.length = l.length ∧
        (∀ j ∈ ps, idx ≤ j ∧ j < idx + t.length) ∧
        ps.Pairwise (· < ·) ∧
        ps.filterMap (fun j => t[j - idx]?) = l
  | [], t, idx, _ => ⟨[], by simp [extractSublistPos], rfl, fun _ hm => (by cases hm),
      List.Pairwise.nil, rfl⟩
  | a :: as, [], idx, hsub => by cases hsub
  | a :: as, b :: bs, idx, hsub => by
      by_cases hab : a = b
      · subst hab
        have htail : List.Sublist as bs := by
          cases hsub with
          | cons _ h => exact (List.sublist_cons_self a as).trans h
          | cons_cons _ h => exact h
        rcases extractSublistPos_spec (idx + 1) htail with ⟨ps, hrec, hlen, hbd, hpw, hfm⟩
        refine ⟨idx :: ps, ?_, ?_, ?_, ?_, ?_⟩
        · simp [extractSublistPos, hrec]
        · simp [hlen]
        · intro j hj
          simp only [List.mem_cons] at hj
          simp only [List.length_cons]
          rcases hj with rfl | hj'
          · omega
          · have := hbd j hj'; omega
        · exact List.Pairwise.cons (fun j hj => (hbd j hj).1) hpw
        · have hcongr : ps.filterMap (fun j => let l := a :: bs; l[j - idx]?) =
              ps.filterMap (fun j => bs[j - (idx + 1)]?) := by
            apply List.filterMap_congr
            intro j hj
            have hjlo : idx + 1 ≤ j := (hbd j hj).1
            rw [show j - idx = (j - (idx + 1)) + 1 by omega]
            rfl
          simp only [List.filterMap_cons, show idx - idx = 0 by omega]
          change Option.elim (some a)
              (ps.filterMap fun j => let l := a :: bs; l[j - idx]?)
              (fun b => b :: (ps.filterMap fun j => let l := a :: bs; l[j - idx]?)) = a :: as
          rw [hcongr, hfm]
          rfl
      · have htail : List.Sublist (a :: as) bs := by
          cases hsub with
          | cons _ h => exact h
          | cons_cons => exact absurd rfl hab
        rcases extractSublistPos_spec (idx + 1) htail with ⟨ps, hrec, hlen, hbd, hpw, hfm⟩
        refine ⟨ps, ?_, hlen, ?_, hpw, ?_⟩
        · simp [extractSublistPos, hab, hrec]
        · intro j hj; have := hbd j hj; simp only [List.length_cons]; omega
        · have hcongr : ps.filterMap (fun j => let l := b :: bs; l[j - idx]?) =
              ps.filterMap (fun j => bs[j - (idx + 1)]?) := by
            apply List.filterMap_congr
            intro j hj
            have hjlo : idx + 1 ≤ j := (hbd j hj).1
            rw [show j - idx = (j - (idx + 1)) + 1 by omega]
            rfl
          exact hcongr.trans hfm

private theorem list_eq_of_perm_pairwise_le {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, List.Perm l₁ l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: as, b :: bs, hp, h1, h2 => by
      have ha1 : ∀ x ∈ as, a ≤ x := (List.pairwise_cons.mp h1).1
      have hb1 : ∀ x ∈ bs, b ≤ x := (List.pairwise_cons.mp h2).1
      have ha_in : a ∈ b :: bs := hp.mem_iff.mp List.mem_cons_self
      have hb_in : b ∈ a :: as := hp.mem_iff.mpr List.mem_cons_self
      have hab : a = b := by
        rcases List.mem_cons.mp ha_in with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_in with hba | hb'
          · exact hba.symm
          · exact le_antisymm (ha1 b hb') (hb1 a ha')
      subst hab
      congr 1
      exact list_eq_of_perm_pairwise_le hp.cons_inv (List.pairwise_cons.mp h1).2
        (List.pairwise_cons.mp h2).2

private theorem finset_sort_toFinset_of_pairwise {r : Nat} (ps : List (Fin r))
    (hp : ps.Pairwise (· < ·)) : ps.toFinset.sort (· ≤ ·) = ps := by
  have hnd : ps.Nodup := hp.nodup
  refine list_eq_of_perm_pairwise_le ?_ (Finset.pairwise_sort _ _) (hp.imp (fun h => le_of_lt h))
  exact (Finset.sort_perm_toList (r := (· ≤ ·)) ps.toFinset).trans
    ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr (fun x => by
      simp [Finset.mem_toList, List.mem_toFinset]))

/-- Proof-free computable encoding of sorted position indices of `l` inside `t` as `Finset (Fin r)`. -/
def sublistToFinset {α : Type*} [DecidableEq α] (r : Nat) (l t : List α) : Finset (Fin r) :=
  ((extractSublistPos l t 0).getD []).filterMap
    (fun j => if h : j < r then some (⟨j, h⟩ : Fin r) else none) |>.toFinset

/-- Whenever `List.Sublist l t` and `t.length ≤ r`, `sublistToFinset r l t` has card `l.length`
and decodes back to `l` identically. -/
theorem sublistToFinset_spec {α : Type*} [DecidableEq α] (r : Nat) (l t : List α)
    (ht : t.length ≤ r) (h : List.Sublist l t) :
    (sublistToFinset r l t).card = l.length ∧
      ((sublistToFinset r l t).sort (· ≤ ·)).filterMap (fun j : Fin r => t[j.val]?) = l := by
  rcases extractSublistPos_spec 0 h with ⟨ps, hrec, hlen, hbd, hpw, hfm⟩
  have hlt_r : ∀ j ∈ ps, j < r := fun j hj => by have := (hbd j hj).2; omega
  let fps : List (Fin r) := ps.pmap (fun j hj => (⟨j, hj⟩ : Fin r)) hlt_r
  have hflt_eq :
      ((extractSublistPos l t 0).getD []).filterMap
        (fun j => if h : j < r then some (⟨j, h⟩ : Fin r) else none) = fps := by
    rw [hrec, Option.getD_some]
    clear hrec hlen hbd hpw hfm
    induction ps with
    | nil => rfl
    | cons x xs ih =>
        have hx : x < r := hlt_r x List.mem_cons_self
        simp only [List.filterMap_cons, hx, ↓reduceDIte]
        congr 1
        exact ih (fun j hj => hlt_r j (List.mem_cons_of_mem _ hj))
  have hp : fps.Pairwise (· < ·) := by
    rw [List.pairwise_pmap]
    exact hpw.imp (fun {a b} hab _ _ => hab)
  have hnd : fps.Nodup := hp.nodup
  have hsort : (sublistToFinset r l t).sort (· ≤ ·) = fps := by
    unfold sublistToFinset
    rw [hflt_eq]
    exact finset_sort_toFinset_of_pairwise fps hp
  refine ⟨?_, ?_⟩
  · unfold sublistToFinset
    rw [hflt_eq, List.toFinset_card_of_nodup hnd, List.length_pmap, hlen]
  · rw [hsort]
    have hpm : ∀ (xs : List Nat) (hxs : ∀ j ∈ xs, j < r),
        (xs.pmap (fun j hj => (⟨j, hj⟩ : Fin r)) hxs).filterMap (fun j : Fin r => t[j.val]?) =
          xs.filterMap (fun j => t[j - 0]?) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x xs' ih =>
          simp only [List.pmap, List.filterMap_cons]
          rw [show x - 0 = x by omega]
          cases hopt : t[x]? with
          | none =>
              simp only
              exact ih (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
          | some v =>
              simp only
              exact congrArg (v :: ·) (ih (fun j hj => hxs j (List.mem_cons_of_mem _ hj)))
    rw [hpm ps hlt_r, hfm]

/-! ## Section 2: Prefix-Free `BeameCode` and `3 * card ≤ (3 * r)^d` -/

/-- Auxiliary inductive code space for Beame's fixed-`l`-star switching lemma of depth `rem`. -/
inductive BeameCode (r : Nat) : Nat → Type
  | last {rem : Nat} (S : { S : Finset (Fin r) // S.card = rem + 1 }) : BeameCode r (rem + 1)
  | step {rem : Nat} (k : Fin rem)
      (S : { S : Finset (Fin r) // S.card = k.val + 1 })
      (mask : { f : Fin (k.val + 1) → Bool // ∃ j : Fin (k.val + 1), f j = false })
      (rest : BeameCode r (rem - k.val)) : BeameCode r (rem + 1)

private def beameCodeEquivZero (r : Nat) : BeameCode r 0 ≃ Empty where
  toFun c := nomatch c
  invFun e := Empty.elim e
  left_inv c := nomatch c
  right_inv e := Empty.elim e

private def beameCodeEquivSucc (r rem : Nat) :
    BeameCode r (rem + 1) ≃
      { S : Finset (Fin r) // S.card = rem + 1 } ⊕
        Σ k : Fin rem,
          { S : Finset (Fin r) // S.card = k.val + 1 } ×
          { f : Fin (k.val + 1) → Bool // ∃ j : Fin (k.val + 1), f j = false } ×
          BeameCode r (rem - k.val) where
  toFun
    | .last S => Sum.inl S
    | .step k S mask rest => Sum.inr ⟨k, S, mask, rest⟩
  invFun
    | Sum.inl S => .last S
    | Sum.inr ⟨k, S, mask, rest⟩ => .step k S mask rest
  left_inv c := by cases c <;> rfl
  right_inv p := by rcases p with S | ⟨k, S, mask, rest⟩ <;> rfl

/-- `BeameCode r rem` is finite for every `r` and `rem`. -/
instance instFintypeBeameCode (r rem : Nat) : Fintype (BeameCode r rem) :=
  match rem with
  | 0 => Fintype.ofEquiv Empty (beameCodeEquivZero r).symm
  | rem + 1 =>
      let _ : ∀ k : Fin rem, Fintype (BeameCode r (rem - k.val)) :=
        fun k => instFintypeBeameCode r (rem - k.val)
      Fintype.ofEquiv _ (beameCodeEquivSucc r rem).symm
termination_by rem
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- Exact cardinality of `{ S : Finset (Fin r) // S.card = k }`. -/
theorem card_finset_card_eq (r k : Nat) :
    Fintype.card { S : Finset (Fin r) // S.card = k } = Nat.choose r k := by
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin r)).powersetCard k)
    (fun S => by simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and])]
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of non-all-true Boolean vectors `Fin k → Bool`: `2 ^ k - 1`. -/
theorem card_nonAllTrue (k : Nat) :
    Fintype.card { f : Fin k → Bool // ∃ j : Fin k, f j = false } = 2 ^ k - 1 := by
  let allT : Fin k → Bool := fun _ => true
  have hcompl : { f : Fin k → Bool // ∃ j : Fin k, f j = false } ≃
      { f : Fin k → Bool // ¬ (f = allT) } :=
    ⟨fun x => ⟨x.1, fun he => by
        obtain ⟨j, hj⟩ := x.2
        have := congrFun he j
        simp only [allT] at this
        rw [hj] at this
        cases this⟩,
     fun x => ⟨x.1, Classical.byContradiction fun hno =>
       x.2 (funext fun j => by
         cases hfj : x.1 j
         · exact absurd ⟨j, hfj⟩ hno
         · rfl)⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr hcompl, Fintype.card_subtype_compl]
  have hu : Fintype.card { f : Fin k → Bool // f = allT } = 1 := by
    have heq : { f : Fin k → Bool // f = allT } ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨allT, rfl⟩, fun x => by ext1; exact x.2.symm, fun _ => rfl⟩
    rw [Fintype.card_congr heq, Fintype.card_unit]
  rw [hu, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- Exact recurrence for `Fintype.card (BeameCode r (rem + 1))`. -/
theorem card_beameCode_succ (r rem : Nat) :
    Fintype.card (BeameCode r (rem + 1)) =
      Nat.choose r (rem + 1) +
        ∑ k : Fin rem,
          Nat.choose r (k.val + 1) * (2 ^ (k.val + 1) - 1) *
            Fintype.card (BeameCode r (rem - k.val)) := by
  let _ : ∀ k : Fin rem, Fintype (BeameCode r (rem - k.val)) :=
    fun k => instFintypeBeameCode r (rem - k.val)
  rw [Fintype.card_congr (beameCodeEquivSucc r rem), Fintype.card_sum, card_finset_card_eq,
    Fintype.card_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.card_prod, Fintype.card_prod, card_finset_card_eq, card_nonAllTrue, mul_assoc]

private theorem two_mul_pow_sub_one_le_three_mul_fact :
    ∀ k : Nat, 2 ≤ k → 2 * (2 ^ k - 1) ≤ 3 * Nat.factorial k
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | 3, _ => by decide
  | k + 4, _ => by
      have ih := two_mul_pow_sub_one_le_three_mul_fact (k + 3) (by omega)
      have hpow : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by rw [pow_succ']
      have hfac : Nat.factorial (k + 4) = (k + 4) * Nat.factorial (k + 3) :=
        Nat.factorial_succ (k + 3)
      have hpos2 : 1 ≤ 2 ^ (k + 3) := Nat.one_le_two_pow
      have hposf : 1 ≤ Nat.factorial (k + 3) := Nat.factorial_pos _
      have h1 : 2 * (2 ^ (k + 4) - 1) ≤ 4 * (2 ^ (k + 3) - 1) + 2 := by omega
      have h2 : 4 * (2 ^ (k + 3) - 1) + 2 ≤ 6 * Nat.factorial (k + 3) + 2 := by omega
      have h3 : 6 * Nat.factorial (k + 3) + 2 ≤ 3 * ((k + 4) * Nat.factorial (k + 3)) := by
        nlinarith
      omega

private theorem choose_mul_fact_le_pow (r k : Nat) :
    Nat.choose r k * Nat.factorial k ≤ r ^ k := by
  calc Nat.choose r k * Nat.factorial k
      = Nat.factorial k * Nat.choose r k := mul_comm _ _
    _ = Nat.descFactorial r k := (Nat.descFactorial_eq_factorial_mul_choose r k).symm
    _ ≤ r ^ k := Nat.descFactorial_le_pow r k

private theorem two_mul_choose_le_pow (r m : Nat) (hm : 2 ≤ m) :
    2 * Nat.choose r m ≤ r ^ m := by
  have hcf := choose_mul_fact_le_pow r m
  have hfac : 2 ≤ Nat.factorial m := le_trans (by decide) (Nat.factorial_le hm)
  calc 2 * Nat.choose r m = Nat.choose r m * 2 := mul_comm _ _
    _ ≤ Nat.choose r m * Nat.factorial m := Nat.mul_le_mul_left _ hfac
    _ ≤ r ^ m := hcf

private theorem sum_three_pow_succ_le :
    ∀ m : Nat, 2 ≤ m →
      2 * (∑ j ∈ Finset.Ico 2 m, 3 ^ (m - j + 1)) + 9 ≤ 3 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp
  | m + 3, _ => by
      have ih := sum_three_pow_succ_le (m + 2) (by omega)
      have hsplit : Finset.Ico 2 (m + 3) = insert (m + 2) (Finset.Ico 2 (m + 2)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m + 2 ∉ Finset.Ico 2 (m + 2) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hcong : ∑ j ∈ Finset.Ico 2 (m + 2), 3 ^ (m + 3 - j + 1) =
          3 * ∑ j ∈ Finset.Ico 2 (m + 2), 3 ^ (m + 2 - j + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjlt : j < m + 2 := (Finset.mem_Ico.mp hj).2
        rw [show m + 3 - j + 1 = (m + 2 - j + 1) + 1 by omega, pow_succ']
      rw [hcong, show m + 3 - (m + 2) + 1 = 2 by omega, show m + 3 = (m + 2) + 1 by omega,
        pow_succ']
      omega

/-- **Key `BeameCode` Cardinality Upper Bound (`three_mul_card_beameCode_le`):**
For every `r ≥ 1` and `d ≥ 1`, `3 * Fintype.card (BeameCode r d) ≤ (3 * r) ^ d`. -/
theorem three_mul_card_beameCode_le (r : Nat) (_hr : 1 ≤ r) :
    ∀ d : Nat, 1 ≤ d → 3 * Fintype.card (BeameCode r d) ≤ (3 * r) ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro hd
      cases d with
      | zero => omega
      | succ rem =>
          rw [card_beameCode_succ]
          cases rem with
          | zero => simp
          | succ rem' =>
              let m := rem' + 2
              change 3 * (Nat.choose r m + ∑ k : Fin (rem' + 1),
                Nat.choose r (k.val + 1) * (2 ^ (k.val + 1) - 1) *
                  Fintype.card (BeameCode r (rem' + 1 - k.val))) ≤ (3 * r) ^ m
              have hsum_ico :
                  ∑ k : Fin (rem' + 1),
                    Nat.choose r (k.val + 1) * (2 ^ (k.val + 1) - 1) *
                      Fintype.card (BeameCode r (rem' + 1 - k.val)) =
                  ∑ j ∈ Finset.Ico 1 m,
                    Nat.choose r j * (2 ^ j - 1) * Fintype.card (BeameCode r (m - j)) := by
                rw [Fin.sum_univ_eq_sum_range (fun j =>
                  Nat.choose r (j + 1) * (2 ^ (j + 1) - 1) *
                    Fintype.card (BeameCode r (rem' + 1 - j))) (rem' + 1)]
                have himg : Finset.Ico 1 m = (Finset.range (rem' + 1)).image (· + 1) := by
                  ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range, m]
                  constructor
                  · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
                  · rintro ⟨y, hy, rfl⟩; omega
                rw [himg, Finset.sum_image (fun a _ b _ hab => by omega)]
                apply Finset.sum_congr rfl
                intro j _
                simp only [m, show rem' + 2 - (j + 1) = rem' + 1 - j by omega]
              rw [hsum_ico]
              have hsplit1 : Finset.Ico 1 m = insert 1 (Finset.Ico 2 m) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert, m]; omega
              have hnot1 : 1 ∉ Finset.Ico 2 m := by simp
              rw [hsplit1, Finset.sum_insert hnot1]
              have hterm1 :
                  3 * (Nat.choose r 1 * (2 ^ 1 - 1) * Fintype.card (BeameCode r (m - 1))) ≤
                    r * (3 * r) ^ (m - 1) := by
                have ih1 := ih (m - 1) (by omega) (by omega)
                simp only [Nat.choose_one_right, pow_one]
                have hassoc : 3 * (r * (2 - 1) * Fintype.card (BeameCode r (m - 1))) =
                    r * (3 * Fintype.card (BeameCode r (m - 1))) := by ring
                rw [hassoc]
                exact Nat.mul_le_mul_left r ih1
              have htail :
                  3 * (∑ j ∈ Finset.Ico 2 m,
                    Nat.choose r j * (2 ^ j - 1) * Fintype.card (BeameCode r (m - j))) ≤
                  ∑ j ∈ Finset.Ico 2 m,
                    Nat.choose r j * (2 ^ j - 1) * (3 * r) ^ (m - j) := by
                rw [Finset.mul_sum]
                apply Finset.sum_le_sum
                intro j hj
                have hj1 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
                have hjm : j < m := (Finset.mem_Ico.mp hj).2
                have ihj := ih (m - j) (by omega) (by omega)
                calc 3 * (Nat.choose r j * (2 ^ j - 1) * Fintype.card (BeameCode r (m - j)))
                    = Nat.choose r j * (2 ^ j - 1) * (3 * Fintype.card (BeameCode r (m - j))) := by
                      ring
                  _ ≤ Nat.choose r j * (2 ^ j - 1) * (3 * r) ^ (m - j) :=
                      Nat.mul_le_mul_left _ ihj
              have htail_each : ∀ j ∈ Finset.Ico 2 m,
                  2 * (Nat.choose r j * (2 ^ j - 1) * (3 * r) ^ (m - j)) ≤
                    3 ^ (m - j + 1) * r ^ m := by
                intro j hj
                have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
                have hjm : j ≤ m := le_of_lt (Finset.mem_Ico.mp hj).2
                have h2p := two_mul_pow_sub_one_le_three_mul_fact j hj2
                have hcf := choose_mul_fact_le_pow r j
                calc 2 * (Nat.choose r j * (2 ^ j - 1) * (3 * r) ^ (m - j))
                    = Nat.choose r j * (2 * (2 ^ j - 1)) * (3 * r) ^ (m - j) := by ring
                  _ ≤ Nat.choose r j * (3 * Nat.factorial j) * (3 * r) ^ (m - j) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2p)
                  _ = 3 * (Nat.choose r j * Nat.factorial j) * (3 * r) ^ (m - j) := by ring
                  _ ≤ 3 * r ^ j * (3 * r) ^ (m - j) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcf)
                  _ = 3 ^ (m - j + 1) * r ^ m := by
                      rw [mul_pow, show 3 ^ (m - j + 1) = 3 * 3 ^ (m - j) by
                          rw [pow_succ', mul_comm]]
                      have hpow_m : r ^ j * r ^ (m - j) = r ^ m := by
                        rw [← pow_add, show j + (m - j) = m by omega]
                      calc 3 * r ^ j * (3 ^ (m - j) * r ^ (m - j))
                          = 3 * 3 ^ (m - j) * (r ^ j * r ^ (m - j)) := by ring
                        _ = 3 * 3 ^ (m - j) * r ^ m := by rw [hpow_m]
              have htail_4 :
                  4 * (∑ j ∈ Finset.Ico 2 m,
                    Nat.choose r j * (2 ^ j - 1) * (3 * r) ^ (m - j)) ≤ (3 * r) ^ m := by
                have h1 : 2 * ∑ j ∈ Finset.Ico 2 m,
                      Nat.choose r j * (2 ^ j - 1) * (3 * r) ^ (m - j) ≤
                    (∑ j ∈ Finset.Ico 2 m, 3 ^ (m - j + 1)) * r ^ m := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_le_sum htail_each
                have h2 : 2 * (2 * ∑ j ∈ Finset.Ico 2 m,
                      Nat.choose r j * (2 ^ j - 1) * (3 * r) ^ (m - j)) ≤
                    (2 * ∑ j ∈ Finset.Ico 2 m, 3 ^ (m - j + 1)) * r ^ m := by
                  calc 2 * (2 * ∑ j ∈ Finset.Ico 2 m, _)
                      ≤ 2 * ((∑ j ∈ Finset.Ico 2 m, 3 ^ (m - j + 1)) * r ^ m) :=
                        Nat.mul_le_mul_left 2 h1
                    _ = (2 * ∑ j ∈ Finset.Ico 2 m, 3 ^ (m - j + 1)) * r ^ m := by ring
                have h3 := sum_three_pow_succ_le m (by omega)
                have h4 : (2 * ∑ j ∈ Finset.Ico 2 m, 3 ^ (m - j + 1)) * r ^ m ≤
                    3 ^ m * r ^ m := Nat.mul_le_mul_right _ (by omega)
                rw [← mul_pow] at h4
                omega
              have hpow3 : 9 ≤ 3 ^ m := by
                calc 9 = 3 ^ 2 := by decide
                  _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
              have hhead : 12 * (3 * Nat.choose r m) ≤ 2 * (3 * r) ^ m := by
                have hcm := two_mul_choose_le_pow r m (by omega)
                calc 12 * (3 * Nat.choose r m) = 18 * (2 * Nat.choose r m) := by ring
                  _ ≤ 18 * r ^ m := Nat.mul_le_mul_left 18 hcm
                  _ = 2 * (9 * r ^ m) := by ring
                  _ ≤ 2 * (3 ^ m * r ^ m) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpow3)
                  _ = 2 * (3 * r) ^ m := by rw [mul_pow]
              have hk1 : 12 * (3 * (Nat.choose r 1 * (2 ^ 1 - 1) *
                  Fintype.card (BeameCode r (m - 1)))) ≤ 4 * (3 * r) ^ m := by
                have h3r : 3 * (r * (3 * r) ^ (m - 1)) = (3 * r) ^ m := by
                  have hmp : (3 * r) ^ ((m - 1) + 1) = (3 * r) ^ (m - 1) * (3 * r) := pow_succ _ _
                  rw [show m - 1 + 1 = m by omega] at hmp
                  rw [hmp]; ring
                calc 12 * (3 * (Nat.choose r 1 * (2 ^ 1 - 1) *
                      Fintype.card (BeameCode r (m - 1))))
                    ≤ 12 * (r * (3 * r) ^ (m - 1)) := Nat.mul_le_mul_left 12 hterm1
                  _ = 4 * (3 * (r * (3 * r) ^ (m - 1))) := by ring
                  _ = 4 * (3 * r) ^ m := by rw [h3r]
              have hkt : 12 * (3 * ∑ j ∈ Finset.Ico 2 m,
                  Nat.choose r j * (2 ^ j - 1) * Fintype.card (BeameCode r (m - j))) ≤
                  3 * (3 * r) ^ m := by
                calc 12 * (3 * ∑ j ∈ Finset.Ico 2 m, _)
                    ≤ 12 * ∑ j ∈ Finset.Ico 2 m,
                        Nat.choose r j * (2 ^ j - 1) * (3 * r) ^ (m - j) :=
                      Nat.mul_le_mul_left 12 htail
                  _ = 3 * (4 * ∑ j ∈ Finset.Ico 2 m, _) := by ring
                  _ ≤ 3 * (3 * r) ^ m := Nat.mul_le_mul_left 3 htail_4
              omega

/-! ## Section 3: Truncated Razborov Trace, Encoding, and Decoding -/

/-- A truncated `d`-variable witness trace extracted from a deep path of `canonDT F ρ`. -/
inductive BeameTrace (n : Nat) : Type
  | last (t : Term n) (pref : List (Lit n))
  | step (t : Term n) (lits : List (Lit n)) (beta : List (Lit n × Bool))
      (rest : BeameTrace n)
  deriving DecidableEq, Repr

/-- Variable list queried along a `BeameTrace` in execution order. -/
def BeameTrace.vars {n : Nat} : BeameTrace n → List (Fin n)
  | .last _ pref => pref.map Lit.var
  | .step _ lits _ rest => lits.map Lit.var ++ rest.vars

/-- Satisfying assignment `σ_tr` for all literals queried along a `BeameTrace`. -/
def BeameTrace.satAssign {n : Nat} : BeameTrace n → List (Fin n × Bool)
  | .last _ pref => pref.map (fun l => (l.var, l.satVal))
  | .step _ lits _ rest => lits.map (fun l => (l.var, l.satVal)) ++ rest.satAssign

/-- `BeameTrace.satAssign` has the exact same variable list as `BeameTrace.vars`. -/
theorem BeameTrace.satAssign_map_fst {n : Nat} (tr : BeameTrace n) :
    (tr.satAssign).map Prod.fst = tr.vars := by
  induction tr with
  | last t pref => simp [BeameTrace.satAssign, BeameTrace.vars, List.map_map, Function.comp_def]
  | step t lits beta rest ih =>
      simp [BeameTrace.satAssign, BeameTrace.vars, List.map_map, Function.comp_def, ih]

/-- Inductive validity predicate for a `BeameTrace` of remaining length `rem`. -/
def BeameTrace.Valid {n : Nat} (F : DNF n) : Restr n → Nat → BeameTrace n → Prop
  | ρ, rem, .last t pref =>
      ∃ lits : Term n, firstLiveTerm F ρ = some (t, lits) ∧
        1 ≤ rem ∧ rem ≤ lits.length ∧ pref = lits.take rem
  | ρ, rem, .step t lits beta rest =>
      firstLiveTerm F ρ = some (t, lits) ∧
        1 ≤ lits.length ∧ lits.length < rem ∧
        beta.map Prod.fst = lits ∧ (∃ p ∈ beta, p.2 ≠ p.1.satVal) ∧
        BeameTrace.Valid F (setVars ρ (beta.map (fun p => (p.1.var, p.2))))
          (rem - lits.length) rest

/-- Every variable in a valid `BeameTrace` is live in `ρ`, variables are pairwise distinct, and
the total variable count is exactly `rem`. -/
theorem BeameTrace.valid_vars_spec {n k : Nat} {F : DNF n} (hF : F.IsKDNF k) :
    ∀ {ρ : Restr n} {rem : Nat} {tr : BeameTrace n}, BeameTrace.Valid F ρ rem tr →
      tr.vars.Nodup ∧ (∀ v ∈ tr.vars, ρ v = none) ∧ tr.vars.length = rem := by
  intro ρ rem tr
  induction tr generalizing ρ rem with
  | last t pref =>
      rintro ⟨lits, hflt, _, hlen, rfl⟩
      have hspec := firstLiveTerm_spec F ρ t lits hflt
      have hts := Term.restrict_some_spec t ρ lits hspec.2
      have hcl : Term.IsClean lits := hts.2.2.2 (hF t hspec.1).2
      have hsub : List.Sublist (lits.take rem) lits := List.take_sublist rem lits
      refine ⟨?_, ?_, ?_⟩
      · exact hcl.sublist (hsub.map Lit.var)
      · intro v hv
        simp only [BeameTrace.vars, List.mem_map] at hv
        rcases hv with ⟨l, hl, rfl⟩
        exact (hts.1 l (hsub.mem hl)).2
      · simp [BeameTrace.vars, List.length_map, List.length_take, Nat.min_eq_left hlen]
  | step t lits beta rest ih =>
      rintro ⟨hflt, _, hlt, hbeta, _, hrest⟩
      have hspec := firstLiveTerm_spec F ρ t lits hflt
      have hts := Term.restrict_some_spec t ρ lits hspec.2
      have hcl : Term.IsClean lits := hts.2.2.2 (hF t hspec.1).2
      let xs := beta.map (fun p => (p.1.var, p.2))
      have hxs_fst : xs.map Prod.fst = lits.map Lit.var := by
        simp [xs, List.map_map, ← hbeta]
      rcases ih hrest with ⟨hnd_r, hnone_r, hlen_r⟩
      have hdisj : ∀ v ∈ lits.map Lit.var, v ∉ rest.vars := by
        intro v hv hvr
        have hsn : setVars ρ xs v = none := hnone_r v hvr
        have hvin : v ∈ xs.map Prod.fst := hxs_fst ▸ hv
        rcases List.mem_map.mp hvin with ⟨p, hp, rfl⟩
        have hsome := setVars_apply_of_mem_nodup ρ xs (hxs_fst ▸ hcl) hp
        rw [hsome] at hsn; cases hsn
      refine ⟨?_, ?_, ?_⟩
      · simp only [BeameTrace.vars]
        exact List.nodup_append.mpr ⟨hcl, hnd_r, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
      · intro v hv
        simp only [BeameTrace.vars, List.mem_append] at hv
        rcases hv with hv1 | hv2
        · rcases List.mem_map.mp hv1 with ⟨l, hl, rfl⟩
          exact (hts.1 l hl).2
        · have hnot : v ∉ xs.map Prod.fst := by
            rw [hxs_fst]; intro hm; exact hdisj v hm hv2
          have hsn := hnone_r v hv2
          rwa [setVars_apply_of_not_mem ρ xs v hnot] at hsn
      · simp only [BeameTrace.vars, List.length_append, List.length_map, hlen_r]
        omega

/-- Fuel-indexed extraction of a `rem`-variable `BeameTrace`. -/
def extractBeameTraceFuel {n : Nat} (F : DNF n) (ρ : Restr n) (rem : Nat) :
    Nat → Option (BeameTrace n)
  | 0 => none
  | fuel + 1 =>
      if rem = 0 then none
      else
        match firstLiveTerm F ρ with
        | none => none
        | some (_, []) => none
        | some (t, l :: ls) =>
            let lits := l :: ls
            if rem ≤ lits.length then
              some (.last t (lits.take rem))
            else
              match findDeepBranch F ρ fuel (rem - 1 - lits.length) lits with
              | none => none
              | some beta =>
                  let ρ' := setVars ρ (beta.map (fun p => (p.1.var, p.2)))
                  match extractBeameTraceFuel F ρ' (rem - lits.length) fuel with
                  | none => none
                  | some rest => some (.step t lits beta rest)

private theorem stars_setVars_lt_of_live {n : Nat} (ρ : Restr n) (v : Fin n) (vs : List (Fin n))
    (hv : ρ v = none) (vals : List (Fin n × Bool)) (hvals : vals.map Prod.fst = v :: vs) :
    stars (setVars ρ vals) < stars ρ := by
  cases vals with
  | nil => cases hvals
  | cons p ps =>
      simp only [List.map_cons, List.cons.injEq] at hvals
      rcases hvals with ⟨rfl, _⟩
      have h1 : stars (Function.update ρ p.1 (some p.2)) + 1 = stars ρ :=
        stars_update_some_of_none ρ p.1 p.2 hv
      have h2 : stars (setVars (Function.update ρ p.1 (some p.2)) ps) ≤
          stars (Function.update ρ p.1 (some p.2)) := by
        have hmono : ∀ (r : Restr n) (qs : List (Fin n × Bool)),
            liveVars (setVars r qs) ⊆ liveVars r := by
          intro r qs
          induction qs generalizing r with
          | nil => exact Finset.Subset.refl _
          | cons q qs' ihq =>
              intro i hi
              have hi' := ihq (Function.update r q.1 (some q.2)) hi
              simp only [liveVars, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
              by_cases hiq : i = q.1
              · subst hiq; simp [Function.update_self] at hi'
              · rwa [Function.update_of_ne hiq] at hi'
        exact Finset.card_le_card (hmono _ _)
      simp only [setVars_cons]
      omega

/-- Soundness and completeness of `extractBeameTraceFuel`. -/
theorem extractBeameTraceFuel_spec {n k : Nat} {F : DNF n} (hF : F.IsKDNF k) :
    ∀ (fuel rem : Nat) (ρ : Restr n), stars ρ + 1 ≤ fuel → 1 ≤ rem →
      rem - 1 < (canonDTFuel F ρ fuel).depth →
      ∃ tr : BeameTrace n, extractBeameTraceFuel F ρ rem fuel = some tr ∧
        BeameTrace.Valid F ρ rem tr := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
      intro rem ρ hfuel hrem hdep
      simp only [extractBeameTraceFuel, show rem ≠ 0 by omega, ↓reduceIte]
      simp only [canonDTFuel] at hdep
      cases hflt : firstLiveTerm F ρ with
      | none => rw [hflt] at hdep; simp [DT.depth] at hdep
      | some pair =>
          rcases pair with ⟨t, lits⟩
          rw [hflt] at hdep
          cases lits with
          | nil => simp [DT.depth] at hdep
          | cons l ls =>
              dsimp only at hdep ⊢
              by_cases hle : rem ≤ (l :: ls).length
              · simp only [hle, ↓reduceIte]
                exact ⟨.last t ((l :: ls).take rem), rfl, l :: ls, hflt, hrem, hle, rfl⟩
              · simp only [hle, ↓reduceIte]
                have htarget : (l :: ls).length + (rem - 1 - (l :: ls).length) <
                    (branchAll ((l :: ls).map Lit.var)
                      (fun ρ' => canonDTFuel F ρ' fuel) ρ).depth := by omega
                have hbr := (findDeepBranch_spec F ρ fuel (rem - 1 - (l :: ls).length)
                  (l :: ls)).2 htarget
                cases hfb : findDeepBranch F ρ fuel (rem - 1 - (l :: ls).length) (l :: ls) with
                | none => rw [hfb] at hbr; cases hbr
                | some beta =>
                    dsimp only
                    rcases (findDeepBranch_spec F ρ fuel (rem - 1 - (l :: ls).length)
                      (l :: ls)).1 beta hfb with ⟨hmap, hdep'⟩
                    have hspec := firstLiveTerm_spec F ρ t (l :: ls) hflt
                    have hts := Term.restrict_some_spec t ρ (l :: ls) hspec.2
                    have hcl : Term.IsClean (l :: ls) := hts.2.2.2 (hF t hspec.1).2
                    have hl_none : ρ l.var = none := (hts.1 l List.mem_cons_self).2
                    let xs := beta.map (fun p => (p.1.var, p.2))
                    have hxs_fst : xs.map Prod.fst = l.var :: ls.map Lit.var := by
                      have : xs.map Prod.fst = (beta.map Prod.fst).map Lit.var := by
                        simp [xs, List.map_map]
                      rw [this, hmap, List.map_cons]
                    have hlt_st := stars_setVars_lt_of_live ρ l.var (ls.map Lit.var) hl_none
                      xs hxs_fst
                    have hrem' : 1 ≤ rem - (l :: ls).length := by omega
                    have hdep'' : (rem - (l :: ls).length) - 1 <
                        (canonDTFuel F (setVars ρ xs) fuel).depth := by
                      rw [show (rem - (l :: ls).length) - 1 = rem - 1 - (l :: ls).length by omega]
                      exact hdep'
                    rcases ih (rem - (l :: ls).length) (setVars ρ xs) (by omega) hrem' hdep'' with
                      ⟨rest, hrec, hval_r⟩
                    rw [hrec]
                    have hnot_all_sat : ∃ p ∈ beta, p.2 ≠ p.1.satVal := by
                      by_contra hno
                      push Not at hno
                      have hnone_xs : ∀ p ∈ xs, ρ p.1 = none := by
                        intro p hp
                        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
                        have hqm : q.1 ∈ l :: ls := hmap ▸ List.mem_map_of_mem hq
                        exact (hts.1 q.1 hqm).2
                      have hext : Restr.Extends ρ (setVars ρ xs) :=
                        Restr.extends_setVars_of_none ρ xs hnone_xs
                      have hsat : ∀ lt ∈ l :: ls, setVars ρ xs lt.var = some lt.satVal := by
                        intro lt hlt_m
                        have hlit' : lt ∈ beta.map Prod.fst := hmap ▸ hlt_m
                        rcases List.mem_map.mp hlit' with ⟨q, hq, rfl⟩
                        have hqeq : q.2 = q.1.satVal := hno q hq
                        have hnd_xs : (xs.map Prod.fst).Nodup := by rw [hxs_fst]; exact hcl
                        exact setVars_apply_of_mem_nodup ρ xs hnd_xs
                          (List.mem_map.mpr ⟨q, hq, by simp [hqeq]⟩)
                      have hflt' := firstLiveTerm_of_extends_sat F hflt hext hsat
                      have hfuel1 : 1 ≤ fuel := by omega
                      obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
                      rw [hf', canonDTFuel, hflt'] at hdep'
                      simp [DT.depth] at hdep'
                    exact ⟨.step t (l :: ls) beta rest, rfl, hflt, by simp, by omega, hmap,
                      hnot_all_sat, hval_r⟩

private def betaToMask {n : Nat} (lits : List (Lit n)) (beta : List (Lit n × Bool))
    (hmap : beta.map Prod.fst = lits) (hne : ∃ p ∈ beta, p.2 ≠ p.1.satVal) :
    { f : Fin lits.length → Bool // ∃ j : Fin lits.length, f j = false } :=
  ⟨fun j =>
      let hj : j.val < beta.length := by
        have := congrArg List.length hmap; simp only [List.length_map] at this; omega
      (beta[j.val]'hj).2 == lits[j.val].satVal,
   by
     rcases hne with ⟨p, hp, hne_p⟩
     rcases List.getElem_of_mem hp with ⟨idx, hidx, rfl⟩
     have hlen : idx < lits.length := by
       have := congrArg List.length hmap; simp only [List.length_map] at this; omega
     refine ⟨⟨idx, hlen⟩, ?_⟩
     have hfst : beta[idx].1 = lits[idx] := by
       have h1 := congrArg (fun xs : List (Lit n) => xs[idx]?) hmap
       simp only [List.getElem?_map, List.getElem?_eq_getElem hidx,
         List.getElem?_eq_getElem hlen, Option.map_some, Option.some.injEq] at h1
       exact h1
     dsimp only
     rw [hfst] at hne_p
     simp [hne_p]⟩

private theorem decodeBetaMask_eq {n : Nat} (lits : List (Lit n)) (beta : List (Lit n × Bool))
    (hmap : beta.map Prod.fst = lits) (hne : ∃ p ∈ beta, p.2 ≠ p.1.satVal) :
    (List.finRange lits.length).map (fun j =>
      (lits[j.val].var,
        if (betaToMask lits beta hmap hne).1 j then lits[j.val].satVal else !lits[j.val].satVal)) =
    beta.map (fun p => (p.1.var, p.2)) := by
  apply List.ext_getElem
  · have hlen := congrArg List.length hmap
    simp only [List.length_map, List.length_finRange] at hlen ⊢
    exact hlen.symm
  · intro i hi1 hi2
    have hlen : i < lits.length := by simp at hi1; exact hi1
    have hidx : i < beta.length := by simp at hi2; exact hi2
    have hfst : beta[i].1 = lits[i] := by
      have h1 := congrArg (fun xs : List (Lit n) => xs[i]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hidx,
        List.getElem?_eq_getElem hlen, Option.map_some, Option.some.injEq] at h1
      exact h1
    simp only [List.getElem_map, List.getElem_finRange, betaToMask, hfst]
    cases h : beta[i].2 <;> cases hs : lits[i].satVal <;> simp [h, hs]

/-- Encode a valid `BeameTrace` for a clean `r`-DNF `F` into `BeameCode r rem`. -/
def encodeBeame {n r : Nat} {F : DNF n} (hF : F.IsKDNF r) :
    (ρ : Restr n) → (rem : Nat) → (tr : BeameTrace n) → BeameTrace.Valid F ρ rem tr →
    BeameCode r rem
  | _, 0, .last _ _, hval => False.elim (by rcases hval with ⟨_, _, h1, _⟩; omega)
  | ρ, rem + 1, .last t pref, hval =>
      have hflt : firstLiveTerm F ρ = some (t, Classical.choose hval) := (Classical.choose_spec hval).1
      have hspec := firstLiveTerm_spec F ρ t _ hflt
      have ht : t.length ≤ r := (hF t hspec.1).1
      have hsub : List.Sublist pref t := by
        have h1 : pref = (Classical.choose hval).take (rem + 1) :=
          (Classical.choose_spec hval).2.2.2
        rw [h1]
        exact (List.take_sublist _ _).trans (Term.sublist_of_restrict_some hspec.2)
      have hsub_spec := sublistToFinset_spec r pref t ht hsub
      have hcard : (sublistToFinset r pref t).card = rem + 1 := by
        rw [hsub_spec.1, (Classical.choose_spec hval).2.2.2, List.length_take,
          Nat.min_eq_left (Classical.choose_spec hval).2.2.1]
      BeameCode.last ⟨sublistToFinset r pref t, hcard⟩
  | _, 0, .step _ _ _ _, hval => False.elim (by rcases hval with ⟨_, h1, _⟩; omega)
  | ρ, rem + 1, .step t lits beta rest, hval =>
      let hflt := hval.1
      let hlo := hval.2.1
      let hlt := hval.2.2.1
      let hmap := hval.2.2.2.1
      let hne := hval.2.2.2.2.1
      let hrest := hval.2.2.2.2.2
      have hspec := firstLiveTerm_spec F ρ t lits hflt
      have ht : t.length ≤ r := (hF t hspec.1).1
      have hsub : List.Sublist lits t := Term.sublist_of_restrict_some hspec.2
      let k : Fin rem := ⟨lits.length - 1, by omega⟩
      have hsub_spec := sublistToFinset_spec r lits t ht hsub
      have hcard : (sublistToFinset r lits t).card = k.val + 1 := by
        rw [hsub_spec.1]; dsimp [k]; omega
      let mask := betaToMask lits beta hmap hne
      have heq_len : lits.length = k.val + 1 := by dsimp [k]; omega
      let mask' : { f : Fin (k.val + 1) → Bool // ∃ j, f j = false } :=
        heq_len ▸ mask
      let rc := encodeBeame hF (setVars ρ (beta.map (fun p => (p.1.var, p.2))))
        (rem + 1 - lits.length) rest hrest
      have hrem_eq : rem + 1 - lits.length = rem - k.val := by dsimp [k]; omega
      BeameCode.step k ⟨sublistToFinset r lits t, hcard⟩ mask' (hrem_eq ▸ rc)

private def stepDecode {n rem : Nat} (rec : Restr n → Option (Restr n))
    (ρ_cur : Restr n) (k : Fin rem)
    (betaBits : { f : Fin (k.val + 1) → Bool // ∃ j : Fin (k.val + 1), f j = false })
    (lits : Term n) : Option (Restr n) :=
  if hlen : lits.length = k.val + 1 then
    let betaPairs := (List.finRange (k.val + 1)).map (fun j =>
      let l := lits[j.val]'(by omega)
      (l.var, if betaBits.1 j then l.satVal else !l.satVal))
    match rec (setVars ρ_cur betaPairs) with
    | none => none
    | some ρ_res => some (clearVars ρ_res (lits.map Lit.var))
  else none

private theorem stepDecode_eq {n rem : Nat} (rec : Restr n → Option (Restr n))
    (ρ_cur : Restr n) (k : Fin rem)
    (betaBits : { f : Fin (k.val + 1) → Bool // ∃ j : Fin (k.val + 1), f j = false })
    (lits : Term n) (hlen : lits.length = k.val + 1) :
    stepDecode rec ρ_cur k betaBits lits =
      let betaPairs := (List.finRange (k.val + 1)).map (fun j =>
        let l := lits[j.val]'(by omega)
        (l.var, if betaBits.1 j then l.satVal else !l.satVal))
      match rec (setVars ρ_cur betaPairs) with
      | none => none
      | some ρ_res => some (clearVars ρ_res (lits.map Lit.var)) := by
  unfold stepDecode
  split_ifs
  rfl

/-- Decoder for `BeameCode r rem`: recovers `ρ` from `ρ_cur` and `code`. -/
def decodeBeame {n r : Nat} (F : DNF n) (ρ_cur : Restr n) :
    {rem : Nat} → BeameCode r rem → Option (Restr n)
  | 0, code => nomatch code
  | _ + 1, .last posSet =>
      match (firstLiveTerm F ρ_cur).map Prod.fst with
      | none => none
      | some t =>
          let pref := (posSet.1.sort (· ≤ ·)).filterMap (fun j : Fin r => t[j.val]?)
          some (clearVars ρ_cur (pref.map Lit.var))
  | _ + 1, .step k posSet betaBits rest =>
      match (firstLiveTerm F ρ_cur).map Prod.fst with
      | none => none
      | some t =>
          stepDecode (fun ρ' => decodeBeame F ρ' rest) ρ_cur k betaBits
            ((posSet.1.sort (· ≤ ·)).filterMap (fun j : Fin r => t[j.val]?))

private theorem decodeBeame_last {n r : Nat} (F : DNF n) (ρ_cur : Restr n) {rem : Nat}
    (posSet : { S : Finset (Fin r) // S.card = rem + 1 }) :
    decodeBeame F ρ_cur (.last posSet) =
      match (firstLiveTerm F ρ_cur).map Prod.fst with
      | none => none
      | some t =>
          let pref := (posSet.1.sort (· ≤ ·)).filterMap (fun j : Fin r => t[j.val]?)
          some (clearVars ρ_cur (pref.map Lit.var)) := rfl

private theorem decodeBeame_step {n r : Nat} (F : DNF n) (ρ_cur : Restr n) {rem : Nat}
    (k : Fin rem) (posSet : { S : Finset (Fin r) // S.card = k.val + 1 })
    (betaBits : { f : Fin (k.val + 1) → Bool // ∃ j : Fin (k.val + 1), f j = false })
    (rest : BeameCode r (rem - k.val)) :
    decodeBeame F ρ_cur (.step k posSet betaBits rest) =
      match (firstLiveTerm F ρ_cur).map Prod.fst with
      | none => none
      | some t =>
          stepDecode (fun ρ' => decodeBeame F ρ' rest) ρ_cur k betaBits
            ((posSet.1.sort (· ≤ ·)).filterMap (fun j : Fin r => t[j.val]?)) := rfl

private theorem mem_restrict_of_mem_of_none {n : Nat} (t₀ : Term n) (ρ : Restr n)
    (l₀ : Term n) (hres : Term.restrict t₀ ρ = some l₀) (l : Lit n) (hlt₀ : l ∈ t₀)
    (hl_none : ρ l.var = none) : l ∈ l₀ := by
  induction t₀ generalizing l₀ with
  | nil => cases hlt₀
  | cons a as iha =>
      simp only [Term.restrict] at hres
      cases ha : a.restrict ρ with
      | some b =>
          cases b
          · rw [ha] at hres; cases hres
          · rw [ha] at hres
            rcases List.mem_cons.mp hlt₀ with rfl | hrest
            · simp only [Lit.restrict, hl_none] at ha; cases ha
            · exact iha l₀ hres hrest
      | none =>
          rw [ha] at hres
          cases hrest : Term.restrict as ρ with
          | none => rw [hrest] at hres; cases hres
          | some ls' =>
              rw [hrest, Option.map_some, Option.some.injEq] at hres
              subst hres
              rcases List.mem_cons.mp hlt₀ with rfl | hrest'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (iha ls' hrest hrest')

private theorem firstLiveTerm_of_extends_no_false {n : Nat} (F : DNF n) {ρ ρ' : Restr n}
    {t lits : Term n} (h : firstLiveTerm F ρ = some (t, lits))
    (hext : Restr.Extends ρ ρ') (hnof : ∀ l ∈ lits, l.restrict ρ' ≠ some false) :
    (firstLiveTerm F ρ').map Prod.fst = some t := by
  induction F with
  | nil => cases h
  | cons t₀ ts ih =>
      simp only [firstLiveTerm] at h ⊢
      cases hres : Term.restrict t₀ ρ with
      | none =>
          rw [hres] at h
          rw [Term.restrict_monotone_none t₀ hext hres]
          exact ih h
      | some l₀ =>
          rw [hres, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hne_none : Term.restrict t₀ ρ' ≠ none := by
            intro hbad
            rcases (Term.restrict_none_iff t₀ ρ').mp hbad with ⟨l, hlt₀, hlf⟩
            have hspec := Term.restrict_some_spec t₀ ρ l₀ hres
            have hl_nf : l.restrict ρ ≠ some false := hspec.2.1 l hlt₀
            have hl_none : ρ l.var = none := by
              cases hρl : ρ l.var with
              | none => rfl
              | some b =>
                  have hρ' := hext l.var b hρl
                  simp only [Lit.restrict, hρl] at hl_nf
                  simp only [Lit.restrict, hρ'] at hlf
                  exact absurd hlf hl_nf
            exact hnof l (mem_restrict_of_mem_of_none t₀ ρ l₀ hres l hlt₀ hl_none) hlf
          cases hres' : Term.restrict t₀ ρ' with
          | none => exact absurd hres' hne_none
          | some _ => rfl

private theorem setVars_last_eq {n : Nat} (r₁ r₂ : Restr n) (qs : List (Fin n × Bool))
    (i : Fin n) (hiq : i ∈ qs.map Prod.fst) : setVars r₁ qs i = setVars r₂ qs i := by
  induction qs generalizing r₁ r₂ with
  | nil => cases hiq
  | cons q qs' ihq =>
      simp only [List.map_cons, List.mem_cons] at hiq
      by_cases htail : i ∈ qs'.map Prod.fst
      · exact ihq _ _ htail
      · rcases hiq with rfl | hbad
        · rw [setVars_cons, setVars_cons, setVars_apply_of_not_mem _ qs' q.1 htail,
            setVars_apply_of_not_mem _ qs' q.1 htail, Function.update_self, Function.update_self]
        · exact absurd hbad htail

private theorem setVars_satAssign_step_comm {n : Nat} (ρ : Restr n)
    (lits : List (Lit n)) (rest_sat xs : List (Fin n × Bool))
    (hnd : (lits.map Lit.var ++ rest_sat.map Prod.fst).Nodup)
    (hxs : xs.map Prod.fst = lits.map Lit.var) :
    setVars (setVars ρ (lits.map (fun l => (l.var, l.satVal)) ++ rest_sat)) xs =
      setVars (setVars ρ xs) rest_sat := by
  funext i
  have hdisj := (List.nodup_append.mp hnd).2.2
  by_cases hixs : i ∈ xs.map Prod.fst
  · have hi_not_r : i ∉ rest_sat.map Prod.fst := by
      rw [hxs] at hixs; intro hr; exact hdisj i hixs i hr rfl
    rw [setVars_apply_of_not_mem _ rest_sat i hi_not_r]
    exact setVars_last_eq _ _ xs i hixs
  · have hi_not_l : i ∉ (lits.map (fun l => (l.var, l.satVal))).map Prod.fst := by
      simpa [List.map_map, Function.comp_def, ← hxs] using hixs
    rw [setVars_apply_of_not_mem _ xs i hixs, setVars_append]
    by_cases hir : i ∈ rest_sat.map Prod.fst
    · exact setVars_last_eq _ _ rest_sat i hir
    · rw [setVars_apply_of_not_mem _ rest_sat i hir, setVars_apply_of_not_mem _ rest_sat i hir,
        setVars_apply_of_not_mem _ _ i hi_not_l, setVars_apply_of_not_mem _ xs i hixs]

private theorem mem_eq_of_clean_var_eq {n : Nat} :
    ∀ {xs : List (Lit n)} (_hcl : (xs.map Lit.var).Nodup) {l l' : Lit n},
      l ∈ xs → l' ∈ xs → l.var = l'.var → l = l'
  | [], _, _, _, hl, _, _ => by cases hl
  | a :: as, hcl, l, l', hl, hl', heqv => by
      simp only [List.map_cons, List.nodup_cons] at hcl
      rcases List.mem_cons.mp hl with rfl | ha1 <;>
        rcases List.mem_cons.mp hl' with rfl | ha2
      · rfl
      · exact absurd (heqv ▸ List.mem_map_of_mem ha2) hcl.1
      · exact absurd (heqv.symm ▸ List.mem_map_of_mem ha1) hcl.1
      · exact mem_eq_of_clean_var_eq hcl.2 ha1 ha2 heqv

/-- Full round-trip recovery for Beame's fixed-`l`-star encoding. -/
theorem decodeBeame_encodeBeame {n r : Nat} {F : DNF n} (hF : F.IsKDNF r) :
    ∀ (ρ : Restr n) (rem : Nat) (tr : BeameTrace n) (hval : BeameTrace.Valid F ρ rem tr),
      decodeBeame F (setVars ρ tr.satAssign) (encodeBeame hF ρ rem tr hval) = some ρ := by
  intro ρ rem tr
  induction tr generalizing ρ rem with
  | last t pref =>
      intro hval
      cases rem with
      | zero => rcases hval with ⟨_, _, h1, _⟩; omega
      | succ rem' =>
          rcases BeameTrace.valid_vars_spec hF hval with ⟨hnd, hnone, _⟩
          have hnone_sat : ∀ p ∈ (BeameTrace.last t pref).satAssign, ρ p.1 = none := by
            intro p hp
            apply hnone p.1
            rw [← BeameTrace.satAssign_map_fst]; exact List.mem_map_of_mem hp
          have hext : Restr.Extends ρ (setVars ρ (BeameTrace.last t pref).satAssign) :=
            Restr.extends_setVars_of_none ρ _ hnone_sat
          have hflt : firstLiveTerm F ρ = some (t, Classical.choose hval) :=
            (Classical.choose_spec hval).1
          have hspec := firstLiveTerm_spec F ρ t _ hflt
          have hts := Term.restrict_some_spec t ρ _ hspec.2
          have hsub_take : List.Sublist pref (Classical.choose hval) := by
            have h1 := (Classical.choose_spec hval).2.2.2
            conv_lhs => rw [h1]
            exact List.take_sublist _ _
          have hnof : ∀ l ∈ Classical.choose hval,
              l.restrict (setVars ρ (BeameTrace.last t pref).satAssign) ≠ some false := by
            intro l hl hbad
            have hl_none : ρ l.var = none := (hts.1 l hl).2
            by_cases hmem : l.var ∈ (BeameTrace.last t pref).vars
            · simp only [BeameTrace.vars, List.mem_map] at hmem
              rcases hmem with ⟨l', hl', heqv⟩
              have hcl := hts.2.2.2 (hF t hspec.1).2
              have hll' : l = l' :=
                mem_eq_of_clean_var_eq hcl hl (hsub_take.mem hl') heqv.symm
              subst hll'
              have hsat := setVars_apply_of_mem_nodup ρ (BeameTrace.last t pref).satAssign
                (BeameTrace.satAssign_map_fst _ ▸ hnd)
                (by simp only [BeameTrace.satAssign]; exact List.mem_map.mpr ⟨l, hl', rfl⟩)
              simp only [Lit.restrict, hsat, Lit.satVal] at hbad
              cases l.neg <;> simp at hbad
            · have hnot : l.var ∉ (BeameTrace.last t pref).satAssign.map Prod.fst := by
                rwa [BeameTrace.satAssign_map_fst]
              rw [Lit.restrict, setVars_apply_of_not_mem _ _ l.var hnot, hl_none] at hbad
              cases hbad
          have hflt_cur := firstLiveTerm_of_extends_no_false F hflt hext hnof
          have hsub : List.Sublist pref t :=
            hsub_take.trans (Term.sublist_of_restrict_some hspec.2)
          have hrec := (sublistToFinset_spec r pref t (hF t hspec.1).1 hsub).2
          unfold encodeBeame
          dsimp only
          rw [decodeBeame_last, hflt_cur]
          dsimp only
          rw [hrec]
          congr 1
          rw [show List.map Lit.var pref = (BeameTrace.last t pref).satAssign.map Prod.fst from
            (BeameTrace.satAssign_map_fst (BeameTrace.last t pref)).symm]
          exact clearVars_setVars_eq ρ _ hnone_sat
  | step t lits beta rest ih =>
      intro hval
      cases rem with
      | zero => rcases hval with ⟨_, h1, _⟩; omega
      | succ rem' =>
          rcases BeameTrace.valid_vars_spec hF hval with ⟨hnd, hnone, _⟩
          let tr := BeameTrace.step t lits beta rest
          have hnone_sat : ∀ p ∈ tr.satAssign, ρ p.1 = none := by
            intro p hp
            apply hnone p.1
            rw [← BeameTrace.satAssign_map_fst]; exact List.mem_map_of_mem hp
          have hext : Restr.Extends ρ (setVars ρ tr.satAssign) :=
            Restr.extends_setVars_of_none ρ _ hnone_sat
          have hflt := hval.1
          have hspec := firstLiveTerm_spec F ρ t lits hflt
          have hts := Term.restrict_some_spec t ρ lits hspec.2
          have hnof : ∀ l ∈ lits, l.restrict (setVars ρ tr.satAssign) ≠ some false := by
            intro l hl hbad
            have hmem_sat : (l.var, l.satVal) ∈ tr.satAssign := by
              simp only [tr, BeameTrace.satAssign, List.mem_append]
              exact Or.inl (List.mem_map.mpr ⟨l, hl, rfl⟩)
            have hsat := setVars_apply_of_mem_nodup ρ tr.satAssign
              (BeameTrace.satAssign_map_fst _ ▸ hnd) hmem_sat
            simp only [Lit.restrict, hsat, Lit.satVal] at hbad
            cases l.neg <;> simp at hbad
          have hflt_cur := firstLiveTerm_of_extends_no_false F hflt hext hnof
          have hsub : List.Sublist lits t := Term.sublist_of_restrict_some hspec.2
          have hdec_lits := (sublistToFinset_spec r lits t (hF t hspec.1).1 hsub).2
          have hlen_lits : lits.length = (lits.length - 1) + 1 := by
            have := hval.2.1; omega
          unfold encodeBeame
          dsimp only
          rw [decodeBeame_step,
            show Option.map Prod.fst (firstLiveTerm F (setVars ρ (BeameTrace.step t lits beta rest).satAssign)) =
              Option.map Prod.fst (firstLiveTerm F (setVars ρ tr.satAssign)) from rfl,
            hflt_cur]
          dsimp only
          rw [hdec_lits, stepDecode_eq _ _ _ _ lits hlen_lits]
          dsimp only
          have hcast_eq :
              (List.finRange (lits.length - 1 + 1)).map (fun j =>
                let l := lits[j.val]'(by omega)
                (l.var, if (hlen_lits ▸ betaToMask lits beta hval.2.2.2.1
                    hval.2.2.2.2.1).1 j then l.satVal else !l.satVal)) =
              beta.map (fun p => (p.1.var, p.2)) := by
            have hgen : ∀ (k : Nat) (hk : lits.length = k)
                (f : Fin k → Bool) (g : Fin lits.length → Bool)
                (hfg : HEq f g),
                (List.finRange k).map (fun j =>
                  let l := lits[j.val]'(by omega)
                  (l.var, if f j then l.satVal else !l.satVal)) =
                (List.finRange lits.length).map (fun j =>
                  let l := lits[j.val]
                  (l.var, if g j then l.satVal else !l.satVal)) := by
              intro k hk f g hfg
              subst hk
              cases eq_of_heq hfg
              rfl
            have hcast_mask : ∀ {a b : Nat} (h : a = b)
                (m : { f : Fin a → Bool // ∃ j, f j = false }), (h ▸ m).1 ≍ m.1 := by
              intro a b h m; subst h; exact HEq.rfl
            rw [hgen (lits.length - 1 + 1) hlen_lits _
              (betaToMask lits beta hval.2.2.2.1 hval.2.2.2.2.1).1
              (hcast_mask hlen_lits _)]
            exact decodeBetaMask_eq lits beta hval.2.2.2.1 hval.2.2.2.2.1
          rw [hcast_eq]
          let betaVars : List (Fin n × Bool) := beta.map (fun p : Lit n × Bool => (p.1.var, p.2))
          have hcomm : setVars (setVars ρ tr.satAssign) betaVars =
              setVars (setVars ρ betaVars) rest.satAssign := by
            have hnd_sat : (lits.map Lit.var ++ rest.satAssign.map Prod.fst).Nodup := by
              simpa [tr, BeameTrace.vars, BeameTrace.satAssign_map_fst] using hnd
            have hxs_fst : betaVars.map Prod.fst = lits.map Lit.var := by
              simp [betaVars, List.map_map, ← hval.2.2.2.1]
            exact setVars_satAssign_step_comm ρ lits rest.satAssign betaVars hnd_sat hxs_fst
          rw [hcomm]
          have hih := ih (setVars ρ betaVars) (rem' + 1 - lits.length) hval.2.2.2.2.2
          have hrem_cast :
              decodeBeame F (setVars (setVars ρ betaVars) rest.satAssign)
                ((show rem' + 1 - lits.length = rem' - (lits.length - 1) by omega) ▸
                  encodeBeame hF (setVars ρ betaVars) (rem' + 1 - lits.length) rest hval.2.2.2.2.2) =
              some (setVars ρ betaVars) := by
            have hcast2 : ∀ {a b : Nat} (hab : a = b) (c : BeameCode r a) (ρ₀ : Restr n),
                decodeBeame F ρ₀ (hab ▸ c) = decodeBeame F ρ₀ c := by
              intro a b hab c ρ₀; subst hab; rfl
            rw [hcast2 _ _ _]
            exact hih
          rw [hrem_cast]
          dsimp only
          congr 1
          have hnone_beta : ∀ p ∈ betaVars, ρ p.1 = none := by
            intro p hp
            rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
            have hqm : q.1 ∈ lits := hval.2.2.2.1 ▸ List.mem_map_of_mem hq
            exact (hts.1 q.1 hqm).2
          have hfst_eq : betaVars.map Prod.fst = lits.map Lit.var := by
            simp [betaVars, List.map_map, ← hval.2.2.2.1]
          rw [← hfst_eq]
          exact clearVars_setVars_eq ρ betaVars hnone_beta

/-! ## Section 4: Uniform Fixed-`l`-Star Restrictions & Beame's (`1994`) Switching Lemma -/

/-- Set of all restrictions on `n` variables leaving exactly `l` coordinates live (`none`). -/
def RestrOfStars (n l : Nat) : Finset (Restr n) :=
  Finset.univ.filter (fun ρ => stars ρ = l)

/-- Canonical restriction constructed from a free-variable set `S` and an assignment `y` outside
`S`. -/
def mkRestr {n : Nat} (S : Finset (Fin n)) (y : { v : Fin n // v ∉ S } → Bool) : Restr n :=
  fun v => if h : v ∈ S then none else some (y ⟨v, h⟩)

/-- `liveVars (mkRestr S y) = S`. -/
@[simp] theorem liveVars_mkRestr {n : Nat} (S : Finset (Fin n))
    (y : { v : Fin n // v ∉ S } → Bool) : liveVars (mkRestr S y) = S := by
  ext v
  simp only [liveVars, mkRestr]
  by_cases hv : v ∈ S <;> simp [hv]

/-- `stars (mkRestr S y) = S.card`. -/
@[simp] theorem stars_mkRestr {n : Nat} (S : Finset (Fin n))
    (y : { v : Fin n // v ∉ S } → Bool) : stars (mkRestr S y) = S.card := by
  simp [stars, liveVars_mkRestr]

private theorem mkRestr_getD_eq {n : Nat} {S : Finset (Fin n)} {ρ : Restr n}
    (hlv : liveVars ρ = S) : mkRestr S (fun v => (ρ v.1).getD false) = ρ := by
  funext v
  simp only [mkRestr]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceDIte]
    have h1 : v ∈ liveVars ρ := hlv ▸ hv
    exact ((Finset.mem_filter.mp h1).2).symm
  · simp only [hv, ↓reduceDIte]
    have h1 : v ∉ liveVars ρ := hlv ▸ hv
    simp only [liveVars, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    cases hρ : ρ v with
    | none => exact absurd hρ h1
    | some b => rfl

private theorem card_fiber_liveVars_eq {n l : Nat} (S : Finset (Fin n)) (hSc : S.card = l) :
    ((RestrOfStars n l).filter (fun ρ => liveVars ρ = S)).card = 2 ^ (n - l) := by
  have hbij : { ρ : Restr n // ρ ∈ RestrOfStars n l ∧ liveVars ρ = S } ≃
      ({ v : Fin n // v ∉ S } → Bool) :=
    ⟨fun ρ v => (ρ.1 v.1).getD false,
     fun y => ⟨mkRestr S y,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [stars_mkRestr, hSc]⟩,
       liveVars_mkRestr S y⟩,
     fun ρ => Subtype.ext (mkRestr_getD_eq ρ.2.2),
     fun y => by funext v; have hv : v.1 ∉ S := v.2; simp [mkRestr, hv]⟩
  have hcoe : ((RestrOfStars n l).filter (fun ρ => liveVars ρ = S)).card =
      Fintype.card { ρ : Restr n // ρ ∈ RestrOfStars n l ∧ liveVars ρ = S } := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Finset.mem_filter))
  rw [hcoe, Fintype.card_congr hbij, Fintype.card_fun, Fintype.card_bool]
  have hcard_c : Fintype.card { v : Fin n // v ∉ S } = n - l := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (· ∉ S)) (fun x => by simp)]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := (· ∈ S))
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have hfs : (Finset.univ.filter (· ∈ S)).card = S.card := by
      congr 1; ext x; simp
    rw [hfs, hSc] at hsum
    omega
  rw [hcard_c]

/-- Exact cardinality of `RestrOfStars n l`: `Nat.choose n l * 2 ^ (n - l)`. -/
theorem card_restrOfStars (n l : Nat) :
    (RestrOfStars n l).card = Nat.choose n l * 2 ^ (n - l) := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := liveVars) (s := RestrOfStars n l)
    (t := (Finset.univ : Finset (Fin n)).powersetCard l) (fun ρ hρ => by
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hρ)).2⟩)
  rw [hfib]
  have hsum : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard l,
      ((RestrOfStars n l).filter (fun ρ => liveVars ρ = S)).card =
      ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard l, 2 ^ (n - l) := by
    apply Finset.sum_congr rfl
    intro S hS
    exact card_fiber_liveVars_eq S (Finset.mem_powersetCard.mp hS).2
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Canonical decision-tree depth is bounded by `stars ρ` for any clean DNF `F`. -/
theorem canonDT_depth_le_stars {n k : Nat} {F : DNF n} (hF : F.IsKDNF k) (ρ : Restr n) :
    (canonDT F ρ).depth ≤ stars ρ := by
  have hgen : ∀ (fuel : Nat) (ρ : Restr n), stars ρ + 1 ≤ fuel →
      (canonDTFuel F ρ fuel).depth ≤ stars ρ := by
    intro fuel
    induction fuel with
    | zero => intro ρ h; omega
    | succ fuel ih =>
        intro ρ hfuel
        simp only [canonDTFuel]
        cases hflt : firstLiveTerm F ρ with
        | none => simp [DT.depth]
        | some pair =>
            rcases pair with ⟨t, lits⟩
            cases lits with
            | nil => simp [DT.depth]
            | cons l ls =>
                dsimp only
                have hspec := firstLiveTerm_spec F ρ t (l :: ls) hflt
                have hts := Term.restrict_some_spec t ρ (l :: ls) hspec.2
                have hcl : Term.IsClean (l :: ls) := hts.2.2.2 (hF t hspec.1).2
                have hsub_live : ((l :: ls).map Lit.var).toFinset ⊆ liveVars ρ := by
                  intro v hv
                  rw [List.mem_toFinset, List.mem_map] at hv
                  rcases hv with ⟨lt, hlt, rfl⟩
                  simp only [liveVars, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact (hts.1 lt hlt).2
                have hlen_le : ((l :: ls).map Lit.var).length ≤ stars ρ := by
                  rw [← List.toFinset_card_of_nodup hcl]
                  exact Finset.card_le_card hsub_live
                have hstars_set : ∀ vals : List (Fin n × Bool),
                    vals.map Prod.fst = (l :: ls).map Lit.var →
                    stars (setVars ρ vals) + ((l :: ls).map Lit.var).length = stars ρ := by
                  intro vals hvals
                  have hnd_v : (vals.map Prod.fst).Nodup := hvals ▸ hcl
                  have hnone_v : ∀ p ∈ vals, ρ p.1 = none := by
                    intro p hp
                    have hm : p.1 ∈ (l :: ls).map Lit.var := hvals ▸ List.mem_map_of_mem hp
                    rcases List.mem_map.mp hm with ⟨lt, hlt, heqv⟩
                    rw [← heqv]
                    exact (hts.1 lt hlt).2
                  have hst := stars_setVars_of_nodup_none ρ vals hnd_v hnone_v
                  have hlv : vals.length = ((l :: ls).map Lit.var).length := by
                    simpa [List.length_map] using congrArg List.length hvals
                  omega
                have hbr := branchAll_depth_le ((l :: ls).map Lit.var)
                  (fun ρ' => canonDTFuel F ρ' fuel) ρ (stars ρ - ((l :: ls).map Lit.var).length)
                  (fun vals hvals => by
                    have hs := hstars_set vals hvals
                    have hlm : ((l :: ls).map Lit.var).length = (l :: ls).length := List.length_map _
                    have hlc : (l :: ls).length = ls.length + 1 := List.length_cons
                    have hlt := ih (setVars ρ vals) (by omega)
                    omega)
                omega
  exact hgen (stars ρ + 1) ρ (le_refl _)

/-- Binomial ratio step: `choose n (l - d) * (n - l + 1)^d ≤ choose n l * l^d`. -/
theorem choose_sub_mul_pow_le (n l : Nat) :
    ∀ d : Nat, d ≤ l → l ≤ n →
      Nat.choose n (l - d) * (n - l + 1) ^ d ≤ Nat.choose n l * l ^ d
  | 0, _, _ => by simp
  | d + 1, hdl, hln => by
      have ih := choose_sub_mul_pow_le n l d (by omega) hln
      have hch := Nat.choose_succ_right_eq n (l - (d + 1))
      rw [show (l - (d + 1)) + 1 = l - d by omega] at hch
      have h1 : n - l + 1 ≤ n - (l - (d + 1)) := by omega
      have h2 : l - d ≤ l := by omega
      have hstep : Nat.choose n (l - (d + 1)) * (n - l + 1) ≤ Nat.choose n (l - d) * l := by
        calc Nat.choose n (l - (d + 1)) * (n - l + 1)
            ≤ Nat.choose n (l - (d + 1)) * (n - (l - (d + 1))) :=
              Nat.mul_le_mul_left _ h1
          _ = Nat.choose n (l - d) * (l - d) := hch.symm
          _ ≤ Nat.choose n (l - d) * l := Nat.mul_le_mul_left _ h2
      calc Nat.choose n (l - (d + 1)) * (n - l + 1) ^ (d + 1)
          = (Nat.choose n (l - (d + 1)) * (n - l + 1)) * (n - l + 1) ^ d := by
            rw [pow_succ']; ring
        _ ≤ (Nat.choose n (l - d) * l) * (n - l + 1) ^ d :=
            Nat.mul_le_mul_right _ hstep
        _ = l * (Nat.choose n (l - d) * (n - l + 1) ^ d) := by ring
        _ ≤ l * (Nat.choose n l * l ^ d) := Nat.mul_le_mul_left _ ih
        _ = Nat.choose n l * l ^ (d + 1) := by rw [pow_succ']; ring

/-- Injection bound for fixed-`l`-star restrictions where `canonDT F ρ` exceeds depth `d`. -/
theorem beame_bad_card_le {n r l d : Nat} {F : DNF n} (hF : F.IsKDNF r) (hd : 1 ≤ d) :
    ((RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth)).card ≤
      Nat.choose n (l - d) * 2 ^ (n - l + d) * Fintype.card (BeameCode r d) := by
  by_cases hdl : l < d
  · have hemp : (RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ρ hρ
      have hs : stars ρ = l := (Finset.mem_filter.mp hρ).2
      have hdp := canonDT_depth_le_stars hF ρ
      omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hln : n < l
    · have hemp : RestrOfStars n l = ∅ := by
        rw [RestrOfStars, Finset.filter_eq_empty_iff]
        intro ρ _
        have hs := stars_le ρ
        omega
      rw [hemp, Finset.filter_empty, Finset.card_empty]; exact Nat.zero_le _
    · let bad := (RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth)
      let target := (RestrOfStars n (l - d)) ×ˢ (Finset.univ : Finset (BeameCode r d))
      let hinj_fn : { ρ : Restr n // ρ ∈ bad } → { x : Restr n × BeameCode r d // x ∈ target } :=
        fun ⟨ρ, hρ⟩ =>
          have hρm := Finset.mem_filter.mp hρ
          have hst : stars ρ = l := (Finset.mem_filter.mp hρm.1).2
          have hdep : d - 1 < (canonDTFuel F ρ (stars ρ + 1)).depth := by
            change d - 1 < (canonDT F ρ).depth; have := hρm.2; omega
          let hex := extractBeameTraceFuel_spec hF (stars ρ + 1) d ρ (le_refl _) hd hdep
          let tr := Classical.choose hex
          let hspec := Classical.choose_spec hex
          have hvs := BeameTrace.valid_vars_spec hF hspec.2
          have hnone : ∀ p ∈ tr.satAssign, ρ p.1 = none := by
            intro p hp
            exact hvs.2.1 p.1 (tr.satAssign_map_fst ▸ List.mem_map_of_mem hp)
          have hst' : stars (setVars ρ tr.satAssign) = l - d := by
            have h1 := stars_setVars_of_nodup_none ρ tr.satAssign (tr.satAssign_map_fst ▸ hvs.1)
              hnone
            have hvd : tr.vars.length = d := hvs.2.2
            have hlen : tr.satAssign.length = d := by
              have hm := congrArg List.length tr.satAssign_map_fst
              simp only [List.length_map] at hm
              omega
            omega
          ⟨(setVars ρ tr.satAssign, encodeBeame hF ρ d tr hspec.2),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst'⟩,
              Finset.mem_univ _⟩⟩
      have hinj : Function.Injective hinj_fn := by
        rintro ⟨ρ₁, hρ₁⟩ ⟨ρ₂, hρ₂⟩ heq
        have h1 : (hinj_fn ⟨ρ₁, hρ₁⟩).1 = (hinj_fn ⟨ρ₂, hρ₂⟩).1 := congrArg Subtype.val heq
        have hR : (hinj_fn ⟨ρ₁, hρ₁⟩).1.1 = (hinj_fn ⟨ρ₂, hρ₂⟩).1.1 := congrArg Prod.fst h1
        have hC : (hinj_fn ⟨ρ₁, hρ₁⟩).1.2 = (hinj_fn ⟨ρ₂, hρ₂⟩).1.2 := congrArg Prod.snd h1
        have hex1 := extractBeameTraceFuel_spec hF (stars ρ₁ + 1) d ρ₁ (le_refl _) hd (by
          change d - 1 < (canonDT F ρ₁).depth; have := (Finset.mem_filter.mp hρ₁).2; omega)
        have hex2 := extractBeameTraceFuel_spec hF (stars ρ₂ + 1) d ρ₂ (le_refl _) hd (by
          change d - 1 < (canonDT F ρ₂).depth; have := (Finset.mem_filter.mp hρ₂).2; omega)
        have hdec1 := decodeBeame_encodeBeame hF ρ₁ d (Classical.choose hex1)
          (Classical.choose_spec hex1).2
        have hdec2 := decodeBeame_encodeBeame hF ρ₂ d (Classical.choose hex2)
          (Classical.choose_spec hex2).2
        change decodeBeame F (hinj_fn ⟨ρ₁, hρ₁⟩).1.1 (hinj_fn ⟨ρ₁, hρ₁⟩).1.2 = some ρ₁ at hdec1
        change decodeBeame F (hinj_fn ⟨ρ₂, hρ₂⟩).1.1 (hinj_fn ⟨ρ₂, hρ₂⟩).1.2 = some ρ₂ at hdec2
        rw [hR, hC, hdec2] at hdec1
        exact Subtype.ext (Option.some.inj hdec1.symm)
      have hcard := Fintype.card_le_of_injective hinj_fn hinj
      rw [Fintype.card_coe, Fintype.card_coe] at hcard
      have htar : target.card = Nat.choose n (l - d) * 2 ^ (n - l + d) *
          Fintype.card (BeameCode r d) := by
        dsimp [target]
        rw [Finset.card_product, card_restrOfStars, Finset.card_univ,
          show n - (l - d) = n - l + d by omega]
      exact hcard.trans htar.le

/-- **Beame's (`1994`) Fixed-`l`-Star Switching Lemma for `r`-DNFs (`beame_switching_lemma_dnf_nat`).** -/
theorem beame_switching_lemma_dnf_nat {n r l d : Nat} {F : DNF n} (hF : F.IsKDNF r)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hcond : 7 * r * l ≤ n) :
    3 * n ^ d * ((RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth)).card ≤
      (7 * r * l) ^ d * (RestrOfStars n l).card := by
  by_cases hdl : l < d
  · have hemp : (RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ρ hρ
      have hs : stars ρ = l := (Finset.mem_filter.mp hρ).2
      have hdp := canonDT_depth_le_stars hF ρ
      omega
    rw [hemp, Finset.card_empty, Nat.mul_zero]; exact Nat.zero_le _
  · have hln : l ≤ n := by
      have : l ≤ 7 * r * l := by
        calc l = 1 * 1 * l := by ring
          _ ≤ 7 * r * l := Nat.mul_le_mul_right l (Nat.mul_le_mul (by omega) hr)
      omega
    have hbad := beame_bad_card_le (l := l) hF hd
    have hcode := three_mul_card_beameCode_le r hr d hd
    have hch := choose_sub_mul_pow_le n l d (by omega) hln
    have h67 : 6 * n ≤ 7 * (n - l + 1) := by
      have h7l : 7 * l ≤ n := by
        calc 7 * l = 7 * 1 * l := by ring
          _ ≤ 7 * r * l := Nat.mul_le_mul_right l (Nat.mul_le_mul_left 7 hr)
          _ ≤ n := hcond
      omega
    have h67p : (6 * n) ^ d ≤ (7 * (n - l + 1)) ^ d := Nat.pow_le_pow_left h67 d
    have hpow2 : 2 ^ (n - l + d) = 2 ^ (n - l) * 2 ^ d := pow_add 2 (n - l) d
    rw [card_restrOfStars]
    calc 3 * n ^ d * ((RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth)).card
        ≤ 3 * n ^ d * (Nat.choose n (l - d) * 2 ^ (n - l + d) * Fintype.card (BeameCode r d)) :=
          Nat.mul_le_mul_left _ hbad
      _ = Nat.choose n (l - d) * 2 ^ (n - l) * (2 ^ d * n ^ d) *
            (3 * Fintype.card (BeameCode r d)) := by rw [hpow2]; ring
      _ ≤ Nat.choose n (l - d) * 2 ^ (n - l) * (2 ^ d * n ^ d) * (3 * r) ^ d :=
          Nat.mul_le_mul_left _ hcode
      _ = Nat.choose n (l - d) * (6 * n) ^ d * r ^ d * 2 ^ (n - l) := by
          rw [mul_pow, mul_pow]
          have h23 : (2 : Nat) ^ d * 3 ^ d = 6 ^ d := by rw [← mul_pow]; norm_num
          calc Nat.choose n (l - d) * 2 ^ (n - l) * (2 ^ d * n ^ d) * (3 ^ d * r ^ d)
              = Nat.choose n (l - d) * ((2 ^ d * 3 ^ d) * n ^ d) * r ^ d * 2 ^ (n - l) := by ring
            _ = Nat.choose n (l - d) * (6 ^ d * n ^ d) * r ^ d * 2 ^ (n - l) := by rw [h23]
      _ ≤ Nat.choose n (l - d) * (7 * (n - l + 1)) ^ d * r ^ d * 2 ^ (n - l) := by
          have := Nat.mul_le_mul_left (Nat.choose n (l - d)) h67p
          have := Nat.mul_le_mul_right (r ^ d) this
          exact Nat.mul_le_mul_right (2 ^ (n - l)) this
      _ = (Nat.choose n (l - d) * (n - l + 1) ^ d) * (7 * r) ^ d * 2 ^ (n - l) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (Nat.choose n l * l ^ d) * (7 * r) ^ d * 2 ^ (n - l) := by
          have := Nat.mul_le_mul_right ((7 * r) ^ d) hch
          exact Nat.mul_le_mul_right (2 ^ (n - l)) this
      _ = (7 * r * l) ^ d * (Nat.choose n l * 2 ^ (n - l)) := by
          rw [mul_pow]; ring

/-- **Beame's (`1994`) Fixed-`l`-Star Switching Lemma for `r`-DNFs (`beame_switching_lemma_dnf`).** -/
theorem beame_switching_lemma_dnf {n r l d : Nat} {F : DNF n} (hF : F.IsKDNF r)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hl : 1 ≤ l) (hln : l ≤ n) :
    (((RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth)).card : ℚ) /
        ((RestrOfStars n l).card : ℚ) <
      ((7 * (r : ℚ) * (l : ℚ)) / (n : ℚ)) ^ d := by
  have hn_pos : 0 < n := lt_of_lt_of_le hl hln
  have htot_pos_nat : 0 < (RestrOfStars n l).card := by
    rw [card_restrOfStars]
    exact Nat.mul_pos (Nat.choose_pos hln) (Nat.pow_pos (by omega))
  have htot_pos : (0 : ℚ) < ((RestrOfStars n l).card : ℚ) := Nat.cast_pos.mpr htot_pos_nat
  have hn_q_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
  by_cases hcond : 7 * r * l ≤ n
  · have hnat := beame_switching_lemma_dnf_nat hF hr hd hcond
    have hq : (3 : ℚ) * (n : ℚ) ^ d *
        (((RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth)).card : ℚ) ≤
        (7 * (r : ℚ) * (l : ℚ)) ^ d * ((RestrOfStars n l).card : ℚ) := by
      exact_mod_cast hnat
    have hdiv : (((RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth)).card : ℚ) /
        ((RestrOfStars n l).card : ℚ) ≤
        (1 / 3 : ℚ) * ((7 * (r : ℚ) * (l : ℚ)) / (n : ℚ)) ^ d := by
      rw [div_pow, div_le_iff₀ htot_pos]
      have hnd_pos : (0 : ℚ) < (n : ℚ) ^ d := pow_pos hn_q_pos d
      rw [show (1 / 3 : ℚ) * ((7 * (r : ℚ) * (l : ℚ)) ^ d / (n : ℚ) ^ d) *
          ((RestrOfStars n l).card : ℚ) =
        ((7 * (r : ℚ) * (l : ℚ)) ^ d * ((RestrOfStars n l).card : ℚ)) / (3 * (n : ℚ) ^ d)
        by ring]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
    have hl_pos : (0 : ℚ) < (l : ℚ) := Nat.cast_pos.mpr hl
    have hbase_pos : 0 < (7 * (r : ℚ) * (l : ℚ)) / (n : ℚ) := by positivity
    have hpow_pos : 0 < ((7 * (r : ℚ) * (l : ℚ)) / (n : ℚ)) ^ d := pow_pos hbase_pos d
    linarith
  · have hgt : (1 : ℚ) < (7 * (r : ℚ) * (l : ℚ)) / (n : ℚ) := by
      rw [one_lt_div hn_q_pos]
      have hlt_nat : n < 7 * r * l := by omega
      exact_mod_cast hlt_nat
    have hpow_gt : (1 : ℚ) < ((7 * (r : ℚ) * (l : ℚ)) / (n : ℚ)) ^ d :=
      one_lt_pow₀ hgt (by omega)
    have hle1 : (((RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth)).card : ℚ) /
        ((RestrOfStars n l).card : ℚ) ≤ 1 := by
      rw [div_le_one htot_pos]
      exact_mod_cast Finset.card_filter_le _ _
    linarith

open Classical in
/-- **Beame's (`1994`) Switching Lemma for `r`-CNFs (`beame_switching_lemma_cnf`).** -/
theorem beame_switching_lemma_cnf {n r l d : Nat} {C : CNF n} (hC : C.IsKCNF r)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hl : 1 ≤ l) (hln : l ≤ n) :
    (((RestrOfStars n l).filter (fun ρ =>
        ¬ ∃ T : DT n Bool, T.depth ≤ d ∧
          ∀ x : Fin n → Bool, T.eval x = CNF.eval C (applyRestr ρ x))).card : ℚ) /
        ((RestrOfStars n l).card : ℚ) <
      ((7 * (r : ℚ) * (l : ℚ)) / (n : ℚ)) ^ d := by
  let F := C.negateToDNF.normalize
  have hF : F.IsKDNF r := DNF.isKDNF_normalize (CNF.negateToDNF_width hC)
  have hsub :
      (RestrOfStars n l).filter (fun ρ =>
        ¬ ∃ T : DT n Bool, T.depth ≤ d ∧
          ∀ x : Fin n → Bool, T.eval x = CNF.eval C (applyRestr ρ x)) ⊆
      (RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth) := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ ⊢
    refine ⟨hρ.1, ?_⟩
    by_contra hle
    have hle' : (canonDT F ρ).depth ≤ d := by omega
    apply hρ.2
    refine ⟨(canonDT F ρ).map (!·), ?_, fun x => cnf_eval_applyRestr_eq_negCanonDT C ρ x⟩
    simpa [DT.depth_map] using hle'
  have htot_pos : (0 : ℚ) < ((RestrOfStars n l).card : ℚ) := by
    rw [card_restrOfStars]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hln) (Nat.pow_pos (by omega)))
  have hcard_le : ((RestrOfStars n l).filter (fun ρ =>
      ¬ ∃ T : DT n Bool, T.depth ≤ d ∧
        ∀ x : Fin n → Bool, T.eval x = CNF.eval C (applyRestr ρ x))).card ≤
      ((RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth)).card :=
    Finset.card_le_card hsub
  have hdiv_le : (((RestrOfStars n l).filter (fun ρ =>
      ¬ ∃ T : DT n Bool, T.depth ≤ d ∧
        ∀ x : Fin n → Bool, T.eval x = CNF.eval C (applyRestr ρ x))).card : ℚ) /
      ((RestrOfStars n l).card : ℚ) ≤
      (((RestrOfStars n l).filter (fun ρ => d < (canonDT F ρ).depth)).card : ℚ) /
        ((RestrOfStars n l).card : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) htot_pos.le
  exact lt_of_le_of_lt hdiv_le (beame_switching_lemma_dnf hF hr hd hl hln)

/-! ## Section 5: Hypergeometric Clause-Killing, Free-Set Averaging, and Wegener `Lemma 2.2` -/

/-- Exact Pascal recurrence counting `n`-variable restrictions with `f` fixed coordinates avoiding
satisfying any of `t` fixed target literals. -/
def badFixedCount : Nat → Nat → Nat → Nat
  | n, f, 0 => Nat.choose n f * 2 ^ f
  | 0, _, _ + 1 => 0
  | n + 1, 0, t + 1 => badFixedCount n 0 t
  | n + 1, f + 1, t + 1 => badFixedCount n (f + 1) t + badFixedCount n f t

private theorem badFixedCount_zero_fixed :
    ∀ (t n : Nat), t ≤ n → badFixedCount n 0 t = 1
  | 0, n, _ => by simp [badFixedCount]
  | t + 1, 0, h => by omega
  | t + 1, n + 1, h => badFixedCount_zero_fixed t n (by omega)

private theorem badFixedCount_step_untargeted :
    ∀ (t n f : Nat), t ≤ n →
      badFixedCount (n + 1) (f + 1) t =
        badFixedCount n (f + 1) t + 2 * badFixedCount n f t
  | 0, n, f, _ => by
      simp only [badFixedCount, Nat.choose_succ_succ, Nat.add_mul, pow_succ']
      ring
  | t + 1, 0, _, htn => by omega
  | t + 1, n + 1, 0, htn => by
      simp only [badFixedCount]
      have ih1 := badFixedCount_step_untargeted t n 0 (by omega)
      have h0a : badFixedCount (n + 1) 0 t = 1 := badFixedCount_zero_fixed t (n + 1) (by omega)
      have h0b : badFixedCount (n + 1) 0 (t + 1) = 1 :=
        badFixedCount_zero_fixed (t + 1) (n + 1) htn
      have h0c : badFixedCount n 0 t = 1 := badFixedCount_zero_fixed t n (by omega)
      rw [h0c] at ih1
      rw [h0a]
      omega
  | t + 1, n + 1, f + 1, htn => by
      simp only [badFixedCount]
      have ih1 := badFixedCount_step_untargeted t n (f + 1) (by omega)
      have ih2 := badFixedCount_step_untargeted t n f (by omega)
      omega

/-- Exact hypergeometric clause-killing inequality in pure `Nat`: whenever `n ≤ 4 * (f - t)`,
`8 ^ t * badFixedCount n f t ≤ 7 ^ t * (Nat.choose n f * 2 ^ f)`. -/
theorem eight_pow_mul_badFixedCount_le :
    ∀ (t n f : Nat), n ≤ 4 * (f - t) →
      8 ^ t * badFixedCount n f t ≤ 7 ^ t * (Nat.choose n f * 2 ^ f)
  | 0, n, f, _ => by simp [badFixedCount]
  | t + 1, 0, f, _ => by simp only [badFixedCount, Nat.mul_zero]; exact Nat.zero_le _
  | t + 1, m + 1, 0, h => by omega
  | t + 1, m + 1, f' + 1, h => by
      have hf' : 1 ≤ f' := by omega
      have ih1 := eight_pow_mul_badFixedCount_le t m (f' + 1) (by omega)
      have ih2 := eight_pow_mul_badFixedCount_le t m f' (by omega)
      simp only [badFixedCount]
      have hch := Nat.choose_succ_right_eq m f'
      have hmf : m - f' ≤ 3 * (f' + 1) := by omega
      have hcm_le : Nat.choose m (f' + 1) ≤ 3 * Nat.choose m f' := by
        have hmul : Nat.choose m (f' + 1) * (f' + 1) ≤ 3 * Nat.choose m f' * (f' + 1) := by
          calc Nat.choose m (f' + 1) * (f' + 1)
              = Nat.choose m f' * (m - f') := hch
            _ ≤ Nat.choose m f' * (3 * (f' + 1)) := Nat.mul_le_mul_left _ hmf
            _ = 3 * Nat.choose m f' * (f' + 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have hstep : 8 * (Nat.choose m (f' + 1) * 2 ^ (f' + 1) + Nat.choose m f' * 2 ^ f') ≤
          7 * (Nat.choose (m + 1) (f' + 1) * 2 ^ (f' + 1)) := by
        rw [Nat.choose_succ_succ, pow_succ']
        have h2 : (16 * Nat.choose m (f' + 1) + 8 * Nat.choose m f') * 2 ^ f' ≤
            (14 * Nat.choose m (f' + 1) + 14 * Nat.choose m f') * 2 ^ f' :=
          Nat.mul_le_mul_right (2 ^ f') (by omega)
        calc 8 * (Nat.choose m (f' + 1) * (2 * 2 ^ f') + Nat.choose m f' * 2 ^ f')
            = (16 * Nat.choose m (f' + 1) + 8 * Nat.choose m f') * 2 ^ f' := by ring
          _ ≤ (14 * Nat.choose m (f' + 1) + 14 * Nat.choose m f') * 2 ^ f' := h2
          _ = 7 * ((Nat.choose m f' + Nat.choose m f'.succ) * (2 * 2 ^ f')) := by
              rw [show f'.succ = f' + 1 by rfl]; ring
      calc 8 ^ (t + 1) * (badFixedCount m (f' + 1) t + badFixedCount m f' t)
          = 8 * (8 ^ t * badFixedCount m (f' + 1) t + 8 ^ t * badFixedCount m f' t) := by
            rw [pow_succ']; ring
        _ ≤ 8 * (7 ^ t * (Nat.choose m (f' + 1) * 2 ^ (f' + 1)) +
              7 ^ t * (Nat.choose m f' * 2 ^ f')) :=
            Nat.mul_le_mul_left 8 (Nat.add_le_add ih1 ih2)
        _ = 7 ^ t * (8 * (Nat.choose m (f' + 1) * 2 ^ (f' + 1) +
              Nat.choose m f' * 2 ^ f')) := by ring
        _ ≤ 7 ^ t * (7 * (Nat.choose (m + 1) (f' + 1) * 2 ^ (f' + 1))) :=
            Nat.mul_le_mul_left _ hstep
        _ = 7 ^ (t + 1) * (Nat.choose (m + 1) (f' + 1) * 2 ^ (f' + 1)) := by
            rw [pow_succ']; ring

/-- Set of `n`-variable restrictions fixing exactly `f` coordinates. -/
def RestrOfFixed (n f : Nat) : Finset (Restr n) :=
  Finset.univ.filter (fun ρ => (Finset.univ.filter (fun v => ρ v ≠ none)).card = f)

/-- `RestrOfFixed n f = RestrOfStars n (n - f)` whenever `f ≤ n`. -/
theorem restrOfFixed_eq_restrOfStars {n f : Nat} (hfn : f ≤ n) :
    RestrOfFixed n f = RestrOfStars n (n - f) := by
  ext ρ
  simp only [RestrOfFixed, RestrOfStars, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun v => ρ v = none)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have h1 : (Finset.univ.filter (fun v => ρ v = none)) = liveVars ρ := by
    ext v; simp [liveVars]
  have h2 : (Finset.univ.filter (fun v => ¬ ρ v = none)) =
      Finset.univ.filter (fun v => ρ v ≠ none) := by
    ext v; simp
  rw [h1, h2] at hsum
  have hst : (liveVars ρ).card = stars ρ := rfl
  rw [hst] at hsum
  omega

/-- Exact count of `f`-fixed restrictions avoiding `some (g v)` on `v ∈ S`: equals
`badFixedCount n f S.card`. -/
theorem card_restrOfFixed_avoiding_finset :
    ∀ (n f : Nat) (S : Finset (Fin n)) (g : Fin n → Bool),
      ((RestrOfFixed n f).filter (fun ρ => ∀ v ∈ S, ρ v ≠ some (g v))).card =
        badFixedCount n f S.card
  | 0, f, S, g => by
      have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem (fun v => Fin.elim0 v)
      subst hSe
      simp only [Finset.card_empty, badFixedCount]
      cases f with
      | zero =>
          have h1 : (RestrOfFixed 0 0).filter (fun ρ => ∀ v ∈ (∅ : Finset (Fin 0)),
              ρ v ≠ some (g v)) = Finset.univ := by
            ext ρ
            simp only [RestrOfFixed, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, false_implies, implies_true, and_true, iff_true]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v; exact Fin.elim0 v
          rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
          simp
      | succ f' =>
          have h2 : ((RestrOfFixed 0 (f' + 1)).filter
              (fun ρ => ∀ v ∈ (∅ : Finset (Fin 0)), ρ v ≠ some (g v))) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro ρ hρ
            simp only [RestrOfFixed, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
            have h0 : (Finset.univ.filter (fun v : Fin 0 => ρ v ≠ none)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro v; exact Fin.elim0 v
            omega
          rw [h2, Finset.card_empty]
          simp
  | n + 1, f, S, g => by
      let S' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.succ ∈ S)
      let g' : Fin n → Bool := fun i => g i.succ
      let T : Finset (Restr (n + 1)) :=
        (RestrOfFixed (n + 1) f).filter (fun ρ => ∀ v ∈ S, ρ v ≠ some (g v))
      let T' : Nat → Finset (Restr n) := fun f' =>
        (RestrOfFixed n f').filter (fun ρ' => ∀ i ∈ S', ρ' i ≠ some (g' i))
      let consR : Option Bool → Restr n → Restr (n + 1) :=
        fun o ρ' v => if hv : v.val = 0 then o else ρ' ⟨v.val - 1, by omega⟩
      have hcons_zero : ∀ o ρ', consR o ρ' 0 = o := fun o ρ' => by simp [consR]
      have hcons_succ : ∀ o ρ' (i : Fin n), consR o ρ' i.succ = ρ' i := by
        intro o ρ' i; simp [consR]
      have hcons_eta : ∀ ρ : Restr (n + 1), consR (ρ 0) (fun i => ρ i.succ) = ρ := by
        intro ρ; funext v
        rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨i, rfl⟩
        · exact hcons_zero (ρ 0) (fun i => ρ i.succ)
        · exact hcons_succ (ρ 0) (fun i => ρ i.succ) i
      have hfix_split : ∀ ρ : Restr (n + 1),
          (Finset.univ.filter (fun v : Fin (n + 1) => ρ v ≠ none)).card =
            (if ρ 0 ≠ none then 1 else 0) +
              (Finset.univ.filter (fun i : Fin n => ρ i.succ ≠ none)).card := by
        intro ρ
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      have hav_split : ∀ ρ : Restr (n + 1),
          (∀ v ∈ S, ρ v ≠ some (g v)) ↔
            (((0 : Fin (n + 1)) ∈ S → ρ 0 ≠ some (g 0)) ∧
              ∀ i ∈ S', ρ i.succ ≠ some (g' i)) := by
        intro ρ
        constructor
        · intro h
          exact ⟨fun h0 => h 0 h0, fun i hi => h i.succ (Finset.mem_filter.mp hi).2⟩
        · rintro ⟨h0, htail⟩ v hv
          rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨i, rfl⟩
          · exact h0 hv
          · exact htail i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      have hSc_split : S.card = (if (0 : Fin (n + 1)) ∈ S then 1 else 0) + S'.card := by
        have hL : S.card = (Finset.univ.filter (fun v : Fin (n + 1) => v ∈ S)).card := by
          congr 1; ext v; simp
        rw [hL, Finset.card_filter, Fin.sum_univ_succ]
        congr 1
        simp only [S', Finset.card_filter]
      have hfiber_eq : ∀ (o : Option Bool) (f_rem : Nat),
          (if o ≠ none then 1 else 0) + f_rem = f →
          ((0 : Fin (n + 1)) ∈ S → o ≠ some (g 0)) →
          (T.filter (fun ρ => ρ 0 = o)).card = (T' f_rem).card := by
        intro o f_rem hf_rel ho
        have hbij :
            { ρ : Restr (n + 1) // ρ ∈ T.filter (fun ρ => ρ 0 = o) } ≃
            { ρ' : Restr n // ρ' ∈ T' f_rem } :=
          ⟨fun ρ => ⟨fun i => ρ.1 i.succ, by
              have hρ := Finset.mem_filter.mp ρ.2
              have hT := Finset.mem_filter.mp hρ.1
              have hfix := (Finset.mem_filter.mp hT.1).2
              rw [hfix_split ρ.1, hρ.2] at hfix
              have htail_fix : (Finset.univ.filter (fun i : Fin n => ρ.1 i.succ ≠ none)).card =
                  f_rem := by omega
              have htail_av := (hav_split ρ.1).mp hT.2 |>.2
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail_fix⟩,
                htail_av⟩⟩,
           fun ρ' => ⟨consR o ρ'.1, by
              have hρ' := Finset.mem_filter.mp ρ'.2
              have hfix' := (Finset.mem_filter.mp hρ'.1).2
              have hfix_c :
                  (Finset.univ.filter (fun v : Fin (n + 1) => consR o ρ'.1 v ≠ none)).card = f := by
                rw [hfix_split, hcons_zero]
                have hcongr : (Finset.univ.filter (fun i : Fin n => consR o ρ'.1 i.succ ≠ none)) =
                    Finset.univ.filter (fun i : Fin n => ρ'.1 i ≠ none) := by
                  ext i; simp [hcons_succ]
                rw [hcongr, hfix', hf_rel]
              have hav_c : ∀ v ∈ S, consR o ρ'.1 v ≠ some (g v) := by
                rw [hav_split]
                refine ⟨fun h0 => by rw [hcons_zero]; exact ho h0, fun i hi => ?_⟩
                rw [hcons_succ]; exact hρ'.2 i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix_c⟩, hav_c⟩, hcons_zero _ _⟩⟩,
           fun ρ => Subtype.ext (by
              have h0 : ρ.1 0 = o := (Finset.mem_filter.mp ρ.2).2
              simpa [h0] using hcons_eta ρ.1),
           fun ρ' => Subtype.ext (by funext i; exact hcons_succ o ρ'.1 i)⟩
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        exact Fintype.card_congr hbij
      have hfiber_zero_of_fix : ∀ (o : Option Bool), o ≠ none → f = 0 →
          (T.filter (fun ρ => ρ 0 = o)).card = 0 := by
        intro o ho hf0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ρ hρ1 hρ0
        have hfix := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ1).1).2
        rw [hfix_split ρ, hρ0] at hfix
        simp only [ne_eq, ho, not_false_eq_true, ↓reduceIte, hf0] at hfix
        omega
      have hfiber_zero_of_hit : ∀ b : Bool, (0 : Fin (n + 1)) ∈ S → g 0 = b →
          (T.filter (fun ρ => ρ 0 = some b)).card = 0 := by
        intro b h0 hgb
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ρ hρ1 hρ0
        have hav := (Finset.mem_filter.mp hρ1).2 0 h0
        rw [hρ0, hgb] at hav
        exact hav rfl
      let opts : Finset (Option Bool) := {none, some false, some true}
      have hopts_mem : ∀ ρ ∈ (T : Finset (Restr (n + 1))), (ρ 0 : Option Bool) ∈ opts := by
        intro ρ _
        cases ρ 0 with
        | none => simp [opts]
        | some b => cases b <;> simp [opts]
      have hpart := Finset.card_eq_sum_card_fiberwise (f := fun ρ : Restr (n + 1) => ρ 0)
        (s := T) (t := opts) (fun ρ hρ => hopts_mem ρ (Finset.mem_coe.mp hρ))
      have hsum_opts :
          ∑ o ∈ opts, (T.filter (fun ρ => ρ 0 = o)).card =
            (T.filter (fun ρ => ρ 0 = none)).card +
            (T.filter (fun ρ => ρ 0 = some false)).card +
            (T.filter (fun ρ => ρ 0 = some true)).card := by
        have h1 : (none : Option Bool) ∉ ({some false, some true} : Finset (Option Bool)) := by
          decide
        have h2 : (some false : Option Bool) ∉ ({some true} : Finset (Option Bool)) := by
          decide
        change ∑ o ∈ insert none (insert (some false) {some true}),
            (T.filter (fun ρ => ρ 0 = o)).card = _
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
        ring
      rw [hsum_opts] at hpart
      have ih_eq : ∀ f_rem, (T' f_rem).card = badFixedCount n f_rem S'.card :=
        fun f_rem => card_restrOfFixed_avoiding_finset n f_rem S' g'
      have hnone_c : (T.filter (fun ρ => ρ 0 = none)).card = badFixedCount n f S'.card := by
        rw [hfiber_eq none f (by simp) (fun _ => by simp), ih_eq f]
      cases f with
      | zero =>
          have hff : (T.filter (fun ρ => ρ 0 = some false)).card = 0 :=
            hfiber_zero_of_fix (some false) (by simp) rfl
          have hft : (T.filter (fun ρ => ρ 0 = some true)).card = 0 :=
            hfiber_zero_of_fix (some true) (by simp) rfl
          have hsum0 : T.card = badFixedCount n 0 S'.card := by
            rw [hpart, hnone_c, hff, hft]; omega
          have hS_le : S.card ≤ n + 1 := by
            simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
          have hSc_le : S'.card ≤ n := by
            simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S'
          have h1 : badFixedCount n 0 S'.card = 1 :=
            badFixedCount_zero_fixed S'.card n hSc_le
          have h2 : badFixedCount (n + 1) 0 S.card = 1 :=
            badFixedCount_zero_fixed S.card (n + 1) hS_le
          exact hsum0.trans (h1.trans h2.symm)
      | succ f' =>
          by_cases h0 : (0 : Fin (n + 1)) ∈ S
          · rw [hSc_split]
            simp only [h0, ↓reduceIte, add_comm 1 S'.card, badFixedCount]
            cases hg0 : g 0
            · have hff : (T.filter (fun ρ => ρ 0 = some false)).card = 0 :=
                hfiber_zero_of_hit false h0 hg0
              have hft : (T.filter (fun ρ => ρ 0 = some true)).card =
                  badFixedCount n f' S'.card := by
                rw [hfiber_eq (some true) f'
                    (by simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]; omega)
                    (fun _ => by simp [hg0]), ih_eq f']
              rw [hpart, hnone_c, hff, hft, Nat.add_zero]
            · have hft : (T.filter (fun ρ => ρ 0 = some true)).card = 0 :=
                hfiber_zero_of_hit true h0 hg0
              have hff : (T.filter (fun ρ => ρ 0 = some false)).card =
                  badFixedCount n f' S'.card := by
                rw [hfiber_eq (some false) f'
                    (by simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]; omega)
                    (fun _ => by simp [hg0]), ih_eq f']
              rw [hpart, hnone_c, hff, hft, Nat.add_zero]
          · rw [hSc_split]
            simp only [h0, ↓reduceIte, Nat.zero_add]
            have hff : (T.filter (fun ρ => ρ 0 = some false)).card =
                badFixedCount n f' S'.card := by
              rw [hfiber_eq (some false) f'
                  (by simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]; omega)
                  (fun hh => absurd hh h0), ih_eq f']
            have hft : (T.filter (fun ρ => ρ 0 = some true)).card =
                badFixedCount n f' S'.card := by
              rw [hfiber_eq (some true) f'
                  (by simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]; omega)
                  (fun hh => absurd hh h0), ih_eq f']
            have hSc_le : S'.card ≤ n := by
              simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S'
            rw [hpart, hnone_c, hff, hft, badFixedCount_step_untargeted S'.card n f' hSc_le]
            omega

/-- Exact complementary-literal-guarded clause-killing bound over `RestrOfStars n s`: for any
list of literals `L` spanning `≥ t` distinct variables, if `n ≤ 4 * (n - s - t)` and `s ≤ n`,
then `#{ρ ∈ RestrOfStars n s | ∀ l ∈ L, l.restrict ρ ≠ some true} * 8 ^ t ≤ 7 ^ t * (RestrOfStars n s).card`. -/
theorem card_restrOfStars_avoiding_lits_le {n s t : Nat} (hsn : s ≤ n) (L : List (Lit n))
    (ht : t ≤ (L.map Lit.var).toFinset.card) (hguard : n ≤ 4 * (n - s - t)) :
    ((RestrOfStars n s).filter (fun ρ => ∀ l ∈ L, l.restrict ρ ≠ some true)).card * 8 ^ t ≤
      7 ^ t * (RestrOfStars n s).card := by
  let V := (L.map Lit.var).toFinset
  obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq ht
  have hrep : ∀ v ∈ S, ∃ l ∈ L, l.var = v := by
    intro v hv
    have hv' : v ∈ V := hSV hv
    rw [List.mem_toFinset, List.mem_map] at hv'
    exact hv'
  let g : Fin n → Bool := fun v =>
    if hv : v ∈ S then (Classical.choose (hrep v hv)).satVal else false
  have hsub :
      (RestrOfStars n s).filter (fun ρ => ∀ l ∈ L, l.restrict ρ ≠ some true) ⊆
      (RestrOfFixed n (n - s)).filter (fun ρ => ∀ v ∈ S, ρ v ≠ some (g v)) := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ ⊢
    refine ⟨?_, ?_⟩
    · rw [restrOfFixed_eq_restrOfStars (by omega), show n - (n - s) = s by omega]
      exact hρ.1
    · intro v hv hbad
      dsimp only [g] at hbad
      simp only [hv, ↓reduceDIte] at hbad
      have hlv := Classical.choose_spec (hrep v hv)
      apply hρ.2 (Classical.choose (hrep v hv)) hlv.1
      simp only [Lit.restrict]
      rw [hlv.2, hbad]
      dsimp only [Lit.satVal]
      cases (Classical.choose (hrep v hv)).neg <;> rfl
  have hc1 := Finset.card_le_card hsub
  rw [card_restrOfFixed_avoiding_finset n (n - s) S g, hSc] at hc1
  have h87 := eight_pow_mul_badFixedCount_le t n (n - s) hguard
  rw [show Nat.choose n (n - s) = Nat.choose n s from
      by rw [← Nat.choose_symm (by omega : n - s ≤ n), show n - (n - s) = s by omega],
    ← card_restrOfStars n s] at h87
  calc ((RestrOfStars n s).filter (fun ρ => ∀ l ∈ L, l.restrict ρ ≠ some true)).card * 8 ^ t
      ≤ badFixedCount n (n - s) t * 8 ^ t := Nat.mul_le_mul_right _ hc1
    _ = 8 ^ t * badFixedCount n (n - s) t := mul_comm _ _
    _ ≤ 7 ^ t * (RestrOfStars n s).card := h87

/-- Companion `RS17MonotoneApproxMajCircuitCore.chernoff_lower_fin` bridge: on `M` independent
uniform Boolean literal choices (`good := id`), at most `2^M * exp (- M / 32)` assignments
satisfy `≤ M / 4` literals. -/
theorem rs17_chernoff_clause_kill_bound (M : Nat) :
    ((Finset.univ.filter (fun ω : Fin M → Bool =>
        ((Finset.univ.filter (fun i : Fin M => ω i = true)).card : ℝ) ≤
          (1 / 4 : ℝ) * (M : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ M * Real.exp (-(M : ℝ) / 32) := by
  have hq : (1 / 2 : ℝ) ≤
      ((Finset.univ.filter (fun a : Bool => a = true)).card : ℝ) /
        (Fintype.card Bool : ℝ) := by
    have hcard_f : (Finset.univ.filter (fun a : Bool => a = true)).card = 1 := by decide
    rw [hcard_f, Fintype.card_bool]
    norm_num
  have hch := PNP.RS17MonotoneApproxMajCircuitCore.chernoff_lower_fin M (fun b : Bool => b)
    (p₀ := 1 / 2) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hq
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hch
  convert hch using 2
  · congr 1; ext ω; norm_num
  · ring_nf

/-- **Free-Set Averaging Lemma (`exists_good_freeSet_of_star_bound`):**
If the fraction of `s`-star restrictions satisfying predicate `Bad` is at most `num / den`, then
there exists a fixed subset `S` of `s` free variables such that at most `(num / den) * 2 ^ (n - s)`
assignments `y` outside `S` yield `Bad (mkRestr S y)`. -/
theorem exists_good_freeSet_of_star_bound {n s : Nat} (hsn : s ≤ n)
    (Bad : Restr n → Prop) [DecidablePred Bad] (num den : Nat)
    (hle : ((RestrOfStars n s).filter Bad).card * den ≤ num * (RestrOfStars n s).card) :
    ∃ S : Finset (Fin n), S.card = s ∧
      ((Finset.univ : Finset ({ v : Fin n // v ∉ S } → Bool)).filter
          (fun y => Bad (mkRestr S y))).card * den ≤
        num * 2 ^ (n - s) := by
  by_contra hnone
  push Not at hnone
  have hchoose_pos : 0 < Nat.choose n s := Nat.choose_pos hsn
  let Pset := (Finset.univ : Finset (Fin n)).powersetCard s
  have hfib := Finset.card_eq_sum_card_fiberwise (f := liveVars)
    (s := (RestrOfStars n s).filter Bad) (t := Pset) (fun ρ hρ => by
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      have hρ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hρ)).1
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hρ').2⟩)
  have hsum_gt :
      ∑ _S ∈ Pset, num * 2 ^ (n - s) <
        ((RestrOfStars n s).filter Bad).card * den := by
    rw [hfib, Finset.sum_mul]
    apply Finset.sum_lt_sum_of_nonempty
    · obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (by simpa using hsn : s ≤ (Finset.univ : Finset (Fin n)).card)
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩⟩
    · intro S hS
      have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hgt := hnone S hSc
      have hbij_card :
          (((RestrOfStars n s).filter Bad).filter (fun ρ => liveVars ρ = S)).card =
          ((Finset.univ : Finset ({ v : Fin n // v ∉ S } → Bool)).filter
            (fun y => Bad (mkRestr S y))).card := by
        have hbij :
            { ρ : Restr n // ρ ∈ ((RestrOfStars n s).filter Bad).filter (fun ρ => liveVars ρ = S) } ≃
            { y : { v : Fin n // v ∉ S } → Bool // Bad (mkRestr S y) } :=
          ⟨fun ρ => ⟨fun v => (ρ.1 v.1).getD false, by
              have hρm := Finset.mem_filter.mp ρ.2
              have hbad : Bad ρ.1 := (Finset.mem_filter.mp hρm.1).2
              rwa [mkRestr_getD_eq hρm.2]⟩,
           fun y => ⟨mkRestr S y.1, by
              rw [Finset.mem_filter, Finset.mem_filter, RestrOfStars, Finset.mem_filter]
              exact ⟨⟨⟨Finset.mem_univ _, by rw [stars_mkRestr, hSc]⟩, y.2⟩,
                liveVars_mkRestr S y.1⟩⟩,
           fun ρ => Subtype.ext (mkRestr_getD_eq (Finset.mem_filter.mp ρ.2).2),
           fun y => Subtype.ext (by funext v; have hv : v.1 ∉ S := v.2; simp [mkRestr, hv])⟩
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        have heq2 : Fintype.card { y : { v : Fin n // v ∉ S } → Bool // Bad (mkRestr S y) } =
            Fintype.card { y // y ∈ (Finset.univ : Finset ({ v : Fin n // v ∉ S } → Bool)).filter
              (fun y => Bad (mkRestr S y)) } :=
          Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))
        rw [← heq2]
        exact Fintype.card_congr hbij
      rw [hbij_card]
      exact hgt
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum_gt
  rw [card_restrOfStars] at hle
  have hmul : Nat.choose n s * (num * 2 ^ (n - s)) = num * (Nat.choose n s * 2 ^ (n - s)) := by
    ring
  rw [hmul] at hsum_gt
  omega

/-- Valid clause predicate for a Boolean function `f`: `f x = true → Clause.eval c x = true`. -/
def IsValidClause {n : Nat} (f : (Fin n → Bool) → Bool) (c : Clause n) : Prop :=
  ∀ x : Fin n → Bool, f x = true → Clause.eval c x = true

/-- Prime clause predicate (Wegener 1987, Ch. 2): `c` is a valid clause of `f` and dropping any
literal occurrence destroys validity. -/
def IsPrimeClause {n : Nat} (f : (Fin n → Bool) → Bool) (c : Clause n) : Prop :=
  IsValidClause f c ∧ ∀ l ∈ c, ¬ IsValidClause f (c.erase l)

/-- Every valid clause `c` covering a falsifying input `a` contains a prime clause `p` covering `a`. -/
theorem exists_primeClause_subset {n : Nat} {f : (Fin n → Bool) → Bool} :
    ∀ (c : Clause n), IsValidClause f c →
      ∃ p : Clause n, IsPrimeClause f p ∧ (∀ l ∈ p, l ∈ c) ∧
        (∀ a : Fin n → Bool, Clause.eval c a = false → Clause.eval p a = false) := by
  intro c
  induction hc_len : c.length using Nat.strong_induction_on generalizing c with
  | h m ih =>
      intro hval
      by_cases hp : ∃ l ∈ c, IsValidClause f (c.erase l)
      · rcases hp with ⟨l, hl, hval'⟩
        have hlt : (c.erase l).length < m := by
          rw [← hc_len, List.length_erase_of_mem hl]
          have hpos := List.length_pos_of_mem hl
          omega
        rcases ih (c.erase l).length hlt (c.erase l) rfl hval' with ⟨p, hpp, hsub, hcov⟩
        refine ⟨p, hpp, fun l' hl' => List.mem_of_mem_erase (hsub l' hl'), fun a ha => ?_⟩
        apply hcov a
        unfold Clause.eval at ha ⊢
        cases hres : (c.erase l).any (fun x => Lit.eval x a)
        · rfl
        · rcases List.any_eq_true.mp hres with ⟨x, hx, hxt⟩
          have hxc : x ∈ c := List.mem_of_mem_erase hx
          have hbad : (c.any (fun y => Lit.eval y a)) = true :=
            List.any_eq_true.mpr ⟨x, hxc, hxt⟩
          rw [ha] at hbad; cases hbad
      · push Not at hp
        exact ⟨c, ⟨hval, hp⟩, fun _ h => h, fun _ h => h⟩

/-- **Wegener (`1987`, Chapter 2, `Lemma 2.2`) Essential Prime Clause Lower Bound:**
If `primes : List (Clause n)` is a `Nodup` list of prime clauses of `f`, and each `p ∈ primes` has
a witness input `a ∈ f⁻¹(0)` covered exclusively by `p` among all prime clauses of `f`, then every
CNF `C` computing `f` has `primes.length ≤ C.length`. -/
theorem wegener_essential_clauses_lb {n : Nat} {f : (Fin n → Bool) → Bool}
    (primes : List (Clause n)) (hnd : primes.Nodup)
    (hess : ∀ p ∈ primes, ∃ a : Fin n → Bool,
      f a = false ∧ Clause.eval p a = false ∧
      ∀ q : Clause n, IsPrimeClause f q → Clause.eval q a = false → q = p)
    (C : CNF n) (hC : ∀ x : Fin n → Bool, CNF.eval C x = f x) :
    primes.length ≤ C.length := by
  have hmap : ∀ p ∈ primes, ∃ c ∈ C, ∃ a : Fin n → Bool,
      f a = false ∧ Clause.eval c a = false ∧ Clause.eval p a = false ∧
      ∀ q : Clause n, IsPrimeClause f q → Clause.eval q a = false → q = p := by
    intro p hp
    rcases hess p hp with ⟨a, hfa, hpa, huniq⟩
    have hc_false : CNF.eval C a = false := by rw [hC a, hfa]
    have hnot_all : ¬ ∀ c ∈ C, Clause.eval c a = true := by
      intro hall
      have ht : CNF.eval C a = true := List.all_eq_true.mpr hall
      rw [ht] at hc_false; cases hc_false
    push Not at hnot_all
    rcases hnot_all with ⟨c, hcC, hca⟩
    have hca_f : Clause.eval c a = false := Bool.eq_false_iff.mpr hca
    exact ⟨c, hcC, a, hfa, hca_f, hpa, huniq⟩
  let pick : Clause n → Clause n := fun p =>
    if hp : p ∈ primes then Classical.choose (hmap p hp) else []
  have hmem_C : ∀ p ∈ primes, pick p ∈ C := by
    intro p hp; dsimp [pick]; simp only [hp, ↓reduceDIte]
    exact (Classical.choose_spec (hmap p hp)).1
  have hinj : ∀ p₁ ∈ primes, ∀ p₂ ∈ primes, pick p₁ = pick p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp [pick] at heq
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    rcases Classical.choose_spec (hmap p₁ hp₁) with ⟨hc1C, a₁, _, hc1a1, _, hu1⟩
    rcases Classical.choose_spec (hmap p₂ hp₂) with ⟨_, a₂, _, hc2a2, _, hu2⟩
    have hval1 : IsValidClause f (Classical.choose (hmap p₁ hp₁)) := by
      intro x hx
      have hCx : CNF.eval C x = true := by rw [hC x, hx]
      exact List.all_eq_true.mp hCx _ hc1C
    rcases exists_primeClause_subset (Classical.choose (hmap p₁ hp₁)) hval1 with
      ⟨q, hqp, _, hqcov⟩
    have hq1 : q = p₁ := hu1 q hqp (hqcov a₁ hc1a1)
    have hq2 : q = p₂ := hu2 q hqp (hqcov a₂ (heq ▸ hc2a2))
    exact hq1.symm.trans hq2
  have hsub : primes.map pick ⊆ C := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
    exact hmem_C p hp
  have hnd_map : (primes.map pick).Nodup := (List.nodup_map_iff_inj_on hnd).mpr hinj
  have hfin : (primes.map pick).toFinset ⊆ C.toFinset := by
    intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hsub hx
  have hc1 := Finset.card_le_card hfin
  rw [List.toFinset_card_of_nodup hnd_map] at hc1
  calc primes.length = (primes.map pick).length := (List.length_map _).symm
    _ ≤ C.toFinset.card := hc1
    _ ≤ C.length := List.toFinset_card_le C

/-- Valid term (implicant) predicate for a Boolean function `f`. -/
def IsValidTerm {n : Nat} (f : (Fin n → Bool) → Bool) (t : Term n) : Prop :=
  ∀ x : Fin n → Bool, Term.eval t x = true → f x = true

/-- Prime implicant predicate for a Boolean function `f`. -/
def IsPrimeTerm {n : Nat} (f : (Fin n → Bool) → Bool) (t : Term n) : Prop :=
  IsValidTerm f t ∧ ∀ l ∈ t, ¬ IsValidTerm f (t.erase l)

/-- Every valid term `t` covering a `1`-input `a` contains a prime term `p` covering `a`. -/
theorem exists_primeTerm_subset {n : Nat} {f : (Fin n → Bool) → Bool} :
    ∀ (t : Term n), IsValidTerm f t →
      ∃ p : Term n, IsPrimeTerm f p ∧ (∀ l ∈ p, l ∈ t) ∧
        (∀ a : Fin n → Bool, Term.eval t a = true → Term.eval p a = true) := by
  intro t
  induction ht_len : t.length using Nat.strong_induction_on generalizing t with
  | h m ih =>
      intro hval
      by_cases hp : ∃ l ∈ t, IsValidTerm f (t.erase l)
      · rcases hp with ⟨l, hl, hval'⟩
        have hlt : (t.erase l).length < m := by
          rw [← ht_len, List.length_erase_of_mem hl]
          have hpos := List.length_pos_of_mem hl
          omega
        rcases ih (t.erase l).length hlt (t.erase l) rfl hval' with ⟨p, hpp, hsub, hcov⟩
        refine ⟨p, hpp, fun l' hl' => List.mem_of_mem_erase (hsub l' hl'), fun a ha => ?_⟩
        apply hcov a
        unfold Term.eval at ha ⊢
        exact List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp ha x (List.mem_of_mem_erase hx))
      · push Not at hp
        exact ⟨t, ⟨hval, hp⟩, fun _ h => h, fun _ h => h⟩

/-- **Wegener (`1987`, Chapter 2, `Lemma 2.2`) Essential Prime Implicant Lower Bound:**
If `primes : List (Term n)` is a `Nodup` list of prime implicants of `f` each uniquely covering some
`a ∈ f⁻¹(1)`, then every DNF `D` computing `f` has `primes.length ≤ D.length`. -/
theorem wegener_essential_terms_lb {n : Nat} {f : (Fin n → Bool) → Bool}
    (primes : List (Term n)) (hnd : primes.Nodup)
    (hess : ∀ p ∈ primes, ∃ a : Fin n → Bool,
      f a = true ∧ Term.eval p a = true ∧
      ∀ q : Term n, IsPrimeTerm f q → Term.eval q a = true → q = p)
    (D : DNF n) (hD : ∀ x : Fin n → Bool, DNF.eval D x = f x) :
    primes.length ≤ D.length := by
  have hmap : ∀ p ∈ primes, ∃ t ∈ D, ∃ a : Fin n → Bool,
      f a = true ∧ Term.eval t a = true ∧ Term.eval p a = true ∧
      ∀ q : Term n, IsPrimeTerm f q → Term.eval q a = true → q = p := by
    intro p hp
    rcases hess p hp with ⟨a, hfa, hpa, huniq⟩
    have hd_true : DNF.eval D a = true := by rw [hD a, hfa]
    simp only [DNF.eval, List.any_eq_true] at hd_true
    rcases hd_true with ⟨t, htD, hta⟩
    exact ⟨t, htD, a, hfa, hta, hpa, huniq⟩
  let pick : Term n → Term n := fun p =>
    if hp : p ∈ primes then Classical.choose (hmap p hp) else []
  have hmem_D : ∀ p ∈ primes, pick p ∈ D := by
    intro p hp; dsimp [pick]; simp only [hp, ↓reduceDIte]
    exact (Classical.choose_spec (hmap p hp)).1
  have hinj : ∀ p₁ ∈ primes, ∀ p₂ ∈ primes, pick p₁ = pick p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp [pick] at heq
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    rcases Classical.choose_spec (hmap p₁ hp₁) with ⟨ht1D, a₁, _, ht1a1, _, hu1⟩
    rcases Classical.choose_spec (hmap p₂ hp₂) with ⟨_, a₂, _, ht2a2, _, hu2⟩
    have hval1 : IsValidTerm f (Classical.choose (hmap p₁ hp₁)) := by
      intro x hx
      rw [← hD x]
      exact List.any_eq_true.mpr ⟨_, ht1D, hx⟩
    rcases exists_primeTerm_subset (Classical.choose (hmap p₁ hp₁)) hval1 with
      ⟨q, hqp, _, hqcov⟩
    have hq1 : q = p₁ := hu1 q hqp (hqcov a₁ ht1a1)
    have hq2 : q = p₂ := hu2 q hqp (hqcov a₂ (heq ▸ ht2a2))
    exact hq1.symm.trans hq2
  have hsub : primes.map pick ⊆ D := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
    exact hmem_D p hp
  have hnd_map : (primes.map pick).Nodup := (List.nodup_map_iff_inj_on hnd).mpr hinj
  have hfin : (primes.map pick).toFinset ⊆ D.toFinset := by
    intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hsub hx
  have hc1 := Finset.card_le_card hfin
  rw [List.toFinset_card_of_nodup hnd_map] at hc1
  calc primes.length = (primes.map pick).length := (List.length_map _).symm
    _ ≤ D.toFinset.card := hc1
    _ ≤ D.length := List.toFinset_card_le D

private theorem injOn_toFinset_of_nodup_map {α : Type*} [DecidableEq α] :
    ∀ {xs : List (List α)}, (xs.map List.toFinset).Nodup →
      ∀ a ∈ xs, ∀ b ∈ xs, a.toFinset = b.toFinset → a = b
  | [], _, _, ha, _, _, _ => by cases ha
  | x :: xs, hnd, a, ha, b, hb, heq => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp ha with rfl | ha' <;>
        rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd ⟨b, hb', heq.symm⟩ hnd.1
      · exact absurd ⟨a, ha', heq⟩ hnd.1
      · exact injOn_toFinset_of_nodup_map hnd.2 a ha' b hb' heq

/-- **Wegener (`1987`, Chapter 2, `Lemma 2.2`, Permutation-Invariant Finset Version — CNF):**
If `primes : List (Clause n)` has pairwise distinct `.toFinset` literal sets and each `p ∈ primes`
has an input `a ∈ f⁻¹(0)` such that every prime clause `q` of `f` falsifying `a` satisfies
`q.toFinset = p.toFinset`, then every CNF `C` computing `f` satisfies `primes.length ≤ C.length`. -/
theorem wegener_essential_clauses_lb_finset {n : Nat} {f : (Fin n → Bool) → Bool}
    (primes : List (Clause n)) (hnd : (primes.map List.toFinset).Nodup)
    (hess : ∀ p ∈ primes, ∃ a : Fin n → Bool,
      f a = false ∧ Clause.eval p a = false ∧
      ∀ q : Clause n, IsPrimeClause f q → Clause.eval q a = false → q.toFinset = p.toFinset)
    (C : CNF n) (hC : ∀ x : Fin n → Bool, CNF.eval C x = f x) :
    primes.length ≤ C.length := by
  have hmap : ∀ p ∈ primes, ∃ c ∈ C, ∃ a : Fin n → Bool,
      f a = false ∧ Clause.eval c a = false ∧ Clause.eval p a = false ∧
      ∀ q : Clause n, IsPrimeClause f q → Clause.eval q a = false → q.toFinset = p.toFinset := by
    intro p hp
    rcases hess p hp with ⟨a, hfa, hpa, huniq⟩
    have hc_false : CNF.eval C a = false := by rw [hC a, hfa]
    have hnot_all : ¬ ∀ c ∈ C, Clause.eval c a = true := by
      intro hall
      have ht : CNF.eval C a = true := List.all_eq_true.mpr hall
      rw [ht] at hc_false; cases hc_false
    push Not at hnot_all
    rcases hnot_all with ⟨c, hcC, hca⟩
    exact ⟨c, hcC, a, hfa, Bool.eq_false_iff.mpr hca, hpa, huniq⟩
  let pick : Clause n → Clause n := fun p =>
    if hp : p ∈ primes then Classical.choose (hmap p hp) else []
  have hmem_C : ∀ p ∈ primes, pick p ∈ C := by
    intro p hp; dsimp [pick]; simp only [hp, ↓reduceDIte]
    exact (Classical.choose_spec (hmap p hp)).1
  have hinj : ∀ p₁ ∈ primes, ∀ p₂ ∈ primes, pick p₁ = pick p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp [pick] at heq
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    rcases Classical.choose_spec (hmap p₁ hp₁) with ⟨hc1C, a₁, _, hc1a1, _, hu1⟩
    rcases Classical.choose_spec (hmap p₂ hp₂) with ⟨_, a₂, _, hc2a2, _, hu2⟩
    have hval1 : IsValidClause f (Classical.choose (hmap p₁ hp₁)) := by
      intro x hx
      have hCx : CNF.eval C x = true := by rw [hC x, hx]
      exact List.all_eq_true.mp hCx _ hc1C
    rcases exists_primeClause_subset (Classical.choose (hmap p₁ hp₁)) hval1 with
      ⟨q, hqp, _, hqcov⟩
    have hq1 : q.toFinset = p₁.toFinset := hu1 q hqp (hqcov a₁ hc1a1)
    have hq2 : q.toFinset = p₂.toFinset := hu2 q hqp (hqcov a₂ (heq ▸ hc2a2))
    exact injOn_toFinset_of_nodup_map hnd p₁ hp₁ p₂ hp₂ (hq1.symm.trans hq2)
  have hnd_p : primes.Nodup := List.Nodup.of_map List.toFinset hnd
  have hnd_map : (primes.map pick).Nodup := (List.nodup_map_iff_inj_on hnd_p).mpr hinj
  have hfin : (primes.map pick).toFinset ⊆ C.toFinset := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    rw [List.mem_toFinset]; exact hmem_C p hp
  have hc1 := Finset.card_le_card hfin
  rw [List.toFinset_card_of_nodup hnd_map] at hc1
  calc primes.length = (primes.map pick).length := (List.length_map _).symm
    _ ≤ C.toFinset.card := hc1
    _ ≤ C.length := List.toFinset_card_le C

/-- **Wegener (`1987`, Chapter 2, `Lemma 2.2`, Permutation-Invariant Finset Version — DNF):**
If `primes : List (Term n)` has pairwise distinct `.toFinset` literal sets and each `p ∈ primes`
has an input `a ∈ f⁻¹(1)` such that every prime implicant `q` of `f` covering `a` satisfies
`q.toFinset = p.toFinset`, then every DNF `D` computing `f` satisfies `primes.length ≤ D.length`. -/
theorem wegener_essential_terms_lb_finset {n : Nat} {f : (Fin n → Bool) → Bool}
    (primes : List (Term n)) (hnd : (primes.map List.toFinset).Nodup)
    (hess : ∀ p ∈ primes, ∃ a : Fin n → Bool,
      f a = true ∧ Term.eval p a = true ∧
      ∀ q : Term n, IsPrimeTerm f q → Term.eval q a = true → q.toFinset = p.toFinset)
    (D : DNF n) (hD : ∀ x : Fin n → Bool, DNF.eval D x = f x) :
    primes.length ≤ D.length := by
  have hmap : ∀ p ∈ primes, ∃ t ∈ D, ∃ a : Fin n → Bool,
      f a = true ∧ Term.eval t a = true ∧ Term.eval p a = true ∧
      ∀ q : Term n, IsPrimeTerm f q → Term.eval q a = true → q.toFinset = p.toFinset := by
    intro p hp
    rcases hess p hp with ⟨a, hfa, hpa, huniq⟩
    have hd_true : DNF.eval D a = true := by rw [hD a, hfa]
    simp only [DNF.eval, List.any_eq_true] at hd_true
    rcases hd_true with ⟨t, htD, hta⟩
    exact ⟨t, htD, a, hfa, hta, hpa, huniq⟩
  let pick : Term n → Term n := fun p =>
    if hp : p ∈ primes then Classical.choose (hmap p hp) else []
  have hmem_D : ∀ p ∈ primes, pick p ∈ D := by
    intro p hp; dsimp [pick]; simp only [hp, ↓reduceDIte]
    exact (Classical.choose_spec (hmap p hp)).1
  have hinj : ∀ p₁ ∈ primes, ∀ p₂ ∈ primes, pick p₁ = pick p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp [pick] at heq
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    rcases Classical.choose_spec (hmap p₁ hp₁) with ⟨ht1D, a₁, _, ht1a1, _, hu1⟩
    rcases Classical.choose_spec (hmap p₂ hp₂) with ⟨_, a₂, _, ht2a2, _, hu2⟩
    have hval1 : IsValidTerm f (Classical.choose (hmap p₁ hp₁)) := by
      intro x hx
      rw [← hD x]
      exact List.any_eq_true.mpr ⟨_, ht1D, hx⟩
    rcases exists_primeTerm_subset (Classical.choose (hmap p₁ hp₁)) hval1 with
      ⟨q, hqp, _, hqcov⟩
    have hq1 : q.toFinset = p₁.toFinset := hu1 q hqp (hqcov a₁ ht1a1)
    have hq2 : q.toFinset = p₂.toFinset := hu2 q hqp (hqcov a₂ (heq ▸ ht2a2))
    exact injOn_toFinset_of_nodup_map hnd p₁ hp₁ p₂ hp₂ (hq1.symm.trans hq2)
  have hnd_p : primes.Nodup := List.Nodup.of_map List.toFinset hnd
  have hnd_map : (primes.map pick).Nodup := (List.nodup_map_iff_inj_on hnd_p).mpr hinj
  have hfin : (primes.map pick).toFinset ⊆ D.toFinset := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    rw [List.mem_toFinset]; exact hmem_D p hp
  have hc1 := Finset.card_le_card hfin
  rw [List.toFinset_card_of_nodup hnd_map] at hc1
  calc primes.length = (primes.map pick).length := (List.length_map _).symm
    _ ≤ D.toFinset.card := hc1
    _ ≤ D.length := List.toFinset_card_le D

end PNP.MRW05FixedLengthSwitchingCore

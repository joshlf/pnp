/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Håstad (2014) Common Partial Decision Trees & Multi-Switching Lemma

This module formalizes the combinatorial foundation of Johan Håstad's paper
*"On the Correlation of Parity and Small-Depth Circuits"* (*SIAM Journal on Computing*
43(1):1–15, January 2014, `doi:10.1137/120897432`):

1. **Boolean Literals, Clean `k`-DNFs / `k`-CNFs, and De Morgan Duality (`Section 1`):**
   - `Lit n`, `Term n`, `DNF n`, `Clause n`, `CNF n`, clean-term normalization preserving semantics
     and width, and De Morgan duality between `k`-DNFs and `k`-CNFs.
2. **Partial Restrictions & Exact Product Distribution `R_p` (`Section 2`):**
   - Restrictions `Restr n := Fin n → Option Bool`, live variable sets `liveVars`, star counts
     `stars`, restriction application `applyRestr`, restriction composition `compRestr`, and the
     exact finite rational product distribution `restrWeight p ρ = p^{stars ρ} · ((1 - p)/2)^{n - stars ρ}`.
   - Proves exact probability normalization (`sum_restrWeight`), the exact weight-ratio identity
     for fixed-star extensions (`restrWeight_ratio`), and the general Razborov encoding probability
     bound (`restrProb_le_of_encoding`).
3. **Decision Trees & Canonical Decision Tree `canonDT` (`Section 3`):**
   - Parameterized decision trees `DT n α`, depth, evaluation, leaf-path enumeration, compilation of
     depth-`≤ s` Boolean decision trees to clean `s`-DNFs and `s`-CNFs, and the canonical decision
     tree `canonDT F ρ` for a `k`-DNF under a restriction `ρ`.
4. **Canonical Common Partial Decision Tree & Multi-Switching Lemma (`Section 4`):**
   - Defines `IsCommonPDT`, the canonical common partial decision tree `canonCommonPDT ℱ s ρ`, and
     proves Håstad's (2014) Multi-Switching Lemma (`hastad14_multi_switching_lemma`,
     `hastad14_multi_switching_exp_bound`) together with the single-DNF switching specialization
     (`hastad14_single_switching_lemma`) via an explicit bijective/injective Razborov encoding and
     decoder (`encodeBadRestr`, `decodeBadRestr`).
-/

set_option maxHeartbeats 1600000

namespace PNP.Hastad14CommonDecisionTreeCore

open scoped BigOperators

/-! ## Section 1: Literals, Clean `k`-DNFs / `k`-CNFs, and De Morgan Duality -/

/-- A Boolean literal over `n` variables: `neg = false` represents `x_var` and `neg = true`
represents `¬x_var`. -/
structure Lit (n : Nat) where
  -- Index of the Boolean variable.
  var : Fin n
  -- Polarity flag (`false` for positive, `true` for negated).
  neg : Bool
  deriving DecidableEq, Repr

/-- Evaluates a literal on a Boolean assignment `x : Fin n → Bool`. -/
def Lit.eval {n : Nat} (l : Lit n) (x : Fin n → Bool) : Bool :=
  xor (x l.var) l.neg

/-- Negates a literal by flipping its polarity flag. -/
def Lit.negate {n : Nat} (l : Lit n) : Lit n :=
  ⟨l.var, !l.neg⟩

/-- The unique Boolean value for `l.var` that satisfies `l`. -/
def Lit.satVal {n : Nat} (l : Lit n) : Bool :=
  !l.neg

/-- Evaluating the negation of a literal negates its value. -/
@[simp] theorem Lit.eval_negate {n : Nat} (l : Lit n) (x : Fin n → Bool) :
    l.negate.eval x = !(l.eval x) := by
  simp only [Lit.eval, Lit.negate]
  cases x l.var <;> cases l.neg <;> rfl

/-- Evaluating a literal at `l.satVal` yields `true`. -/
@[simp] theorem Lit.eval_satVal {n : Nat} (l : Lit n) (x : Fin n → Bool)
    (hx : x l.var = l.satVal) : l.eval x = true := by
  simp only [Lit.eval, Lit.satVal] at hx ⊢
  rw [hx]
  cases l.neg <;> rfl

/-- A conjunction of literals (DNF term). -/
abbrev Term (n : Nat) := List (Lit n)

/-- Evaluates a term as the conjunction of its literals. -/
def Term.eval {n : Nat} (t : Term n) (x : Fin n → Bool) : Bool :=
  t.all (fun l => l.eval x)

/-- A term is clean if no variable appears more than once (hence no duplicate or contradictory
literals occur). -/
def Term.IsClean {n : Nat} (t : Term n) : Prop :=
  (t.map Lit.var).Nodup

/-- Normalizes a term by dropping duplicate literals and returning `none` if contradictory
literals on the same variable appear. -/
def Term.normalize {n : Nat} : Term n → Option (Term n)
  | [] => some []
  | l :: ls =>
      match Term.normalize ls with
      | none => none
      | some rest =>
          match rest.find? (fun l' => decide (l'.var = l.var)) with
          | none => some (l :: rest)
          | some l' => if l'.neg = l.neg then some rest else none

/-- Normalization of a term yields a clean term of at most the original length. -/
theorem Term.normalize_spec {n : Nat} (t : Term n) :
    match Term.normalize t with
    | none => ∀ x, Term.eval t x = false
    | some t' => t'.IsClean ∧ t'.length ≤ t.length ∧ ∀ x, Term.eval t' x = Term.eval t x := by
  induction t with
  | nil =>
      simp only [Term.normalize, Term.IsClean, List.map_nil, List.nodup_nil, le_refl,
        implies_true, and_self]
  | cons l ls ih =>
      simp only [Term.normalize]
      cases hnorm : Term.normalize ls with
      | none =>
          rw [hnorm] at ih
          dsimp only at ih ⊢
          intro x
          simp only [Term.eval, List.all_cons]
          rw [show (ls.all fun l => l.eval x) = false from ih x, Bool.and_false]
      | some rest =>
          rw [hnorm] at ih
          dsimp only at ih ⊢
          rcases ih with ⟨hclean, hlen, heval⟩
          cases hfind : rest.find? (fun l' => decide (l'.var = l.var)) with
          | none =>
              dsimp only
              refine ⟨?_, ?_, ?_⟩
              · simp only [Term.IsClean, List.map_cons, List.nodup_cons]
                refine ⟨?_, hclean⟩
                intro hmem
                rcases List.mem_map.mp hmem with ⟨l', hl'mem, hl'eq⟩
                have hne := List.find?_eq_none.mp hfind l' hl'mem
                simp [hl'eq] at hne
              · simp only [List.length_cons]
                omega
              · intro x
                simp only [Term.eval, List.all_cons]
                rw [show (rest.all fun l => l.eval x) = Term.eval ls x from heval x]
                rfl
          | some l' =>
              have hl'mem : l' ∈ rest := List.mem_of_find?_eq_some hfind
              have hl'dec : decide (l'.var = l.var) = true :=
                List.find?_some (p := fun x : Lit n => decide (x.var = l.var)) hfind
              have hl'var : l'.var = l.var := of_decide_eq_true hl'dec
              by_cases hneg : l'.neg = l.neg
              · simp only [hneg, ↓reduceIte]
                refine ⟨hclean, Nat.le_trans hlen (Nat.le_succ _), ?_⟩
                intro x
                have hl'eq : l' = l := by
                  cases l; cases l'; simp only [Lit.mk.injEq] at *; exact ⟨hl'var, hneg⟩
                have hsub : Term.eval rest x = true → l.eval x = true := by
                  intro htr
                  rw [← hl'eq]
                  exact List.all_eq_true.mp htr l' hl'mem
                have hev : Term.eval rest x = Term.eval ls x := heval x
                change Term.eval rest x = (l.eval x && Term.eval ls x)
                rw [← hev]
                cases hrx : Term.eval rest x
                · simp
                · simp [hsub hrx]
              · simp only [hneg, ↓reduceIte]
                intro x
                have hev : Term.eval rest x = Term.eval ls x := heval x
                change (l.eval x && Term.eval ls x) = false
                rw [← hev]
                cases hrx : Term.eval rest x
                · simp
                · have hl'tr : l'.eval x = true := List.all_eq_true.mp hrx l' hl'mem
                  have hlf : l.eval x = false := by
                    simp only [Lit.eval] at hl'tr ⊢
                    rw [← hl'var]
                    cases hxl : x l'.var <;> cases hl'n : l'.neg <;> cases hln : l.neg <;>
                      simp_all
                  simp [hlf]

/-- A disjunctive normal form formula represented as a list of terms. -/
abbrev DNF (n : Nat) := List (Term n)

/-- Evaluates a DNF formula as the disjunction of its terms. -/
def DNF.eval {n : Nat} (F : DNF n) (x : Fin n → Bool) : Bool :=
  F.any (fun t => Term.eval t x)

/-- Predicate asserting that every term in `F` is clean and has width at most `k`. -/
def DNF.IsKDNF {n : Nat} (k : Nat) (F : DNF n) : Prop :=
  ∀ t ∈ F, t.length ≤ k ∧ t.IsClean

/-- Normalizes every term in a DNF, dropping contradictory terms. -/
def DNF.normalize {n : Nat} (F : DNF n) : DNF n :=
  F.filterMap Term.normalize

/-- Normalized DNFs preserve Boolean evaluation. -/
theorem DNF.eval_normalize {n : Nat} (F : DNF n) (x : Fin n → Bool) :
    DNF.eval F.normalize x = DNF.eval F x := by
  induction F with
  | nil => rfl
  | cons t ts ih =>
      simp only [DNF.normalize, List.filterMap_cons, DNF.eval, List.any_cons]
      have hspec := Term.normalize_spec t
      cases hnorm : Term.normalize t with
      | none =>
          rw [hnorm] at hspec
          simp only [hspec x, Bool.false_or]
          exact ih
      | some t' =>
          rw [hnorm] at hspec
          simp only [List.any_cons, hspec.2.2 x]
          exact congrArg (Term.eval t x || ·) ih

/-- Normalizing a DNF whose terms all have width `≤ k` yields a clean `k`-DNF. -/
theorem DNF.isKDNF_normalize {n k : Nat} {F : DNF n} (hF : ∀ t ∈ F, t.length ≤ k) :
    F.normalize.IsKDNF k := by
  intro t' ht'
  rcases List.mem_filterMap.mp ht' with ⟨t, htmem, htnorm⟩
  have hspec := Term.normalize_spec t
  rw [htnorm] at hspec
  exact ⟨Nat.le_trans hspec.2.1 (hF t htmem), hspec.1⟩

/-- A disjunction of literals (CNF clause). -/
abbrev Clause (n : Nat) := List (Lit n)

/-- Evaluates a clause as the disjunction of its literals. -/
def Clause.eval {n : Nat} (c : Clause n) (x : Fin n → Bool) : Bool :=
  c.any (fun l => l.eval x)

/-- A conjunctive normal form formula represented as a list of clauses. -/
abbrev CNF (n : Nat) := List (Clause n)

/-- Evaluates a CNF formula as the conjunction of its clauses. -/
def CNF.eval {n : Nat} (F : CNF n) (x : Fin n → Bool) : Bool :=
  F.all (fun c => Clause.eval c x)

/-- Predicate asserting that every clause in `F` has width at most `k`. -/
def CNF.IsKCNF {n : Nat} (k : Nat) (F : CNF n) : Prop :=
  ∀ c ∈ F, c.length ≤ k

/-- De Morgan negation of a clause into a term. -/
def Clause.negateToTerm {n : Nat} (c : Clause n) : Term n :=
  c.map Lit.negate

/-- De Morgan negation of a CNF into a DNF. -/
def CNF.negateToDNF {n : Nat} (F : CNF n) : DNF n :=
  F.map Clause.negateToTerm

/-- De Morgan duality for a clause and its negated term. -/
theorem Clause.eval_negateToTerm {n : Nat} (c : Clause n) (x : Fin n → Bool) :
    Term.eval c.negateToTerm x = !(Clause.eval c x) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [Clause.negateToTerm, List.map_cons, Term.eval, Clause.eval, List.all_cons,
        List.any_cons, Lit.eval_negate, Bool.not_or]
      exact congrArg (!(l.eval x) && ·) ih

/-- De Morgan duality between a CNF and its negated DNF. -/
theorem CNF.eval_negateToDNF {n : Nat} (F : CNF n) (x : Fin n → Bool) :
    DNF.eval F.negateToDNF x = !(CNF.eval F x) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [CNF.negateToDNF, List.map_cons, DNF.eval, CNF.eval, List.any_cons,
        List.all_cons, Clause.eval_negateToTerm, Bool.not_and]
      exact congrArg (!(Clause.eval c x) || ·) ih

/-- Negating a `k`-CNF produces a DNF whose terms all have width at most `k`. -/
theorem CNF.negateToDNF_width {n k : Nat} {F : CNF n} (hF : F.IsKCNF k) :
    ∀ t ∈ F.negateToDNF, t.length ≤ k := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨c, hcmem, rfl⟩
  simpa only [Clause.negateToTerm, List.length_map] using hF c hcmem

/-! ## Section 2: Restrictions and the Exact Product Distribution `R_p` -/

/-- A partial Boolean restriction on `n` variables: `none` denotes `*` (unset/live) and `some b`
fixes the coordinate to `b`. -/
abbrev Restr (n : Nat) := Fin n → Option Bool

/-- The set of live (`none` / `*`) coordinates of a restriction `ρ`. -/
def liveVars {n : Nat} (ρ : Restr n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ρ i = none)

/-- The number of live (`*`) variables of a restriction `ρ`. -/
def stars {n : Nat} (ρ : Restr n) : Nat :=
  (liveVars ρ).card

/-- `stars ρ ≤ n` for every restriction `ρ : Restr n`. -/
theorem stars_le {n : Nat} (ρ : Restr n) : stars ρ ≤ n := by
  simpa only [stars, Fintype.card_fin] using Finset.card_le_univ (liveVars ρ)

/-- Extends a restriction `ρ` by an assignment `x` on the live coordinates. -/
def applyRestr {n : Nat} (ρ : Restr n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (ρ i).getD (x i)

/-- Sequential composition of restrictions: `ρ₁` fixes variables first and `ρ₂` acts on variables
left live (`none`) by `ρ₁`. -/
def compRestr {n : Nat} (ρ₁ ρ₂ : Restr n) : Restr n :=
  fun i => match ρ₁ i with
    | some b => some b
    | none => ρ₂ i

/-- Applying a composed restriction `compRestr ρ₁ ρ₂` equals applying `ρ₂` then `ρ₁`. -/
theorem applyRestr_compRestr {n : Nat} (ρ₁ ρ₂ : Restr n) (x : Fin n → Bool) :
    applyRestr (compRestr ρ₁ ρ₂) x = applyRestr ρ₁ (applyRestr ρ₂ x) := by
  funext i
  simp only [applyRestr, compRestr]
  cases ρ₁ i <;> rfl

/-- Composition of restrictions is associative. -/
theorem compRestr_assoc {n : Nat} (ρ₁ ρ₂ ρ₃ : Restr n) :
    compRestr (compRestr ρ₁ ρ₂) ρ₃ = compRestr ρ₁ (compRestr ρ₂ ρ₃) := by
  funext i
  simp only [compRestr]
  cases ρ₁ i <;> rfl

/-- The empty restriction leaving all `n` variables live (`*`). -/
def emptyRestr (n : Nat) : Restr n := fun _ => none

/-- Applying the empty restriction is the identity on assignments. -/
@[simp] theorem applyRestr_emptyRestr {n : Nat} (x : Fin n → Bool) :
    applyRestr (emptyRestr n) x = x := rfl

/-- Composing on the left with `emptyRestr` is the identity. -/
@[simp] theorem compRestr_emptyRestr_left {n : Nat} (ρ : Restr n) :
    compRestr (emptyRestr n) ρ = ρ := rfl

/-- Composing on the right with `emptyRestr` is the identity. -/
@[simp] theorem compRestr_emptyRestr_right {n : Nat} (ρ : Restr n) :
    compRestr ρ (emptyRestr n) = ρ := by
  funext i
  simp only [compRestr, emptyRestr]
  cases ρ i <;> rfl

/-- Sets a list of `(var, val)` assignments on top of a restriction `ρ`. -/
def setVars {n : Nat} (ρ : Restr n) (xs : List (Fin n × Bool)) : Restr n :=
  xs.foldl (fun r p => Function.update r p.1 (some p.2)) ρ

/-- Resets a list of variables back to `none` (`*`). -/
def clearVars {n : Nat} (ρ : Restr n) (vs : List (Fin n)) : Restr n :=
  vs.foldl (fun r v => Function.update r v none) ρ

/-- Setting a single live coordinate to `some b` decreases `stars ρ` by `1`. -/
theorem stars_update_some_of_none {n : Nat} (ρ : Restr n) (v : Fin n) (b : Bool)
    (hv : ρ v = none) :
    stars (Function.update ρ v (some b)) + 1 = stars ρ := by
  have hmem : v ∈ liveVars ρ := by
    simp only [liveVars, Finset.mem_filter, Finset.mem_univ, true_and, hv]
  have heq : liveVars (Function.update ρ v (some b)) = (liveVars ρ).erase v := by
    ext i
    simp only [liveVars, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hi : i = v
    · subst hi
      simp [Function.update_self]
    · simp [hi]
  simp only [stars, heq, Finset.card_erase_add_one hmem]

/-- Single-coordinate probability weight for the independent random restriction distribution `R_p`. -/
def coordWeight (p : ℚ) : Option Bool → ℚ
  | none => p
  | some _ => (1 - p) / 2

/-- Sum of `coordWeight p` over `Option Bool` is identically `1`. -/
theorem sum_coordWeight (p : ℚ) : ∑ o : Option Bool, coordWeight p o = 1 := by
  simp only [Fintype.sum_option, Fintype.sum_bool, coordWeight]
  ring

/-- Product probability weight of a restriction `ρ` under `R_p`. -/
def restrWeight {n : Nat} (p : ℚ) (ρ : Restr n) : ℚ :=
  p ^ stars ρ * ((1 - p) / 2) ^ (n - stars ρ)

/-- `restrWeight p ρ` equals the coordinatewise product of `coordWeight p (ρ i)`. -/
theorem restrWeight_eq_prod {n : Nat} (p : ℚ) (ρ : Restr n) :
    restrWeight p ρ = ∏ i : Fin n, coordWeight p (ρ i) := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => ρ i = none) (f := fun i => coordWeight p (ρ i))).symm
  rw [hsplit]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => ρ i = none), coordWeight p (ρ i) = p ^ stars ρ := by
    rw [Finset.prod_congr rfl (fun i hi => by
      have hnone : ρ i = none := (Finset.mem_filter.mp hi).2
      rw [hnone, coordWeight])]
    simp only [Finset.prod_const, stars, liveVars]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ ρ i = none), coordWeight p (ρ i) =
      ((1 - p) / 2) ^ (n - stars ρ) := by
    rw [Finset.prod_congr rfl (fun i hi => by
      have hne : ρ i ≠ none := (Finset.mem_filter.mp hi).2
      cases hρ : ρ i with
      | none => exact absurd hρ hne
      | some b => exact rfl)]
    rw [Finset.prod_const]
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => ρ i = none)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have hsub : (Finset.univ.filter (fun i => ¬ ρ i = none)).card = n - stars ρ := by
      simp only [stars, liveVars]; omega
    rw [hsub]
    rfl
  rw [h1, h2, restrWeight]

/-- `restrWeight p` is a normalized probability distribution over `Restr n`. -/
theorem sum_restrWeight {n : Nat} (p : ℚ) : ∑ ρ : Restr n, restrWeight p ρ = 1 := by
  simp_rw [restrWeight_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (o : Option Bool) => coordWeight p o)]
  simp only [sum_coordWeight, Finset.prod_const_one]

/-- `restrWeight p ρ ≥ 0` whenever `0 ≤ p ≤ 1`. -/
theorem restrWeight_nonneg {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Restr n) :
    0 ≤ restrWeight p ρ := by
  unfold restrWeight
  apply mul_nonneg
  · exact pow_nonneg hp0 _
  · exact pow_nonneg (by linarith) _

/-- Exact weight ratio when `ρ'` fixes `r` more coordinates than `ρ`. -/
theorem restrWeight_ratio {n r : Nat} {p : ℚ} (hp1 : p < 1) {ρ ρ' : Restr n}
    (hstars : stars ρ' + r = stars ρ) :
    restrWeight p ρ = (2 * p / (1 - p)) ^ r * restrWeight p ρ' := by
  unfold restrWeight
  have h1p : (1 - p : ℚ) ≠ 0 := by linarith
  have hle : stars ρ ≤ n := stars_le ρ
  have hsub : n - stars ρ' = (n - stars ρ) + r := by omega
  have hpow : (2 * p / (1 - p)) ^ r * ((1 - p) / 2) ^ r = p ^ r := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc
    p ^ stars ρ * ((1 - p) / 2) ^ (n - stars ρ)
        = p ^ (stars ρ' + r) * ((1 - p) / 2) ^ (n - stars ρ) := by rw [← hstars]
    _ = p ^ stars ρ' * p ^ r * ((1 - p) / 2) ^ (n - stars ρ) := by rw [pow_add]
    _ = p ^ stars ρ' * ((2 * p / (1 - p)) ^ r * ((1 - p) / 2) ^ r) *
          ((1 - p) / 2) ^ (n - stars ρ) := by rw [hpow]
    _ = (2 * p / (1 - p)) ^ r *
          (p ^ stars ρ' * (((1 - p) / 2) ^ (n - stars ρ) * ((1 - p) / 2) ^ r)) := by ring
    _ = (2 * p / (1 - p)) ^ r * (p ^ stars ρ' * ((1 - p) / 2) ^ (n - stars ρ')) := by
          rw [hsub, pow_add]

/-- Probability of a decidable event `P` under the random restriction distribution `R_p`. -/
def restrProb {n : Nat} (p : ℚ) (P : Restr n → Prop) [DecidablePred P] : ℚ :=
  ∑ ρ : Restr n, if P ρ then restrWeight p ρ else 0

/-- `restrProb p P` is non-negative when `0 ≤ p ≤ 1`. -/
theorem restrProb_nonneg {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Restr n → Prop) [DecidablePred P] :
    0 ≤ restrProb p P := by
  unfold restrProb
  apply Finset.sum_nonneg
  intro ρ _
  split_ifs
  · exact restrWeight_nonneg hp0 hp1 ρ
  · exact le_refl 0

/-- Monotonicity of `restrProb` with respect to event implication. -/
theorem restrProb_mono {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : Restr n → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ ρ, P ρ → Q ρ) :
    restrProb p P ≤ restrProb p Q := by
  unfold restrProb
  apply Finset.sum_le_sum
  intro ρ _
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (hPQ ρ h1) h2
  · exact restrWeight_nonneg hp0 hp1 ρ
  · exact le_refl 0

/-- Union bound for `restrProb`. -/
theorem restrProb_union_le {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : Restr n → Prop) [DecidablePred P] [DecidablePred Q] :
    restrProb p (fun ρ => P ρ ∨ Q ρ) ≤ restrProb p P + restrProb p Q := by
  unfold restrProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ρ _
  have hw := restrWeight_nonneg hp0 hp1 ρ
  by_cases hP : P ρ <;> by_cases hQ : Q ρ <;> simp [hP, hQ, hw]

/-- General Razborov encoding probability bound for variable-length encodings: if every bad
restriction `ρ` (`P ρ`) injects into `(r, ρ', aux)` where `r_min ≤ r ≤ n`, `stars ρ' + r = stars ρ`,
and `aux` lies in a finite code type `Code r`, then
`restrProb p P ≤ ∑ r ∈ Finset.Icc r_min n, (Fintype.card (Code r) : ℚ) * (2p/(1-p))^r`. -/
theorem restrProb_le_of_encoding {n r_min : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (P : Restr n → Prop) [DecidablePred P]
    (Code : Nat → Type) [∀ r, Fintype (Code r)] [∀ r, DecidableEq (Code r)]
    (encLen : Restr n → Nat)
    (encR : Restr n → Restr n)
    (encAux : (ρ : Restr n) → Code (encLen ρ))
    (hlen_lo : ∀ ρ, P ρ → r_min ≤ encLen ρ)
    (hlen_hi : ∀ ρ, P ρ → encLen ρ ≤ n)
    (hstars : ∀ ρ, P ρ → stars (encR ρ) + encLen ρ = stars ρ)
    (hinj : ∀ ρ₁ ρ₂, P ρ₁ → P ρ₂ → encLen ρ₁ = encLen ρ₂ → encR ρ₁ = encR ρ₂ →
      HEq (encAux ρ₁) (encAux ρ₂) → ρ₁ = ρ₂) :
    restrProb p P ≤
      ∑ r ∈ Finset.Icc r_min n, (Fintype.card (Code r) : ℚ) * (2 * p / (1 - p)) ^ r := by
  have hdecomp : restrProb p P =
      ∑ r ∈ Finset.Icc r_min n,
        ∑ ρ ∈ Finset.univ.filter (fun ρ => P ρ ∧ encLen ρ = r), restrWeight p ρ := by
    unfold restrProb
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter P) (t := Finset.Icc r_min n)
      (g := encLen)]
    · apply Finset.sum_congr rfl
      intro r _
      congr 1
      ext ρ
      simp [Finset.mem_filter]
    · intro ρ hρ
      have hP : P ρ := (Finset.mem_filter.mp hρ).2
      exact Finset.mem_Icc.mpr ⟨hlen_lo ρ hP, hlen_hi ρ hP⟩
  rw [hdecomp]
  apply Finset.sum_le_sum
  intro r _
  let S_r := Finset.univ.filter (fun ρ : Restr n => P ρ ∧ encLen ρ = r)
  have hstep1 : ∑ ρ ∈ S_r, restrWeight p ρ =
      (2 * p / (1 - p)) ^ r * ∑ ρ ∈ S_r, restrWeight p (encR ρ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rcases (Finset.mem_filter.mp hρ).2 with ⟨hP, hlen⟩
    have hs := hstars ρ hP
    rw [hlen] at hs
    exact restrWeight_ratio hp1 hs
  rw [hstep1]
  have hfactor : 0 ≤ (2 * p / (1 - p)) ^ r :=
    pow_nonneg (div_nonneg (by linarith) (by linarith)) r
  have hsum_le : ∑ ρ ∈ S_r, restrWeight p (encR ρ) ≤ (Fintype.card (Code r) : ℚ) := by
    let f : Restr n → Restr n × Option (Code r) := fun ρ =>
      if h : encLen ρ = r then (encR ρ, some (h ▸ encAux ρ)) else (encR ρ, none)
    have hf_inj : Set.InjOn f (S_r : Set (Restr n)) := by
      intro ρ₁ hρ₁ ρ₂ hρ₂ hfeq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hρ₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hρ₂)).2
      dsimp only [f] at hfeq
      simp only [h1.2, h2.2, ↓reduceDIte] at hfeq
      have hR : encR ρ₁ = encR ρ₂ := congrArg Prod.fst hfeq
      have hA : some (h1.2 ▸ encAux ρ₁) = some (h2.2 ▸ encAux ρ₂) := congrArg Prod.snd hfeq
      have hA' : (h1.2 ▸ encAux ρ₁) = (h2.2 ▸ encAux ρ₂) := Option.some.inj hA
      have hheq : HEq (encAux ρ₁) (encAux ρ₂) := by
        have h1e : HEq (encAux ρ₁) (h1.2 ▸ encAux ρ₁) := by
          cases h1.2; exact HEq.rfl
        have h2e : HEq (encAux ρ₂) (h2.2 ▸ encAux ρ₂) := by
          cases h2.2; exact HEq.rfl
        exact h1e.trans ((heq_of_eq hA').trans h2e.symm)
      exact hinj ρ₁ ρ₂ h1.1 h2.1 (h1.2.trans h2.2.symm) hR hheq
    have hmap : ∑ ρ ∈ S_r, restrWeight p (encR ρ) =
        ∑ y ∈ S_r.image f, restrWeight p y.1 := by
      rw [Finset.sum_image (fun ρ₁ h₁ ρ₂ h₂ h => hf_inj h₁ h₂ h)]
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hlen := ((Finset.mem_filter.mp hρ).2).2
      dsimp only [f]
      simp only [hlen, ↓reduceDIte]
    rw [hmap]
    let T : Finset (Restr n × Option (Code r)) :=
      (Finset.univ : Finset (Restr n)) ×ˢ ((Finset.univ : Finset (Code r)).image some)
    have hsub : S_r.image f ⊆ T := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨ρ, hρ, rfl⟩
      have hlen := ((Finset.mem_filter.mp hρ).2).2
      dsimp only [f]
      simp only [hlen, ↓reduceDIte]
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem some (Finset.mem_univ _)⟩
    calc
      ∑ y ∈ S_r.image f, restrWeight p y.1
          ≤ ∑ y ∈ T, restrWeight p y.1 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro y _ _
            exact restrWeight_nonneg hp0 (le_of_lt hp1) y.1
      _ = (∑ ρ' : Restr n, restrWeight p ρ') *
            (((Finset.univ : Finset (Code r)).image some).card : ℚ) := by
            dsimp only [T]
            rw [Finset.sum_product]
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            rw [mul_comm]
      _ = (Fintype.card (Code r) : ℚ) := by
            rw [sum_restrWeight, one_mul,
              Finset.card_image_of_injective _ (Option.some_injective (Code r)),
              Finset.card_univ]
  calc
    (2 * p / (1 - p)) ^ r * ∑ ρ ∈ S_r, restrWeight p (encR ρ)
        ≤ (2 * p / (1 - p)) ^ r * (Fintype.card (Code r) : ℚ) :=
          mul_le_mul_of_nonneg_left hsum_le hfactor
    _ = (Fintype.card (Code r) : ℚ) * (2 * p / (1 - p)) ^ r := mul_comm _ _

/-! ## Section 3: Restriction Helpers, Decision Trees, and `canonDT` -/

/-- `ρ'` extends `ρ` if every variable fixed by `ρ` keeps the same Boolean value in `ρ'`. -/
def Restr.Extends {n : Nat} (ρ ρ' : Restr n) : Prop :=
  ∀ i b, ρ i = some b → ρ' i = some b

/-- Restriction extension is reflexive. -/
theorem Restr.extends_refl {n : Nat} (ρ : Restr n) : Restr.Extends ρ ρ :=
  fun _ _ h => h

/-- Restriction extension is transitive. -/
theorem Restr.extends_trans {n : Nat} {ρ₁ ρ₂ ρ₃ : Restr n}
    (h12 : Restr.Extends ρ₁ ρ₂) (h23 : Restr.Extends ρ₂ ρ₃) : Restr.Extends ρ₁ ρ₃ :=
  fun i b h => h23 i b (h12 i b h)

/-- Updating a live (`none`) coordinate extends the restriction. -/
theorem Restr.extends_update_of_none {n : Nat} {ρ : Restr n} {v : Fin n} (hv : ρ v = none)
    (b : Bool) : Restr.Extends ρ (Function.update ρ v (some b)) := by
  intro i c hi
  by_cases hiv : i = v
  · subst hiv; rw [hv] at hi; cases hi
  · simpa only [Function.update_of_ne hiv] using hi

/-- `setVars` on the empty list is the identity. -/
@[simp] theorem setVars_nil {n : Nat} (ρ : Restr n) : setVars ρ [] = ρ := rfl

/-- `setVars` on a cons list updates the head coordinate and folds the tail. -/
@[simp] theorem setVars_cons {n : Nat} (ρ : Restr n) (p : Fin n × Bool)
    (xs : List (Fin n × Bool)) :
    setVars ρ (p :: xs) = setVars (Function.update ρ p.1 (some p.2)) xs := rfl

/-- `setVars` distributes over list concatenation. -/
theorem setVars_append {n : Nat} (ρ : Restr n) (xs ys : List (Fin n × Bool)) :
    setVars ρ (xs ++ ys) = setVars (setVars ρ xs) ys := by
  simp only [setVars, List.foldl_append]

/-- `setVars` leaves coordinates outside `xs.map Prod.fst` unchanged. -/
theorem setVars_apply_of_not_mem {n : Nat} (ρ : Restr n) (xs : List (Fin n × Bool)) (i : Fin n)
    (hi : i ∉ xs.map Prod.fst) : setVars ρ xs i = ρ i := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons p xs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hi
      rw [setVars_cons, ih (Function.update ρ p.1 (some p.2)) hi.2,
        Function.update_of_ne hi.1]

/-- `setVars` on a list with distinct coordinates assigns each `(v, b) ∈ xs` to `some b`. -/
theorem setVars_apply_of_mem_nodup {n : Nat} (ρ : Restr n) (xs : List (Fin n × Bool))
    (hnd : (xs.map Prod.fst).Nodup) {v : Fin n} {b : Bool} (hm : (v, b) ∈ xs) :
    setVars ρ xs v = some b := by
  induction xs generalizing ρ with
  | nil => cases hm
  | cons p xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | hrest
      · rw [setVars_cons, setVars_apply_of_not_mem _ xs v hnd.1, Function.update_self]
      · exact ih (Function.update ρ p.1 (some p.2)) hnd.2 hrest

/-- Setting only live coordinates extends `ρ`. -/
theorem Restr.extends_setVars_of_none {n : Nat} (ρ : Restr n) (xs : List (Fin n × Bool))
    (hnone : ∀ p ∈ xs, ρ p.1 = none) :
    Restr.Extends ρ (setVars ρ xs) := by
  intro i b hi
  have hnot : i ∉ xs.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    rw [hnone p hp] at hi
    cases hi
  rw [setVars_apply_of_not_mem ρ xs i hnot]
  exact hi

/-- Setting distinct live coordinates reduces `stars` by `xs.length`. -/
theorem stars_setVars_of_nodup_none {n : Nat} (ρ : Restr n) (xs : List (Fin n × Bool))
    (hnd : (xs.map Prod.fst).Nodup) (hnone : ∀ p ∈ xs, ρ p.1 = none) :
    stars (setVars ρ xs) + xs.length = stars ρ := by
  induction xs generalizing ρ with
  | nil => simp
  | cons p xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hp : ρ p.1 = none := hnone p List.mem_cons_self
      have hrest : ∀ q ∈ xs, Function.update ρ p.1 (some p.2) q.1 = none := by
        intro q hq
        have hne : q.1 ≠ p.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hq)
        rw [Function.update_of_ne hne]
        exact hnone q (List.mem_cons_of_mem _ hq)
      have h1 := ih (Function.update ρ p.1 (some p.2)) hnd.2 hrest
      have h2 := stars_update_some_of_none ρ p.1 p.2 hp
      simp only [setVars_cons, List.length_cons]
      omega

/-- `clearVars` on the empty list is the identity. -/
@[simp] theorem clearVars_nil {n : Nat} (ρ : Restr n) : clearVars ρ [] = ρ := rfl

/-- `clearVars` on a cons list clears the head coordinate and folds the tail. -/
@[simp] theorem clearVars_cons {n : Nat} (ρ : Restr n) (v : Fin n) (vs : List (Fin n)) :
    clearVars ρ (v :: vs) = clearVars (Function.update ρ v none) vs := rfl

/-- `clearVars` distributes over list concatenation. -/
theorem clearVars_append {n : Nat} (ρ : Restr n) (vs ws : List (Fin n)) :
    clearVars ρ (vs ++ ws) = clearVars (clearVars ρ vs) ws := by
  simp only [clearVars, List.foldl_append]

/-- `clearVars` sets every `v ∈ vs` to `none` and leaves every `v ∉ vs` unchanged. -/
theorem clearVars_apply {n : Nat} (ρ : Restr n) (vs : List (Fin n)) (i : Fin n) :
    clearVars ρ vs i = if i ∈ vs then none else ρ i := by
  induction vs generalizing ρ with
  | nil => simp
  | cons v vs ih =>
      rw [clearVars_cons, ih]
      by_cases hvs : i ∈ vs
      · simp [hvs]
      · by_cases hiv : i = v
        · subst hiv; simp [Function.update_self]
        · simp [hvs, hiv]

/-- Clearing all variables set by `setVars` restores `ρ` when those variables were live in `ρ`. -/
theorem clearVars_setVars_eq {n : Nat} (ρ : Restr n) (xs : List (Fin n × Bool))
    (hnone : ∀ p ∈ xs, ρ p.1 = none) :
    clearVars (setVars ρ xs) (xs.map Prod.fst) = ρ := by
  funext i
  rw [clearVars_apply]
  by_cases hi : i ∈ xs.map Prod.fst
  · simp only [hi, ↓reduceIte]
    rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
    exact (hnone p hp).symm
  · simp only [hi, ↓reduceIte]
    exact setVars_apply_of_not_mem ρ xs i hi

/-- Parameterized decision tree over `n` Boolean variables with leaf values in `α`. -/
inductive DT (n : Nat) (α : Type) where
  -- Leaf returning a constant value `val`.
  | leaf (val : α)
  -- Internal node querying `var`, branching to `lo` (`false`) and `hi` (`true`).
  | branch (var : Fin n) (lo hi : DT n α)
  deriving DecidableEq, Repr

/-- Depth (maximum root-to-leaf query count) of a decision tree. -/
def DT.depth {n : Nat} {α : Type} : DT n α → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Evaluates a decision tree on a Boolean input `x : Fin n → Bool`. -/
def DT.eval {n : Nat} {α : Type} : DT n α → (Fin n → Bool) → α
  | .leaf v, _ => v
  | .branch v lo hi, x => if x v then hi.eval x else lo.eval x

/-- Maps a function over the leaves of a decision tree without changing its structure. -/
def DT.map {n : Nat} {α β : Type} (f : α → β) : DT n α → DT n β
  | .leaf v => .leaf (f v)
  | .branch v lo hi => .branch v (lo.map f) (hi.map f)

/-- Mapping over leaves preserves decision tree depth. -/
@[simp] theorem DT.depth_map {n : Nat} {α β : Type} (f : α → β) (T : DT n α) :
    (T.map f).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | branch _ lo hi ihlo ihhi => simp only [DT.map, DT.depth, ihlo, ihhi]

/-- Mapping over leaves commutes with evaluation. -/
@[simp] theorem DT.eval_map {n : Nat} {α β : Type} (f : α → β) (T : DT n α) (x : Fin n → Bool) :
    (T.map f).eval x = f (T.eval x) := by
  induction T with
  | leaf _ => rfl
  | branch v lo hi ihlo ihhi =>
      simp only [DT.map, DT.eval]
      cases x v <;> simp [ihlo, ihhi]

/-- Compiles a Boolean decision tree into an equivalent DNF of width at most `T.depth`. -/
def dtToDNF {n : Nat} : DT n Bool → DNF n
  | .leaf false => []
  | .leaf true => [[]]
  | .branch v lo hi =>
      (dtToDNF lo).map (⟨v, true⟩ :: ·) ++ (dtToDNF hi).map (⟨v, false⟩ :: ·)

/-- `dtToDNF` computes the exact same Boolean function as `T`. -/
theorem dtToDNF_eval {n : Nat} (T : DT n Bool) (x : Fin n → Bool) :
    DNF.eval (dtToDNF T) x = T.eval x := by
  induction T with
  | leaf b => cases b <;> rfl
  | branch v lo hi ihlo ihhi =>
      simp only [dtToDNF, DT.eval, DNF.eval, List.any_append, List.any_map]
      have hlo : (dtToDNF lo).any (fun t => Term.eval (⟨v, true⟩ :: t) x) =
          (!(x v) && DNF.eval (dtToDNF lo) x) := by
        induction dtToDNF lo with
        | nil => simp [DNF.eval]
        | cons t ts ih =>
            simp only [DNF.eval, List.any_cons, Term.eval, List.all_cons, Lit.eval] at ih ⊢
            rw [ih]
            cases x v <;> simp
      have hhi : (dtToDNF hi).any (fun t => Term.eval (⟨v, false⟩ :: t) x) =
          (x v && DNF.eval (dtToDNF hi) x) := by
        induction dtToDNF hi with
        | nil => simp [DNF.eval]
        | cons t ts ih =>
            simp only [DNF.eval, List.any_cons, Term.eval, List.all_cons, Lit.eval] at ih ⊢
            rw [ih]
            cases x v <;> simp
      change ((dtToDNF lo).any (fun t => Term.eval (⟨v, true⟩ :: t) x) ||
        (dtToDNF hi).any (fun t => Term.eval (⟨v, false⟩ :: t) x)) = _
      rw [hlo, hhi, ihlo, ihhi]
      cases x v <;> simp

/-- Every term of `dtToDNF T` has width at most `T.depth`. -/
theorem dtToDNF_width {n : Nat} (T : DT n Bool) :
    ∀ t ∈ dtToDNF T, t.length ≤ T.depth := by
  induction T with
  | leaf b =>
      cases b <;> intro t ht
      · cases ht
      · simp only [dtToDNF, List.mem_singleton] at ht; subst ht; simp [DT.depth]
  | branch v lo hi ihlo ihhi =>
      intro t ht
      simp only [dtToDNF, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t₀, ht₀, rfl⟩ | ⟨t₀, ht₀, rfl⟩
      · have := ihlo t₀ ht₀; simp only [List.length_cons, DT.depth]; omega
      · have := ihhi t₀ ht₀; simp only [List.length_cons, DT.depth]; omega

/-- Compiles a Boolean decision tree into an equivalent CNF of width at most `T.depth`. -/
def dtToCNF {n : Nat} : DT n Bool → CNF n
  | .leaf true => []
  | .leaf false => [[]]
  | .branch v lo hi =>
      (dtToCNF lo).map (⟨v, false⟩ :: ·) ++ (dtToCNF hi).map (⟨v, true⟩ :: ·)

/-- `dtToCNF` computes the exact same Boolean function as `T`. -/
theorem dtToCNF_eval {n : Nat} (T : DT n Bool) (x : Fin n → Bool) :
    CNF.eval (dtToCNF T) x = T.eval x := by
  induction T with
  | leaf b => cases b <;> rfl
  | branch v lo hi ihlo ihhi =>
      simp only [dtToCNF, DT.eval, CNF.eval, List.all_append, List.all_map]
      have hlo : (dtToCNF lo).all (fun c => Clause.eval (⟨v, false⟩ :: c) x) =
          (x v || CNF.eval (dtToCNF lo) x) := by
        induction dtToCNF lo with
        | nil => simp [CNF.eval]
        | cons c cs ih =>
            simp only [CNF.eval, List.all_cons, Clause.eval, List.any_cons, Lit.eval] at ih ⊢
            rw [ih]
            cases x v <;> simp
      have hhi : (dtToCNF hi).all (fun c => Clause.eval (⟨v, true⟩ :: c) x) =
          (!(x v) || CNF.eval (dtToCNF hi) x) := by
        induction dtToCNF hi with
        | nil => simp [CNF.eval]
        | cons c cs ih =>
            simp only [CNF.eval, List.all_cons, Clause.eval, List.any_cons, Lit.eval] at ih ⊢
            rw [ih]
            cases x v <;> simp
      change ((dtToCNF lo).all (fun c => Clause.eval (⟨v, false⟩ :: c) x) &&
        (dtToCNF hi).all (fun c => Clause.eval (⟨v, true⟩ :: c) x)) = _
      rw [hlo, hhi, ihlo, ihhi]
      cases x v <;> simp

/-- Every clause of `dtToCNF T` has width at most `T.depth`. -/
theorem dtToCNF_width {n : Nat} (T : DT n Bool) :
    ∀ c ∈ dtToCNF T, c.length ≤ T.depth := by
  induction T with
  | leaf b =>
      cases b <;> intro c hc
      · simp only [dtToCNF, List.mem_singleton] at hc; subst hc; simp [DT.depth]
      · cases hc
  | branch v lo hi ihlo ihhi =>
      intro c hc
      simp only [dtToCNF, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · have := ihlo c₀ hc₀; simp only [List.length_cons, DT.depth]; omega
      · have := ihhi c₀ hc₀; simp only [List.length_cons, DT.depth]; omega

/-- Restricts a single literal under `ρ`: returns `some b` if fixed, `none` if live. -/
def Lit.restrict {n : Nat} (l : Lit n) (ρ : Restr n) : Option Bool :=
  match ρ l.var with
  | none => none
  | some b => some (xor b l.neg)

/-- Restricts a term under `ρ`: returns `none` if falsified, or `some liveLits` otherwise. -/
def Term.restrict {n : Nat} : Term n → Restr n → Option (Term n)
  | [], _ => some []
  | l :: ls, ρ =>
      match l.restrict ρ with
      | some false => none
      | some true => Term.restrict ls ρ
      | none => (Term.restrict ls ρ).map (l :: ·)

/-- `Term.restrict t ρ = none` iff some literal in `t` is falsified by `ρ`. -/
theorem Term.restrict_none_iff {n : Nat} (t : Term n) (ρ : Restr n) :
    Term.restrict t ρ = none ↔ ∃ l ∈ t, l.restrict ρ = some false := by
  induction t with
  | nil => simp [Term.restrict]
  | cons l ls ih =>
      simp only [Term.restrict]
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · simp [hl]
          · simp only [ih, List.mem_cons, exists_eq_or_imp, hl, Option.some.injEq,
              Bool.true_eq_false, false_or]
      | none =>
          simp only [Option.map_eq_none_iff, ih, List.mem_cons, exists_eq_or_imp, hl,
            reduceCtorEq, false_or]

/-- When `Term.restrict t ρ = some lits`, `lits` is the sublist of live literals of `t` under `ρ`
and no literal of `t` is falsified by `ρ`. -/
theorem Term.restrict_some_spec {n : Nat} (t : Term n) (ρ : Restr n) (lits : Term n)
    (h : Term.restrict t ρ = some lits) :
    (∀ l ∈ lits, l ∈ t ∧ ρ l.var = none) ∧
    (∀ l ∈ t, l.restrict ρ ≠ some false) ∧
    lits.length ≤ t.length ∧
    (t.IsClean → lits.IsClean) := by
  induction t generalizing lits with
  | nil =>
      simp only [Term.restrict, Option.some.injEq] at h
      subst h
      exact ⟨fun _ hm => (by cases hm), fun _ hm => (by cases hm), le_refl 0, fun hc => hc⟩
  | cons l ls ih =>
      simp only [Term.restrict] at h
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · rw [hl] at h; cases h
          · rw [hl] at h
            rcases ih lits h with ⟨hmem, hnf, hlen, hcl⟩
            refine ⟨fun l' hl' => ⟨List.mem_cons_of_mem _ (hmem l' hl').1, (hmem l' hl').2⟩,
              ?_, Nat.le_trans hlen (Nat.le_succ _), ?_⟩
            · intro l' hl'
              rcases List.mem_cons.mp hl' with rfl | hrest
              · rw [hl]; intro hbad; cases hbad
              · exact hnf l' hrest
            · intro hc
              simp only [Term.IsClean, List.map_cons, List.nodup_cons] at hc
              exact hcl hc.2
      | none =>
          rw [hl] at h
          cases hrest : Term.restrict ls ρ with
          | none => rw [hrest] at h; cases h
          | some ls' =>
              rw [hrest, Option.map_some, Option.some.injEq] at h
              subst h
              rcases ih ls' hrest with ⟨hmem, hnf, hlen, hcl⟩
              have hl_none : ρ l.var = none := by
                simp only [Lit.restrict] at hl
                cases hρv : ρ l.var with
                | none => rfl
                | some b => rw [hρv] at hl; cases hl
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro l' hl'
                rcases List.mem_cons.mp hl' with rfl | h'
                · exact ⟨List.mem_cons_self, hl_none⟩
                · exact ⟨List.mem_cons_of_mem _ (hmem l' h').1, (hmem l' h').2⟩
              · intro l' hl'
                rcases List.mem_cons.mp hl' with rfl | h'
                · rw [hl]; intro hbad; cases hbad
                · exact hnf l' h'
              · simp only [List.length_cons]; omega
              · intro hc
                simp only [Term.IsClean, List.map_cons, List.nodup_cons] at hc ⊢
                refine ⟨?_, hcl hc.2⟩
                intro hmemv
                rcases List.mem_map.mp hmemv with ⟨l', hl'mem, hl'eq⟩
                exact hc.1 (List.mem_map.mpr ⟨l', (hmem l' hl'mem).1, hl'eq⟩)

/-- Evaluating a falsified term under `applyRestr ρ x` returns `false`. -/
theorem Term.eval_applyRestr_of_restrict_none {n : Nat} (t : Term n) (ρ : Restr n)
    (h : Term.restrict t ρ = none) (x : Fin n → Bool) :
    Term.eval t (applyRestr ρ x) = false := by
  rcases (Term.restrict_none_iff t ρ).mp h with ⟨l, hlmem, hlf⟩
  have hev : l.eval (applyRestr ρ x) = false := by
    simp only [Lit.restrict] at hlf
    cases hρ : ρ l.var with
    | none => rw [hρ] at hlf; cases hlf
    | some b =>
        rw [hρ, Option.some.injEq] at hlf
        simp only [Lit.eval, applyRestr, hρ, Option.getD_some, hlf]
  unfold Term.eval
  exact List.all_eq_false.mpr ⟨l, hlmem, by simp [hev]⟩

/-- Evaluating a non-falsified term under `applyRestr ρ x` equals evaluating its live literals. -/
theorem Term.eval_applyRestr_of_restrict_some {n : Nat} (t : Term n) (ρ : Restr n) (lits : Term n)
    (h : Term.restrict t ρ = some lits) (x : Fin n → Bool) :
    Term.eval t (applyRestr ρ x) = Term.eval lits x := by
  induction t generalizing lits with
  | nil =>
      simp only [Term.restrict, Option.some.injEq] at h; subst h; rfl
  | cons l ls ih =>
      simp only [Term.restrict] at h
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · rw [hl] at h; cases h
          · rw [hl] at h
            have hle : l.eval (applyRestr ρ x) = true := by
              simp only [Lit.restrict] at hl
              cases hρ : ρ l.var with
              | none => rw [hρ] at hl; cases hl
              | some c =>
                  rw [hρ, Option.some.injEq] at hl
                  simp only [Lit.eval, applyRestr, hρ, Option.getD_some, hl]
            simp only [Term.eval, List.all_cons, hle, Bool.true_and]
            exact ih lits h
      | none =>
          rw [hl] at h
          cases hrest : Term.restrict ls ρ with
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
              simp only [Term.eval, List.all_cons, hle]
              exact congrArg (l.eval x && ·) (ih ls' hrest)

/-- A term falsified by `ρ` stays falsified by every extension `ρ'` of `ρ`. -/
theorem Term.restrict_monotone_none {n : Nat} (t : Term n) {ρ ρ' : Restr n}
    (hext : Restr.Extends ρ ρ') (h : Term.restrict t ρ = none) :
    Term.restrict t ρ' = none := by
  rcases (Term.restrict_none_iff t ρ).mp h with ⟨l, hlmem, hlf⟩
  apply (Term.restrict_none_iff t ρ').mpr
  refine ⟨l, hlmem, ?_⟩
  simp only [Lit.restrict] at hlf ⊢
  cases hρ : ρ l.var with
  | none => rw [hρ] at hlf; cases hlf
  | some b =>
      rw [hρ] at hlf
      rw [hext l.var b hρ]
      exact hlf

/-- If `Term.restrict t ρ = some lits`, and `ρ'` extends `ρ` while satisfying every `l ∈ lits`,
then `Term.restrict t ρ' = some []`. -/
theorem Term.restrict_sat_of_extends {n : Nat} (t : Term n) {ρ ρ' : Restr n} {lits : Term n}
    (h : Term.restrict t ρ = some lits) (hext : Restr.Extends ρ ρ')
    (hsat : ∀ l ∈ lits, ρ' l.var = some l.satVal) :
    Term.restrict t ρ' = some [] := by
  induction t generalizing lits with
  | nil => rfl
  | cons l ls ih =>
      simp only [Term.restrict] at h ⊢
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · rw [hl] at h; cases h
          · rw [hl] at h
            have hl' : l.restrict ρ' = some true := by
              simp only [Lit.restrict] at hl ⊢
              cases hρ : ρ l.var with
              | none => rw [hρ] at hl; cases hl
              | some c => rw [hρ] at hl; rw [hext l.var c hρ]; exact hl
            rw [hl']
            exact ih h hsat
      | none =>
          rw [hl] at h
          cases hrest : Term.restrict ls ρ with
          | none => rw [hrest] at h; cases h
          | some ls' =>
              rw [hrest, Option.map_some, Option.some.injEq] at h
              subst h
              have hlv : ρ' l.var = some l.satVal := hsat l List.mem_cons_self
              have hl' : l.restrict ρ' = some true := by
                simp only [Lit.restrict, hlv, Lit.satVal]
                cases l.neg <;> rfl
              rw [hl']
              exact ih hrest (fun l' hl' => hsat l' (List.mem_cons_of_mem _ hl'))

/-- Finds the first term of `F` not falsified by `ρ`, returning `(originalTerm, liveLits)`. -/
def firstLiveTerm {n : Nat} : DNF n → Restr n → Option (Term n × Term n)
  | [], _ => none
  | t :: ts, ρ =>
      match Term.restrict t ρ with
      | none => firstLiveTerm ts ρ
      | some lits => some (t, lits)

/-- If `firstLiveTerm F ρ = some (t, lits)`, then `t ∈ F` and `Term.restrict t ρ = some lits`. -/
theorem firstLiveTerm_spec {n : Nat} (F : DNF n) (ρ : Restr n) (t lits : Term n)
    (h : firstLiveTerm F ρ = some (t, lits)) :
    t ∈ F ∧ Term.restrict t ρ = some lits := by
  induction F with
  | nil => cases h
  | cons t₀ ts ih =>
      simp only [firstLiveTerm] at h
      cases hres : Term.restrict t₀ ρ with
      | none =>
          rw [hres] at h
          rcases ih h with ⟨hmem, hr⟩
          exact ⟨List.mem_cons_of_mem _ hmem, hr⟩
      | some l₀ =>
          rw [hres, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨List.mem_cons_self, hres⟩

/-- Key decoder recovery lemma: if `firstLiveTerm F ρ = some (t, lits)` and `ρ'` extends `ρ`
while satisfying every `l ∈ lits`, then `firstLiveTerm F ρ' = some (t, [])`. -/
theorem firstLiveTerm_of_extends_sat {n : Nat} (F : DNF n) {ρ ρ' : Restr n} {t lits : Term n}
    (h : firstLiveTerm F ρ = some (t, lits)) (hext : Restr.Extends ρ ρ')
    (hsat : ∀ l ∈ lits, ρ' l.var = some l.satVal) :
    firstLiveTerm F ρ' = some (t, []) := by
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
          rw [Term.restrict_sat_of_extends t₀ hres hext hsat]

/-- Builds a complete binary decision tree querying every variable in `vars` in order, invoking
`cont` on the updated restriction at each leaf. -/
def branchAll {n : Nat} {α : Type} : List (Fin n) → (Restr n → DT n α) → Restr n → DT n α
  | [], cont, ρ => cont ρ
  | v :: vs, cont, ρ =>
      DT.branch v
        (branchAll vs cont (Function.update ρ v (some false)))
        (branchAll vs cont (Function.update ρ v (some true)))

/-- Evaluating `branchAll vars cont ρ` on `x` equals evaluating `cont` at the restriction updated
by `x` on `vars`. -/
theorem branchAll_eval {n : Nat} {α : Type} (vars : List (Fin n)) (cont : Restr n → DT n α)
    (ρ : Restr n) (x : Fin n → Bool) :
    (branchAll vars cont ρ).eval x = (cont (setVars ρ (vars.map (fun v => (v, x v))))).eval x := by
  induction vars generalizing ρ with
  | nil => rfl
  | cons v vs ih =>
      simp only [branchAll, DT.eval, List.map_cons, setVars_cons]
      cases hx : x v <;> simp [ih]

/-- Depth upper bound for `branchAll`. -/
theorem branchAll_depth_le {n : Nat} {α : Type} (vars : List (Fin n)) (cont : Restr n → DT n α)
    (ρ : Restr n) (d : Nat)
    (hcont : ∀ vals : List (Fin n × Bool), vals.map Prod.fst = vars →
      (cont (setVars ρ vals)).depth ≤ d) :
    (branchAll vars cont ρ).depth ≤ vars.length + d := by
  induction vars generalizing ρ with
  | nil =>
      simpa [branchAll] using hcont [] rfl
  | cons v vs ih =>
      simp only [branchAll, DT.depth, List.length_cons]
      have hlo : (branchAll vs cont (Function.update ρ v (some false))).depth ≤ vs.length + d :=
        ih _ (fun vals hv => by
          simpa only [setVars_cons] using hcont ((v, false) :: vals) (by simp [hv]))
      have hhi : (branchAll vs cont (Function.update ρ v (some true))).depth ≤ vs.length + d :=
        ih _ (fun vals hv => by
          simpa only [setVars_cons] using hcont ((v, true) :: vals) (by simp [hv]))
      omega

/-- Fuel-indexed canonical decision tree for a DNF `F` under restriction `ρ`. -/
def canonDTFuel {n : Nat} (F : DNF n) (ρ : Restr n) : Nat → DT n Bool
  | 0 => DT.leaf false
  | fuel + 1 =>
      match firstLiveTerm F ρ with
      | none => DT.leaf false
      | some (_, []) => DT.leaf true
      | some (_, l :: ls) =>
          branchAll ((l :: ls).map Lit.var) (fun ρ' => canonDTFuel F ρ' fuel) ρ

/-- Canonical decision tree `CDT(F, ρ)` for a DNF `F` under restriction `ρ`. -/
def canonDT {n : Nat} (F : DNF n) (ρ : Restr n) : DT n Bool :=
  canonDTFuel F ρ (stars ρ + 1)

private theorem stars_setVars_le_sub_one {n : Nat} (ρ : Restr n) (v : Fin n) (vs : List (Fin n))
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

/-- `canonDTFuel` is independent of `fuel` once `stars ρ + 1 ≤ fuel`. -/
theorem canonDTFuel_eq_of_le {n : Nat} (F : DNF n) (ρ : Restr n) {f₁ f₂ : Nat}
    (h1 : stars ρ + 1 ≤ f₁) (h2 : stars ρ + 1 ≤ f₂) :
    canonDTFuel F ρ f₁ = canonDTFuel F ρ f₂ := by
  induction hst : stars ρ using Nat.strong_induction_on generalizing ρ f₁ f₂ with
  | h k ih =>
      cases f₁ with
      | zero => omega
      | succ f₁' =>
          cases f₂ with
          | zero => omega
          | succ f₂' =>
              simp only [canonDTFuel]
              cases hflt : firstLiveTerm F ρ with
              | none => rfl
              | some pair =>
                  rcases pair with ⟨t, lits⟩
                  cases lits with
                  | nil => rfl
                  | cons l ls =>
                      have hspec := Term.restrict_some_spec t ρ (l :: ls)
                        (firstLiveTerm_spec F ρ t (l :: ls) hflt).2
                      have hl_none : ρ l.var = none := (hspec.1 l List.mem_cons_self).2
                      have hbranch : ∀ (vs : List (Fin n)) (r : Restr n),
                          (∀ vals : List (Fin n × Bool), vals.map Prod.fst = vs →
                            stars (setVars r vals) < k) →
                          branchAll vs (fun ρ' => canonDTFuel F ρ' f₁') r =
                            branchAll vs (fun ρ' => canonDTFuel F ρ' f₂') r := by
                        intro vs
                        induction vs with
                        | nil =>
                            intro r hr
                            have hlt : stars r < k := hr [] rfl
                            exact ih (stars r) hlt r (by omega) (by omega) rfl
                        | cons v vs' ihv =>
                            intro r hr
                            simp only [branchAll]
                            congr 1
                            · exact ihv _ (fun vals hv => by
                                simpa only [setVars_cons] using hr ((v, false) :: vals) (by simp [hv]))
                            · exact ihv _ (fun vals hv => by
                                simpa only [setVars_cons] using hr ((v, true) :: vals) (by simp [hv]))
                      exact hbranch ((l :: ls).map Lit.var) ρ (fun vals hv => by
                        have := stars_setVars_le_sub_one ρ l.var (ls.map Lit.var) hl_none vals hv
                        omega)

/-- `canonDT F ρ` computes `DNF.eval F (applyRestr ρ x)` on every input `x`. -/
theorem canonDT_eval {n : Nat} (F : DNF n) (ρ : Restr n) (x : Fin n → Bool) :
    (canonDT F ρ).eval x = DNF.eval F (applyRestr ρ x) := by
  have hgen : ∀ (fuel : Nat) (ρ : Restr n), stars ρ + 1 ≤ fuel →
      (canonDTFuel F ρ fuel).eval x = DNF.eval F (applyRestr ρ x) := by
    intro fuel
    induction fuel with
    | zero => intro ρ h; omega
    | succ fuel ih =>
        intro ρ hfuel
        simp only [canonDTFuel]
        cases hflt : firstLiveTerm F ρ with
        | none =>
            simp only [DT.eval]
            symm
            unfold DNF.eval
            have hall : ∀ t ∈ F, Term.eval t (applyRestr ρ x) = false := by
              intro t ht
              have hnone : Term.restrict t ρ = none := by
                clear ih hfuel
                induction F with
                | nil => cases ht
                | cons t₀ ts ihF =>
                    simp only [firstLiveTerm] at hflt
                    cases hres : Term.restrict t₀ ρ with
                    | some _ => rw [hres] at hflt; cases hflt
                    | none =>
                        rw [hres] at hflt
                        rcases List.mem_cons.mp ht with rfl | hrest
                        · exact hres
                        · exact ihF hflt hrest
              exact Term.eval_applyRestr_of_restrict_none t ρ hnone x
            cases h : F.any (fun t => Term.eval t (applyRestr ρ x)) with
            | false => rfl
            | true =>
                rcases List.any_eq_true.mp h with ⟨t, ht, htr⟩
                rw [hall t ht] at htr; cases htr
        | some pair =>
            rcases pair with ⟨t, lits⟩
            have hflts := firstLiveTerm_spec F ρ t lits hflt
            cases lits with
            | nil =>
                simp only [DT.eval]
                symm
                unfold DNF.eval
                apply List.any_eq_true.mpr
                refine ⟨t, hflts.1, ?_⟩
                rw [Term.eval_applyRestr_of_restrict_some t ρ [] hflts.2 x]
                rfl
            | cons l ls =>
                rw [branchAll_eval]
                have hspec := Term.restrict_some_spec t ρ (l :: ls) hflts.2
                have hl_none : ρ l.var = none := (hspec.1 l List.mem_cons_self).2
                let vals := ((l :: ls).map Lit.var).map (fun v => (v, x v))
                have hvals_fst : vals.map Prod.fst = l.var :: ls.map Lit.var := by
                  simp [vals, List.map_map]
                have hlt := stars_setVars_le_sub_one ρ l.var (ls.map Lit.var) hl_none vals hvals_fst
                rw [ih (setVars ρ vals) (by omega)]
                have happ : applyRestr (setVars ρ vals) x = applyRestr ρ x := by
                  funext i
                  by_cases hi : i ∈ vals.map Prod.fst
                  · have hi_none : ρ i = none := by
                      rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
                      rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
                      rcases List.mem_map.mp hv with ⟨lit, hlit, rfl⟩
                      exact (hspec.1 lit hlit).2
                    have hset_x : ∀ (r : Restr n) (qs : List (Fin n × Bool)),
                        (∀ q ∈ qs, q.2 = x q.1) →
                        (r i = none ∨ r i = some (x i)) →
                        (setVars r qs i).getD (x i) = x i := by
                      intro r qs hq hri
                      induction qs generalizing r with
                      | nil =>
                          rcases hri with h1 | h2
                          · simp [h1]
                          · simp [h2]
                      | cons q qs' ihq =>
                          rw [setVars_cons]
                          apply ihq _ (fun p hp => hq p (List.mem_cons_of_mem _ hp))
                          by_cases hiq : i = q.1
                          · subst hiq; right; rw [Function.update_self, hq q List.mem_cons_self]
                          · rwa [Function.update_of_ne hiq]
                    simp only [applyRestr, hi_none, Option.getD_none]
                    exact hset_x ρ vals (fun q hq => by
                      rcases List.mem_map.mp hq with ⟨v, _, rfl⟩; rfl) (Or.inl hi_none)
                  · simp only [applyRestr, setVars_apply_of_not_mem ρ vals i hi]
                rw [happ]
  exact hgen (stars ρ + 1) ρ (le_refl _)

/-! ## Section 4: Canonical Common Partial Decision Trees & Håstad (2014) Multi-Switching Lemma -/

/-- A leaf path of a decision tree `T : DT n α`: returns the list of `(assignments, val)` pairs
corresponding to every root-to-leaf path in `T`. -/
def DT.leafPaths {n : Nat} {α : Type} : DT n α → List (List (Fin n × Bool) × α)
  | .leaf v => [([], v)]
  | .branch v lo hi =>
      (lo.leafPaths.map fun p => ((v, false) :: p.1, p.2)) ++
      (hi.leafPaths.map fun p => ((v, true) :: p.1, p.2))

/-- Every leaf path of `T` has length at most `T.depth`. -/
theorem DT.leafPaths_length_le {n : Nat} {α : Type} (T : DT n α) :
    ∀ p ∈ T.leafPaths, p.1.length ≤ T.depth := by
  induction T with
  | leaf _ =>
      intro p hp
      simp only [DT.leafPaths, List.mem_singleton] at hp
      subst hp; simp [DT.depth]
  | branch v lo hi ihlo ihhi =>
      intro p hp
      simp only [DT.leafPaths, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have := ihlo q hq; simp only [List.length_cons, DT.depth]; omega
      · have := ihhi q hq; simp only [List.length_cons, DT.depth]; omega

/-- Predicate asserting that `T : DT n Unit` is a common partial decision tree of depth `≤ t` for
the family `ℱ` of DNFs under restriction `ρ`, with residual decision-tree depth `≤ s` at every
leaf of `T`. -/
def IsCommonPDT {n : Nat} (T : DT n Unit) (ℱ : List (DNF n)) (ρ : Restr n) (t s : Nat) : Prop :=
  T.depth ≤ t ∧
  ∀ p ∈ T.leafPaths, ∀ F ∈ ℱ,
    ∃ TF : DT n Bool, TF.depth ≤ s ∧
      ∀ x : Fin n → Bool, TF.eval x = DNF.eval F (applyRestr (setVars ρ p.1) x)

/-- Finds a branch assignment `β` to `lits` whose resulting restriction forces
`(canonDTFuel F ρ' fuel).depth > target`, returning the leftmost such branch if one exists. -/
def findDeepBranch {n : Nat} (F : DNF n) (ρ : Restr n) (fuel target : Nat) :
    List (Lit n) → Option (List (Lit n × Bool))
  | [] => if target < (canonDTFuel F ρ fuel).depth then some [] else none
  | l :: ls =>
      match findDeepBranch F (Function.update ρ l.var (some false)) fuel target ls with
      | some rest => some ((l, false) :: rest)
      | none =>
          match findDeepBranch F (Function.update ρ l.var (some true)) fuel target ls with
          | some rest => some ((l, true) :: rest)
          | none => none

/-- Soundness and completeness of `findDeepBranch` with respect to `branchAll` depth. -/
theorem findDeepBranch_spec {n : Nat} (F : DNF n) (ρ : Restr n) (fuel target : Nat)
    (lits : List (Lit n)) :
    (∀ beta, findDeepBranch F ρ fuel target lits = some beta →
      beta.map Prod.fst = lits ∧
      target < (canonDTFuel F (setVars ρ (beta.map (fun p => (p.1.var, p.2)))) fuel).depth) ∧
    (lits.length + target < (branchAll (lits.map Lit.var) (fun ρ' => canonDTFuel F ρ' fuel) ρ).depth →
      (findDeepBranch F ρ fuel target lits).isSome = true) := by
  induction lits generalizing ρ with
  | nil =>
      refine ⟨?_, ?_⟩
      · intro beta h
        simp only [findDeepBranch] at h
        split_ifs at h with hlt
        · cases h; exact ⟨rfl, hlt⟩
      · intro hlt
        simp only [List.length_nil, Nat.zero_add, List.map_nil, branchAll] at hlt
        simp only [findDeepBranch, hlt, ↓reduceIte, Option.isSome_some]
  | cons l ls ih =>
      have ih0 := ih (Function.update ρ l.var (some false))
      have ih1 := ih (Function.update ρ l.var (some true))
      refine ⟨?_, ?_⟩
      · intro beta h
        simp only [findDeepBranch] at h
        cases h0 : findDeepBranch F (Function.update ρ l.var (some false)) fuel target ls with
        | some rest =>
            rw [h0] at h; cases h
            rcases ih0.1 rest h0 with ⟨hmap, hdep⟩
            exact ⟨by simp [hmap], by simpa [setVars_cons] using hdep⟩
        | none =>
            rw [h0] at h
            cases h1 : findDeepBranch F (Function.update ρ l.var (some true)) fuel target ls with
            | some rest =>
                rw [h1] at h; cases h
                rcases ih1.1 rest h1 with ⟨hmap, hdep⟩
                exact ⟨by simp [hmap], by simpa [setVars_cons] using hdep⟩
            | none => rw [h1] at h; cases h
      · intro hlt
        simp only [List.length_cons, List.map_cons, branchAll, DT.depth] at hlt
        have hdisj :
            ls.length + target <
              (branchAll (ls.map Lit.var) (fun ρ' => canonDTFuel F ρ' fuel)
                (Function.update ρ l.var (some false))).depth ∨
            ls.length + target <
              (branchAll (ls.map Lit.var) (fun ρ' => canonDTFuel F ρ' fuel)
                (Function.update ρ l.var (some true))).depth := by omega
        simp only [findDeepBranch]
        cases h0 : findDeepBranch F (Function.update ρ l.var (some false)) fuel target ls with
        | some _ => rfl
        | none =>
            rcases hdisj with hlo | hhi
            · have := ih0.2 hlo; rw [h0] at this; cases this
            · have := ih1.2 hhi
              cases h1 : findDeepBranch F (Function.update ρ l.var (some true)) fuel target ls with
              | some _ => rfl
              | none => rw [h1] at this; cases this

/-- A single complete-term step inside a canonical block witness for a DNF `F`. -/
structure TermStep (n : Nat) where
  -- Original term from `F` that was the first non-falsified term at this step.
  term : Term n
  -- Nonempty list of live literals of `term` at this step.
  lits : List (Lit n)
  -- Branch values assigned to `lits` along the witness path in `canonDT`.
  beta : List (Lit n × Bool)
  deriving DecidableEq, Repr

/-- A canonical block witness: a sequence of complete term steps whose total queried literals
exceeds the leaf-depth threshold `s`. -/
abbrev BlockWitness (n : Nat) := List (TermStep n)

/-- All variables queried across a block witness, in query order. -/
def BlockWitness.vars {n : Nat} (blk : BlockWitness n) : List (Fin n) :=
  blk.flatMap (fun st => st.lits.map Lit.var)

/-- The satisfying assignment `σ_blk` for all live literals queried in a block witness. -/
def BlockWitness.satAssign {n : Nat} (blk : BlockWitness n) : List (Fin n × Bool) :=
  blk.flatMap (fun st => st.lits.map (fun l => (l.var, l.satVal)))

/-- `satAssign` has the exact same variable list as `BlockWitness.vars`. -/
theorem BlockWitness.satAssign_map_fst {n : Nat} (blk : BlockWitness n) :
    (blk.satAssign).map Prod.fst = blk.vars := by
  induction blk with
  | nil => rfl
  | cons st rest ih =>
      simp only [BlockWitness.satAssign, BlockWitness.vars, List.flatMap_cons, List.map_append,
        List.map_map]
      exact congrArg (_ ++ ·) ih

/-- Fuel-indexed extraction of a canonical complete-term block witness for `F` under `ρ` exceeding
depth threshold `s`. -/
def extractBlockFuel {n : Nat} (F : DNF n) (ρ : Restr n) (s : Nat) :
    Nat → Option (BlockWitness n)
  | 0 => none
  | fuel + 1 =>
      match firstLiveTerm F ρ with
      | none => none
      | some (_, []) => none
      | some (t, l :: ls) =>
          let lits := l :: ls
          if s < lits.length then
            some [⟨t, lits, lits.map (fun lit => (lit, false))⟩]
          else
            match findDeepBranch F ρ fuel (s - lits.length) lits with
            | none => none
            | some beta =>
                let ρ' := setVars ρ (beta.map (fun p => (p.1.var, p.2)))
                match extractBlockFuel F ρ' (s - lits.length) fuel with
                | none => none
                | some rest => some (⟨t, lits, beta⟩ :: rest)

/-- Canonical complete-term block witness for `F` under `ρ` with threshold `s`. -/
def extractBlock {n : Nat} (F : DNF n) (ρ : Restr n) (s : Nat) : Option (BlockWitness n) :=
  extractBlockFuel F ρ s (stars ρ + 1)

/-- Inductive validity predicate for a block witness `blk` of a DNF `F` starting at `ρ`. -/
def BlockWitness.Valid {n : Nat} (F : DNF n) : Restr n → BlockWitness n → Prop
  | _, [] => False
  | ρ, [st] =>
      firstLiveTerm F ρ = some (st.term, st.lits) ∧
      st.lits ≠ [] ∧
      st.beta.map Prod.fst = st.lits
  | ρ, st :: st2 :: rest =>
      firstLiveTerm F ρ = some (st.term, st.lits) ∧
      st.lits ≠ [] ∧
      st.beta.map Prod.fst = st.lits ∧
      BlockWitness.Valid F (setVars ρ (st.beta.map (fun p => (p.1.var, p.2)))) (st2 :: rest)

/-- Every variable in a valid block witness is live in `ρ` and all queried variables are pairwise
distinct when `F` is a clean `k`-DNF. -/
theorem BlockWitness.valid_vars_spec {n k : Nat} {F : DNF n} (hF : F.IsKDNF k) :
    ∀ {ρ : Restr n} {blk : BlockWitness n}, BlockWitness.Valid F ρ blk →
      blk.vars.Nodup ∧ (∀ v ∈ blk.vars, ρ v = none) := by
  intro ρ blk
  induction blk generalizing ρ with
  | nil => intro h; cases h
  | cons st rest ih =>
      cases rest with
      | nil =>
          intro ⟨hflt, _, _⟩
          have hspec := firstLiveTerm_spec F ρ st.term st.lits hflt
          have hts := Term.restrict_some_spec st.term ρ st.lits hspec.2
          have hcl : Term.IsClean st.lits := hts.2.2.2 (hF st.term hspec.1).2
          refine ⟨?_, ?_⟩
          · simpa only [BlockWitness.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              Term.IsClean] using hcl
          · intro v hv
            simp only [BlockWitness.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_map] at hv
            rcases hv with ⟨l, hl, rfl⟩
            exact (hts.1 l hl).2
      | cons st2 tail =>
          intro ⟨hflt, _, hbeta, hrest⟩
          have hspec := firstLiveTerm_spec F ρ st.term st.lits hflt
          have hts := Term.restrict_some_spec st.term ρ st.lits hspec.2
          have hcl : Term.IsClean st.lits := hts.2.2.2 (hF st.term hspec.1).2
          let xs := st.beta.map (fun p => (p.1.var, p.2))
          have hxs_fst : xs.map Prod.fst = st.lits.map Lit.var := by
            simp [xs, List.map_map, ← hbeta]
          rcases ih hrest with ⟨hnd_rest, hnone_rest⟩
          have hdisj : ∀ v ∈ st.lits.map Lit.var, v ∉ BlockWitness.vars (st2 :: tail) := by
            intro v hv hvrest
            have hset_none : setVars ρ xs v = none := hnone_rest v hvrest
            have hv_in : v ∈ xs.map Prod.fst := hxs_fst ▸ hv
            rcases List.mem_map.mp hv_in with ⟨p, hp, rfl⟩
            have hsome := setVars_apply_of_mem_nodup ρ xs (hxs_fst ▸ hcl) hp
            rw [hsome] at hset_none; cases hset_none
          refine ⟨?_, ?_⟩
          · simp only [BlockWitness.vars, List.flatMap_cons]
            exact List.nodup_append.mpr ⟨hcl, hnd_rest, fun a ha b hb heq =>
              hdisj a ha (heq ▸ hb)⟩
          · intro v hv
            change v ∈ st.lits.map Lit.var ++ BlockWitness.vars (st2 :: tail) at hv
            rcases List.mem_append.mp hv with hv1 | hv2
            · rcases List.mem_map.mp hv1 with ⟨l, hl, rfl⟩
              exact (hts.1 l hl).2
            · have hnot : v ∉ xs.map Prod.fst := by
                rw [hxs_fst]; intro hm; exact hdisj v hm hv2
              have hset_none := hnone_rest v hv2
              rwa [setVars_apply_of_not_mem ρ xs v hnot] at hset_none

/-- Soundness and completeness of `extractBlockFuel` for clean `k`-DNFs. -/
theorem extractBlockFuel_spec {n k : Nat} {F : DNF n} (hF : F.IsKDNF k) :
    ∀ (fuel s : Nat) (ρ : Restr n), stars ρ + 1 ≤ fuel →
      ((s < (canonDTFuel F ρ fuel).depth → (extractBlockFuel F ρ s fuel).isSome = true) ∧
       (∀ blk, extractBlockFuel F ρ s fuel = some blk →
         BlockWitness.Valid F ρ blk ∧
         s + 1 ≤ blk.vars.length ∧
         blk.vars.length ≤ s + k)) := by
  intro fuel
  induction fuel with
  | zero => intro s ρ h; omega
  | succ fuel ih =>
      intro s ρ hfuel
      refine ⟨?_, ?_⟩
      · intro hdep
        simp only [canonDTFuel] at hdep
        simp only [extractBlockFuel]
        cases hflt : firstLiveTerm F ρ with
        | none => rw [hflt] at hdep; simp [DT.depth] at hdep
        | some pair =>
            rcases pair with ⟨t, lits⟩
            rw [hflt] at hdep
            cases lits with
            | nil => simp [DT.depth] at hdep
            | cons l ls =>
                dsimp only at hdep ⊢
                by_cases hslt : s < (l :: ls).length
                · simp only [hslt, ↓reduceIte, Option.isSome_some]
                · simp only [hslt, ↓reduceIte]
                  have htarget : (l :: ls).length + (s - (l :: ls).length) <
                      (branchAll ((l :: ls).map Lit.var)
                        (fun ρ' => canonDTFuel F ρ' fuel) ρ).depth := by omega
                  have hbr := (findDeepBranch_spec F ρ fuel (s - (l :: ls).length) (l :: ls)).2
                    htarget
                  cases hfb : findDeepBranch F ρ fuel (s - (l :: ls).length) (l :: ls) with
                  | none => rw [hfb] at hbr; cases hbr
                  | some beta =>
                      dsimp only
                      rcases (findDeepBranch_spec F ρ fuel (s - (l :: ls).length) (l :: ls)).1
                        beta hfb with ⟨hmap, hdep'⟩
                      have hspec := firstLiveTerm_spec F ρ t (l :: ls) hflt
                      have hts := Term.restrict_some_spec t ρ (l :: ls) hspec.2
                      have hl_none : ρ l.var = none := (hts.1 l List.mem_cons_self).2
                      let xs := beta.map (fun p => (p.1.var, p.2))
                      have hxs_fst : xs.map Prod.fst = l.var :: ls.map Lit.var := by
                        have : xs.map Prod.fst = (beta.map Prod.fst).map Lit.var := by
                          simp [xs, List.map_map]
                        rw [this, hmap, List.map_cons]
                      have hlt_st := stars_setVars_le_sub_one ρ l.var (ls.map Lit.var) hl_none
                        xs hxs_fst
                      have hex := (ih (s - (l :: ls).length) (setVars ρ xs) (by omega)).1 hdep'
                      cases hrec : extractBlockFuel F (setVars ρ xs) (s - (l :: ls).length) fuel with
                      | none => rw [hrec] at hex; cases hex
                      | some rest => rfl
      · intro blk hblk
        simp only [extractBlockFuel] at hblk
        cases hflt : firstLiveTerm F ρ with
        | none => rw [hflt] at hblk; cases hblk
        | some pair =>
            rcases pair with ⟨t, lits⟩
            rw [hflt] at hblk
            cases lits with
            | nil => cases hblk
            | cons l ls =>
                dsimp only at hblk
                have hspec := firstLiveTerm_spec F ρ t (l :: ls) hflt
                have hts := Term.restrict_some_spec t ρ (l :: ls) hspec.2
                have hlen_k : (l :: ls).length ≤ k := Nat.le_trans hts.2.2.1 (hF t hspec.1).1
                by_cases hslt : s < (l :: ls).length
                · simp only [hslt, ↓reduceIte, Option.some.injEq] at hblk
                  subst hblk
                  refine ⟨?_, ?_, ?_⟩
                  · exact ⟨hflt, List.cons_ne_nil _ _, by simp [List.map_map, Function.comp_def]⟩
                  · simp only [BlockWitness.vars, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, List.length_map]
                    omega
                  · simp only [BlockWitness.vars, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, List.length_map]
                    omega
                · simp only [hslt, ↓reduceIte] at hblk
                  cases hfb : findDeepBranch F ρ fuel (s - (l :: ls).length) (l :: ls) with
                  | none => rw [hfb] at hblk; cases hblk
                  | some beta =>
                      rw [hfb] at hblk
                      dsimp only at hblk
                      rcases (findDeepBranch_spec F ρ fuel (s - (l :: ls).length) (l :: ls)).1
                        beta hfb with ⟨hmap, _⟩
                      let xs := beta.map (fun p => (p.1.var, p.2))
                      have hl_none : ρ l.var = none := (hts.1 l List.mem_cons_self).2
                      have hxs_fst : xs.map Prod.fst = l.var :: ls.map Lit.var := by
                        have : xs.map Prod.fst = (beta.map Prod.fst).map Lit.var := by
                          simp [xs, List.map_map]
                        rw [this, hmap, List.map_cons]
                      have hlt_st := stars_setVars_le_sub_one ρ l.var (ls.map Lit.var) hl_none
                        xs hxs_fst
                      cases hrec : extractBlockFuel F (setVars ρ xs) (s - (l :: ls).length) fuel with
                      | none => rw [hrec] at hblk; cases hblk
                      | some rest =>
                          rw [hrec] at hblk
                          dsimp only at hblk
                          rw [Option.some.injEq] at hblk
                          subst hblk
                          rcases (ih (s - (l :: ls).length) (setVars ρ xs) (by omega)).2
                            rest hrec with ⟨hval_r, hlo_r, hhi_r⟩
                          cases rest with
                          | nil => cases hval_r
                          | cons st2 tail =>
                              refine ⟨⟨hflt, List.cons_ne_nil _ _, hmap, hval_r⟩, ?_, ?_⟩
                              · simp only [BlockWitness.vars, List.flatMap_cons, List.length_append,
                                  List.length_map] at hlo_r ⊢
                                omega
                              · simp only [BlockWitness.vars, List.flatMap_cons, List.length_append,
                                  List.length_map] at hhi_r ⊢
                                omega

/-- Finds the first index `idx` in `ℱ` whose canonical decision tree under `ρ` has depth `> s`. -/
def findFirstDeepDNF {n : Nat} (ℱ : List (DNF n)) (s : Nat) (ρ : Restr n) : Option Nat :=
  let rec go : List (DNF n) → Nat → Option Nat
    | [], _ => none
    | F :: Fs, idx => if s < (canonDT F ρ).depth then some idx else go Fs (idx + 1)
  go ℱ 0

/-- Specification of `findFirstDeepDNF`. -/
theorem findFirstDeepDNF_spec {n : Nat} (ℱ : List (DNF n)) (s : Nat) (ρ : Restr n) :
    (findFirstDeepDNF ℱ s ρ = none → ∀ F ∈ ℱ, (canonDT F ρ).depth ≤ s) ∧
    (∀ idx, findFirstDeepDNF ℱ s ρ = some idx →
      ∃ h : idx < ℱ.length, s < (canonDT ℱ[idx] ρ).depth) := by
  have hgo : ∀ (Fs : List (DNF n)) (base : Nat),
      (findFirstDeepDNF.go s ρ Fs base = none → ∀ F ∈ Fs, (canonDT F ρ).depth ≤ s) ∧
      (∀ idx, findFirstDeepDNF.go s ρ Fs base = some idx →
        ∃ h : idx - base < Fs.length, base ≤ idx ∧ s < (canonDT Fs[idx - base] ρ).depth) := by
    intro Fs
    induction Fs with
    | nil =>
        intro base
        exact ⟨fun _ _ hm => (by cases hm), fun _ h => (by cases h)⟩
    | cons F Fs ih =>
        intro base
        refine ⟨?_, ?_⟩
        · intro h F' hF'
          simp only [findFirstDeepDNF.go] at h
          by_cases hlt : s < (canonDT F ρ).depth
          · simp [hlt] at h
          · simp only [hlt, ↓reduceIte] at h
            rcases List.mem_cons.mp hF' with rfl | hrest
            · omega
            · exact (ih (base + 1)).1 h F' hrest
        · intro idx h
          simp only [findFirstDeepDNF.go] at h
          by_cases hlt : s < (canonDT F ρ).depth
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
            subst h
            refine ⟨by simp, le_refl _, ?_⟩
            simpa using hlt
          · simp only [hlt, ↓reduceIte] at h
            rcases (ih (base + 1)).2 idx h with ⟨hlt', hle', hdep⟩
            have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
            refine ⟨by simp; omega, by omega, ?_⟩
            simpa [hsub] using hdep
  rcases hgo ℱ 0 with ⟨hnone, hsome⟩
  refine ⟨hnone, fun idx h => ?_⟩
  rcases hsome idx h with ⟨hlt, _, hdep⟩
  simpa using ⟨hlt, hdep⟩

/-- Fuel-indexed canonical common partial decision tree `canonCommonPDT` for a DNF family `ℱ`. -/
def canonCommonPDTFuel {n : Nat} (ℱ : List (DNF n)) (s : Nat) (ρ : Restr n) :
    Nat → DT n Unit
  | 0 => DT.leaf ()
  | fuel + 1 =>
      match findFirstDeepDNF ℱ s ρ with
      | none => DT.leaf ()
      | some idx =>
          match ℱ[idx]? with
          | none => DT.leaf ()
          | some F =>
              match extractBlock F ρ s with
              | none => DT.leaf ()
              | some blk =>
                  branchAll blk.vars (fun ρ' => canonCommonPDTFuel ℱ s ρ' fuel) ρ

/-- Canonical common partial decision tree for a family `ℱ` of DNFs with leaf-depth bound `s`. -/
def canonCommonPDT {n : Nat} (ℱ : List (DNF n)) (s : Nat) (ρ : Restr n) : DT n Unit :=
  canonCommonPDTFuel ℱ s ρ (stars ρ + 1)

/-- Fuel-indexed macro-block depth of `canonCommonPDT`: counts the maximum number of macro-blocks
expanded along any root-to-leaf path. -/
def commonPDTBlockDepthFuel {n : Nat} (ℱ : List (DNF n)) (s : Nat) (ρ : Restr n) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
      match findFirstDeepDNF ℱ s ρ with
      | none => 0
      | some idx =>
          match ℱ[idx]? with
          | none => 0
          | some F =>
              match extractBlock F ρ s with
              | none => 0
              | some blk =>
                  let rec maxOver : List (Fin n) → Restr n → Nat
                    | [], r => commonPDTBlockDepthFuel ℱ s r fuel
                    | v :: vs, r =>
                        max (maxOver vs (Function.update r v (some false)))
                            (maxOver vs (Function.update r v (some true)))
                  1 + maxOver blk.vars ρ

/-- Macro-block depth of `canonCommonPDT ℱ s ρ`. -/
def commonPDTBlockDepth {n : Nat} (ℱ : List (DNF n)) (s : Nat) (ρ : Restr n) : Nat :=
  commonPDTBlockDepthFuel ℱ s ρ (stars ρ + 1)

private theorem branchAll_leafPaths_mem {n : Nat} {α : Type}
    (vars : List (Fin n)) (cont : Restr n → DT n α) (ρ : Restr n) :
    ∀ p ∈ (branchAll vars cont ρ).leafPaths,
      ∃ (vals : List (Fin n × Bool)) (q : List (Fin n × Bool) × α),
        vals.map Prod.fst = vars ∧
        q ∈ (cont (setVars ρ vals)).leafPaths ∧
        p = (vals ++ q.1, q.2) := by
  induction vars generalizing ρ with
  | nil =>
      intro p hp
      exact ⟨[], p, rfl, hp, by simp⟩
  | cons v vs ih =>
      intro p hp
      simp only [branchAll, DT.leafPaths, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
      · rcases ih (Function.update ρ v (some false)) p' hp' with ⟨vals, q, hfst, hq, rfl⟩
        exact ⟨(v, false) :: vals, q, by simp [hfst], by simpa [setVars_cons] using hq, rfl⟩
      · rcases ih (Function.update ρ v (some true)) p' hp' with ⟨vals, q, hfst, hq, rfl⟩
        exact ⟨(v, true) :: vals, q, by simp [hfst], by simpa [setVars_cons] using hq, rfl⟩

/-- At every leaf of `canonCommonPDT ℱ s ρ`, every clean `k`-DNF `F ∈ ℱ` collapses to a canonical
decision tree of depth `≤ s`. -/
theorem canonCommonPDT_leaf_sound {n k : Nat} {ℱ : List (DNF n)}
    (hℱ : ∀ F ∈ ℱ, F.IsKDNF k) (s : Nat) (ρ : Restr n) :
    ∀ p ∈ (canonCommonPDT ℱ s ρ).leafPaths, ∀ F ∈ ℱ,
      (canonDT F (setVars ρ p.1)).depth ≤ s := by
  have hgen : ∀ (fuel : Nat) (ρ : Restr n), stars ρ + 1 ≤ fuel →
      ∀ p ∈ (canonCommonPDTFuel ℱ s ρ fuel).leafPaths, ∀ F ∈ ℱ,
        (canonDT F (setVars ρ p.1)).depth ≤ s := by
    intro fuel
    induction fuel with
    | zero => intro ρ h; omega
    | succ fuel ih =>
        intro ρ hfuel p hp F hF
        simp only [canonCommonPDTFuel] at hp
        cases hfind : findFirstDeepDNF ℱ s ρ with
        | none =>
            rw [hfind] at hp
            simp only [DT.leafPaths, List.mem_singleton] at hp
            subst hp
            exact (findFirstDeepDNF_spec ℱ s ρ).1 hfind F hF
        | some idx =>
            rw [hfind] at hp
            dsimp only at hp
            rcases (findFirstDeepDNF_spec ℱ s ρ).2 idx hfind with ⟨hidx, hdep⟩
            have hget : ℱ[idx]? = some ℱ[idx] := List.getElem?_eq_getElem hidx
            rw [hget] at hp
            dsimp only at hp
            have hFi : ℱ[idx].IsKDNF k := hℱ ℱ[idx] (List.getElem_mem hidx)
            have hex := (extractBlockFuel_spec hFi (stars ρ + 1) s ρ (le_refl _)).1 hdep
            cases hblk : extractBlock ℱ[idx] ρ s with
            | none => unfold extractBlock at hblk; rw [hblk] at hex; cases hex
            | some blk =>
                rw [hblk] at hp
                dsimp only at hp
                rcases (extractBlockFuel_spec hFi (stars ρ + 1) s ρ (le_refl _)).2 blk hblk with
                  ⟨hval, hlo, _⟩
                rcases BlockWitness.valid_vars_spec hFi hval with ⟨_, hnone⟩
                rcases branchAll_leafPaths_mem blk.vars
                  (fun ρ' => canonCommonPDTFuel ℱ s ρ' fuel) ρ p hp with
                  ⟨vals, q, hfst, hq, rfl⟩
                cases hvars : blk.vars with
                | nil => rw [hvars] at hlo; simp at hlo
                | cons v vs =>
                    have hv_none : ρ v = none := hnone v (hvars ▸ List.mem_cons_self)
                    have hlt := stars_setVars_le_sub_one ρ v vs hv_none vals (hvars ▸ hfst)
                    have hres := ih (setVars ρ vals) (by omega) q hq F hF
                    simpa only [setVars_append] using hres
  exact hgen (stars ρ + 1) ρ (le_refl _)

/-- `canonCommonPDT ℱ s ρ` is a genuine `IsCommonPDT` of depth `(canonCommonPDT ℱ s ρ).depth`. -/
theorem canonCommonPDT_isCommonPDT {n k : Nat} {ℱ : List (DNF n)}
    (hℱ : ∀ F ∈ ℱ, F.IsKDNF k) (s : Nat) (ρ : Restr n) :
    IsCommonPDT (canonCommonPDT ℱ s ρ) ℱ ρ (canonCommonPDT ℱ s ρ).depth s := by
  refine ⟨le_refl _, fun p hp F hF => ?_⟩
  exact ⟨canonDT F (setVars ρ p.1), canonCommonPDT_leaf_sound hℱ s ρ p hp F hF,
    fun x => canonDT_eval F (setVars ρ p.1) x⟩

/-- Decision-tree depth of `canonCommonPDT` is bounded by `commonPDTBlockDepth * (s + k)`. -/
theorem canonCommonPDT_depth_le_blockDepth {n k : Nat} {ℱ : List (DNF n)}
    (hℱ : ∀ F ∈ ℱ, F.IsKDNF k) (s : Nat) (ρ : Restr n) :
    (canonCommonPDT ℱ s ρ).depth ≤ commonPDTBlockDepth ℱ s ρ * (s + k) := by
  have hgen : ∀ (fuel : Nat) (ρ : Restr n), stars ρ + 1 ≤ fuel →
      (canonCommonPDTFuel ℱ s ρ fuel).depth ≤
        commonPDTBlockDepthFuel ℱ s ρ fuel * (s + k) := by
    intro fuel
    induction fuel with
    | zero => intro ρ h; omega
    | succ fuel ih =>
        intro ρ hfuel
        simp only [canonCommonPDTFuel, commonPDTBlockDepthFuel]
        cases hfind : findFirstDeepDNF ℱ s ρ with
        | none => simp [DT.depth]
        | some idx =>
            dsimp only
            rcases (findFirstDeepDNF_spec ℱ s ρ).2 idx hfind with ⟨hidx, hdep⟩
            have hget : ℱ[idx]? = some ℱ[idx] := List.getElem?_eq_getElem hidx
            rw [hget]
            dsimp only
            have hFi : ℱ[idx].IsKDNF k := hℱ ℱ[idx] (List.getElem_mem hidx)
            cases hblk : extractBlock ℱ[idx] ρ s with
            | none => simp [DT.depth]
            | some blk =>
                dsimp only
                rcases (extractBlockFuel_spec hFi (stars ρ + 1) s ρ (le_refl _)).2 blk hblk with
                  ⟨hval, hlo, hhi⟩
                rcases BlockWitness.valid_vars_spec hFi hval with ⟨_, hnone⟩
                have hmax_le : ∀ (vs : List (Fin n)) (r : Restr n),
                    (∀ vals : List (Fin n × Bool), vals.map Prod.fst = vs →
                      stars (setVars r vals) + 1 ≤ fuel) →
                    (branchAll vs (fun ρ' => canonCommonPDTFuel ℱ s ρ' fuel) r).depth ≤
                      vs.length +
                        commonPDTBlockDepthFuel.maxOver ℱ s fuel vs r * (s + k) := by
                  intro vs
                  induction vs with
                  | nil =>
                      intro r hr
                      simpa [branchAll, commonPDTBlockDepthFuel.maxOver] using
                        ih r (hr [] rfl)
                  | cons v vs' ihv =>
                      intro r hr
                      simp only [branchAll, DT.depth, List.length_cons,
                        commonPDTBlockDepthFuel.maxOver]
                      have h0 := ihv (Function.update r v (some false)) (fun vals hv => by
                        simpa [setVars_cons] using hr ((v, false) :: vals) (by simp [hv]))
                      have h1 := ihv (Function.update r v (some true)) (fun vals hv => by
                        simpa [setVars_cons] using hr ((v, true) :: vals) (by simp [hv]))
                      have hle0 : commonPDTBlockDepthFuel.maxOver ℱ s fuel vs'
                          (Function.update r v (some false)) * (s + k) ≤
                          max (commonPDTBlockDepthFuel.maxOver ℱ s fuel vs'
                            (Function.update r v (some false)))
                            (commonPDTBlockDepthFuel.maxOver ℱ s fuel vs'
                              (Function.update r v (some true))) * (s + k) :=
                        Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
                      have hle1 : commonPDTBlockDepthFuel.maxOver ℱ s fuel vs'
                          (Function.update r v (some true)) * (s + k) ≤
                          max (commonPDTBlockDepthFuel.maxOver ℱ s fuel vs'
                            (Function.update r v (some false)))
                            (commonPDTBlockDepthFuel.maxOver ℱ s fuel vs'
                              (Function.update r v (some true))) * (s + k) :=
                        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
                      omega
                have hbr := hmax_le blk.vars ρ (fun vals hv => by
                  cases hvs : blk.vars with
                  | nil => rw [hvs] at hlo; simp at hlo
                  | cons v vs' =>
                      have hv_none : ρ v = none := hnone v (hvs ▸ List.mem_cons_self)
                      have hlt := stars_setVars_le_sub_one ρ v vs' hv_none vals (hvs ▸ hv)
                      omega)
                rw [Nat.add_mul, Nat.one_mul]
                omega
  exact hgen (stars ρ + 1) ρ (le_refl _)

/-! ### Razborov Multi-Switching Canonical Encoding & Decoder -/

/-- A single macro-block step in a deep path of `canonCommonPDT ℱ s ρ`. -/
structure MultiBlockStep (n : Nat) where
  -- Index into `ℱ` of the first DNF whose canonical decision tree exceeded depth `s`.
  dnfIdx : Nat
  -- Canonical complete-term block witness for `ℱ[dnfIdx]`.
  blk : BlockWitness n
  -- Branch values assigned to `blk.vars` along the deep path in `canonCommonPDT`.
  tau : List (Fin n × Bool)
  deriving DecidableEq, Repr

/-- Finds a branch assignment `τ` to `vars` whose resulting restriction has
`commonPDTBlockDepthFuel ℱ s ρ' fuel ≥ target`, returning the leftmost such assignment. -/
def findDeepCommonBranch {n : Nat} (ℱ : List (DNF n)) (s fuel target : Nat) :
    List (Fin n) → Restr n → Option (List (Fin n × Bool))
  | [], r => if target ≤ commonPDTBlockDepthFuel ℱ s r fuel then some [] else none
  | v :: vs, r =>
      match findDeepCommonBranch ℱ s fuel target vs (Function.update r v (some false)) with
      | some rest => some ((v, false) :: rest)
      | none =>
          match findDeepCommonBranch ℱ s fuel target vs (Function.update r v (some true)) with
          | some rest => some ((v, true) :: rest)
          | none => none

/-- Soundness and completeness of `findDeepCommonBranch` with respect to
`commonPDTBlockDepthFuel.maxOver`. -/
theorem findDeepCommonBranch_spec {n : Nat} (ℱ : List (DNF n)) (s fuel target : Nat)
    (vars : List (Fin n)) (r : Restr n) :
    (∀ tau, findDeepCommonBranch ℱ s fuel target vars r = some tau →
      tau.map Prod.fst = vars ∧
      target ≤ commonPDTBlockDepthFuel ℱ s (setVars r tau) fuel) ∧
    (target ≤ commonPDTBlockDepthFuel.maxOver ℱ s fuel vars r →
      (findDeepCommonBranch ℱ s fuel target vars r).isSome = true) := by
  induction vars generalizing r with
  | nil =>
      refine ⟨?_, ?_⟩
      · intro tau h
        simp only [findDeepCommonBranch] at h
        by_cases hle : target ≤ commonPDTBlockDepthFuel ℱ s r fuel
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨rfl, hle⟩
        · simp [hle] at h
      · intro hle
        simp only [commonPDTBlockDepthFuel.maxOver] at hle
        simp only [findDeepCommonBranch, hle, ↓reduceIte, Option.isSome_some]
  | cons v vs ih =>
      have ih0 := ih (Function.update r v (some false))
      have ih1 := ih (Function.update r v (some true))
      refine ⟨?_, ?_⟩
      · intro tau h
        simp only [findDeepCommonBranch] at h
        cases h0 : findDeepCommonBranch ℱ s fuel target vs (Function.update r v (some false)) with
        | some rest =>
            rw [h0] at h; cases h
            rcases ih0.1 rest h0 with ⟨hmap, hbd⟩
            exact ⟨by simp [hmap], by simpa [setVars_cons] using hbd⟩
        | none =>
            rw [h0] at h
            cases h1 : findDeepCommonBranch ℱ s fuel target vs
                (Function.update r v (some true)) with
            | some rest =>
                rw [h1] at h; cases h
                rcases ih1.1 rest h1 with ⟨hmap, hbd⟩
                exact ⟨by simp [hmap], by simpa [setVars_cons] using hbd⟩
            | none => rw [h1] at h; cases h
      · intro hle
        simp only [commonPDTBlockDepthFuel.maxOver] at hle
        have hdisj :
            target ≤ commonPDTBlockDepthFuel.maxOver ℱ s fuel vs
              (Function.update r v (some false)) ∨
            target ≤ commonPDTBlockDepthFuel.maxOver ℱ s fuel vs
              (Function.update r v (some true)) := by omega
        simp only [findDeepCommonBranch]
        cases h0 : findDeepCommonBranch ℱ s fuel target vs (Function.update r v (some false)) with
        | some _ => rfl
        | none =>
            rcases hdisj with hlo | hhi
            · have := ih0.2 hlo; rw [h0] at this; cases this
            · have := ih1.2 hhi
              cases h1 : findDeepCommonBranch ℱ s fuel target vs
                  (Function.update r v (some true)) with
              | some _ => rfl
              | none => rw [h1] at this; cases this

/-- Fuel-indexed extraction of `b` consecutive macro-blocks from a deep path of
`canonCommonPDT ℱ s ρ`. -/
def extractMultiBlockFuel {n : Nat} (ℱ : List (DNF n)) (s : Nat) :
    Nat → Nat → Restr n → Option (List (MultiBlockStep n))
  | _, 0, _ => some []
  | 0, _ + 1, _ => none
  | fuel + 1, b + 1, ρ =>
      match findFirstDeepDNF ℱ s ρ with
      | none => none
      | some idx =>
          match ℱ[idx]? with
          | none => none
          | some F =>
              match extractBlock F ρ s with
              | none => none
              | some blk =>
                  match findDeepCommonBranch ℱ s fuel b blk.vars ρ with
                  | none => none
                  | some tau =>
                      match extractMultiBlockFuel ℱ s fuel b (setVars ρ tau) with
                      | none => none
                      | some rest => some (⟨idx, blk, tau⟩ :: rest)

/-- Inductive validity predicate for a multi-block witness list of length `b`. -/
def MultiBlockValid {n : Nat} (ℱ : List (DNF n)) (s : Nat) :
    Restr n → List (MultiBlockStep n) → Prop
  | _, [] => True
  | ρ, mb :: rest =>
      ∃ hidx : mb.dnfIdx < ℱ.length,
        BlockWitness.Valid ℱ[mb.dnfIdx] ρ mb.blk ∧
        s + 1 ≤ mb.blk.vars.length ∧
        mb.tau.map Prod.fst = mb.blk.vars ∧
        MultiBlockValid ℱ s (setVars ρ mb.tau) rest

/-- Concatenated list of all variables queried across a list of macro-blocks. -/
def multiVars {n : Nat} (mbs : List (MultiBlockStep n)) : List (Fin n) :=
  mbs.flatMap (fun mb => mb.blk.vars)

/-- Concatenated satisfying assignment `σ_all` across a list of macro-blocks. -/
def multiSatAssign {n : Nat} (mbs : List (MultiBlockStep n)) : List (Fin n × Bool) :=
  mbs.flatMap (fun mb => mb.blk.satAssign)

/-- `multiSatAssign` has the exact same variable list as `multiVars`. -/
theorem multiSatAssign_map_fst {n : Nat} (mbs : List (MultiBlockStep n)) :
    (multiSatAssign mbs).map Prod.fst = multiVars mbs := by
  induction mbs with
  | nil => rfl
  | cons mb rest ih =>
      simp only [multiSatAssign, multiVars, List.flatMap_cons, List.map_append,
        BlockWitness.satAssign_map_fst]
      exact congrArg (_ ++ ·) ih

/-- Every variable in a valid multi-block trace is live in `ρ`, all variables across all blocks are
pairwise distinct, and the total variable count is at least `mbs.length * (s + 1)`. -/
theorem multiBlockValid_vars_spec {n k : Nat} {ℱ : List (DNF n)}
    (hℱ : ∀ F ∈ ℱ, F.IsKDNF k) (s : Nat) :
    ∀ {ρ : Restr n} {mbs : List (MultiBlockStep n)}, MultiBlockValid ℱ s ρ mbs →
      (multiVars mbs).Nodup ∧
      (∀ v ∈ multiVars mbs, ρ v = none) ∧
      mbs.length * (s + 1) ≤ (multiVars mbs).length := by
  intro ρ mbs
  induction mbs generalizing ρ with
  | nil =>
      intro _
      exact ⟨List.nodup_nil, fun _ hm => (by cases hm), by simp [multiVars]⟩
  | cons mb rest ih =>
      intro ⟨hidx, hval, hlo, htau, hrest⟩
      have hFi : ℱ[mb.dnfIdx].IsKDNF k := hℱ ℱ[mb.dnfIdx] (List.getElem_mem hidx)
      rcases BlockWitness.valid_vars_spec hFi hval with ⟨hnd_mb, hnone_mb⟩
      rcases ih hrest with ⟨hnd_rest, hnone_rest, hlen_rest⟩
      have hdisj : ∀ v ∈ mb.blk.vars, v ∉ multiVars rest := by
        intro v hv hvrest
        have hset_none : setVars ρ mb.tau v = none := hnone_rest v hvrest
        have hv_in : v ∈ mb.tau.map Prod.fst := htau ▸ hv
        rcases List.mem_map.mp hv_in with ⟨p, hp, rfl⟩
        have hsome := setVars_apply_of_mem_nodup ρ mb.tau (htau ▸ hnd_mb) hp
        rw [hsome] at hset_none; cases hset_none
      refine ⟨?_, ?_, ?_⟩
      · simp only [multiVars, List.flatMap_cons]
        exact List.nodup_append.mpr ⟨hnd_mb, hnd_rest, fun a ha b hb heq =>
          hdisj a ha (heq ▸ hb)⟩
      · intro v hv
        simp only [multiVars, List.flatMap_cons, List.mem_append] at hv
        rcases hv with hv1 | hv2
        · exact hnone_mb v hv1
        · have hnot : v ∉ mb.tau.map Prod.fst := by
            rw [htau]; intro hm; exact hdisj v hm hv2
          have hset_none := hnone_rest v hv2
          rwa [setVars_apply_of_not_mem ρ mb.tau v hnot] at hset_none
      · simp only [multiVars, List.flatMap_cons, List.length_append, List.length_cons,
          Nat.succ_mul] at hlen_rest ⊢
        omega

/-- Completeness and soundness of `extractMultiBlockFuel`. -/
theorem extractMultiBlockFuel_spec {n k : Nat} {ℱ : List (DNF n)}
    (hℱ : ∀ F ∈ ℱ, F.IsKDNF k) (s : Nat) :
    ∀ (fuel b : Nat) (ρ : Restr n), stars ρ + 1 ≤ fuel →
      ((b ≤ commonPDTBlockDepthFuel ℱ s ρ fuel →
        (extractMultiBlockFuel ℱ s fuel b ρ).isSome = true) ∧
       (∀ mbs, extractMultiBlockFuel ℱ s fuel b ρ = some mbs →
         mbs.length = b ∧ MultiBlockValid ℱ s ρ mbs)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro b ρ h; omega
  | succ fuel ih =>
      intro b ρ hfuel
      cases b with
      | zero =>
          refine ⟨fun _ => rfl, fun mbs hm => ?_⟩
          simp only [extractMultiBlockFuel, Option.some.injEq] at hm
          subst hm; exact ⟨rfl, trivial⟩
      | succ b =>
          refine ⟨?_, ?_⟩
          · intro hbd
            simp only [commonPDTBlockDepthFuel] at hbd
            simp only [extractMultiBlockFuel]
            cases hfind : findFirstDeepDNF ℱ s ρ with
            | none => rw [hfind] at hbd; simp at hbd
            | some idx =>
                rw [hfind] at hbd; dsimp only at hbd ⊢
                rcases (findFirstDeepDNF_spec ℱ s ρ).2 idx hfind with ⟨hidx, hdep⟩
                have hget : ℱ[idx]? = some ℱ[idx] := List.getElem?_eq_getElem hidx
                rw [hget] at hbd ⊢; dsimp only at hbd ⊢
                have hFi : ℱ[idx].IsKDNF k := hℱ ℱ[idx] (List.getElem_mem hidx)
                cases hblk : extractBlock ℱ[idx] ρ s with
                | none => rw [hblk] at hbd; simp at hbd
                | some blk =>
                    rw [hblk] at hbd; dsimp only at hbd ⊢
                    rcases (extractBlockFuel_spec hFi (stars ρ + 1) s ρ (le_refl _)).2
                      blk hblk with ⟨hval, hlo, _⟩
                    rcases BlockWitness.valid_vars_spec hFi hval with ⟨_, hnone⟩
                    have hle_max : b ≤ commonPDTBlockDepthFuel.maxOver ℱ s fuel blk.vars ρ := by
                      omega
                    have hbr := (findDeepCommonBranch_spec ℱ s fuel b blk.vars ρ).2 hle_max
                    cases htau : findDeepCommonBranch ℱ s fuel b blk.vars ρ with
                    | none => rw [htau] at hbr; cases hbr
                    | some tau =>
                        dsimp only
                        rcases (findDeepCommonBranch_spec ℱ s fuel b blk.vars ρ).1
                          tau htau with ⟨hmap, hbd'⟩
                        cases hvs : blk.vars with
                        | nil => rw [hvs] at hlo; simp at hlo
                        | cons v vs =>
                            have hv_none : ρ v = none := hnone v (hvs ▸ List.mem_cons_self)
                            have hlt := stars_setVars_le_sub_one ρ v vs hv_none tau (hvs ▸ hmap)
                            have hrec := (ih b (setVars ρ tau) (by omega)).1 hbd'
                            cases hr : extractMultiBlockFuel ℱ s fuel b (setVars ρ tau) with
                            | none => rw [hr] at hrec; cases hrec
                            | some rest => rfl
          · intro mbs hm
            simp only [extractMultiBlockFuel] at hm
            cases hfind : findFirstDeepDNF ℱ s ρ with
            | none => rw [hfind] at hm; cases hm
            | some idx =>
                rw [hfind] at hm; dsimp only at hm
                rcases (findFirstDeepDNF_spec ℱ s ρ).2 idx hfind with ⟨hidx, _⟩
                have hget : ℱ[idx]? = some ℱ[idx] := List.getElem?_eq_getElem hidx
                rw [hget] at hm; dsimp only at hm
                have hFi : ℱ[idx].IsKDNF k := hℱ ℱ[idx] (List.getElem_mem hidx)
                cases hblk : extractBlock ℱ[idx] ρ s with
                | none => rw [hblk] at hm; cases hm
                | some blk =>
                    rw [hblk] at hm; dsimp only at hm
                    rcases (extractBlockFuel_spec hFi (stars ρ + 1) s ρ (le_refl _)).2
                      blk hblk with ⟨hval, hlo, _⟩
                    rcases BlockWitness.valid_vars_spec hFi hval with ⟨_, hnone⟩
                    cases htau : findDeepCommonBranch ℱ s fuel b blk.vars ρ with
                    | none => rw [htau] at hm; cases hm
                    | some tau =>
                        rw [htau] at hm; dsimp only at hm
                        rcases (findDeepCommonBranch_spec ℱ s fuel b blk.vars ρ).1
                          tau htau with ⟨hmap, _⟩
                        cases hvs : blk.vars with
                        | nil => rw [hvs] at hlo; simp at hlo
                        | cons v vs =>
                            have hv_none : ρ v = none := hnone v (hvs ▸ List.mem_cons_self)
                            have hlt := stars_setVars_le_sub_one ρ v vs hv_none tau (hvs ▸ hmap)
                            cases hr : extractMultiBlockFuel ℱ s fuel b (setVars ρ tau) with
                            | none => rw [hr] at hm; cases hm
                            | some rest =>
                                rw [hr] at hm; dsimp only at hm
                                rw [Option.some.injEq] at hm
                                subst hm
                                rcases (ih b (setVars ρ tau) (by omega)).2 rest hr with
                                  ⟨hlen_r, hval_r⟩
                                exact ⟨by simp [hlen_r], ⟨hidx, hval, hlo, hmap, hval_r⟩⟩

/-- One per-variable auxiliary code word in the Razborov multi-switching encoding:
`pos ∈ Fin k` locates the literal inside the current term, `beta` records the CDT witness bit,
`tau` records the common-PDT branch bit, and `tag ∈ Fin 3` marks continue-term (`0`), end-term (`1`),
or end-block (`2`). -/
structure StepCode (k : Nat) where
  -- Literal index within the current `k`-term.
  pos : Fin k
  -- Witness-path assignment bit `β`.
  beta : Bool
  -- Common-PDT branch bit `τ`.
  tau : Bool
  -- Boundary tag: `0` = continue term, `1` = end term, `2` = end block.
  tag : Fin 3
  deriving DecidableEq, Repr

/-- Equivalence between `StepCode k` and `Fin k × Bool × Bool × Fin 3`. -/
def stepCodeEquiv (k : Nat) : StepCode k ≃ Fin k × Bool × Bool × Fin 3 where
  toFun sc := (sc.pos, sc.beta, sc.tau, sc.tag)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k : Nat) : Fintype (StepCode k) :=
  Fintype.ofEquiv _ (stepCodeEquiv k).symm

/-- Exact cardinality of `StepCode k`: `12 * k`. -/
theorem card_stepCode (k : Nat) : Fintype.card (StepCode k) = 12 * k := by
  rw [Fintype.card_congr (stepCodeEquiv k)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Auxiliary code space for a `b`-block encoding of total variable length `r` over `M` `k`-DNFs. -/
abbrev MultiCode (b M k r : Nat) := (Fin b → Fin M) × (Fin r → StepCode k)

/-- Exact cardinality of `MultiCode b M k r`: `M ^ b * (12 * k) ^ r`. -/
theorem card_multiCode (b M k r : Nat) :
    Fintype.card (MultiCode b M k r) = M ^ b * (12 * k) ^ r := by
  simp only [MultiCode, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_stepCode]

/-- Locates a literal `l ∈ t` inside a term `t`, returning an index in `Fin t.length`. -/
def findLitPosRaw {n : Nat} : (t : Term n) → (l : Lit n) → l ∈ t → Fin t.length
  | [], _, hl => absurd hl (by simp)
  | l₀ :: ls, l, hl =>
      if h : l₀ = l then
        ⟨0, Nat.zero_lt_succ _⟩
      else
        let r := findLitPosRaw ls l (by
          rcases List.mem_cons.mp hl with rfl | hrest
          · exact absurd rfl h
          · exact hrest)
        ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

/-- `t[(findLitPosRaw t l hl).val]? = some l`. -/
theorem getElem?_findLitPosRaw {n : Nat} (t : Term n) (l : Lit n) (hl : l ∈ t) :
    t[(findLitPosRaw t l hl).val]? = some l := by
  induction t with
  | nil => cases hl
  | cons l₀ ls ih =>
      simp only [findLitPosRaw]
      split_ifs with h
      · subst h; rfl
      · simpa using ih (by
          rcases List.mem_cons.mp hl with rfl | hrest
          · exact absurd rfl h
          · exact hrest)

/-- Locates a literal `l ∈ t` inside a term `t` of length `≤ k`, returning an index in `Fin k`. -/
def findLitPos {n k : Nat} (t : Term n) (ht : t.length ≤ k) (l : Lit n) (hl : l ∈ t) : Fin k :=
  Fin.castLE ht (findLitPosRaw t l hl)

/-- `t[(findLitPos t ht l hl).val]? = some l`. -/
theorem getElem?_findLitPos {n k : Nat} (t : Term n) (ht : t.length ≤ k) (l : Lit n) (hl : l ∈ t) :
    t[(findLitPos t ht l hl).val]? = some l :=
  getElem?_findLitPosRaw t l hl

/-- Encodes a nonempty list of `(lit, beta, tau)` triples belonging to term `t` (width `≤ k`)
into `StepCode k` words, placing `tag = 0` on all entries except the last, which receives `endTag`. -/
def encodeTermTriples {n k : Nat} (t : Term n) (ht : t.length ≤ k) (endTag : Fin 3) :
    (triples : List (Lit n × Bool × Bool)) → (∀ tr ∈ triples, tr.1 ∈ t) → List (StepCode k)
  | [], _ => []
  | [tr], hmem =>
      [⟨findLitPos t ht tr.1 (hmem tr List.mem_cons_self), tr.2.1, tr.2.2, endTag⟩]
  | tr :: tr2 :: rest, hmem =>
      ⟨findLitPos t ht tr.1 (hmem tr List.mem_cons_self), tr.2.1, tr.2.2, ⟨0, by omega⟩⟩ ::
        encodeTermTriples t ht endTag (tr2 :: rest)
          (fun x hx => hmem x (List.mem_cons_of_mem _ hx))

/-- Length of `encodeTermTriples` equals the number of encoded triples. -/
theorem encodeTermTriples_length {n k : Nat} (t : Term n) (ht : t.length ≤ k) (endTag : Fin 3) :
    ∀ (triples : List (Lit n × Bool × Bool)) (hmem : ∀ tr ∈ triples, tr.1 ∈ t),
      (encodeTermTriples t ht endTag triples hmem).length = triples.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: tr2 :: rest, hmem => by
      simp only [encodeTermTriples, List.length_cons]
      exact congrArg Nat.succ (encodeTermTriples_length t ht endTag (tr2 :: rest) _)

/-- Razborov multi-switching decoder: sequentially consumes `StepCode k` words, reconstructing each
term from `firstLiveTerm`, applying `beta` at term boundaries (`tag = 1`) and `tau` at macro-block
boundaries (`tag = 2`), and clearing all touched variables at the end. -/
def decodeSteps {n k : Nat} (ℱ : List (DNF n)) (indices : List Nat)
    (ρ_cur : Restr n) (curTerm : Option (Term n))
    (termAcc : List (Fin n × Bool))
    (blockAcc : List (Fin n × Bool))
    (allAcc : List (Fin n)) :
    List (StepCode k) → Option (Restr n)
  | [] => some (clearVars ρ_cur allAcc)
  | sc :: rest =>
      let tOpt : Option (Term n) :=
        match curTerm with
        | some t => some t
        | none =>
            match indices with
            | [] => none
            | idx :: _ =>
                match ℱ[idx]? with
                | none => none
                | some F => (firstLiveTerm F ρ_cur).map Prod.fst
      match tOpt with
      | none => none
      | some t =>
          match t[sc.pos.val]? with
          | none => none
          | some l =>
              let termAcc' := termAcc ++ [(l.var, sc.beta)]
              let blockAcc' := blockAcc ++ [(l.var, sc.tau)]
              let allAcc' := allAcc ++ [l.var]
              if sc.tag.val = 0 then
                decodeSteps ℱ indices ρ_cur (some t) termAcc' blockAcc' allAcc' rest
              else if sc.tag.val = 1 then
                decodeSteps ℱ indices (setVars ρ_cur termAcc') none [] blockAcc' allAcc' rest
              else
                decodeSteps ℱ indices.tail (setVars ρ_cur blockAcc') none [] [] allAcc' rest

/-- Level-1 decoder soundness: consuming `encodeTermTriples` when `curTerm = some t` (with
`endTag = 1` or `2`). -/
theorem decodeSteps_encodeTermTriples_some {n k : Nat} (ℱ : List (DNF n)) (indices : List Nat)
    (ρ_cur : Restr n) (t : Term n) (ht : t.length ≤ k) (endTag : Fin 3) (hend : endTag.val ≠ 0) :
    ∀ (triples : List (Lit n × Bool × Bool)) (_hne : triples ≠ [])
      (hmem : ∀ tr ∈ triples, tr.1 ∈ t)
      (termAcc blockAcc : List (Fin n × Bool)) (allAcc : List (Fin n))
      (rest : List (StepCode k)),
      decodeSteps ℱ indices ρ_cur (some t) termAcc blockAcc allAcc
        (encodeTermTriples t ht endTag triples hmem ++ rest) =
      if endTag.val = 1 then
        decodeSteps ℱ indices
          (setVars ρ_cur (termAcc ++ triples.map (fun tr => (tr.1.var, tr.2.1))))
          none []
          (blockAcc ++ triples.map (fun tr => (tr.1.var, tr.2.2)))
          (allAcc ++ triples.map (fun tr => tr.1.var))
          rest
      else
        decodeSteps ℱ indices.tail
          (setVars ρ_cur (blockAcc ++ triples.map (fun tr => (tr.1.var, tr.2.2))))
          none [] []
          (allAcc ++ triples.map (fun tr => tr.1.var))
          rest := by
  intro triples
  induction triples with
  | nil => intro hne; exact absurd rfl hne
  | cons tr tail ih =>
      intro _ hmem termAcc blockAcc allAcc rest
      cases tail with
      | nil =>
          simp only [encodeTermTriples, List.cons_append, List.nil_append, decodeSteps,
            getElem?_findLitPos, hend, ↓reduceIte, List.map_cons, List.map_nil]
      | cons tr2 tail2 =>
          simp only [encodeTermTriples, List.cons_append, decodeSteps, getElem?_findLitPos,
            ↓reduceIte]
          have hrec := ih (List.cons_ne_nil _ _)
            (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
            (termAcc ++ [(tr.1.var, tr.2.1)])
            (blockAcc ++ [(tr.1.var, tr.2.2)])
            (allAcc ++ [tr.1.var]) rest
          rw [hrec]
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons]

/-- Level-1 decoder soundness starting from `curTerm = none` when `firstLiveTerm` recovers `t`. -/
theorem decodeSteps_encodeTermTriples_none {n k : Nat} (ℱ : List (DNF n)) (idx : Nat)
    (idxs : List Nat) (ρ_cur : Restr n) (F : DNF n) (t : Term n) (ht : t.length ≤ k)
    (hget : ℱ[idx]? = some F) (hflt : (firstLiveTerm F ρ_cur).map Prod.fst = some t)
    (endTag : Fin 3) (hend : endTag.val ≠ 0)
    (triples : List (Lit n × Bool × Bool)) (hne : triples ≠ [])
    (hmem : ∀ tr ∈ triples, tr.1 ∈ t)
    (blockAcc : List (Fin n × Bool)) (allAcc : List (Fin n)) (rest : List (StepCode k)) :
    decodeSteps ℱ (idx :: idxs) ρ_cur none [] blockAcc allAcc
      (encodeTermTriples t ht endTag triples hmem ++ rest) =
    if endTag.val = 1 then
      decodeSteps ℱ (idx :: idxs)
        (setVars ρ_cur (triples.map (fun tr => (tr.1.var, tr.2.1))))
        none []
        (blockAcc ++ triples.map (fun tr => (tr.1.var, tr.2.2)))
        (allAcc ++ triples.map (fun tr => tr.1.var))
        rest
    else
      decodeSteps ℱ idxs
        (setVars ρ_cur (blockAcc ++ triples.map (fun tr => (tr.1.var, tr.2.2))))
        none [] []
        (allAcc ++ triples.map (fun tr => tr.1.var))
        rest := by
  cases triples with
  | nil => exact absurd rfl hne
  | cons tr tail =>
      cases tail with
      | nil =>
          simp only [encodeTermTriples, List.cons_append, List.nil_append, decodeSteps, hget,
            hflt, getElem?_findLitPos, hend, ↓reduceIte, List.nil_append, List.tail_cons,
            List.map_cons, List.map_nil]
      | cons tr2 tail2 =>
          simp only [encodeTermTriples, List.cons_append, decodeSteps, hget, hflt,
            getElem?_findLitPos, ↓reduceIte, List.nil_append]
          have hrec := decodeSteps_encodeTermTriples_some ℱ (idx :: idxs) ρ_cur t ht endTag hend
            (tr2 :: tail2) (List.cons_ne_nil _ _)
            (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
            [(tr.1.var, tr.2.1)] (blockAcc ++ [(tr.1.var, tr.2.2)]) (allAcc ++ [tr.1.var]) rest
          rw [hrec]
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.tail_cons,
            List.map_cons]

/-- Combines a term step's `beta` pairs with a matching slice of `tau` pairs into
`(lit, beta, tau)` triples. -/
def zipBetaTau {n : Nat} : List (Lit n × Bool) → List (Fin n × Bool) →
    List (Lit n × Bool × Bool)
  | [], _ => []
  | _, [] => []
  | (l, b) :: bs, (_, t) :: ts => (l, b, t) :: zipBetaTau bs ts

/-- Projections of `zipBetaTau` when the two lists have matching variable sequences. -/
theorem zipBetaTau_spec {n : Nat} :
    ∀ (bs : List (Lit n × Bool)) (ts : List (Fin n × Bool)),
      bs.map (fun p => p.1.var) = ts.map Prod.fst →
      (zipBetaTau bs ts).map Prod.fst = bs.map Prod.fst ∧
      (zipBetaTau bs ts).map (fun tr => (tr.1.var, tr.2.1)) =
        bs.map (fun p => (p.1.var, p.2)) ∧
      (zipBetaTau bs ts).map (fun tr => (tr.1.var, tr.2.2)) = ts ∧
      (zipBetaTau bs ts).map (fun tr => tr.1.var) = ts.map Prod.fst
  | [], [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (l, b) :: bs, (v, t) :: ts, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases h with ⟨hv, hrest⟩
      rcases zipBetaTau_spec bs ts hrest with ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [zipBetaTau, List.map_cons, h1]
      · simp only [zipBetaTau, List.map_cons, h2]
      · simp only [zipBetaTau, List.map_cons, h3, hv]
      · simp only [zipBetaTau, List.map_cons, h4, hv]

/-- Encodes a valid block witness `blk` for a clean `k`-DNF `F` together with its `tau` branch
assignment into `StepCode k` words. -/
def encodeBlockSteps {n k : Nat} {F : DNF n} (hF : F.IsKDNF k) :
    (ρ : Restr n) → (blk : BlockWitness n) → BlockWitness.Valid F ρ blk →
    (tau : List (Fin n × Bool)) → tau.map Prod.fst = blk.vars → List (StepCode k)
  | _, [], hval, _, _ => False.elim hval
  | ρ, [st], hval, tau, htau =>
      let hspec := firstLiveTerm_spec F ρ st.term st.lits hval.1
      let hts := Term.restrict_some_spec st.term ρ st.lits hspec.2
      let ht : st.term.length ≤ k := (hF st.term hspec.1).1
      let hbm : st.beta.map (fun p => p.1.var) = tau.map Prod.fst := by
        have h1 : st.beta.map (fun p => p.1.var) = (st.beta.map Prod.fst).map Lit.var := by
          simp [List.map_map]
        rw [h1, hval.2.2, htau]
        simp [BlockWitness.vars]
      let triples := zipBetaTau st.beta tau
      encodeTermTriples st.term ht ⟨2, by omega⟩ triples (fun tr htr => by
        have hlit : tr.1 ∈ st.lits := by
          have hm : tr.1 ∈ triples.map Prod.fst := List.mem_map_of_mem htr
          rw [(zipBetaTau_spec st.beta tau hbm).1, hval.2.2] at hm
          exact hm
        exact (hts.1 tr.1 hlit).1)
  | ρ, st :: st2 :: rest, hval, tau, htau =>
      let hspec := firstLiveTerm_spec F ρ st.term st.lits hval.1
      let hts := Term.restrict_some_spec st.term ρ st.lits hspec.2
      let ht : st.term.length ≤ k := (hF st.term hspec.1).1
      let m := st.lits.length
      let tau₁ := tau.take m
      let tau₂ := tau.drop m
      have htau_split : tau₁.map Prod.fst = st.lits.map Lit.var ∧
          tau₂.map Prod.fst = BlockWitness.vars (st2 :: rest) := by
        have hcat : tau.map Prod.fst = st.lits.map Lit.var ++ BlockWitness.vars (st2 :: rest) := by
          simpa [BlockWitness.vars] using htau
        have hlen1 : (st.lits.map Lit.var).length = m := List.length_map _
        refine ⟨?_, ?_⟩
        · dsimp only [tau₁]
          rw [List.map_take, hcat, List.take_append_of_le_length (by omega),
            ← hlen1, List.take_length]
        · dsimp only [tau₂]
          rw [List.map_drop, hcat, List.drop_append_of_le_length (by omega),
            ← hlen1, List.drop_length, List.nil_append]
      let hbm : st.beta.map (fun p => p.1.var) = tau₁.map Prod.fst := by
        have h1 : st.beta.map (fun p => p.1.var) = (st.beta.map Prod.fst).map Lit.var := by
          simp [List.map_map]
        rw [h1, hval.2.2.1, htau_split.1]
      let triples := zipBetaTau st.beta tau₁
      encodeTermTriples st.term ht ⟨1, by omega⟩ triples (fun tr htr => by
        have hlit : tr.1 ∈ st.lits := by
          have hm : tr.1 ∈ triples.map Prod.fst := List.mem_map_of_mem htr
          rw [(zipBetaTau_spec st.beta tau₁ hbm).1, hval.2.2.1] at hm
          exact hm
        exact (hts.1 tr.1 hlit).1) ++
      encodeBlockSteps hF (setVars ρ (st.beta.map (fun p => (p.1.var, p.2))))
        (st2 :: rest) hval.2.2.2 tau₂ htau_split.2

/-- Length of `encodeBlockSteps` equals `blk.vars.length`. -/
theorem encodeBlockSteps_length {n k : Nat} {F : DNF n} (hF : F.IsKDNF k) :
    ∀ (ρ : Restr n) (blk : BlockWitness n) (hval : BlockWitness.Valid F ρ blk)
      (tau : List (Fin n × Bool)) (htau : tau.map Prod.fst = blk.vars),
      (encodeBlockSteps hF ρ blk hval tau htau).length = blk.vars.length
  | _, [], hval, _, _ => False.elim hval
  | ρ, [st], hval, tau, htau => by
      simp only [encodeBlockSteps, encodeTermTriples_length]
      have hbm : st.beta.map (fun p => p.1.var) = tau.map Prod.fst := by
        have h1 : st.beta.map (fun p => p.1.var) = (st.beta.map Prod.fst).map Lit.var := by
          simp [List.map_map]
        rw [h1, hval.2.2, htau]; simp [BlockWitness.vars]
      have hz := (zipBetaTau_spec st.beta tau hbm).2.2.1
      have hlen1 := congrArg List.length hz
      simp only [List.length_map] at hlen1
      have hlen2 := congrArg List.length htau
      simp only [List.length_map] at hlen2
      omega
  | ρ, st :: st2 :: rest, hval, tau, htau => by
      simp only [encodeBlockSteps, List.length_append, encodeTermTriples_length]
      rw [encodeBlockSteps_length hF]
      have hcat : tau.map Prod.fst = st.lits.map Lit.var ++ BlockWitness.vars (st2 :: rest) := by
        simpa [BlockWitness.vars] using htau
      have hlen1 : (st.lits.map Lit.var).length = st.lits.length := List.length_map _
      have htake : (tau.take st.lits.length).map Prod.fst = st.lits.map Lit.var := by
        rw [List.map_take, hcat, List.take_append_of_le_length (by omega),
          ← hlen1, List.take_length]
      have hbm : st.beta.map (fun p => p.1.var) = (tau.take st.lits.length).map Prod.fst := by
        have h1 : st.beta.map (fun p => p.1.var) = (st.beta.map Prod.fst).map Lit.var := by
          simp [List.map_map]
        rw [h1, hval.2.2.1, htake]
      have hz := congrArg List.length (zipBetaTau_spec st.beta (tau.take st.lits.length) hbm).2.2.1
      have htl := congrArg List.length htake
      simp only [List.length_map] at hz htl
      change (zipBetaTau st.beta (tau.take st.lits.length)).length +
          (BlockWitness.vars (st2 :: rest)).length =
        (st.lits.map Lit.var ++ BlockWitness.vars (st2 :: rest)).length
      rw [List.length_append, List.length_map]
      omega

/-- Level-2 decoder soundness: consuming `encodeBlockSteps` for block `blk` transitions `ρ_cur`
by overwriting `blk.vars` with `tau` and pops `idx` from `indices`. -/
theorem decodeSteps_encodeBlockSteps {n k : Nat} {ℱ : List (DNF n)} {idx : Nat} {F : DNF n}
    (hget : ℱ[idx]? = some F) (hF : F.IsKDNF k) :
    ∀ (ρ ρ_cur : Restr n) (blk : BlockWitness n) (hval : BlockWitness.Valid F ρ blk)
      (tau : List (Fin n × Bool)) (htau : tau.map Prod.fst = blk.vars),
      Restr.Extends ρ ρ_cur →
      (∀ p ∈ blk.satAssign, ρ_cur p.1 = some p.2) →
      ∀ (idxs : List Nat) (blockAcc : List (Fin n × Bool)) (allAcc : List (Fin n))
      (rest : List (StepCode k)),
      decodeSteps ℱ (idx :: idxs) ρ_cur none [] blockAcc allAcc
        (encodeBlockSteps hF ρ blk hval tau htau ++ rest) =
      decodeSteps ℱ idxs (setVars ρ_cur (blockAcc ++ tau)) none [] []
        (allAcc ++ blk.vars) rest := by
  intro ρ ρ_cur blk
  induction blk generalizing ρ ρ_cur with
  | nil => intro hval; exact False.elim hval
  | cons st tail ih =>
      cases tail with
      | nil =>
          intro hval tau htau hext hsat idxs blockAcc allAcc rest
          simp only [encodeBlockSteps]
          have hspec := firstLiveTerm_spec F ρ st.term st.lits hval.1
          have hsat_st : ∀ l ∈ st.lits, ρ_cur l.var = some l.satVal := by
            intro l hl
            apply hsat (l.var, l.satVal)
            simp only [BlockWitness.satAssign, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            exact List.mem_map.mpr ⟨l, hl, rfl⟩
          have hflt_cur : (firstLiveTerm F ρ_cur).map Prod.fst = some st.term := by
            rw [firstLiveTerm_of_extends_sat F hval.1 hext hsat_st]; rfl
          have hbm : st.beta.map (fun p => p.1.var) = tau.map Prod.fst := by
            have h1 : st.beta.map (fun p => p.1.var) = (st.beta.map Prod.fst).map Lit.var := by
              simp [List.map_map]
            rw [h1, hval.2.2, htau]; simp [BlockWitness.vars]
          have hz := zipBetaTau_spec st.beta tau hbm
          have hne : zipBetaTau st.beta tau ≠ [] := by
            intro heq
            have h1 := hz.1
            rw [heq, List.map_nil, hval.2.2] at h1
            exact hval.2.1 h1.symm
          rw [decodeSteps_encodeTermTriples_none ℱ idx idxs ρ_cur F st.term
            (hF st.term hspec.1).1 hget hflt_cur ⟨2, by omega⟩ (by simp)
            (zipBetaTau st.beta tau) hne _ blockAcc allAcc rest]
          simp only [show (⟨2, by omega⟩ : Fin 3).val ≠ 1 by simp, ↓reduceIte, hz.2.2.1,
            hz.2.2.2, htau]
      | cons st2 tail2 =>
          intro hval tau htau hext hsat idxs blockAcc allAcc rest
          simp only [encodeBlockSteps, List.append_assoc]
          have hspec := firstLiveTerm_spec F ρ st.term st.lits hval.1
          have hvs := BlockWitness.valid_vars_spec hF hval
          have hsat_st : ∀ l ∈ st.lits, ρ_cur l.var = some l.satVal := by
            intro l hl
            apply hsat (l.var, l.satVal)
            simp only [BlockWitness.satAssign, List.flatMap_cons, List.mem_append]
            exact Or.inl (List.mem_map.mpr ⟨l, hl, rfl⟩)
          have hflt_cur : (firstLiveTerm F ρ_cur).map Prod.fst = some st.term := by
            rw [firstLiveTerm_of_extends_sat F hval.1 hext hsat_st]; rfl
          let m := st.lits.length
          let tau₁ := tau.take m
          let tau₂ := tau.drop m
          have hcat : tau.map Prod.fst = st.lits.map Lit.var ++ BlockWitness.vars (st2 :: tail2) := by
            simpa [BlockWitness.vars] using htau
          have hlen1 : (st.lits.map Lit.var).length = m := List.length_map _
          have htau₁ : tau₁.map Prod.fst = st.lits.map Lit.var := by
            dsimp only [tau₁]
            rw [List.map_take, hcat, List.take_append_of_le_length (by omega),
              ← hlen1, List.take_length]
          have htau₂ : tau₂.map Prod.fst = BlockWitness.vars (st2 :: tail2) := by
            dsimp only [tau₂]
            rw [List.map_drop, hcat, List.drop_append_of_le_length (by omega),
              ← hlen1, List.drop_length, List.nil_append]
          have hbm : st.beta.map (fun p => p.1.var) = tau₁.map Prod.fst := by
            have h1 : st.beta.map (fun p => p.1.var) = (st.beta.map Prod.fst).map Lit.var := by
              simp [List.map_map]
            rw [h1, hval.2.2.1, htau₁]
          have hz := zipBetaTau_spec st.beta tau₁ hbm
          have hne : zipBetaTau st.beta tau₁ ≠ [] := by
            intro heq
            have h1 := hz.1
            rw [heq, List.map_nil, hval.2.2.1] at h1
            exact hval.2.1 h1.symm
          rw [decodeSteps_encodeTermTriples_none ℱ idx idxs ρ_cur F st.term
            (hF st.term hspec.1).1 hget hflt_cur ⟨1, by omega⟩ (by simp)
            (zipBetaTau st.beta tau₁) hne _ blockAcc allAcc _]
          simp only [↓reduceIte, hz.2.1, hz.2.2.1, hz.2.2.2, htau₁]
          let xs := st.beta.map (fun p => (p.1.var, p.2))
          have hxs_fst : xs.map Prod.fst = st.lits.map Lit.var := by
            have h1 : xs.map Prod.fst = (st.beta.map Prod.fst).map Lit.var := by
              simp [xs, List.map_map]
            rw [h1, hval.2.2.1]
          have hnd_all : (st.lits.map Lit.var ++ BlockWitness.vars (st2 :: tail2)).Nodup := by
            simpa [BlockWitness.vars] using hvs.1
          have hcl_st : (st.lits.map Lit.var).Nodup := (List.nodup_append.mp hnd_all).1
          have hdisj := (List.nodup_append.mp hnd_all).2.2
          have hext' : Restr.Extends (setVars ρ xs) (setVars ρ_cur xs) := by
            intro i b hi
            by_cases hm : i ∈ xs.map Prod.fst
            · rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
              have h1 := setVars_apply_of_mem_nodup ρ xs (hxs_fst ▸ hcl_st) hp
              have h2 := setVars_apply_of_mem_nodup ρ_cur xs (hxs_fst ▸ hcl_st) hp
              rw [h1, Option.some.injEq] at hi; rw [h2, hi]
            · rw [setVars_apply_of_not_mem ρ xs i hm] at hi
              rw [setVars_apply_of_not_mem ρ_cur xs i hm]
              exact hext i b hi
          have hsat' : ∀ p ∈ BlockWitness.satAssign (st2 :: tail2),
              setVars ρ_cur xs p.1 = some p.2 := by
            intro p hp
            have hp_in_rest : p.1 ∈ BlockWitness.vars (st2 :: tail2) := by
              rw [← BlockWitness.satAssign_map_fst]
              exact List.mem_map_of_mem hp
            have hnot : p.1 ∉ xs.map Prod.fst := by
              rw [hxs_fst]; intro hm; exact hdisj p.1 hm p.1 hp_in_rest rfl
            rw [setVars_apply_of_not_mem ρ_cur xs p.1 hnot]
            apply hsat p
            change p ∈ st.lits.map (fun l => (l.var, l.satVal)) ++
              BlockWitness.satAssign (st2 :: tail2)
            exact List.mem_append_right _ hp
          have hrec := ih (setVars ρ xs) (setVars ρ_cur xs) hval.2.2.2 tau₂ htau₂ hext' hsat'
            idxs (blockAcc ++ tau₁) (allAcc ++ st.lits.map Lit.var) rest
          rw [hrec]
          have htau_eq : tau₁ ++ tau₂ = tau := List.take_append_drop m tau
          have hset_eq : setVars (setVars ρ_cur xs) (blockAcc ++ tau₁ ++ tau₂) =
              setVars ρ_cur (blockAcc ++ tau) := by
            rw [List.append_assoc, htau_eq]
            funext i
            by_cases hm : i ∈ (blockAcc ++ tau).map Prod.fst
            · have hlast : ∀ (r₁ r₂ : Restr n) (qs : List (Fin n × Bool)),
                  i ∈ qs.map Prod.fst → setVars r₁ qs i = setVars r₂ qs i := by
                intro r₁ r₂ qs hiq
                induction qs generalizing r₁ r₂ with
                | nil => cases hiq
                | cons q qs' ihq =>
                    simp only [List.map_cons, List.mem_cons] at hiq
                    by_cases htail : i ∈ qs'.map Prod.fst
                    · exact ihq _ _ htail
                    · rcases hiq with rfl | hbad
                      · rw [setVars_cons, setVars_cons, setVars_apply_of_not_mem _ qs' q.1 htail,
                          setVars_apply_of_not_mem _ qs' q.1 htail, Function.update_self,
                          Function.update_self]
                      · exact absurd hbad htail
              exact hlast (setVars ρ_cur xs) ρ_cur (blockAcc ++ tau) hm
            · have hnot_xs : i ∉ xs.map Prod.fst := by
                intro hxi
                apply hm
                rw [List.map_append, List.mem_append]
                right
                rw [hcat, List.mem_append]
                exact Or.inl (hxs_fst ▸ hxi)
              rw [setVars_apply_of_not_mem _ _ i hm, setVars_apply_of_not_mem _ _ i hm,
                setVars_apply_of_not_mem _ _ i hnot_xs]
          rw [hset_eq]
          simp only [List.append_assoc, BlockWitness.vars, List.flatMap_cons]

/-- Encodes a valid multi-block witness list into `StepCode k` words. -/
def encodeMultiSteps {n k : Nat} {ℱ : List (DNF n)} (hℱ : ∀ F ∈ ℱ, F.IsKDNF k) (s : Nat) :
    (ρ : Restr n) → (mbs : List (MultiBlockStep n)) → MultiBlockValid ℱ s ρ mbs →
    List (StepCode k)
  | _, [], _ => []
  | ρ, mb :: rest, hval =>
      have hidx : mb.dnfIdx < ℱ.length := hval.1
      have hFi : ℱ[mb.dnfIdx].IsKDNF k := hℱ ℱ[mb.dnfIdx] (List.getElem_mem hidx)
      encodeBlockSteps hFi ρ mb.blk hval.2.1 mb.tau hval.2.2.2.1 ++
        encodeMultiSteps hℱ s (setVars ρ mb.tau) rest hval.2.2.2.2

/-- Length of `encodeMultiSteps` equals `(multiVars mbs).length`. -/
theorem encodeMultiSteps_length {n k : Nat} {ℱ : List (DNF n)} (hℱ : ∀ F ∈ ℱ, F.IsKDNF k)
    (s : Nat) :
    ∀ (ρ : Restr n) (mbs : List (MultiBlockStep n)) (hval : MultiBlockValid ℱ s ρ mbs),
      (encodeMultiSteps hℱ s ρ mbs hval).length = (multiVars mbs).length
  | _, [], _ => rfl
  | ρ, mb :: rest, hval => by
      simp only [encodeMultiSteps, List.length_append, encodeBlockSteps_length,
        encodeMultiSteps_length hℱ s, multiVars, List.flatMap_cons]

/-- Level-3 decoder soundness: decoding `encodeMultiSteps` from `ρ_cur` yields `clearVars` of
`ρ_cur` updated with `tau`. -/
theorem decodeSteps_encodeMultiSteps {n k : Nat} {ℱ : List (DNF n)} (hℱ : ∀ F ∈ ℱ, F.IsKDNF k)
    (s : Nat) :
    ∀ (ρ ρ_cur : Restr n) (mbs : List (MultiBlockStep n)) (hval : MultiBlockValid ℱ s ρ mbs),
      Restr.Extends ρ ρ_cur →
      (∀ p ∈ multiSatAssign mbs, ρ_cur p.1 = some p.2) →
      ∀ (allAcc : List (Fin n)),
      decodeSteps ℱ (mbs.map MultiBlockStep.dnfIdx) ρ_cur none [] [] allAcc
        (encodeMultiSteps hℱ s ρ mbs hval) =
      some (clearVars (setVars ρ_cur (mbs.flatMap MultiBlockStep.tau))
        (allAcc ++ multiVars mbs)) := by
  intro ρ ρ_cur mbs
  induction mbs generalizing ρ ρ_cur with
  | nil =>
      intro _ _ _ allAcc
      simp [encodeMultiSteps, decodeSteps, multiVars]
  | cons mb rest ih =>
      intro hval hext hsat allAcc
      simp only [encodeMultiSteps, List.map_cons]
      have hidx : mb.dnfIdx < ℱ.length := hval.1
      have hget : ℱ[mb.dnfIdx]? = some ℱ[mb.dnfIdx] := List.getElem?_eq_getElem hidx
      have hFi : ℱ[mb.dnfIdx].IsKDNF k := hℱ ℱ[mb.dnfIdx] (List.getElem_mem hidx)
      have hsat_mb : ∀ p ∈ mb.blk.satAssign, ρ_cur p.1 = some p.2 := by
        intro p hp
        apply hsat p
        simp only [multiSatAssign, List.flatMap_cons, List.mem_append]
        exact Or.inl hp
      rw [decodeSteps_encodeBlockSteps hget hFi ρ ρ_cur mb.blk hval.2.1 mb.tau hval.2.2.2.1
        hext hsat_mb (rest.map MultiBlockStep.dnfIdx) [] allAcc _]
      simp only [List.nil_append]
      rcases multiBlockValid_vars_spec hℱ s hval with ⟨hnd_all, _, _⟩
      simp only [multiVars, List.flatMap_cons] at hnd_all
      have hnd_mb := (List.nodup_append.mp hnd_all).1
      have hdisj := (List.nodup_append.mp hnd_all).2.2
      have htau_fst : mb.tau.map Prod.fst = mb.blk.vars := hval.2.2.2.1
      have hext' : Restr.Extends (setVars ρ mb.tau) (setVars ρ_cur mb.tau) := by
        intro i b hi
        by_cases hm : i ∈ mb.tau.map Prod.fst
        · rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
          have h1 := setVars_apply_of_mem_nodup ρ mb.tau (htau_fst ▸ hnd_mb) hp
          have h2 := setVars_apply_of_mem_nodup ρ_cur mb.tau (htau_fst ▸ hnd_mb) hp
          rw [h1, Option.some.injEq] at hi; rw [h2, hi]
        · rw [setVars_apply_of_not_mem ρ mb.tau i hm] at hi
          rw [setVars_apply_of_not_mem ρ_cur mb.tau i hm]
          exact hext i b hi
      have hsat' : ∀ p ∈ multiSatAssign rest, setVars ρ_cur mb.tau p.1 = some p.2 := by
        intro p hp
        have hp_rest : p.1 ∈ multiVars rest := by
          rw [← multiSatAssign_map_fst]; exact List.mem_map_of_mem hp
        have hnot : p.1 ∉ mb.tau.map Prod.fst := by
          rw [htau_fst]; intro hm; exact hdisj p.1 hm p.1 hp_rest rfl
        rw [setVars_apply_of_not_mem ρ_cur mb.tau p.1 hnot]
        apply hsat p
        simp only [multiSatAssign, List.flatMap_cons, List.mem_append]
        exact Or.inr hp
      rw [ih (setVars ρ mb.tau) (setVars ρ_cur mb.tau) hval.2.2.2.2 hext' hsat'
        (allAcc ++ mb.blk.vars)]
      simp only [List.flatMap_cons, setVars_append, List.append_assoc, multiVars]

/-- Full round-trip recovery: decoding the encoded restriction `setVars ρ (multiSatAssign mbs)`
and code `(indices, steps)` recovers `some ρ` identically. -/
theorem decodeSteps_recover_restr {n k : Nat} {ℱ : List (DNF n)} (hℱ : ∀ F ∈ ℱ, F.IsKDNF k)
    (s : Nat) (ρ : Restr n) (mbs : List (MultiBlockStep n)) (hval : MultiBlockValid ℱ s ρ mbs) :
    decodeSteps ℱ (mbs.map MultiBlockStep.dnfIdx) (setVars ρ (multiSatAssign mbs))
      none [] [] [] (encodeMultiSteps hℱ s ρ mbs hval) = some ρ := by
  rcases multiBlockValid_vars_spec hℱ s hval with ⟨hnd, hnone, _⟩
  have hnone_sat : ∀ p ∈ multiSatAssign mbs, ρ p.1 = none := by
    intro p hp
    apply hnone p.1
    rw [← multiSatAssign_map_fst]; exact List.mem_map_of_mem hp
  have hext : Restr.Extends ρ (setVars ρ (multiSatAssign mbs)) :=
    Restr.extends_setVars_of_none ρ (multiSatAssign mbs) hnone_sat
  have hsat : ∀ p ∈ multiSatAssign mbs, setVars ρ (multiSatAssign mbs) p.1 = some p.2 := by
    intro p hp
    exact setVars_apply_of_mem_nodup ρ (multiSatAssign mbs) (multiSatAssign_map_fst mbs ▸ hnd) hp
  rw [decodeSteps_encodeMultiSteps hℱ s ρ (setVars ρ (multiSatAssign mbs)) mbs hval hext hsat []]
  congr 1
  simp only [List.nil_append]
  funext i
  rw [clearVars_apply]
  by_cases hi : i ∈ multiVars mbs
  · simp only [hi, ↓reduceIte]
    exact (hnone i hi).symm
  · simp only [hi, ↓reduceIte]
    have hnot_tau : i ∉ (mbs.flatMap MultiBlockStep.tau).map Prod.fst := by
      have htau_vars : ∀ (r : Restr n) (xs : List (MultiBlockStep n)),
          MultiBlockValid ℱ s r xs →
          (xs.flatMap MultiBlockStep.tau).map Prod.fst = multiVars xs := by
        intro r xs
        induction xs generalizing r with
        | nil => intro _; rfl
        | cons mb rest ih =>
            intro hv
            simp only [List.flatMap_cons, List.map_append, multiVars, hv.2.2.2.1]
            exact congrArg (_ ++ ·) (ih (setVars r mb.tau) hv.2.2.2.2)
      rw [htau_vars ρ mbs hval]
      exact hi
    have hnot_sat : i ∉ (multiSatAssign mbs).map Prod.fst := by
      rwa [multiSatAssign_map_fst]
    rw [setVars_apply_of_not_mem _ _ i hnot_tau, setVars_apply_of_not_mem _ _ i hnot_sat]

/-- Elementary finite geometric series bound on `ℚ`: for `0 ≤ α ≤ 1/2` and any `a, n`,
`∑ r ∈ Finset.Icc a n, α ^ r ≤ 2 * α ^ a`. -/
theorem sum_Icc_pow_le_two_mul {α : ℚ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) (a n : Nat) :
    ∑ r ∈ Finset.Icc a n, α ^ r ≤ 2 * α ^ a := by
  have hgeo : (1 - α) * ∑ r ∈ Finset.Icc a n, α ^ r ≤ α ^ a := by
    by_cases han : a ≤ n
    · have htel : (1 - α) * ∑ r ∈ Finset.Icc a n, α ^ r = α ^ a - α ^ (n + 1) := by
        induction n with
        | zero =>
            have ha0 : a = 0 := by omega
            subst ha0
            simp only [Finset.Icc_self, Finset.sum_singleton, pow_zero]
            ring
        | succ m ih =>
            by_cases ham : a ≤ m
            · have hins : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnotm : m + 1 ∉ Finset.Icc a m := by
                simp only [Finset.mem_Icc]; omega
              rw [hins, Finset.sum_insert hnotm, mul_add, ih ham]
              rw [pow_succ]
              ring
            · have haeq : a = m + 1 := by omega
              subst haeq
              simp only [Finset.Icc_self, Finset.sum_singleton, pow_succ]
              ring
      rw [htel]
      have hnn : 0 ≤ α ^ (n + 1) := pow_nonneg h0 _
      linarith
    · have hemp : Finset.Icc a n = ∅ := Finset.Icc_eq_empty han
      rw [hemp, Finset.sum_empty, mul_zero]
      exact pow_nonneg h0 a
  have hhalf : 1 / 2 ≤ 1 - α := by linarith
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc a n, α ^ r :=
    Finset.sum_nonneg (fun r _ => pow_nonneg h0 r)
  have h2 : (1 / 2 : ℚ) * ∑ r ∈ Finset.Icc a n, α ^ r ≤ α ^ a :=
    le_trans (mul_le_mul_of_nonneg_right hhalf hsum_nn) hgeo
  linarith

/-- Helper: `1 / b ≤ 1 / a` for positive rationals `0 < a ≤ b`. -/
private theorem one_div_le_one_div_of_pos {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) :
    1 / b ≤ 1 / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ hb ha]
  linarith

/-- **Håstad (2014) Multi-Switching Lemma (`hastad14_multi_switching_lemma`)**:
For any family `ℱ` of `M = ℱ.length` clean `k`-DNFs (`k ≥ 1`), any leaf-depth bound `s`,
macro-block target `b`, and restriction probability `0 ≤ p ≤ 1 / (96 * k)`:
`Pr_{ρ ~ R_p}[commonPDTBlockDepth ℱ s ρ ≥ b] ≤ 2 * M ^ b * (24 * p * k / (1 - p)) ^ (b * (s + 1))`. -/
theorem hastad14_multi_switching_lemma {n k : Nat} (hk : 1 ≤ k) {ℱ : List (DNF n)}
    (hℱ : ∀ F ∈ ℱ, F.IsKDNF k) (s b : Nat) {p : ℚ} (hp0 : 0 ≤ p)
    (hp_le : p ≤ 1 / (96 * (k : ℚ))) :
    restrProb p (fun ρ => b ≤ commonPDTBlockDepth ℱ s ρ) ≤
      2 * (ℱ.length : ℚ) ^ b * (24 * p * (k : ℚ) / (1 - p)) ^ (b * (s + 1)) := by
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
  have hp_half : p ≤ 1 / 2 := by
    have h1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have h2 : (2 : ℚ) ≤ 96 * k := by linarith
    have h3 : 1 / (96 * (k : ℚ)) ≤ 1 / 2 := one_div_le_one_div_of_pos (by norm_num) h2
    linarith
  have hp1 : p < 1 := by linarith
  have h1p_pos : (0 : ℚ) < 1 - p := by linarith
  cases b with
  | zero =>
      simp only [Nat.zero_mul, pow_zero, mul_one]
      have hle1 : restrProb p (fun ρ => 0 ≤ commonPDTBlockDepth ℱ s ρ) ≤ 1 := by
        unfold restrProb
        calc
          ∑ ρ : Restr n, (if 0 ≤ commonPDTBlockDepth ℱ s ρ then restrWeight p ρ else 0)
              ≤ ∑ ρ : Restr n, restrWeight p ρ := by
                apply Finset.sum_le_sum; intro ρ _
                split_ifs; exact le_refl _; exact restrWeight_nonneg hp0 (le_of_lt hp1) ρ
          _ = 1 := sum_restrWeight p
      linarith
  | succ b' =>
      let b := b' + 1
      by_cases hM0 : ℱ.length = 0
      · have hℱnil : ℱ = [] := List.eq_nil_of_length_eq_zero hM0
        subst hℱnil
        have hzero : restrProb p (fun ρ => b ≤ commonPDTBlockDepth ([] : List (DNF n)) s ρ) = 0 := by
          unfold restrProb
          apply Finset.sum_eq_zero
          intro ρ _
          have hbd0 : commonPDTBlockDepth ([] : List (DNF n)) s ρ = 0 := by
            simp [commonPDTBlockDepth, commonPDTBlockDepthFuel, findFirstDeepDNF,
              findFirstDeepDNF.go]
          have hnot : ¬ b ≤ commonPDTBlockDepth ([] : List (DNF n)) s ρ := by omega
          simp [hnot]
        rw [hzero]
        apply mul_nonneg
        · apply mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)
        · exact pow_nonneg (div_nonneg (by positivity) (le_of_lt h1p_pos)) _
      · have hM_pos : 0 < ℱ.length := Nat.pos_of_ne_zero hM0
        let P : Restr n → Prop := fun ρ => b ≤ commonPDTBlockDepth ℱ s ρ
        let encOpt : Restr n → Option (List (MultiBlockStep n)) := fun ρ =>
          extractMultiBlockFuel ℱ s (stars ρ + 1) b ρ
        have henc_some : ∀ ρ, P ρ → ∃ mbs, encOpt ρ = some mbs ∧
            mbs.length = b ∧ MultiBlockValid ℱ s ρ mbs := by
          intro ρ hP
          have hspec := extractMultiBlockFuel_spec hℱ s (stars ρ + 1) b ρ (le_refl _)
          have his := hspec.1 hP
          cases h : encOpt ρ with
          | none => dsimp only [encOpt] at h; rw [h] at his; cases his
          | some mbs =>
              dsimp only [encOpt] at h
              rcases hspec.2 mbs h with ⟨hlen, hval⟩
              exact ⟨mbs, rfl, hlen, hval⟩
        let encLen : Restr n → Nat := fun ρ =>
          match encOpt ρ with
          | none => 0
          | some mbs => (multiVars mbs).length
        let encR : Restr n → Restr n := fun ρ =>
          match encOpt ρ with
          | none => ρ
          | some mbs => setVars ρ (multiSatAssign mbs)
        let dummyStep : StepCode k := ⟨⟨0, by omega⟩, false, false, ⟨0, by omega⟩⟩
        let encAux : (ρ : Restr n) → MultiCode b ℱ.length k (encLen ρ) := fun ρ =>
          if hP : P ρ then
            match h : encOpt ρ with
            | none =>
                False.elim (by rcases henc_some ρ hP with ⟨_, he, _, _⟩; rw [h] at he; cases he)
            | some mbs =>
                have hspec :=
                  (extractMultiBlockFuel_spec hℱ s (stars ρ + 1) b ρ (le_refl _)).2 mbs h
                let idxsFn : Fin b → Fin ℱ.length := fun i =>
                  have hi : i.val < mbs.length := by have := i.isLt; have := hspec.1; omega
                  have hmem_idx : mbs[i.val].dnfIdx < ℱ.length := by
                    have haux : ∀ (r : Restr n) (xs : List (MultiBlockStep n)),
                        MultiBlockValid ℱ s r xs →
                        ∀ j : Fin xs.length, xs[j.val].dnfIdx < ℱ.length := by
                      intro r xs
                      induction xs generalizing r with
                      | nil => intro _ j; exact absurd j.isLt (Nat.not_lt_zero _)
                      | cons mb tl ihtl =>
                          intro hv ⟨jv, hjv⟩
                          cases jv with
                          | zero => exact hv.1
                          | succ j' =>
                              exact ihtl (setVars r mb.tau) hv.2.2.2.2
                                ⟨j', by simp at hjv; omega⟩
                    exact haux ρ mbs hspec.2 ⟨i.val, hi⟩
                  ⟨mbs[i.val].dnfIdx, hmem_idx⟩
                let codes := encodeMultiSteps hℱ s ρ mbs hspec.2
                have hcodes_len : codes.length = encLen ρ := by
                  simp only [encLen, h, encodeMultiSteps_length, codes]
                let stepsFn : Fin (encLen ρ) → StepCode k := fun j =>
                  codes[j.val]'(by have := j.isLt; omega)
                (idxsFn, stepsFn)
          else
            (fun _ => ⟨0, hM_pos⟩, fun _ => dummyStep)
        have hlen_lo : ∀ ρ, P ρ → b * (s + 1) ≤ encLen ρ := by
          intro ρ hP
          rcases henc_some ρ hP with ⟨mbs, h, hlen_b, hval⟩
          rcases multiBlockValid_vars_spec hℱ s hval with ⟨_, _, hlo⟩
          simpa only [encLen, h, hlen_b] using hlo
        have hstars : ∀ ρ, P ρ → stars (encR ρ) + encLen ρ = stars ρ := by
          intro ρ hP
          rcases henc_some ρ hP with ⟨mbs, h, _, hval⟩
          rcases multiBlockValid_vars_spec hℱ s hval with ⟨hnd, hnone, _⟩
          have hnone_sat : ∀ p ∈ multiSatAssign mbs, ρ p.1 = none := by
            intro p hp
            apply hnone p.1
            rw [← multiSatAssign_map_fst]; exact List.mem_map_of_mem hp
          have hst := stars_setVars_of_nodup_none ρ (multiSatAssign mbs)
            (multiSatAssign_map_fst mbs ▸ hnd) hnone_sat
          have hlen_sat : (multiSatAssign mbs).length = (multiVars mbs).length := by
            have := congrArg List.length (multiSatAssign_map_fst mbs)
            simpa only [List.length_map] using this
          simpa only [encR, encLen, h, hlen_sat] using hst
        have hlen_hi : ∀ ρ, P ρ → encLen ρ ≤ n := by
          intro ρ hP
          have hs := hstars ρ hP
          have hle := stars_le ρ
          omega
        have hinj : ∀ ρ₁ ρ₂, P ρ₁ → P ρ₂ → encLen ρ₁ = encLen ρ₂ → encR ρ₁ = encR ρ₂ →
            HEq (encAux ρ₁) (encAux ρ₂) → ρ₁ = ρ₂ := by
          intro ρ₁ ρ₂ hP₁ hP₂ hlen_eq hR_eq hA_heq
          have hdec_eq : ∀ ρ (hP : P ρ),
              decodeSteps ℱ (List.ofFn (fun i : Fin b => ((encAux ρ).1 i).val)) (encR ρ)
                none [] [] [] (List.ofFn (encAux ρ).2) = some ρ := by
            intro ρ hP
            rcases henc_some ρ hP with ⟨mbs, h, hlen_b, hval⟩
            have hrec := decodeSteps_recover_restr hℱ s ρ mbs hval
            have hR_def : encR ρ = setVars ρ (multiSatAssign mbs) := by
              simp only [encR, h]
            have hidx_list : List.ofFn (fun i : Fin b => ((encAux ρ).1 i).val) =
                mbs.map MultiBlockStep.dnfIdx := by
              apply List.ext_getElem
              · simp [hlen_b, b]
              · intro i h1 h2
                simp only [List.getElem_ofFn, List.getElem_map]
                dsimp only [encAux]
                simp only [hP, ↓reduceDIte]
                generalize_proofs
                split
                · next heq => rw [h] at heq; cases heq
                · next mbs' heq =>
                    rw [h, Option.some.injEq] at heq; subst heq; rfl
            have hsteps_list : List.ofFn (encAux ρ).2 =
                encodeMultiSteps hℱ s ρ mbs hval := by
              apply List.ext_getElem
              · simp [encLen, h, encodeMultiSteps_length]
              · intro i h1 h2
                simp only [List.getElem_ofFn]
                dsimp only [encAux]
                simp only [hP, ↓reduceDIte]
                generalize_proofs
                split
                · next heq => rw [h] at heq; cases heq
                · next mbs' heq =>
                    rw [h, Option.some.injEq] at heq; subst heq; rfl
            rw [hR_def, hidx_list, hsteps_list, hrec]
          have h1 := hdec_eq ρ₁ hP₁
          have h2 := hdec_eq ρ₂ hP₂
          have hlist_eq :
              (List.ofFn (fun i : Fin b => ((encAux ρ₁).1 i).val) =
               List.ofFn (fun i : Fin b => ((encAux ρ₂).1 i).val)) ∧
              (List.ofFn (encAux ρ₁).2 = List.ofFn (encAux ρ₂).2) := by
            have hpair : ∀ {r₁ r₂ : Nat} (hr : r₁ = r₂)
                (x₁ : MultiCode b ℱ.length k r₁) (x₂ : MultiCode b ℱ.length k r₂),
                HEq x₁ x₂ →
                (List.ofFn (fun i : Fin b => (x₁.1 i).val) =
                 List.ofFn (fun i : Fin b => (x₂.1 i).val)) ∧
                (List.ofFn x₁.2 = List.ofFn x₂.2) := by
              intro r₁ r₂ hr x₁ x₂ hh
              subst hr
              cases eq_of_heq hh
              exact ⟨rfl, rfl⟩
            exact hpair hlen_eq (encAux ρ₁) (encAux ρ₂) hA_heq
          rw [hlist_eq.1, hlist_eq.2, hR_eq, h2] at h1
          exact Option.some.inj h1.symm
        have hmain := restrProb_le_of_encoding (r_min := b * (s + 1)) hp0 hp1 P
          (fun r => MultiCode b ℱ.length k r) encLen encR encAux hlen_lo hlen_hi hstars hinj
        let α : ℚ := 24 * p * (k : ℚ) / (1 - p)
        have hα0 : 0 ≤ α := div_nonneg (by positivity) (le_of_lt h1p_pos)
        have hα_half : α ≤ 1 / 2 := by
          have hpk : 96 * p * (k : ℚ) ≤ 1 := by
            have hpos : (0 : ℚ) < 96 * k := by linarith
            have := (le_div_iff₀ hpos).mp hp_le
            linarith
          have h1p : (1 / 2 : ℚ) ≤ 1 - p := by linarith
          dsimp only [α]
          rw [div_le_iff₀ h1p_pos]
          linarith
        calc
          restrProb p P
              ≤ ∑ r ∈ Finset.Icc (b * (s + 1)) n,
                  (Fintype.card (MultiCode b ℱ.length k r) : ℚ) * (2 * p / (1 - p)) ^ r := hmain
          _ = (ℱ.length : ℚ) ^ b * ∑ r ∈ Finset.Icc (b * (s + 1)) n, α ^ r := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro r _
                rw [card_multiCode]
                push_cast
                rw [mul_assoc, ← mul_pow]
                congr 1
                congr 1
                dsimp only [α]
                ring
          _ ≤ (ℱ.length : ℚ) ^ b * (2 * α ^ (b * (s + 1))) := by
                exact mul_le_mul_of_nonneg_left
                  (sum_Icc_pow_le_two_mul hα0 hα_half (b * (s + 1)) n)
                  (pow_nonneg (Nat.cast_nonneg _) _)
          _ = 2 * (ℱ.length : ℚ) ^ b * α ^ (b * (s + 1)) := by ring

/-- **Håstad (2014) Multi-Switching Exponential Bound (`hastad14_multi_switching_exp_bound`)**:
When `M = ℱ.length ≤ 2 ^ s`, `k ≥ 1`, `b ≥ 1`, and `p = 1 / (192 * k)`, the probability that
`canonCommonPDT ℱ s ρ` has depth `> (b - 1) * (s + k)` is at most `(1 / 2) ^ (b * (s + 1))`
(eliminating any dependence on `M` in `p` once `s ≥ log₂ M`!). -/
theorem hastad14_multi_switching_exp_bound {n k : Nat} (hk : 1 ≤ k) {ℱ : List (DNF n)}
    (hℱ : ∀ F ∈ ℱ, F.IsKDNF k) {s b : Nat} (hb : 1 ≤ b) (hM : ℱ.length ≤ 2 ^ s) :
    restrProb (1 / (192 * (k : ℚ)))
      (fun ρ => (b - 1) * (s + k) < (canonCommonPDT ℱ s ρ).depth) ≤
      (1 / 2 : ℚ) ^ (b * (s + 1)) := by
  let p : ℚ := 1 / (192 * (k : ℚ))
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := div_nonneg (by norm_num) (by positivity)
  have hp_le : p ≤ 1 / (96 * (k : ℚ)) := by
    exact one_div_le_one_div_of_pos (by positivity) (by linarith)
  have hp_half : p ≤ 1 / 2 := by
    have h1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_pos (by norm_num) (by linarith)
  have hp1 : p ≤ 1 := by linarith
  have himp : ∀ ρ : Restr n,
      (b - 1) * (s + k) < (canonCommonPDT ℱ s ρ).depth → b ≤ commonPDTBlockDepth ℱ s ρ := by
    intro ρ hlt
    have hle := canonCommonPDT_depth_le_blockDepth hℱ s ρ
    by_contra hlt_b
    have hbd : commonPDTBlockDepth ℱ s ρ ≤ b - 1 := by omega
    have hmul := Nat.mul_le_mul_right (s + k) hbd
    omega
  have hmono := restrProb_mono hp0 hp1 himp
  have hmsl := hastad14_multi_switching_lemma hk hℱ s b hp0 hp_le
  have hα_le : 24 * p * (k : ℚ) / (1 - p) ≤ 1 / 4 := by
    have h1p : (1 / 2 : ℚ) ≤ 1 - p := by linarith
    have h1p_pos : (0 : ℚ) < 1 - p := by linarith
    rw [div_le_iff₀ h1p_pos]
    have hpk : 24 * p * (k : ℚ) = 1 / 8 := by
      dsimp only [p]; field_simp; ring
    linarith
  have hα0 : 0 ≤ 24 * p * (k : ℚ) / (1 - p) :=
    div_nonneg (by positivity) (by linarith)
  have hM_q : (ℱ.length : ℚ) ≤ (2 : ℚ) ^ s := by exact_mod_cast hM
  have hstep : (ℱ.length : ℚ) ^ b * (24 * p * (k : ℚ) / (1 - p)) ^ (b * (s + 1)) ≤
      ((1 / 2 : ℚ) ^ (s + 2)) ^ b := by
    rw [Nat.mul_comm b (s + 1), pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα0 _))
    calc
      (ℱ.length : ℚ) * (24 * p * (k : ℚ) / (1 - p)) ^ (s + 1)
          ≤ (2 : ℚ) ^ s * (1 / 4 : ℚ) ^ (s + 1) := by
            apply mul_le_mul hM_q (pow_le_pow_left₀ hα0 hα_le _) (pow_nonneg hα0 _)
              (pow_nonneg (by norm_num) _)
      _ = (1 / 2 : ℚ) ^ (s + 2) := by
            have h4 : (1 / 4 : ℚ) = (1 / 2 : ℚ) ^ 2 := by norm_num
            rw [h4, ← pow_mul, show 2 * (s + 1) = s + (s + 2) by omega, pow_add, ← mul_assoc,
              ← mul_pow]
            norm_num
  have h2_le : 2 * ((1 / 2 : ℚ) ^ (s + 2)) ^ b ≤ (1 / 2 : ℚ) ^ (b * (s + 1)) := by
    rw [← pow_mul]
    have hexp : (s + 2) * b = b * (s + 1) + (b - 1) + 1 := by
      have : (s + 2) * b = b * (s + 1) + b := by ring
      omega
    rw [hexp, pow_add, pow_add, pow_one]
    have hpow_le : (1 / 2 : ℚ) ^ (b - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hnn : 0 ≤ (1 / 2 : ℚ) ^ (b * (s + 1)) := pow_nonneg (by norm_num) _
    nlinarith
  calc
    restrProb p (fun ρ => (b - 1) * (s + k) < (canonCommonPDT ℱ s ρ).depth)
        ≤ restrProb p (fun ρ => b ≤ commonPDTBlockDepth ℱ s ρ) := hmono
    _ ≤ 2 * (ℱ.length : ℚ) ^ b * (24 * p * (k : ℚ) / (1 - p)) ^ (b * (s + 1)) := hmsl
    _ = 2 * ((ℱ.length : ℚ) ^ b * (24 * p * (k : ℚ) / (1 - p)) ^ (b * (s + 1))) := by ring
    _ ≤ 2 * ((1 / 2 : ℚ) ^ (s + 2)) ^ b := by linarith
    _ ≤ (1 / 2 : ℚ) ^ (b * (s + 1)) := h2_le

/-- **Håstad Single-DNF Switching Lemma (`hastad14_single_switching_lemma`)**:
Immediate `M = 1, b = 1` specialization of `hastad14_multi_switching_lemma`. For any clean `k`-DNF
`F` (`k ≥ 1`), any `t ≥ 1`, and `0 ≤ p ≤ 1 / (96 * k)`:
`Pr_{ρ ~ R_p}[(canonDT F ρ).depth ≥ t] ≤ 2 * (24 * p * k / (1 - p)) ^ t`,
and in particular at `p = 1 / (192 * k)`, `Pr ≤ (1 / 2) ^ t`. -/
theorem hastad14_single_switching_lemma {n k : Nat} (hk : 1 ≤ k) {F : DNF n} (hF : F.IsKDNF k)
    {t : Nat} (ht : 1 ≤ t) {p : ℚ} (hp0 : 0 ≤ p) (hp_le : p ≤ 1 / (96 * (k : ℚ))) :
    restrProb p (fun ρ => t ≤ (canonDT F ρ).depth) ≤
      2 * (24 * p * (k : ℚ) / (1 - p)) ^ t := by
  have hℱ : ∀ G ∈ ([F] : List (DNF n)), G.IsKDNF k := by
    intro G hG; simp only [List.mem_singleton] at hG; subst hG; exact hF
  have hp1 : p ≤ 1 := by
    have h1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have h3 : 1 / (96 * (k : ℚ)) ≤ 1 / 2 := one_div_le_one_div_of_pos (by norm_num) (by linarith)
    linarith
  have himp : ∀ ρ : Restr n,
      t ≤ (canonDT F ρ).depth → 1 ≤ commonPDTBlockDepth [F] (t - 1) ρ := by
    intro ρ hdep
    have hlt : t - 1 < (canonDT F ρ).depth := by omega
    unfold commonPDTBlockDepth
    simp only [commonPDTBlockDepthFuel, findFirstDeepDNF, findFirstDeepDNF.go, hlt, ↓reduceIte,
      List.getElem?_cons_zero]
    have hex := (extractBlockFuel_spec hF (stars ρ + 1) (t - 1) ρ (le_refl _)).1 hlt
    cases hblk : extractBlock F ρ (t - 1) with
    | none => unfold extractBlock at hblk; rw [hblk] at hex; cases hex
    | some blk => simp
  have hmono := restrProb_mono hp0 hp1 himp
  have hmsl := hastad14_multi_switching_lemma hk hℱ (t - 1) 1 hp0 hp_le
  simp only [List.length_singleton, Nat.cast_one, pow_one, mul_one, one_mul,
    show t - 1 + 1 = t by omega] at hmsl
  exact le_trans hmono hmsl

/-- Single-DNF switching specialization at `p = 1 / (192 * k)`: failure probability `≤ (1 / 2) ^ t`. -/
theorem hastad14_single_switching_exp_bound {n k : Nat} (hk : 1 ≤ k) {F : DNF n} (hF : F.IsKDNF k)
    {t : Nat} (ht : 1 ≤ t) :
    restrProb (1 / (192 * (k : ℚ))) (fun ρ => t ≤ (canonDT F ρ).depth) ≤ (1 / 2 : ℚ) ^ t := by
  let p : ℚ := 1 / (192 * (k : ℚ))
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := div_nonneg (by norm_num) (by positivity)
  have hp_le : p ≤ 1 / (96 * (k : ℚ)) := one_div_le_one_div_of_pos (by positivity) (by linarith)
  have hp_half : p ≤ 1 / 2 := by
    have h1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_pos (by norm_num) (by linarith)
  have hα_le : 24 * p * (k : ℚ) / (1 - p) ≤ 1 / 4 := by
    have h1p : (1 / 2 : ℚ) ≤ 1 - p := by linarith
    have h1p_pos : (0 : ℚ) < 1 - p := by linarith
    rw [div_le_iff₀ h1p_pos]
    have hpk : 24 * p * (k : ℚ) = 1 / 8 := by dsimp only [p]; field_simp; ring
    linarith
  have hα0 : 0 ≤ 24 * p * (k : ℚ) / (1 - p) := div_nonneg (by positivity) (by linarith)
  calc
    restrProb p (fun ρ => t ≤ (canonDT F ρ).depth)
        ≤ 2 * (24 * p * (k : ℚ) / (1 - p)) ^ t :=
          hastad14_single_switching_lemma hk hF ht hp0 hp_le
    _ ≤ 2 * (1 / 4 : ℚ) ^ t := by
          have := pow_le_pow_left₀ hα0 hα_le t
          linarith
    _ ≤ (1 / 2 : ℚ) ^ t := by
          have h4 : (1 / 4 : ℚ) ^ t = (1 / 2 : ℚ) ^ t * (1 / 2 : ℚ) ^ t := by
            rw [← mul_pow]; norm_num
          rw [h4]
          have hhalf : (1 / 2 : ℚ) ^ t ≤ 1 / 2 := by
            cases t with
            | zero => omega
            | succ t' =>
                rw [pow_succ']
                have hle1 : (1 / 2 : ℚ) ^ t' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                linarith
          have hnn : 0 ≤ (1 / 2 : ℚ) ^ t := pow_nonneg (by norm_num) _
          nlinarith

end PNP.Hastad14CommonDecisionTreeCore





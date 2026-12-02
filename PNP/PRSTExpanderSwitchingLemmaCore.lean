/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.ExpanderRestrictionAndTseitinCore

/-!
# A Switching Lemma for Random Edge Restrictions, by Razborov's Encoding

Switching lemmas are the engine of every known lower bound for bounded-depth Frege.  Pitassi,
Rossman, Servedio and Tan (*STOC 2016*, `doi:10.1145/2897518.2897637`) prove such a lemma for
restrictions of the edge variables of Tseitin formulas on expanders.  This module proves the
classical switching lemma for random restrictions of `n` variables (for example the edges of a
graph) by Razborov's encoding argument, as exact finite counting with no probabilistic
assumptions.

## The restriction space

A restriction is drawn from `RSpace n ℓ`: a set `S` of exactly `ℓ` variables (the stars) together
with a full assignment `a`; the restriction `restrictOf (S, a)` leaves the variables of `S` free
and fixes every other variable `x` to `a x`.  The uniform distribution on `RSpace n ℓ` is the
standard distribution `R_ℓ` (a uniformly random set of `ℓ` free variables, independent uniform
values elsewhere), because each restriction is hit by exactly `2 ^ ℓ` pairs.

## Canonical decision trees as walks

The canonical decision tree of a DNF `F` under `ρ` takes the first term not falsified by `ρ`,
queries its free variables, and continues with the answers.  We describe it by the walk it takes
on a full answer vector `y`: `queryCount F y (n + 1) ρ` is the number of queries along that walk
and `walkValue F y (n + 1) ρ` its output.  `walkValue_correct` shows that the walk computes `F` on
the completion of `ρ` by `y`, so the depth of the canonical decision tree is the largest
`queryCount` over all `y`.  A restriction is *bad* for depth `s` if some walk makes at least `s`
queries.

## Main results

- `decode_pathEntries`: the first `s` queries of a bad walk, recorded with their positions inside
  their terms, can be decoded from the restriction obtained by setting those variables so that
  their terms are satisfied.
- `card_badSet_le`: Razborov's injection.  At most `C(n, ℓ - s) · 2 ^ n · (8 w) ^ s` pairs of
  `RSpace n ℓ` are bad for a `w`-DNF.
- `prst_switching_lemma`: `|bad| · (n - ℓ + 1) ^ s ≤ |RSpace n ℓ| · (8 w ℓ) ^ s`, that is, the
  canonical decision tree has depth at least `s` with probability at most `(8 w ℓ / (n - ℓ + 1)) ^ s`.
- `prst_switching_lemma_pw`: if `2 ℓ ≤ n`, the probability is at most `(16 p w) ^ s` with
  `p = ℓ / n`.
- `prst_multi_switching_lemma`: a union bound for a family of `m` DNFs.
- `expander_survives_restriction`: every restriction in the support fixes exactly `n - ℓ` edges, so
  cut expansion `E` of a graph survives as `E - (n - ℓ)` and the restricted Tseitin formula stays
  unsatisfiable.

What is *not* proved here is the PRST expander switching lemma itself, which uses restrictions
adapted to the expander so that most of the graph survives.  Under `R_ℓ` with small `ℓ` almost all
edges are fixed, so the survival statement above is only useful for sparse restrictions.
-/

namespace PNP.PRSTExpanderSwitchingLemmaCore

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.ExpanderRestrictionAndTseitinCore

/-! ### Section 1: DNFs and restrictions -/

/-- A literal `(x, b)` requires variable `x` to take value `b`. -/
abbrev SLit (n : Nat) : Type := Fin n × Bool

/-- A term is a conjunction of literals. -/
abbrev STerm (n : Nat) : Type := List (SLit n)

/-- A DNF is a disjunction of terms. -/
abbrev SDNF (n : Nat) : Type := List (STerm n)

/-- Value of a term under a total assignment. -/
def evalTerm {n : Nat} (a : Assignment n) (T : STerm n) : Bool :=
  T.all fun l => decide (a l.1 = l.2)

/-- Value of a DNF under a total assignment. -/
def evalDNF {n : Nat} (a : Assignment n) (F : SDNF n) : Bool :=
  F.any (evalTerm a)

/-- `F` is a `w`-DNF: every term has at most `w` literals, on distinct variables. -/
def IsWidthDNF {n : Nat} (w : Nat) (F : SDNF n) : Prop :=
  ∀ T ∈ F, T.length ≤ w ∧ (T.map Prod.fst).Nodup

/-- A term is falsified by `ρ` if some literal is fixed to the wrong value. -/
def termFalsified {n : Nat} (ρ : EdgeRestriction n) (T : STerm n) : Bool :=
  T.any fun l => decide (ρ l.1 = some (!l.2))

/-- The first term of `F` that `ρ` does not falsify. -/
def firstLive {n : Nat} (F : SDNF n) (ρ : EdgeRestriction n) : Option (STerm n) :=
  F.find? fun T => !termFalsified ρ T

/-- The variables of `T` left free by `ρ`, in the order of `T`. -/
def freeVars {n : Nat} (ρ : EdgeRestriction n) (T : STerm n) : List (Fin n) :=
  (T.map Prod.fst).filter fun x => (ρ x).isNone

/-- `ρ'` extends `ρ`: every variable fixed by `ρ` is fixed to the same value by `ρ'`. -/
def Extends {n : Nat} (ρ ρ' : EdgeRestriction n) : Prop :=
  ∀ x b, ρ x = some b → ρ' x = some b

/-- Fix the variables of a list of pairs; earlier pairs take precedence. -/
def updates {n : Nat} (ρ : EdgeRestriction n) : List (Fin n × Bool) → EdgeRestriction n
  | [] => ρ
  | p :: ps => fun x => if x = p.1 then some p.2 else updates ρ ps x

/-- The pairs fixing the variables of `S` to their values under `y`. -/
def stagePairs {n : Nat} (y : Assignment n) (S : List (Fin n)) : List (Fin n × Bool) :=
  S.map fun x => (x, y x)

/-- Membership in `termFalsified`. -/
theorem termFalsified_iff {n : Nat} (ρ : EdgeRestriction n) (T : STerm n) :
    termFalsified ρ T = true ↔ ∃ l ∈ T, ρ l.1 = some (!l.2) := by
  simp only [termFalsified, List.any_eq_true, decide_eq_true_eq]

/-- Falsified terms stay falsified under extensions. -/
theorem termFalsified_mono {n : Nat} {ρ ρ' : EdgeRestriction n} (h : Extends ρ ρ') {T : STerm n}
    (hT : termFalsified ρ T = true) : termFalsified ρ' T = true := by
  obtain ⟨l, hl, hρ⟩ := (termFalsified_iff ρ T).mp hT
  exact (termFalsified_iff ρ' T).mpr ⟨l, hl, h _ _ hρ⟩

/-- What `firstLive` returns. -/
theorem firstLive_spec {n : Nat} {F : SDNF n} {ρ : EdgeRestriction n} {T : STerm n}
    (h : firstLive F ρ = some T) :
    T ∈ F ∧ termFalsified ρ T = false ∧
      ∃ as bs, F = as ++ T :: bs ∧ ∀ T' ∈ as, termFalsified ρ T' = true := by
  have hmem := List.mem_of_find?_eq_some h
  rw [firstLive, List.find?_eq_some_iff_append] at h
  obtain ⟨hT, as, bs, hF, has⟩ := h
  refine ⟨hmem, by simpa using hT, as, bs, hF, fun T' hT' => by simpa using has T' hT'⟩

/-- **Stability of the first live term.**  If `ρ'` extends `ρ` and does not falsify the first live
term `T` of `ρ`, then `T` is also the first live term of `ρ'`. -/
theorem firstLive_stable {n : Nat} {F : SDNF n} {ρ ρ' : EdgeRestriction n} {T : STerm n}
    (h : firstLive F ρ = some T) (hext : Extends ρ ρ') (hT : termFalsified ρ' T = false) :
    firstLive F ρ' = some T := by
  obtain ⟨_, _, as, bs, hF, has⟩ := firstLive_spec h
  rw [firstLive, List.find?_eq_some_iff_append]
  refine ⟨by simp [hT], as, bs, hF, fun T' hT' => ?_⟩
  simp [termFalsified_mono hext (has T' hT')]

/-- Membership in `freeVars`. -/
theorem mem_freeVars {n : Nat} {ρ : EdgeRestriction n} {T : STerm n} {x : Fin n} :
    x ∈ freeVars ρ T ↔ x ∈ T.map Prod.fst ∧ ρ x = none := by
  simp only [freeVars, List.mem_filter, Option.isNone_iff_eq_none]

/-- `freeVars` has no repetitions when the term has none. -/
theorem freeVars_nodup {n : Nat} (ρ : EdgeRestriction n) {T : STerm n}
    (hT : (T.map Prod.fst).Nodup) : (freeVars ρ T).Nodup :=
  hT.filter _

/-! ### Section 2: The update operation -/

/-- Updating with a concatenation updates with the second list first. -/
theorem updates_append {n : Nat} (ρ : EdgeRestriction n) (ps qs : List (Fin n × Bool)) :
    updates ρ (ps ++ qs) = updates (updates ρ qs) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => funext x; simp only [List.cons_append, updates, ih]

/-- Variables outside the list keep their old value. -/
theorem updates_of_not_mem {n : Nat} (ρ : EdgeRestriction n) (ps : List (Fin n × Bool)) (x : Fin n)
    (hx : x ∉ ps.map Prod.fst) : updates ρ ps x = ρ x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      simp only [updates, ite_eq_right hx.1, ih hx.2]

/-- Variables in the list do not depend on the old restriction. -/
theorem updates_of_mem_base {n : Nat} (ρ ρ' : EdgeRestriction n) (ps : List (Fin n × Bool))
    (x : Fin n) (hx : x ∈ ps.map Prod.fst) : updates ρ ps x = updates ρ' ps x := by
  induction ps with
  | nil => cases hx
  | cons p ps ih =>
      simp only [updates]
      by_cases h : x = p.1
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h]
        simp only [List.map_cons, List.mem_cons] at hx
        exact ih (hx.resolve_left h)

/-- With distinct variables, a listed pair determines the updated value. -/
theorem updates_of_mem {n : Nat} (ρ : EdgeRestriction n) (ps : List (Fin n × Bool))
    (hnd : (ps.map Prod.fst).Nodup) (x : Fin n) (b : Bool) (hx : (x, b) ∈ ps) :
    updates ρ ps x = some b := by
  induction ps with
  | nil => cases hx
  | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [updates]
      rcases List.mem_cons.mp hx with h | h
      · subst h; simp
      · have hne : x ≠ p.1 := fun he => hnd.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) h)
        simp only [ite_eq_right hne]
        exact ih hnd.2 h

/-- Updating free variables only extends the restriction. -/
theorem extends_updates {n : Nat} (ρ : EdgeRestriction n) (ps : List (Fin n × Bool))
    (hfree : ∀ p ∈ ps, ρ p.1 = none) : Extends ρ (updates ρ ps) := by
  intro x b hx
  by_cases hm : x ∈ ps.map Prod.fst
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    rw [hfree p hp] at hx
    cases hx
  · rw [updates_of_not_mem ρ ps x hm]
    exact hx

/-- Updating with `stagePairs` sets the listed variables to the values of `y`. -/
theorem updates_stagePairs {n : Nat} (ρ : EdgeRestriction n) (y : Assignment n) (S : List (Fin n))
    (x : Fin n) : updates ρ (stagePairs y S) x = if x ∈ S then some (y x) else ρ x := by
  induction S with
  | nil => simp [stagePairs, updates]
  | cons z S ih =>
      simp only [stagePairs, List.map_cons, updates] at ih ⊢
      by_cases h : x = z
      · subst h; simp
      · simp [h, ih]

/-- The variables of `stagePairs y S` are `S`. -/
theorem stagePairs_map_fst {n : Nat} (y : Assignment n) (S : List (Fin n)) :
    (stagePairs y S).map Prod.fst = S := by
  simp [stagePairs, List.map_map, Function.comp_def]

/-! ### Section 3: The canonical decision tree as a walk -/

/-- Number of queries the canonical decision tree of `F` under `ρ` makes on the answer vector `y`,
with `k` stages of fuel.  Each stage queries all free variables of the first live term. -/
def queryCount {n : Nat} (F : SDNF n) (y : Assignment n) : Nat → EdgeRestriction n → Nat
  | 0, _ => 0
  | k + 1, ρ =>
      match firstLive F ρ with
      | none => 0
      | some T => (freeVars ρ T).length +
          queryCount F y k (updates ρ (stagePairs y (freeVars ρ T)))

/-- Output of the canonical decision tree of `F` under `ρ` on the answer vector `y`: `false` if
every term is falsified, `true` once the first live term is satisfied. -/
def walkValue {n : Nat} (F : SDNF n) (y : Assignment n) : Nat → EdgeRestriction n → Bool
  | 0, _ => false
  | k + 1, ρ =>
      match firstLive F ρ with
      | none => false
      | some T => if freeVars ρ T = [] then true else
          walkValue F y k (updates ρ (stagePairs y (freeVars ρ T)))

/-- Length of a filter is monotone in the predicate. -/
theorem length_filter_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
      have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.filter_cons]
      cases hp : p a <;> cases hq : q a
      · simpa using ih'
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · exact absurd (h a List.mem_cons_self hp) (by simp [hq])
      · simpa using ih'

/-- A filter is strictly shorter when the weaker predicate has an extra witness. -/
theorem length_filter_lt_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) (x : α) (hx : x ∈ l) (hq : q x = true)
    (hp : p x = false) : (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
      have hle := length_filter_le_of_imp l p q (fun z hz => h z (List.mem_cons_of_mem _ hz))
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · have ih' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hx'
        cases hpa : p a <;> cases hqa : q a
        · simpa using ih'
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · exact absurd (h a List.mem_cons_self hpa) (by simp [hqa])
        · simp only [↓reduceIte, List.length_cons]; omega

/-- Fixing a nonempty set of free variables strictly decreases the number of free variables. -/
theorem freeEdges_updates_lt {n : Nat} (ρ : EdgeRestriction n) (y : Assignment n)
    (S : List (Fin n)) (hS : S ≠ []) (hfree : ∀ x ∈ S, ρ x = none) :
    (freeEdges (updates ρ (stagePairs y S))).length < (freeEdges ρ).length := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S hS
  unfold freeEdges
  refine length_filter_lt_of_imp _ _ _ (fun z _ hz => ?_) x (List.mem_finRange x) ?_ ?_
  · rw [updates_stagePairs] at hz
    by_cases hzS : z ∈ S
    · rw [hfree z hzS]; rfl
    · rw [ite_eq_right hzS] at hz; exact hz
  · rw [hfree x hx]; rfl
  · rw [updates_stagePairs, ite_eq_left hx]; rfl

/-- **Correctness of the canonical decision tree.**  With more fuel than free variables, the walk
on `y` outputs the value of `F` on the completion of `ρ` by `y`. -/
theorem walkValue_correct {n : Nat} (F : SDNF n) (y : Assignment n) :
    ∀ (k : Nat) (ρ : EdgeRestriction n), (freeEdges ρ).length < k →
      walkValue F y k ρ = evalDNF (completeWith ρ y) F
  | 0, ρ, h => absurd h (Nat.not_lt_zero _)
  | k + 1, ρ, h => by
      simp only [walkValue]
      cases hfl : firstLive F ρ with
      | none =>
          simp only
          symm
          rw [evalDNF, List.any_eq_false]
          intro T hT hev
          have hfals : termFalsified ρ T = true := by
            have := List.find?_eq_none.mp hfl T hT
            simpa using this
          obtain ⟨l, hl, hρ⟩ := (termFalsified_iff ρ T).mp hfals
          have hall := List.all_eq_true.mp hev l hl
          simp only [completeWith, hρ, Option.getD_some, decide_eq_true_eq] at hall
          cases hb : l.2 <;> simp [hb] at hall
      | some T =>
          obtain ⟨hTF, hTn, -⟩ := firstLive_spec hfl
          simp only
          by_cases hS : freeVars ρ T = []
          · rw [ite_eq_left hS]
            symm
            rw [evalDNF, List.any_eq_true]
            refine ⟨T, hTF, List.all_eq_true.mpr fun l hl => ?_⟩
            have hfix : (ρ l.1).isSome = true := by
              cases hρ : ρ l.1 with
              | none =>
                  have : l.1 ∈ freeVars ρ T :=
                    mem_freeVars.mpr ⟨List.mem_map_of_mem hl, hρ⟩
                  rw [hS] at this; cases this
              | some _ => rfl
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hfix
            have hc' : c = l.2 := by
              by_contra hne
              have : termFalsified ρ T = true :=
                (termFalsified_iff ρ T).mpr ⟨l, hl, by rw [hc]; cases c <;> cases hl2 : l.2 <;>
                  simp_all⟩
              rw [hTn] at this; cases this
            simp [completeWith, hc, hc']
          · rw [ite_eq_right hS]
            have hfree : ∀ x ∈ freeVars ρ T, ρ x = none := fun x hx => (mem_freeVars.mp hx).2
            have hlt := freeEdges_updates_lt ρ y _ hS hfree
            rw [walkValue_correct F y k _ (by omega)]
            congr 1
            funext x
            simp only [completeWith, updates_stagePairs]
            by_cases hx : x ∈ freeVars ρ T
            · rw [ite_eq_left hx, hfree x hx]; rfl
            · rw [ite_eq_right hx]

/-- The canonical decision tree of `F` under `ρ` has depth less than `s`: every walk makes fewer
than `s` queries. -/
def CDTDepthLT {n : Nat} (F : SDNF n) (ρ : EdgeRestriction n) (s : Nat) : Prop :=
  ∀ y : Assignment n, queryCount F y (n + 1) ρ < s

/-! ### Section 4: Recording a bad walk -/

/-- One recorded query: the variable `var`, its position `pos` among the variables of its term,
the answer `yval` that `y` gave, whether it is the last recorded query of its stage (`last`), and
the value `sval` that the term requires of the variable. -/
structure PathEntry (n : Nat) where
  var : Fin n
  pos : Nat
  yval : Bool
  last : Bool
  sval : Bool

/-- The value that the term `T` requires of the variable `x` (`false` if `x` is absent). -/
def reqVal {n : Nat} (T : STerm n) (x : Fin n) : Bool :=
  ((T.find? fun l => decide (l.1 = x)).map Prod.snd).getD false

/-- The entries recorded for the queried variables `S` of a stage with term `T`. -/
def stageEntries {n : Nat} (T : STerm n) (y : Assignment n) : List (Fin n) → List (PathEntry n)
  | [] => []
  | x :: xs => ⟨x, (T.map Prod.fst).idxOf x, y x, xs.isEmpty, reqVal T x⟩ :: stageEntries T y xs

/-- The first `b` queries of the walk on `y` from `ρ`, with `k` stages of fuel. -/
def pathEntries {n : Nat} (F : SDNF n) (y : Assignment n) :
    Nat → Nat → EdgeRestriction n → List (PathEntry n)
  | 0, _, _ => []
  | k + 1, b, ρ =>
      match firstLive F ρ with
      | none => []
      | some T => stageEntries T y ((freeVars ρ T).take b) ++
          pathEntries F y k (b - ((freeVars ρ T).take b).length)
            (updates ρ (stagePairs y (freeVars ρ T)))

/-- The auxiliary information kept for decoding: position, answer, and end-of-stage flag. -/
def PathEntry.aux {n : Nat} (e : PathEntry n) : Nat × Bool × Bool := (e.pos, e.yval, e.last)

/-- The pair recording the satisfying value of an entry. -/
def PathEntry.spair {n : Nat} (e : PathEntry n) : Fin n × Bool := (e.var, e.sval)

/-- A stage records one entry per queried variable. -/
theorem stageEntries_length {n : Nat} (T : STerm n) (y : Assignment n) (S : List (Fin n)) :
    (stageEntries T y S).length = S.length := by
  induction S with
  | nil => rfl
  | cons x xs ih => simp [stageEntries, ih]

/-- The variables of a stage are the queried variables. -/
theorem stageEntries_map_var {n : Nat} (T : STerm n) (y : Assignment n) (S : List (Fin n)) :
    (stageEntries T y S).map PathEntry.var = S := by
  induction S with
  | nil => rfl
  | cons x xs ih => simp [stageEntries, ih]

/-- What a stage entry records. -/
theorem mem_stageEntries {n : Nat} {T : STerm n} {y : Assignment n} {S : List (Fin n)}
    {e : PathEntry n} (he : e ∈ stageEntries T y S) :
    e.var ∈ S ∧ e.pos = (T.map Prod.fst).idxOf e.var ∧ e.yval = y e.var ∧
      e.sval = reqVal T e.var := by
  induction S with
  | nil => cases he
  | cons x xs ih =>
      rcases List.mem_cons.mp he with rfl | h
      · exact ⟨List.mem_cons_self, rfl, rfl, rfl⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4⟩

/-- A variable of a term, with the value the term requires, is a literal of the term. -/
theorem reqVal_mem {n : Nat} (T : STerm n) (x : Fin n) (hx : x ∈ T.map Prod.fst) :
    (x, reqVal T x) ∈ T := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  cases hf : T.find? (fun l' => decide (l'.1 = l.1)) with
  | none =>
      exact absurd (List.find?_eq_none.mp hf l hl) (by simp)
  | some l' =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 : l'.1 = l.1 := by simpa using List.find?_some hf
      simp only [reqVal, hf, Option.map_some, Option.getD_some]
      rw [← h2]
      exact h1

/-- In a term with distinct variables, `reqVal` reads off the literal of a variable. -/
theorem reqVal_eq {n : Nat} (T : STerm n) (hT : (T.map Prod.fst).Nodup) (x : Fin n) (b : Bool)
    (hx : (x, b) ∈ T) : reqVal T x = b := by
  have hmem := reqVal_mem T x (List.mem_map_of_mem (f := Prod.fst) hx)
  have := List.inj_on_of_nodup_map hT hmem hx rfl
  exact (Prod.mk.inj this).2

/-- With budget `0` nothing is recorded. -/
theorem pathEntries_zero_budget {n : Nat} (F : SDNF n) (y : Assignment n) :
    ∀ (k : Nat) (ρ : EdgeRestriction n), pathEntries F y k 0 ρ = []
  | 0, _ => rfl
  | k + 1, ρ => by
      simp only [pathEntries]
      cases firstLive F ρ with
      | none => rfl
      | some T =>
          simp only [List.take_zero, List.length_nil, Nat.sub_zero]
          exact pathEntries_zero_budget F y k _

/-- Once the first live term is satisfied, nothing is recorded. -/
theorem pathEntries_satisfied {n : Nat} (F : SDNF n) (y : Assignment n) (ρ : EdgeRestriction n)
    (T : STerm n) (hfl : firstLive F ρ = some T) (hS : freeVars ρ T = []) :
    ∀ (k b : Nat), pathEntries F y k b ρ = []
  | 0, _ => rfl
  | k + 1, b => by
      simp only [pathEntries, hfl, hS, List.take_nil, List.length_nil, Nat.sub_zero]
      exact pathEntries_satisfied F y ρ T hfl hS k b

/-- **Length of the record.**  The record has length `min b q`, where `q` is the number of queries
of the walk. -/
theorem pathEntries_length {n : Nat} (F : SDNF n) (y : Assignment n) :
    ∀ (k b : Nat) (ρ : EdgeRestriction n),
      (pathEntries F y k b ρ).length = min b (queryCount F y k ρ)
  | 0, b, _ => by simp [pathEntries, queryCount]
  | k + 1, b, ρ => by
      simp only [pathEntries, queryCount]
      cases firstLive F ρ with
      | none => simp
      | some T =>
          simp only [List.length_append, stageEntries_length, List.length_take]
          rw [pathEntries_length F y k]
          omega

/-- Recorded variables are free in the starting restriction. -/
theorem pathEntries_free {n : Nat} (F : SDNF n) (y : Assignment n) :
    ∀ (k b : Nat) (ρ : EdgeRestriction n), ∀ e ∈ pathEntries F y k b ρ, ρ e.var = none
  | 0, _, _, e, he => by cases he
  | k + 1, b, ρ, e, he => by
      simp only [pathEntries] at he
      cases hfl : firstLive F ρ with
      | none => rw [hfl] at he; cases he
      | some T =>
          rw [hfl] at he
          rcases List.mem_append.mp he with h | h
          · have h1 := (mem_stageEntries h).1
            exact (mem_freeVars.mp ((List.take_sublist _ _).subset h1)).2
          · have h2 := pathEntries_free F y k _ _ e h
            rw [updates_stagePairs] at h2
            by_cases hm : e.var ∈ freeVars ρ T
            · rw [ite_eq_left hm] at h2; cases h2
            · rwa [ite_eq_right hm] at h2

/-- Recorded variables are distinct. -/
theorem pathEntries_nodup {n : Nat} (F : SDNF n) (hF : ∀ T ∈ F, (T.map Prod.fst).Nodup)
    (y : Assignment n) :
    ∀ (k b : Nat) (ρ : EdgeRestriction n), ((pathEntries F y k b ρ).map PathEntry.var).Nodup
  | 0, _, _ => List.nodup_nil
  | k + 1, b, ρ => by
      simp only [pathEntries]
      cases hfl : firstLive F ρ with
      | none => exact List.nodup_nil
      | some T =>
          have hTF := (firstLive_spec hfl).1
          rw [List.map_append, stageEntries_map_var, List.nodup_append]
          refine ⟨((freeVars_nodup ρ (hF T hTF)).sublist (List.take_sublist _ _)),
            pathEntries_nodup F hF y k _ _, ?_⟩
          intro a ha c hc hac
          subst hac
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
          have h2 := pathEntries_free F y k _ _ e he
          rw [updates_stagePairs, ite_eq_left ((List.take_sublist _ _).subset ha)] at h2
          cases h2

/-- Recorded positions are below the width. -/
theorem pathEntries_pos_lt {n : Nat} (F : SDNF n) (w : Nat) (hF : IsWidthDNF w F)
    (y : Assignment n) :
    ∀ (k b : Nat) (ρ : EdgeRestriction n), ∀ e ∈ pathEntries F y k b ρ, e.pos < w
  | 0, _, _, e, he => by cases he
  | k + 1, b, ρ, e, he => by
      simp only [pathEntries] at he
      cases hfl : firstLive F ρ with
      | none => rw [hfl] at he; cases he
      | some T =>
          rw [hfl] at he
          rcases List.mem_append.mp he with h | h
          · obtain ⟨h1, h2, -, -⟩ := mem_stageEntries h
            have hx := (mem_freeVars.mp ((List.take_sublist _ _).subset h1)).1
            have hlt := List.idxOf_lt_length_iff.mpr hx
            rw [List.length_map] at hlt
            rw [h2]
            exact lt_of_lt_of_le hlt (hF T (firstLive_spec hfl).1).1
          · exact pathEntries_pos_lt F w hF y k _ _ e h

/-! ### Section 5: Decoding -/

/-- The entries of one stage: up to and including the first end-of-stage flag. -/
def takeStage : List (Nat × Bool × Bool) → List (Nat × Bool × Bool)
  | [] => []
  | a :: as => if a.2.2 then [a] else a :: takeStage as

/-- The variable at a position of a term. -/
def varAt {n : Nat} (T : STerm n) (pos : Nat) : Option (Fin n) :=
  let vs := T.map Prod.fst
  vs[pos]?

/-- **The decoder.**  Starting from the restriction in which every recorded variable satisfies its
term, repeatedly find the first live term, read the positions of the current stage, and replace
the satisfying values by the recorded answers.  Returns the recorded variables. -/
def decodeVars {n : Nat} (F : SDNF n) :
    Nat → EdgeRestriction n → List (Nat × Bool × Bool) → List (Fin n)
  | 0, _, _ => []
  | k + 1, ρ, L =>
      if L = [] then [] else
      match firstLive F ρ with
      | none => []
      | some T =>
          (((takeStage L).filterMap fun c => (varAt T c.1).map fun x => (x, c.2.1)).map
            Prod.fst) ++
          decodeVars F k
            (updates ρ ((takeStage L).filterMap fun c => (varAt T c.1).map fun x => (x, c.2.1)))
            (L.drop (takeStage L).length)

/-- The decoder stops on an empty record. -/
theorem decodeVars_nil {n : Nat} (F : SDNF n) (k : Nat) (ρ : EdgeRestriction n) :
    decodeVars F k ρ [] = [] := by
  cases k <;> simp [decodeVars]

/-- `takeStage` reads exactly one nonempty stage. -/
theorem takeStage_stage {n : Nat} (T : STerm n) (y : Assignment n) :
    ∀ (S : List (Fin n)), S ≠ [] → ∀ rest : List (Nat × Bool × Bool),
      takeStage ((stageEntries T y S).map PathEntry.aux ++ rest) =
        (stageEntries T y S).map PathEntry.aux
  | [], h, _ => absurd rfl h
  | [x], _, rest => by simp [stageEntries, takeStage, PathEntry.aux]
  | x :: x' :: xs, _, rest => by
      have ih := takeStage_stage T y (x' :: xs) (List.cons_ne_nil _ _) rest
      simp only [stageEntries, List.map_cons, List.cons_append, takeStage, PathEntry.aux,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [ih]

/-- The variable at the recorded position is the recorded variable. -/
theorem varAt_idxOf {n : Nat} (T : STerm n) (x : Fin n) (hx : x ∈ T.map Prod.fst) :
    varAt T ((T.map Prod.fst).idxOf x) = some x := by
  have hlt := List.idxOf_lt_length_iff.mpr hx
  rw [varAt, List.getElem?_eq_getElem hlt, List.getElem_idxOf]

/-- Reading back a stage gives its answer pairs. -/
theorem filterMap_stage {n : Nat} (T : STerm n) (y : Assignment n) (S : List (Fin n))
    (hS : ∀ x ∈ S, x ∈ T.map Prod.fst) :
    ((stageEntries T y S).map PathEntry.aux).filterMap
        (fun c => (varAt T c.1).map fun x => (x, c.2.1)) = stagePairs y S := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
      have hx := hS x List.mem_cons_self
      have ih' := ih (fun z hz => hS z (List.mem_cons_of_mem _ hz))
      simp only [stageEntries, List.map_cons, List.filterMap_cons, PathEntry.aux,
        varAt_idxOf T x hx, Option.map_some, stagePairs] at ih' ⊢
      rw [ih']

/-- **Razborov decoding (`decode_pathEntries`).**  Let `E` be the record of the first `b` queries
of the walk on `y` from `ρ`.  Running the decoder on the restriction that sets every recorded
variable to the value its term requires, with the auxiliary information of `E`, returns the
recorded variables. -/
theorem decode_pathEntries {n : Nat} (F : SDNF n) (hF : ∀ T ∈ F, (T.map Prod.fst).Nodup)
    (y : Assignment n) :
    ∀ (k b : Nat) (ρ : EdgeRestriction n),
      decodeVars F k (updates ρ ((pathEntries F y k b ρ).map PathEntry.spair))
        ((pathEntries F y k b ρ).map PathEntry.aux) = (pathEntries F y k b ρ).map PathEntry.var
  | 0, _, _ => by simp [pathEntries, decodeVars]
  | k + 1, b, ρ => by
      cases hfl : firstLive F ρ with
      | none => simp [pathEntries, hfl, decodeVars_nil]
      | some T =>
          obtain ⟨hTF, hTn, -⟩ := firstLive_spec hfl
          have hE : pathEntries F y (k + 1) b ρ =
              stageEntries T y ((freeVars ρ T).take b) ++
                pathEntries F y k (b - ((freeVars ρ T).take b).length)
                  (updates ρ (stagePairs y (freeVars ρ T))) := by
            simp only [pathEntries, hfl]
          rw [hE]
          by_cases hS : (freeVars ρ T).take b = []
          · have hEr : pathEntries F y k (b - ((freeVars ρ T).take b).length)
                (updates ρ (stagePairs y (freeVars ρ T))) = [] := by
              rcases List.take_eq_nil_iff.mp hS with hb | hSf
              · rw [hS, hb]; exact pathEntries_zero_budget F y k _
              · have hfl' : firstLive F (updates ρ (stagePairs y (freeVars ρ T))) = some T := by
                  rw [hSf]; exact hfl
                exact pathEntries_satisfied F y _ T hfl' (by rw [hSf]; exact hSf) k _
            rw [hEr, hS]
            simp [stageEntries, decodeVars_nil]
          · -- Notation for the pieces of the record.
            have hfree : ∀ x ∈ freeVars ρ T, ρ x = none := fun x hx => (mem_freeVars.mp hx).2
            have hTvars : ∀ x ∈ (freeVars ρ T).take b, x ∈ T.map Prod.fst :=
              fun x hx => (mem_freeVars.mp ((List.take_sublist _ _).subset hx)).1
            have hall := pathEntries_free F y (k + 1) b ρ
            have hnd := pathEntries_nodup F hF y (k + 1) b ρ
            rw [hE] at hall hnd
            -- The decoder sees the same first live term.
            have hext : Extends ρ (updates ρ ((stageEntries T y ((freeVars ρ T).take b) ++
                pathEntries F y k (b - ((freeVars ρ T).take b).length)
                  (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.spair)) := by
              apply extends_updates
              intro p hp
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
              exact hall e he
            have hnd' : ((stageEntries T y ((freeVars ρ T).take b) ++
                pathEntries F y k (b - ((freeVars ρ T).take b).length)
                  (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.spair).map
                    Prod.fst |>.Nodup := by
              rw [List.map_map]; exact hnd
            have hlive : firstLive F (updates ρ ((stageEntries T y ((freeVars ρ T).take b) ++
                pathEntries F y k (b - ((freeVars ρ T).take b).length)
                  (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.spair)) = some T := by
              refine firstLive_stable hfl hext ?_
              cases hfalse : termFalsified (updates ρ ((stageEntries T y ((freeVars ρ T).take b) ++
                  pathEntries F y k (b - ((freeVars ρ T).take b).length)
                    (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.spair)) T with
              | false => rfl
              | true =>
                exfalso
                obtain ⟨l, hl, hval⟩ := (termFalsified_iff _ T).mp hfalse
                cases hρl : ρ l.1 with
                | some c =>
                    have h1 := hext _ _ hρl
                    rw [h1] at hval
                    have hc : c = !l.2 := Option.some.inj hval
                    have : termFalsified ρ T = true :=
                      (termFalsified_iff ρ T).mpr ⟨l, hl, by rw [hρl, hc]⟩
                    rw [hTn] at this; cases this
                | none =>
                    have hlS : l.1 ∈ freeVars ρ T := mem_freeVars.mpr ⟨List.mem_map_of_mem hl, hρl⟩
                    by_cases hm : l.1 ∈ ((stageEntries T y ((freeVars ρ T).take b) ++
                        pathEntries F y k (b - ((freeVars ρ T).take b).length)
                          (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.spair).map
                            Prod.fst
                    · rw [List.map_map] at hm
                      obtain ⟨e, he, hev⟩ := List.mem_map.mp hm
                      have hpair : (e.var, e.sval) ∈ ((stageEntries T y ((freeVars ρ T).take b) ++
                          pathEntries F y k (b - ((freeVars ρ T).take b).length)
                            (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.spair) :=
                        List.mem_map.mpr ⟨e, he, rfl⟩
                      have hupd := updates_of_mem ρ _ hnd' _ _ hpair
                      simp only [Function.comp_apply, PathEntry.spair] at hev
                      rw [hev] at hupd
                      rw [hupd] at hval
                      rcases List.mem_append.mp he with hst | hrest
                      · obtain ⟨-, -, -, hsv⟩ := mem_stageEntries hst
                        have hreq := reqVal_eq T (hF T hTF) l.1 l.2 hl
                        rw [hsv, hev, hreq] at hval
                        cases hl2 : l.2 <;> simp [hl2] at hval
                      · have h2 := pathEntries_free F y k _ _ e hrest
                        rw [updates_stagePairs, hev, ite_eq_left hlS] at h2
                        cases h2
                    · rw [updates_of_not_mem ρ _ _ hm, hρl] at hval
                      cases hval
            -- Unfold one decoder step.
            have hne : (stageEntries T y ((freeVars ρ T).take b) ++
                pathEntries F y k (b - ((freeVars ρ T).take b).length)
                  (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.aux ≠ [] := by
              intro h
              have := congrArg List.length h
              simp only [List.length_map, List.length_append, stageEntries_length,
                List.length_nil] at this
              exact hS (List.eq_nil_of_length_eq_zero (by omega))
            simp only [decodeVars]
            rw [ite_eq_right hne, hlive]
            simp only [List.map_append]
            rw [takeStage_stage T y _ hS, filterMap_stage T y _ hTvars, stagePairs_map_fst,
              stageEntries_map_var]
            congr 1
            have hdrop : ((stageEntries T y ((freeVars ρ T).take b)).map PathEntry.aux ++
                (pathEntries F y k (b - ((freeVars ρ T).take b).length)
                  (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.aux).drop
                ((stageEntries T y ((freeVars ρ T).take b)).map PathEntry.aux).length =
                (pathEntries F y k (b - ((freeVars ρ T).take b).length)
                  (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.aux := List.drop_left
            rw [hdrop]
            by_cases htr : (freeVars ρ T).take b = freeVars ρ T
            · -- No truncation: the decoder state matches the walk state.
              have hstate : updates (updates ρ ((stageEntries T y ((freeVars ρ T).take b)).map
                  PathEntry.spair ++ (pathEntries F y k (b - ((freeVars ρ T).take b).length)
                    (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.spair))
                  (stagePairs y ((freeVars ρ T).take b)) =
                  updates (updates ρ (stagePairs y (freeVars ρ T)))
                    ((pathEntries F y k (b - ((freeVars ρ T).take b).length)
                      (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.spair) := by
                funext x
                rw [updates_stagePairs]
                by_cases hx : x ∈ freeVars ρ T
                · have hx' : x ∈ (freeVars ρ T).take b := by rw [htr]; exact hx
                  rw [ite_eq_left hx']
                  have hxr : x ∉ ((pathEntries F y k (b - ((freeVars ρ T).take b).length)
                      (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.spair).map
                        Prod.fst := by
                    intro hm
                    rw [List.map_map] at hm
                    obtain ⟨e, he, hev⟩ := List.mem_map.mp hm
                    have h2 := pathEntries_free F y k _ _ e he
                    simp only [Function.comp_apply, PathEntry.spair] at hev
                    rw [updates_stagePairs, hev, ite_eq_left hx] at h2
                    cases h2
                  rw [updates_of_not_mem _ _ _ hxr, updates_stagePairs, ite_eq_left hx]
                · have hx' : x ∉ (freeVars ρ T).take b := by rw [htr]; exact hx
                  rw [ite_eq_right hx', updates_append]
                  have hxs : x ∉ ((stageEntries T y ((freeVars ρ T).take b)).map
                      PathEntry.spair).map Prod.fst := by
                    rw [List.map_map]
                    have : ((stageEntries T y ((freeVars ρ T).take b)).map
                        (Prod.fst ∘ PathEntry.spair)) =
                        (stageEntries T y ((freeVars ρ T).take b)).map PathEntry.var := rfl
                    rw [this, stageEntries_map_var]
                    exact hx'
                  rw [updates_of_not_mem _ _ _ hxs]
                  by_cases hxr : x ∈ ((pathEntries F y k (b - ((freeVars ρ T).take b).length)
                      (updates ρ (stagePairs y (freeVars ρ T)))).map PathEntry.spair).map
                        Prod.fst
                  · exact updates_of_mem_base _ _ _ _ hxr
                  · rw [updates_of_not_mem _ _ _ hxr, updates_of_not_mem _ _ _ hxr,
                      updates_stagePairs, ite_eq_right hx]
              rw [hstate]
              exact decode_pathEntries F hF y k _ _
            · -- Truncation: the budget is used up.
              have hb : b - ((freeVars ρ T).take b).length = 0 := by
                have hlen := List.length_take (i := b) (l := freeVars ρ T)
                have hne2 : ((freeVars ρ T).take b).length ≠ (freeVars ρ T).length := by
                  intro heq
                  exact htr (List.take_of_length_le (by omega))
                omega
              rw [hb, pathEntries_zero_budget]
              simp only [List.map_nil, decodeVars_nil]
/-! ### Section 6: Razborov's injection and the counting bound -/

/-- The restriction with star set `p.1` that fixes every other variable `x` to `p.2 x`. -/
def restrictOf {n : Nat} (p : Finset (Fin n) × Assignment n) : EdgeRestriction n :=
  fun x => if x ∈ p.1 then none else some (p.2 x)

/-- The restriction space `R_ℓ`: star sets of size exactly `ℓ` together with full assignments. -/
def RSpace (n ℓ : Nat) : Finset (Finset (Fin n) × Assignment n) :=
  (Finset.univ.powersetCard ℓ) ×ˢ Finset.univ

/-- `|R_ℓ| = C(n, ℓ) · 2 ^ n`. -/
theorem card_RSpace (n ℓ : Nat) : (RSpace n ℓ).card = n.choose ℓ * 2 ^ n := by
  simp [RSpace, Finset.card_product, Finset.card_powersetCard, Finset.card_univ]

/-- The variables left free by `restrictOf p` are exactly the stars. -/
theorem restrictOf_eq_none {n : Nat} (p : Finset (Fin n) × Assignment n) (x : Fin n) :
    restrictOf p x = none ↔ x ∈ p.1 := by
  unfold restrictOf
  by_cases hx : x ∈ p.1 <;> simp [hx]

/-- The pairs of `R_ℓ` whose restriction is bad for depth `s`: some walk of the canonical decision
tree of `F` makes at least `s` queries. -/
def badSet {n : Nat} (F : SDNF n) (s ℓ : Nat) : Finset (Finset (Fin n) × Assignment n) :=
  (RSpace n ℓ).filter fun p => ∃ y : Assignment n, s ≤ queryCount F y (n + 1) (restrictOf p)

/-- A long walk of a bad restriction, chosen once and for all. -/
noncomputable def badWitness {n : Nat} (F : SDNF n) (s : Nat) (ρ : EdgeRestriction n) :
    Assignment n :=
  if h : ∃ y : Assignment n, s ≤ queryCount F y (n + 1) ρ then Classical.choose h
  else fun _ => false

/-- The chosen walk of a bad restriction makes at least `s` queries. -/
theorem badWitness_spec {n : Nat} (F : SDNF n) (s : Nat) (ρ : EdgeRestriction n)
    (h : ∃ y : Assignment n, s ≤ queryCount F y (n + 1) ρ) :
    s ≤ queryCount F (badWitness F s ρ) (n + 1) ρ := by
  unfold badWitness
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · contradiction

/-- The record of the first `s` queries of the chosen walk. -/
noncomputable def badRecord {n : Nat} (F : SDNF n) (s : Nat) (p : Finset (Fin n) × Assignment n) :
    List (PathEntry n) :=
  pathEntries F (badWitness F s (restrictOf p)) (n + 1) s (restrictOf p)

/-- A bad restriction records exactly `s` queries. -/
theorem badRecord_length {n : Nat} (F : SDNF n) (s : Nat) (p : Finset (Fin n) × Assignment n)
    (h : ∃ y : Assignment n, s ≤ queryCount F y (n + 1) (restrictOf p)) :
    (badRecord F s p).length = s := by
  unfold badRecord
  rw [pathEntries_length]
  have := badWitness_spec F s _ h
  omega

/-- The code of one entry: position, answer, end-of-stage flag, and the overwritten value of the
assignment at the variable. -/
def codeOf {n : Nat} (e : PathEntry n) (junk : Bool) : Nat :=
  8 * e.pos + 4 * e.yval.toNat + 2 * e.last.toNat + junk.toNat

/-- Inverse of `codeOf` on its range. -/
def decodeCode (c : Nat) : Nat × Bool × Bool × Bool :=
  (c / 8, decide (c / 4 % 2 = 1), decide (c / 2 % 2 = 1), decide (c % 2 = 1))

/-- `decodeCode` inverts `codeOf`. -/
theorem decodeCode_codeOf {n : Nat} (e : PathEntry n) (j : Bool) :
    decodeCode (codeOf e j) = (e.pos, e.yval, e.last, j) := by
  unfold decodeCode codeOf
  cases e.yval <;> cases e.last <;> cases j <;> simp <;> omega

/-- Codes of entries with position below `w` are below `8 w`. -/
theorem codeOf_lt {n : Nat} (e : PathEntry n) (j : Bool) (w : Nat) (h : e.pos < w) :
    codeOf e j < 8 * w := by
  unfold codeOf
  have h1 := Bool.toNat_le e.yval
  have h2 := Bool.toNat_le e.last
  have h3 := Bool.toNat_le j
  omega

/-- **Razborov's encoding.**  A bad pair `(S, a)` is mapped to the star set without the `s`
recorded variables, the assignment in which they satisfy their terms, and the codes of the
record. -/
noncomputable def encodeBad {n : Nat} (F : SDNF n) (w s : Nat) (hw : 0 < w)
    (p : Finset (Fin n) × Assignment n) : Finset (Fin n) × Assignment n × (Fin s → Fin (8 * w)) :=
  let E := badRecord F s p
  (p.1 \ (E.map PathEntry.var).toFinset,
    fun x => (updates (restrictOf p) (E.map PathEntry.spair) x).getD (p.2 x),
    fun j => ⟨((E[j.val]?).map fun e => codeOf e (p.2 e.var)).getD 0 % (8 * w),
      Nat.mod_lt _ (by omega)⟩)

/-- **The decoding map.**  Read the codes, run `decodeVars` to recover the recorded variables,
put them back into the star set, and restore their overwritten values. -/
def decodeBad {n : Nat} (F : SDNF n) (w s : Nat)
    (q : Finset (Fin n) × Assignment n × (Fin s → Fin (8 * w))) :
    Finset (Fin n) × Assignment n :=
  let aux4 := List.ofFn fun j => decodeCode (q.2.2 j).val
  let xs := decodeVars F (n + 1) (restrictOf (q.1, q.2.1))
    (aux4.map fun c => (c.1, c.2.1, c.2.2.1))
  (q.1 ∪ xs.toFinset,
    fun x => (updates (fun _ => none) (xs.zip (aux4.map fun c => c.2.2.2)) x).getD (q.2.1 x))

/-- **Decoding inverts encoding on bad pairs.** -/
theorem decodeBad_encodeBad {n : Nat} (F : SDNF n) (w s ℓ : Nat) (hw : 0 < w)
    (hF : IsWidthDNF w F) (p : Finset (Fin n) × Assignment n) (hp : p ∈ badSet F s ℓ) :
    decodeBad F w s (encodeBad F w s hw p) = p := by
  have hbad := (Finset.mem_filter.mp hp).2
  have hnodupF : ∀ T ∈ F, (T.map Prod.fst).Nodup := fun T hT => (hF T hT).2
  have hlen := badRecord_length F s p hbad
  have hpos : ∀ e ∈ badRecord F s p, e.pos < w := pathEntries_pos_lt F w hF _ _ _ _
  have hfree : ∀ e ∈ badRecord F s p, restrictOf p e.var = none := pathEntries_free F _ _ _ _
  have hnd : ((badRecord F s p).map PathEntry.var).Nodup := pathEntries_nodup F hnodupF _ _ _ _
  have hnd2 : (((badRecord F s p).map PathEntry.spair).map Prod.fst).Nodup := by
    rw [List.map_map]; exact hnd
  -- The codes decode to the record.
  have haux4 : (List.ofFn fun j : Fin s => decodeCode ((encodeBad F w s hw p).2.2 j).val) =
      (badRecord F s p).map fun e => (e.pos, e.yval, e.last, p.2 e.var) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have hi : i < (badRecord F s p).length := by simpa using h2
      simp only [List.getElem_ofFn, List.getElem_map, encodeBad]
      rw [List.getElem?_eq_getElem hi]
      simp only [Option.map_some, Option.getD_some]
      rw [Nat.mod_eq_of_lt (codeOf_lt _ _ w (hpos _ (List.getElem_mem hi))), decodeCode_codeOf]
  -- The encoded restriction sets the recorded variables to their satisfying values.
  have hstate : restrictOf ((encodeBad F w s hw p).1, (encodeBad F w s hw p).2.1) =
      updates (restrictOf p) ((badRecord F s p).map PathEntry.spair) := by
    funext x
    simp only [encodeBad, restrictOf, Finset.mem_sdiff, List.mem_toFinset]
    by_cases hx : x ∈ (badRecord F s p).map PathEntry.var
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have hupd := updates_of_mem (restrictOf p) _ hnd2 e.var e.sval
        (List.mem_map.mpr ⟨e, he, rfl⟩)
      rw [hupd]
      simp [hx]
    · have hxm : x ∉ ((badRecord F s p).map PathEntry.spair).map Prod.fst := by
        rw [List.map_map]; exact hx
      rw [updates_of_not_mem _ _ _ hxm]
      by_cases hxp : x ∈ p.1 <;> simp [hx, hxp, restrictOf]
  have hxs : decodeVars F (n + 1) (restrictOf ((encodeBad F w s hw p).1,
      (encodeBad F w s hw p).2.1))
      ((List.ofFn fun j : Fin s => decodeCode ((encodeBad F w s hw p).2.2 j).val).map
        fun c => (c.1, c.2.1, c.2.2.1)) = (badRecord F s p).map PathEntry.var := by
    rw [hstate, haux4, List.map_map]
    exact decode_pathEntries F hnodupF _ _ _ _
  have hsub : ∀ x ∈ (badRecord F s p).map PathEntry.var, x ∈ p.1 := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (restrictOf_eq_none p e.var).mp (hfree e he)
  simp only [decodeBad]
  rw [hxs, haux4]
  refine Prod.ext ?_ ?_
  · ext x
    simp only [encodeBad, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
    by_cases hx : x ∈ (badRecord F s p).map PathEntry.var
    · simp [hx, hsub x hx]
    · simp [hx]
  · funext x
    simp only [List.map_map]
    have hzip : ((badRecord F s p).map PathEntry.var).zip
        ((badRecord F s p).map ((fun c : Nat × Bool × Bool × Bool => c.2.2.2) ∘
          fun e => (e.pos, e.yval, e.last, p.2 e.var))) =
        (badRecord F s p).map fun e => (e.var, p.2 e.var) := List.zip_map'
    rw [hzip]
    have hnd3 : (((badRecord F s p).map fun e => (e.var, p.2 e.var)).map Prod.fst).Nodup := by
      rw [List.map_map]; exact hnd
    by_cases hx : x ∈ (badRecord F s p).map PathEntry.var
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      rw [updates_of_mem _ _ hnd3 e.var (p.2 e.var) (List.mem_map.mpr ⟨e, he, rfl⟩)]
      rfl
    · have hxm : x ∉ ((badRecord F s p).map fun e => (e.var, p.2 e.var)).map Prod.fst := by
        rw [List.map_map]; exact hx
      rw [updates_of_not_mem _ _ _ hxm]
      simp only [Option.getD_none, encodeBad]
      have hxm2 : x ∉ ((badRecord F s p).map PathEntry.spair).map Prod.fst := by
        rw [List.map_map]; exact hx
      rw [updates_of_not_mem _ _ _ hxm2]
      by_cases hxp : x ∈ p.1 <;> simp [hxp, restrictOf]

/-- A bad pair has at least `s` stars. -/
theorem bad_le {n : Nat} (F : SDNF n) (w s ℓ : Nat) (hF : IsWidthDNF w F)
    (p : Finset (Fin n) × Assignment n) (hp : p ∈ badSet F s ℓ) : s ≤ ℓ := by
  obtain ⟨hpR, hbad⟩ := Finset.mem_filter.mp hp
  have hnodupF : ∀ T ∈ F, (T.map Prod.fst).Nodup := fun T hT => (hF T hT).2
  have hlen := badRecord_length F s p hbad
  have hnd : ((badRecord F s p).map PathEntry.var).Nodup := pathEntries_nodup F hnodupF _ _ _ _
  have hfree : ∀ e ∈ badRecord F s p, restrictOf p e.var = none := pathEntries_free F _ _ _ _
  have hsub : ((badRecord F s p).map PathEntry.var).toFinset ⊆ p.1 := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (restrictOf_eq_none p e.var).mp (hfree e he)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen] at hcard
  have hℓ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpR).1).2
  omega

/-- **Razborov's counting bound (`card_badSet_le`).**  For a `w`-DNF, at most
`C(n, ℓ - s) · 2 ^ n · (8 w) ^ s` pairs of `R_ℓ` are bad for depth `s`. -/
theorem card_badSet_le {n : Nat} (F : SDNF n) (w s ℓ : Nat) (hw : 0 < w) (hF : IsWidthDNF w F) :
    (badSet F s ℓ).card ≤ n.choose (ℓ - s) * (2 ^ n * (8 * w) ^ s) := by
  have hmaps : Set.MapsTo (encodeBad F w s hw) (badSet F s ℓ : Set _)
      (↑((Finset.univ.powersetCard (ℓ - s)) ×ˢ (Finset.univ ×ˢ Finset.univ) :
        Finset (Finset (Fin n) × Assignment n × (Fin s → Fin (8 * w))))) := by
    intro p hp
    have hp' : p ∈ badSet F s ℓ := hp
    obtain ⟨hpR, hbad⟩ := Finset.mem_filter.mp hp'
    have hnodupF : ∀ T ∈ F, (T.map Prod.fst).Nodup := fun T hT => (hF T hT).2
    have hlen := badRecord_length F s p hbad
    have hnd : ((badRecord F s p).map PathEntry.var).Nodup :=
      pathEntries_nodup F hnodupF _ _ _ _
    have hfree : ∀ e ∈ badRecord F s p, restrictOf p e.var = none := pathEntries_free F _ _ _ _
    have hsub : ((badRecord F s p).map PathEntry.var).toFinset ⊆ p.1 := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact (restrictOf_eq_none p e.var).mp (hfree e he)
    have hℓ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpR).1).2
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, encodeBad]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, List.toFinset_card_of_nodup hnd,
      List.length_map, hlen, hℓ]
  have hinj : Set.InjOn (encodeBad F w s hw) (badSet F s ℓ : Set _) := by
    intro p1 hp1 p2 hp2 heq
    rw [← decodeBad_encodeBad F w s ℓ hw hF p1 hp1, ← decodeBad_encodeBad F w s ℓ hw hF p2 hp2,
      heq]
  have h := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun]
    using h

/-- One step of the binomial ratio: `C(n, j) · (n - j) = C(n, j + 1) · (j + 1)`, iterated. -/
theorem choose_mul_pow_le (n ℓ : Nat) :
    ∀ s : Nat, s ≤ ℓ → ℓ ≤ n → n.choose (ℓ - s) * (n - ℓ + 1) ^ s ≤ n.choose ℓ * ℓ ^ s
  | 0, _, _ => by simp
  | s + 1, h1, h2 => by
      have ih := choose_mul_pow_le n ℓ s (by omega) h2
      have key := Nat.choose_succ_right_eq n (ℓ - (s + 1))
      have hj : ℓ - (s + 1) + 1 = ℓ - s := by omega
      rw [hj] at key
      have h3 : n - ℓ + 1 ≤ n - (ℓ - (s + 1)) := by omega
      have h4 : ℓ - s ≤ ℓ := Nat.sub_le ℓ s
      calc n.choose (ℓ - (s + 1)) * (n - ℓ + 1) ^ (s + 1)
          = (n.choose (ℓ - (s + 1)) * (n - ℓ + 1)) * (n - ℓ + 1) ^ s := by ring
        _ ≤ (n.choose (ℓ - (s + 1)) * (n - (ℓ - (s + 1)))) * (n - ℓ + 1) ^ s :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
        _ = (n.choose (ℓ - s) * (ℓ - s)) * (n - ℓ + 1) ^ s := by rw [← key]
        _ ≤ (n.choose (ℓ - s) * ℓ) * (n - ℓ + 1) ^ s :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
        _ = (n.choose (ℓ - s) * (n - ℓ + 1) ^ s) * ℓ := by ring
        _ ≤ (n.choose ℓ * ℓ ^ s) * ℓ := Nat.mul_le_mul_right _ ih
        _ = n.choose ℓ * ℓ ^ (s + 1) := by ring

/-- **The switching lemma for random edge restrictions (`prst_switching_lemma`).**  For every
`w`-DNF `F` over `n` variables and every `ℓ ≤ n`,
`|bad| · (n - ℓ + 1) ^ s ≤ |R_ℓ| · (8 w ℓ) ^ s`: under a uniformly random restriction with exactly
`ℓ` free variables, the canonical decision tree of `F` has depth at least `s` with probability at
most `(8 w ℓ / (n - ℓ + 1)) ^ s`.  The proof is the exact injection `encodeBad` with left inverse
`decodeBad`. -/
theorem prst_switching_lemma {n : Nat} (F : SDNF n) (w s ℓ : Nat) (hw : 0 < w)
    (hF : IsWidthDNF w F) (hℓ : ℓ ≤ n) :
    (badSet F s ℓ).card * (n - ℓ + 1) ^ s ≤ (RSpace n ℓ).card * (8 * w * ℓ) ^ s := by
  rw [card_RSpace]
  by_cases hs : s ≤ ℓ
  · have h1 := card_badSet_le F w s ℓ hw hF
    have h2 := choose_mul_pow_le n ℓ s hs hℓ
    calc (badSet F s ℓ).card * (n - ℓ + 1) ^ s
        ≤ n.choose (ℓ - s) * (2 ^ n * (8 * w) ^ s) * (n - ℓ + 1) ^ s :=
          Nat.mul_le_mul_right _ h1
      _ = (n.choose (ℓ - s) * (n - ℓ + 1) ^ s) * (2 ^ n * (8 * w) ^ s) := by ring
      _ ≤ (n.choose ℓ * ℓ ^ s) * (2 ^ n * (8 * w) ^ s) := Nat.mul_le_mul_right _ h2
      _ = n.choose ℓ * 2 ^ n * (8 * w * ℓ) ^ s := by rw [Nat.mul_pow (8 * w) ℓ s]; ring
  · have hempty : badSet F s ℓ = ∅ :=
      Finset.eq_empty_of_forall_notMem fun p hp => hs (bad_le F w s ℓ hF p hp)
    simp [hempty]

/-- **The switching lemma in `p`-form.**  If at most half of the variables are free (`2 ℓ ≤ n`),
then `|bad| · n ^ s ≤ |R_ℓ| · (16 w ℓ) ^ s`: the failure probability is at most `(16 p w) ^ s` for
the star density `p = ℓ / n`. -/
theorem prst_switching_lemma_pw {n : Nat} (F : SDNF n) (w s ℓ : Nat) (hw : 0 < w)
    (hF : IsWidthDNF w F) (hℓ : 2 * ℓ ≤ n) :
    (badSet F s ℓ).card * n ^ s ≤ (RSpace n ℓ).card * (16 * w * ℓ) ^ s := by
  have h := prst_switching_lemma F w s ℓ hw hF (by omega)
  have hn : n ^ s ≤ 2 ^ s * (n - ℓ + 1) ^ s := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) s
  calc (badSet F s ℓ).card * n ^ s ≤ (badSet F s ℓ).card * (2 ^ s * (n - ℓ + 1) ^ s) :=
        Nat.mul_le_mul_left _ hn
    _ = 2 ^ s * ((badSet F s ℓ).card * (n - ℓ + 1) ^ s) := by ring
    _ ≤ 2 ^ s * ((RSpace n ℓ).card * (8 * w * ℓ) ^ s) := Nat.mul_le_mul_left _ h
    _ = (RSpace n ℓ).card * (16 * w * ℓ) ^ s := by
        rw [show 16 * w * ℓ = 2 * (8 * w * ℓ) by ring, Nat.mul_pow 2 (8 * w * ℓ) s]; ring

/-! ### Section 7: Many DNFs at once, and survival of the graph -/

/-- The pairs of `R_ℓ` that are bad for at least one DNF of the family. -/
def multiBadSet {n : Nat} (Fs : List (SDNF n)) (s ℓ : Nat) :
    Finset (Finset (Fin n) × Assignment n) :=
  (RSpace n ℓ).filter fun p =>
    ∃ F ∈ Fs, ∃ y : Assignment n, s ≤ queryCount F y (n + 1) (restrictOf p)

/-- **Simultaneous collapse by a union bound (`prst_multi_switching_lemma`).**  For a family of
`m` DNFs of width `w`, a random restriction from `R_ℓ` leaves some canonical decision tree of depth
at least `s` with probability at most `m · (8 w ℓ / (n - ℓ + 1)) ^ s`.  This is the union bound
over single DNFs, not Håstad's multi-switching lemma, whose bound does not grow with `m`. -/
theorem prst_multi_switching_lemma {n : Nat} (Fs : List (SDNF n)) (w s ℓ : Nat) (hw : 0 < w)
    (hFs : ∀ F ∈ Fs, IsWidthDNF w F) (hℓ : ℓ ≤ n) :
    (multiBadSet Fs s ℓ).card * (n - ℓ + 1) ^ s ≤
      Fs.length * ((RSpace n ℓ).card * (8 * w * ℓ) ^ s) := by
  induction Fs with
  | nil => simp [multiBadSet]
  | cons F Fs ih =>
      have ih' := ih (fun F' hF' => hFs F' (List.mem_cons_of_mem _ hF'))
      have h1 := prst_switching_lemma F w s ℓ hw (hFs F List.mem_cons_self) hℓ
      have hsub : multiBadSet (F :: Fs) s ℓ ⊆ badSet F s ℓ ∪ multiBadSet Fs s ℓ := by
        intro p hp
        obtain ⟨hpR, F', hF', hbad⟩ := Finset.mem_filter.mp hp
        rcases List.mem_cons.mp hF' with rfl | hF''
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, hbad⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, F', hF'', hbad⟩)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      calc (multiBadSet (F :: Fs) s ℓ).card * (n - ℓ + 1) ^ s
          ≤ ((badSet F s ℓ).card + (multiBadSet Fs s ℓ).card) * (n - ℓ + 1) ^ s :=
            Nat.mul_le_mul_right _ hcard
        _ = (badSet F s ℓ).card * (n - ℓ + 1) ^ s +
            (multiBadSet Fs s ℓ).card * (n - ℓ + 1) ^ s := by ring
        _ ≤ (RSpace n ℓ).card * (8 * w * ℓ) ^ s +
            Fs.length * ((RSpace n ℓ).card * (8 * w * ℓ) ^ s) := Nat.add_le_add h1 ih'
        _ = (F :: Fs).length * ((RSpace n ℓ).card * (8 * w * ℓ) ^ s) := by
            simp only [List.length_cons]; ring

/-- `restrictOf p` leaves exactly `|p.1|` variables free. -/
theorem freeEdges_restrictOf_length {n : Nat} (p : Finset (Fin n) × Assignment n) :
    (freeEdges (restrictOf p)).length = p.1.card := by
  have hset : (freeEdges (restrictOf p)).toFinset = p.1 := by
    ext x
    simp only [List.mem_toFinset, freeEdges, List.mem_filter, List.mem_finRange, true_and,
      Option.isNone_iff_eq_none, restrictOf_eq_none]
  rw [← hset, List.toFinset_card_of_nodup (freeEdges_nodup _)]

/-- Every restriction of `R_ℓ` fixes exactly `n - ℓ` variables. -/
theorem numFixed_restrictOf {n ℓ : Nat} (p : Finset (Fin n) × Assignment n)
    (hp : p ∈ RSpace n ℓ) : numFixed (restrictOf p) = n - ℓ := by
  have h := freeEdges_length_add_numFixed (restrictOf p)
  rw [freeEdges_restrictOf_length,
    (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2] at h
  omega

/-- **Survival of the graph under restrictions in the support (`expander_survives_restriction`).**
For a graph with cut expansion `E` and odd total charge, every restriction of `R_ℓ` on its edges
leaves a free subgraph with cut expansion `E - (numE - ℓ)`, whose restricted Tseitin formula is
unsatisfiable.  This is informative only when few edges are fixed (`ℓ` close to `numE`). -/
theorem expander_survives_restriction (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hodd : totalCharge G χ = true) (E ℓ : Nat) (hexp : CutExpansion G E)
    (p : Finset (Fin G.numE) × Assignment G.numE) (hp : p ∈ RSpace G.numE ℓ) :
    CutExpansion (restrictGraph G (restrictOf p)) (E - (G.numE - ℓ)) ∧
      (tseitinCNF (restrictGraph G (restrictOf p)) (restrictCharge G χ (restrictOf p))).Unsatisfiable
      := by
  refine ⟨?_, restricted_tseitin_unsat G χ hodd _⟩
  have h := expansion_survives_restriction G E hexp (restrictOf p)
  rwa [numFixed_restrictOf p hp] at h

end PNP.PRSTExpanderSwitchingLemmaCore

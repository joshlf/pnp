/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proof Skeletons, First-Order Unification, and Decidability of `k`-Line Provability

This module develops the combinatorial core of Buss (*On Gödel's theorems on lengths of proofs I:
number of lines and speedup for arithmetics*, J. Symbolic Logic 59(3):737–756, 1994) and of the
earlier analysis of Krajíček and Pudlák (1989) and Parikh (1973): the number of lines of a proof
behaves very differently from its number of symbols, because the shape of a proof (its
*skeleton*) determines the proved formulas only up to a solution of a system of first-order term
equations.

## Main definitions

* `Tm`: finite first-order terms over a signature with constants `leaf c` and binary function
  symbols `node f l r`, with metavariables `var x`. Any finite signature can be curried into this
  binary form.
* `Tm.subst`, `Subst.comp`, `Unifies`: substitutions, their composition, and unifiers of a finite
  list of term equations.
* `unify`: Robinson's unification algorithm, defined by well-founded recursion on the
  lexicographic measure (number of variables, total size, orientation flag).
* `HilbertSystem`, `Just`, `Proves`: schematic Hilbert systems (finitely many axiom schemas plus
  modus ponens), proof skeletons (the justification of each line), and proofs (lines together with
  the axiom-instance substitutions).
* `skelEqns`: the term equations induced by a skeleton and a target formula.
* `KLineProvable`: provability with a proof of exactly `k` lines.
* `SFProof`: Hilbert proofs extended with a propositional substitution rule (Substitution Frege).

## Main results

1. **Unification (`unify_sound`, `unify_complete`, `unify_most_general`, `unify_none_iff`):**
   `unify` returns a unifier whenever one exists, the returned unifier is most general in the
   strong form `σ ∘ μ = σ` for every unifier `σ`, and failure certifies that no unifier exists.
   The algorithm and these four theorems depend only on `propext` and `Quot.sound` (no
   `Classical.choice`); variable occurrence is a Boolean test and the termination measure counts
   occurring variables below an explicit bound, so no finite-set library is involved.
2. **Skeleton characterization (`provableWith_iff`, `provableWith_iff_unify`, `mgu_proof`):**
   a ground formula `φ` has a proof with skeleton `S` iff `S` is well formed and the equations
   `skelEqns H S φ` are unifiable, iff `unify (skelEqns H S φ)` succeeds; the most general unifier
   yields a most general proof with skeleton `S`.
3. **Decidability of `k`-line provability (`decideKLine`, `kLineProvable_iff_decide`,
   `kLineDecidable`):** for every schematic Hilbert system and every `k`, provability
   with exactly `k` lines is decided by enumerating the finitely many skeletons and running
   unification. Unbounded provability is the union over `k` (`provable_iff_exists_kLine`).
4. **Lines versus symbols (`lines_le_symLen`, `luk_exp_gap`, `sf_double_exp_gap`):** in the
   Łukasiewicz system `luk` the tautologies `dbl n` have `5 + 2n`-line proofs while every proof of
   `dbl n` has at least `3 * 2 ^ n` symbols; with the substitution rule, the tautologies
   `sq j` have `7 + j`-line proofs and at least `2 ^ (2 ^ (j + 1))` symbols.

## Scope

The Hilbert systems here are propositional-style schematic systems whose only rule is modus
ponens (plus, in `SFProof`, propositional substitution). First-order quantifier rules, where
Buss's analysis needs second-order unification fragments, are not formalized; the
undecidability of general provability for first-order theories is likewise not formalized here.
-/

namespace PNP.GodelProofLengthAndSkeletonCore

/-! ## Section 1: Terms and substitutions -/

/-- Finite first-order terms: metavariables `var x`, constants `leaf c`, and binary applications
`node f l r` of the function symbol `f`. -/
inductive Tm where
  | var : Nat → Tm
  | leaf : Nat → Tm
  | node : Nat → Tm → Tm → Tm
  deriving DecidableEq, Repr

namespace Tm

/-- Number of symbols of a term (every constructor counts one). -/
def size : Tm → Nat
  | var _ => 1
  | leaf _ => 1
  | node _ l r => l.size + r.size + 1

/-- `t.occurs x`: the metavariable `x` occurs in `t` (a Boolean test, so that the unification
algorithm and its correctness proofs need no finite-set library and no choice). -/
def occurs (x : Nat) : Tm → Bool
  | var y => decide (x = y)
  | leaf _ => false
  | node _ l r => l.occurs x || r.occurs x

/-- A strict upper bound on the metavariables of a term. -/
def bound : Tm → Nat
  | var y => y + 1
  | leaf _ => 0
  | node _ l r => max l.bound r.bound

/-- A term is ground when no metavariable occurs in it. -/
def Ground (t : Tm) : Prop := ∀ x : Nat, t.occurs x = false

/-- Occurring metavariables are below the bound. -/
theorem lt_bound_of_occurs {x : Nat} {t : Tm} (h : t.occurs x = true) : x < t.bound := by
  induction t with
  | var y =>
    simp only [occurs, decide_eq_true_eq] at h
    simp only [bound]
    omega
  | leaf c => simp [occurs] at h
  | node f l r ihl ihr =>
    simp only [occurs, Bool.or_eq_true] at h
    simp only [bound]
    rcases h with h | h
    · have := ihl h; omega
    · have := ihr h; omega

/-- Every term has at least one symbol. -/
theorem one_le_size (t : Tm) : 1 ≤ t.size := by
  cases t with
  | var _ => exact Nat.le_refl 1
  | leaf _ => exact Nat.le_refl 1
  | node _ l r => exact Nat.succ_le_succ (Nat.zero_le _)

end Tm

/-- A substitution assigns a term to every metavariable. -/
abbrev Subst := Nat → Tm

namespace Tm

/-- Apply a substitution to a term. -/
def subst (σ : Subst) : Tm → Tm
  | var x => σ x
  | leaf c => leaf c
  | node f l r => node f (l.subst σ) (r.subst σ)

end Tm

/-- Composition of substitutions: `σ.comp τ` applies `τ` first and then `σ`. -/
def Subst.comp (σ τ : Subst) : Subst := fun x => (τ x).subst σ

/-- The substitution replacing the single metavariable `x` by `t`. -/
def single (x : Nat) (t : Tm) : Subst := fun y => if y = x then t else Tm.var y

namespace Tm

/-- Substituting twice is substituting the composition. -/
theorem subst_subst (σ τ : Subst) (t : Tm) : (t.subst τ).subst σ = t.subst (σ.comp τ) := by
  induction t with
  | var x => rfl
  | leaf c => rfl
  | node f l r ihl ihr => simp [subst, ihl, ihr]

/-- The identity substitution. -/
theorem subst_var (t : Tm) : t.subst Tm.var = t := by
  induction t with
  | var x => rfl
  | leaf c => rfl
  | node f l r ihl ihr => simp [subst, ihl, ihr]

/-- A substitution only matters on the variables of the term. -/
theorem subst_congr {σ τ : Subst} {t : Tm} (h : ∀ x, t.occurs x = true → σ x = τ x) :
    t.subst σ = t.subst τ := by
  induction t with
  | var x => exact h x (by simp [occurs])
  | leaf c => rfl
  | node f l r ihl ihr =>
    simp only [subst]
    rw [ihl (fun x hx => h x (by simp [occurs, hx])), ihr (fun x hx => h x (by simp [occurs, hx]))]

/-- A ground term (no metavariables) is fixed by every substitution. -/
theorem subst_ground {σ : Subst} {t : Tm} (h : Ground t) : t.subst σ = t := by
  rw [← subst_var t, subst_subst]
  exact subst_congr (fun x hx => by rw [h x] at hx; cases hx)

/-- The metavariables of a substitution instance come from the images of the variables. -/
theorem occurs_subst {σ : Subst} {y : Nat} {t : Tm} (h : (t.subst σ).occurs y = true) :
    ∃ x, t.occurs x = true ∧ (σ x).occurs y = true := by
  induction t with
  | var x => exact ⟨x, by simp [occurs], h⟩
  | leaf c => simp [subst, occurs] at h
  | node f l r ihl ihr =>
    simp only [subst, occurs, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x, hx, hy⟩ := ihl h
      exact ⟨x, by simp [occurs, hx], hy⟩
    · obtain ⟨x, hx, hy⟩ := ihr h
      exact ⟨x, by simp [occurs, hx], hy⟩

/-- Substituting `x := t` for a variable `x` not occurring in `t` removes `x` and introduces only
variables of `t`. -/
theorem occurs_subst_single {x y : Nat} {t : Tm} (hx : t.occurs x = false) {s : Tm}
    (h : (s.subst (single x t)).occurs y = true) :
    (s.occurs y = true ∧ y ≠ x) ∨ t.occurs y = true := by
  obtain ⟨z, hz, hyz⟩ := occurs_subst h
  by_cases hzx : z = x
  · subst hzx
    simp only [single, ite_true] at hyz
    exact Or.inr hyz
  · simp only [single, hzx, ite_false, occurs, decide_eq_true_eq] at hyz
    subst hyz
    refine Or.inl ⟨hz, hzx⟩

/-- If `x` occurs in `t`, the image of `x` is no larger than the image of `t`. -/
theorem size_le_of_occurs (σ : Subst) {x : Nat} {t : Tm} (hx : t.occurs x = true) :
    (σ x).size ≤ (t.subst σ).size := by
  induction t with
  | var y =>
    simp only [occurs, decide_eq_true_eq] at hx
    subst hx
    exact Nat.le_refl _
  | leaf c => simp [occurs] at hx
  | node f l r ihl ihr =>
    simp only [occurs, Bool.or_eq_true] at hx
    simp only [subst, size]
    rcases hx with h | h
    · have := ihl h; omega
    · have := ihr h; omega

/-- **Occurs check:** if `x` occurs strictly inside `t`, no substitution equates `x` and `t`,
because the image of `t` is strictly larger than the image of `x`. -/
theorem size_lt_of_occurs (σ : Subst) {x : Nat} {t : Tm} (hx : t.occurs x = true)
    (hne : t ≠ var x) : (σ x).size < (t.subst σ).size := by
  cases t with
  | var y =>
    simp only [occurs, decide_eq_true_eq] at hx
    subst hx
    exact absurd rfl hne
  | leaf c => simp [occurs] at hx
  | node f l r =>
    simp only [occurs, Bool.or_eq_true] at hx
    simp only [subst, size]
    rcases hx with h | h
    · have := size_le_of_occurs σ h; omega
    · have := size_le_of_occurs σ h; omega

end Tm

/-- Composition with `single x t` is the identity on any `σ` that already solves `x = t`. -/
theorem comp_single_eq {σ : Subst} {x : Nat} {t : Tm} (h : σ x = t.subst σ) :
    σ.comp (single x t) = σ := by
  funext y
  by_cases hy : y = x
  · subst hy
    simp [Subst.comp, single, h]
  · simp [Subst.comp, single, hy, Tm.subst]

/-! ## Section 2: Equations, unifiers, and Robinson's algorithm -/

/-- A term equation `s = t`. -/
abbrev Eqn := Tm × Tm

/-- `σ` unifies every equation of the list. -/
def Unifies (σ : Subst) (P : List Eqn) : Prop :=
  ∀ e ∈ P, e.1.subst σ = e.2.subst σ

/-- `occursP x P`: the metavariable `x` occurs in some equation of `P`. -/
def occursP (x : Nat) : List Eqn → Bool
  | [] => false
  | e :: P => e.1.occurs x || e.2.occurs x || occursP x P

/-- A strict upper bound on the metavariables of a list of equations. -/
def boundP : List Eqn → Nat
  | [] => 0
  | e :: P => max (max e.1.bound e.2.bound) (boundP P)

/-- Occurring metavariables are below the bound. -/
theorem lt_boundP_of_occursP {x : Nat} {P : List Eqn} (h : occursP x P = true) : x < boundP P := by
  induction P with
  | nil => simp [occursP] at h
  | cons e P ih =>
    simp only [occursP, Bool.or_eq_true] at h
    simp only [boundP]
    rcases h with (h | h) | h
    · have := Tm.lt_bound_of_occurs h; omega
    · have := Tm.lt_bound_of_occurs h; omega
    · have := ih h; omega

/-- `cnt p V` counts the numbers below `V` satisfying the Boolean predicate `p`. -/
def cnt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt p n + (if p n = true then 1 else 0)

/-- Counting is monotone in the predicate. -/
theorem cnt_mono {p q : Nat → Bool} {V : Nat} (h : ∀ y, y < V → q y = true → p y = true) :
    cnt q V ≤ cnt p V := by
  induction V with
  | zero => exact Nat.le_refl _
  | succ V ih =>
    have ih' := ih (fun y hy hq => h y (by omega) hq)
    simp only [cnt]
    cases hq : q V with
    | false => simp only [Bool.false_eq_true, ite_false]; omega
    | true =>
      have hp : p V = true := h V (by omega) hq
      simp only [hp, ite_true]
      omega

/-- Counting is strictly monotone when the larger predicate has an extra witness below `V`. -/
theorem cnt_lt {p q : Nat → Bool} {V x : Nat} (h : ∀ y, y < V → q y = true → p y = true)
    (hx : x < V) (hpx : p x = true) (hqx : q x = false) : cnt q V < cnt p V := by
  induction V with
  | zero => omega
  | succ V ih =>
    have hm := cnt_mono (V := V) (fun y hy hq => h y (by omega) hq)
    simp only [cnt]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | heq
    · have ih' := ih (fun y hy hq => h y (by omega) hq) hlt
      cases hq : q V with
      | false => simp only [Bool.false_eq_true, ite_false]; split <;> omega
      | true =>
        have hp : p V = true := h V (by omega) hq
        simp only [hp, ite_true]
        omega
    · subst heq
      simp only [hpx, hqx, Bool.false_eq_true, ite_true, ite_false]
      omega

/-- Counting stabilizes beyond a bound on the witnesses. -/
theorem cnt_stable {p : Nat → Bool} {V W : Nat} (h : ∀ y, p y = true → y < V) (hVW : V ≤ W) :
    cnt p W = cnt p V := by
  induction W with
  | zero =>
    have : V = 0 := by omega
    subst this
    rfl
  | succ W ih =>
    rcases Nat.lt_or_eq_of_le hVW with hlt | heq
    · have hW : p W = false := by
        cases hpW : p W with
        | false => rfl
        | true => have := h W hpW; omega
      simp only [cnt, hW, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih (by omega)
    · rw [heq]

/-- The number of distinct metavariables of a list of equations. -/
def nvars (P : List Eqn) : Nat := cnt (fun x => occursP x P) (boundP P)

/-- Count the variables of `P` up to any bound `V` above all of them. -/
theorem nvars_eq_cnt {P : List Eqn} {V : Nat} (hV : boundP P ≤ V) :
    nvars P = cnt (fun x => occursP x P) V :=
  (cnt_stable (fun _ hy => lt_boundP_of_occursP hy) hV).symm

/-- Fewer variables: if every variable of `P'` occurs in `P`, then `nvars P' ≤ nvars P`. -/
theorem nvars_le {P P' : List Eqn} (h : ∀ y, occursP y P' = true → occursP y P = true) :
    nvars P' ≤ nvars P := by
  rw [nvars_eq_cnt (V := max (boundP P') (boundP P)) (Nat.le_max_left _ _),
    nvars_eq_cnt (P := P) (V := max (boundP P') (boundP P)) (Nat.le_max_right _ _)]
  exact cnt_mono (fun y _ hy => h y hy)

/-- Strictly fewer variables when some variable of `P` is missing from `P'`. -/
theorem nvars_lt {P P' : List Eqn} (h : ∀ y, occursP y P' = true → occursP y P = true) {x : Nat}
    (hx : occursP x P = true) (hnx : occursP x P' = false) : nvars P' < nvars P := by
  rw [nvars_eq_cnt (V := max (boundP P') (boundP P)) (Nat.le_max_left _ _),
    nvars_eq_cnt (P := P) (V := max (boundP P') (boundP P)) (Nat.le_max_right _ _)]
  exact cnt_lt (fun y _ hy => h y hy)
    (Nat.lt_of_lt_of_le (lt_boundP_of_occursP hx) (Nat.le_max_right _ _)) hx hnx

/-- The total size of a list of equations. -/
def sizeP : List Eqn → Nat
  | [] => 0
  | e :: P => e.1.size + e.2.size + sizeP P

/-- Orientation flag: `1` when the first equation has a non-variable on the left and a variable
on the right, which the algorithm swaps. -/
def flagP : List Eqn → Nat
  | (Tm.leaf _, Tm.var _) :: _ => 1
  | (Tm.node _ _ _, Tm.var _) :: _ => 1
  | _ => 0

/-- Apply a substitution to both sides of an equation. -/
def substEqn (σ : Subst) (e : Eqn) : Eqn := (e.1.subst σ, e.2.subst σ)

/-- Unifying a list of equations is the same as unifying its head and its tail. -/
theorem unifies_cons {σ : Subst} {e : Eqn} {P : List Eqn} :
    Unifies σ (e :: P) ↔ e.1.subst σ = e.2.subst σ ∧ Unifies σ P := by
  simp [Unifies]

/-- Unifying the substituted list. -/
theorem unifies_map_subst {σ τ : Subst} {P : List Eqn} :
    Unifies σ (P.map (substEqn τ)) ↔ Unifies (σ.comp τ) P := by
  constructor
  · intro h e he
    have := h (substEqn τ e) (List.mem_map_of_mem he)
    simpa [substEqn, Tm.subst_subst] using this
  · intro h e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    simpa [substEqn, Tm.subst_subst] using h e' he'

/-- Variables of a substituted list of equations. -/
theorem occursP_map_single {x y : Nat} {t : Tm} (hx : t.occurs x = false) {P : List Eqn}
    (h : occursP y (P.map (substEqn (single x t))) = true) :
    (occursP y P = true ∧ y ≠ x) ∨ t.occurs y = true := by
  induction P with
  | nil => simp [occursP] at h
  | cons e P ih =>
    simp only [List.map_cons, occursP, substEqn, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · rcases Tm.occurs_subst_single hx h with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨by simp [occursP, h1], h2⟩
      · exact Or.inr h1
    · rcases Tm.occurs_subst_single hx h with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨by simp [occursP, h1], h2⟩
      · exact Or.inr h1
    · rcases ih h with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨by simp [occursP, h1], h2⟩
      · exact Or.inr h1

/-- Lexicographic decrease from a strict decrease of the first component. -/
theorem lex_fst {a b c d e f : Nat} (h : a < d) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a, b, c) (d, e, f) :=
  Prod.Lex.left _ _ h

/-- Lexicographic decrease from a non-increase of the first and decrease of the second. -/
theorem lex_snd {a b c d e f : Nat} (h1 : a ≤ d) (h2 : b < e) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a, b, c) (d, e, f) := by
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · exact Prod.Lex.left _ _ h
  · subst h; exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)

/-- Lexicographic decrease from equal first two components and decrease of the third. -/
theorem lex_thd {a b c f : Nat} (h : c < f) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a, b, c) (a, b, f) :=
  Prod.Lex.right _ (Prod.Lex.right _ h)

/-- The equations left after eliminating `x := t`: the substitution applied to the rest. -/
def elimEqns (x : Nat) (t : Tm) (P : List Eqn) : List Eqn := P.map (substEqn (single x t))

/-- Measure decrease when eliminating `x := t` from `(var x, t) :: P`. -/
theorem nvars_elim_lt {x : Nat} {t : Tm} (hx : t.occurs x = false) (P : List Eqn) :
    nvars (elimEqns x t P) < nvars ((Tm.var x, t) :: P) := by
  have hsub : ∀ y, occursP y (elimEqns x t P) = true → occursP y ((Tm.var x, t) :: P) = true := by
    intro y hy
    rcases occursP_map_single hx hy with ⟨h1, _⟩ | h1
    · simp [occursP, h1]
    · simp [occursP, h1]
  refine nvars_lt hsub (x := x) (by simp [occursP, Tm.occurs]) ?_
  cases hc : occursP x (elimEqns x t P) with
  | false => rfl
  | true =>
    rcases occursP_map_single hx hc with ⟨_, h2⟩ | h1
    · exact absurd rfl h2
    · rw [hx] at h1; cases h1

/-- Swapping the sides of the head equation does not change the occurring variables. -/
theorem occursP_swap (y : Nat) (s t : Tm) (P : List Eqn) :
    occursP y ((s, t) :: P) = occursP y ((t, s) :: P) := by
  simp only [occursP]
  cases s.occurs y <;> cases t.occurs y <;> rfl

/-- Swapping the sides of the head equation does not change the number of variables. -/
theorem nvars_swap (s t : Tm) (P : List Eqn) : nvars ((s, t) :: P) = nvars ((t, s) :: P) :=
  Nat.le_antisymm (nvars_le (fun y hy => by rw [occursP_swap]; exact hy))
    (nvars_le (fun y hy => by rw [occursP_swap]; exact hy))

/-- The tail has no more variables than the whole list. -/
theorem nvars_tail_le (e : Eqn) (P : List Eqn) : nvars P ≤ nvars (e :: P) :=
  nvars_le (fun y hy => by simp [occursP, hy])

/-- **Robinson's unification algorithm** on a list of term equations. It returns `some μ` with a
most general unifier `μ`, or `none` when no unifier exists. -/
def unify : List Eqn → Option Subst
  | [] => some Tm.var
  | (Tm.var x, t) :: P =>
    if t = Tm.var x then unify P
    else if t.occurs x then none
    else (unify (elimEqns x t P)).map (fun ρ => ρ.comp (single x t))
  | (Tm.leaf a, Tm.var x) :: P => unify ((Tm.var x, Tm.leaf a) :: P)
  | (Tm.node f l r, Tm.var x) :: P => unify ((Tm.var x, Tm.node f l r) :: P)
  | (Tm.leaf a, Tm.leaf b) :: P => if a = b then unify P else none
  | (Tm.node f l r, Tm.node g l' r') :: P =>
    if f = g then unify ((l, l') :: (r, r') :: P) else none
  | (Tm.leaf _, Tm.node _ _ _) :: _ => none
  | (Tm.node _ _ _, Tm.leaf _) :: _ => none
termination_by P => (nvars P, sizeP P, flagP P)
decreasing_by
  · exact lex_snd (nvars_tail_le _ P) (by have := Tm.one_le_size t; simp only [sizeP, Tm.size]; omega)
  · exact lex_fst (nvars_elim_lt (by simpa using ‹¬ t.occurs x = true›) P)
  · have h1 : nvars ((Tm.var x, Tm.leaf a) :: P) = nvars ((Tm.leaf a, Tm.var x) :: P) :=
      nvars_swap _ _ _
    have h2 : sizeP ((Tm.var x, Tm.leaf a) :: P) = sizeP ((Tm.leaf a, Tm.var x) :: P) := by
      simp only [sizeP]; omega
    rw [h1, h2]
    exact lex_thd (by simp [flagP])
  · have h1 : nvars ((Tm.var x, Tm.node f l r) :: P) = nvars ((Tm.node f l r, Tm.var x) :: P) :=
      nvars_swap _ _ _
    have h2 : sizeP ((Tm.var x, Tm.node f l r) :: P) = sizeP ((Tm.node f l r, Tm.var x) :: P) := by
      simp only [sizeP]; omega
    rw [h1, h2]
    exact lex_thd (by simp [flagP])
  · exact lex_snd (nvars_tail_le _ P) (by simp only [sizeP, Tm.size]; omega)
  · refine lex_snd (nvars_le ?_) (by simp only [sizeP, Tm.size]; omega)
    intro y hy
    simp only [occursP, Tm.occurs] at hy ⊢
    revert hy
    cases l.occurs y <;> cases r.occurs y <;> cases l'.occurs y <;> cases r'.occurs y <;>
      cases occursP y P <;> decide

/-- Composition of substitutions is associative. -/
theorem Subst.comp_assoc (σ ρ τ : Subst) : σ.comp (ρ.comp τ) = (σ.comp ρ).comp τ := by
  funext x
  simp [Subst.comp, Tm.subst_subst]

/-- The identity substitution is a right unit for composition. -/
theorem Subst.comp_var (σ : Subst) : σ.comp Tm.var = σ := by
  funext x
  rfl

/-- Unifiers of a swapped head equation. -/
theorem unifies_swap {σ : Subst} {s t : Tm} {P : List Eqn} :
    Unifies σ ((s, t) :: P) ↔ Unifies σ ((t, s) :: P) := by
  simp only [unifies_cons]
  exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩

/-- Unifiers of a decomposed head equation between two applications of the same symbol. -/
theorem unifies_node {σ : Subst} {f : Nat} {l r l' r' : Tm} {P : List Eqn} :
    Unifies σ ((Tm.node f l r, Tm.node f l' r') :: P) ↔ Unifies σ ((l, l') :: (r, r') :: P) := by
  simp only [unifies_cons, Tm.subst, Tm.node.injEq, true_and]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- **Soundness of unification:** a returned substitution unifies every equation. -/
theorem unify_sound (P : List Eqn) : ∀ μ : Subst, unify P = some μ → Unifies μ P := by
  induction P using unify.induct with
  | case1 =>
    intro μ _ e he
    simp at he
  | case2 x P ih =>
    intro μ h
    simp only [unify, ↓reduceIte] at h
    exact unifies_cons.mpr ⟨rfl, ih μ h⟩
  | case3 x t P h1 h2 =>
    intro μ h
    simp [unify, h1, h2] at h
  | case4 x t P h1 h2 ih =>
    intro μ h
    have h2' : t.occurs x = false := by simpa using h2
    simp only [unify, h1, h2', Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
    obtain ⟨ρ, hρ, rfl⟩ := h
    have hu := ih ρ hρ
    have hfix : t.subst (single x t) = t := by
      rw [← Tm.subst_var t, Tm.subst_subst]
      refine Tm.subst_congr (fun y hy => ?_)
      have hyx : y ≠ x := fun hyx => h2 (hyx ▸ hy)
      simp [Subst.comp, single, hyx, Tm.subst]
    refine unifies_cons.mpr ⟨?_, ?_⟩
    · show (single x t x).subst ρ = t.subst (ρ.comp (single x t))
      rw [← Tm.subst_subst, hfix]
      simp [single]
    · exact unifies_map_subst.mp hu
  | case5 a x P ih =>
    intro μ h
    rw [unify] at h
    exact unifies_swap.mpr (ih μ h)
  | case6 f l r x P ih =>
    intro μ h
    rw [unify] at h
    exact unifies_swap.mpr (ih μ h)
  | case7 b P ih =>
    intro μ h
    simp only [unify, ite_true] at h
    exact unifies_cons.mpr ⟨rfl, ih μ h⟩
  | case8 a b P hab =>
    intro μ h
    simp [unify, hab] at h
  | case9 l r g l' r' P ih =>
    intro μ h
    simp only [unify, ite_true] at h
    exact unifies_node.mpr (ih μ h)
  | case10 f l r g l' r' P hfg =>
    intro μ h
    simp [unify, hfg] at h
  | case11 => intro μ h; simp [unify] at h
  | case12 => intro μ h; simp [unify] at h

/-- **Completeness and most-generality of unification:** if `σ` unifies the equations, then
`unify` succeeds with some `μ`, and `σ` factors through `μ` as `σ ∘ μ = σ`. -/
theorem unify_complete (P : List Eqn) :
    ∀ σ : Subst, Unifies σ P → ∃ μ : Subst, unify P = some μ ∧ σ.comp μ = σ := by
  induction P using unify.induct with
  | case1 =>
    intro σ _
    exact ⟨Tm.var, by simp [unify], Subst.comp_var σ⟩
  | case2 x P ih =>
    intro σ h
    obtain ⟨μ, hμ, hσ⟩ := ih σ (unifies_cons.mp h).2
    exact ⟨μ, by simp only [unify, ↓reduceIte]; exact hμ, hσ⟩
  | case3 x t P h1 h2 =>
    intro σ h
    have heq : σ x = t.subst σ := (unifies_cons.mp h).1
    have hlt := Tm.size_lt_of_occurs σ h2 h1
    rw [heq] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  | case4 x t P h1 h2 ih =>
    intro σ h
    have heq : σ x = t.subst σ := (unifies_cons.mp h).1
    have hc : σ.comp (single x t) = σ := comp_single_eq heq
    have hP : Unifies σ (elimEqns x t P) := by
      unfold elimEqns
      rw [unifies_map_subst, hc]
      exact (unifies_cons.mp h).2
    obtain ⟨ρ, hρ, hσρ⟩ := ih σ hP
    refine ⟨ρ.comp (single x t), ?_, ?_⟩
    · have h2' : t.occurs x = false := by simpa using h2
      simp only [unify, h1, h2', Bool.false_eq_true, ite_false, hρ, Option.map_some]
    · rw [Subst.comp_assoc, hσρ, hc]
  | case5 a x P ih =>
    intro σ h
    obtain ⟨μ, hμ, hσ⟩ := ih σ (unifies_swap.mp h)
    exact ⟨μ, by rw [unify]; exact hμ, hσ⟩
  | case6 f l r x P ih =>
    intro σ h
    obtain ⟨μ, hμ, hσ⟩ := ih σ (unifies_swap.mp h)
    exact ⟨μ, by rw [unify]; exact hμ, hσ⟩
  | case7 b P ih =>
    intro σ h
    obtain ⟨μ, hμ, hσ⟩ := ih σ (unifies_cons.mp h).2
    exact ⟨μ, by simp only [unify, ite_true]; exact hμ, hσ⟩
  | case8 a b P hab =>
    intro σ h
    have := (unifies_cons.mp h).1
    simp only [Tm.subst, Tm.leaf.injEq] at this
    exact absurd this hab
  | case9 l r g l' r' P ih =>
    intro σ h
    obtain ⟨μ, hμ, hσ⟩ := ih σ (unifies_node.mp h)
    exact ⟨μ, by simp only [unify, ite_true]; exact hμ, hσ⟩
  | case10 f l r g l' r' P hfg =>
    intro σ h
    have := (unifies_cons.mp h).1
    simp only [Tm.subst, Tm.node.injEq] at this
    exact absurd this.1 hfg
  | case11 =>
    intro σ h
    have := (unifies_cons.mp h).1
    simp [Tm.subst] at this
  | case12 =>
    intro σ h
    have := (unifies_cons.mp h).1
    simp [Tm.subst] at this

/-- **Most general unifier:** the substitution returned by `unify` is a unifier through which
every unifier factors: `t[μ][σ] = t[σ]` for all terms `t`. -/
theorem unify_most_general {P : List Eqn} {μ σ : Subst} (hμ : unify P = some μ)
    (hσ : Unifies σ P) : Unifies μ P ∧ ∀ t : Tm, (t.subst μ).subst σ = t.subst σ := by
  refine ⟨unify_sound P μ hμ, fun t => ?_⟩
  obtain ⟨μ', hμ', hc⟩ := unify_complete P σ hσ
  rw [hμ] at hμ'
  cases hμ'
  rw [Tm.subst_subst, hc]

/-- Unification fails exactly when no unifier exists. -/
theorem unify_none_iff (P : List Eqn) : unify P = none ↔ ¬ ∃ σ : Subst, Unifies σ P := by
  constructor
  · rintro h ⟨σ, hσ⟩
    obtain ⟨μ, hμ, _⟩ := unify_complete P σ hσ
    rw [h] at hμ
    cases hμ
  · intro h
    cases hu : unify P with
    | none => rfl
    | some μ => exact absurd ⟨μ, unify_sound P μ hu⟩ h

/-- Unification succeeds exactly when a unifier exists. -/
theorem unify_isSome_iff (P : List Eqn) : (unify P).isSome = true ↔ ∃ σ : Subst, Unifies σ P := by
  constructor
  · intro h
    cases hu : unify P with
    | none => rw [hu] at h; cases h
    | some μ => exact ⟨μ, unify_sound P μ hu⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨μ, hμ, _⟩ := unify_complete P σ hσ
    rw [hμ]
    rfl

/-- Unifiability of a finite list of term equations is decidable, by running `unify`. -/
instance instDecidableUnifiable (P : List Eqn) : Decidable (∃ σ : Subst, Unifies σ P) :=
  decidable_of_iff _ (unify_isSome_iff P)

/-! ## Section 3: Schematic Hilbert systems, skeletons, and proofs -/

/-- A schematic Hilbert system: finitely many axiom schemas (terms whose metavariables range over
formulas) and modus ponens for the binary implication symbol `impSym`. -/
structure HilbertSystem where
  -- The axiom schemas.
  axioms : List Tm
  -- The function symbol used for implication.
  impSym : Nat

namespace HilbertSystem

/-- The implication `a → b` of the system. -/
def imp (H : HilbertSystem) (a b : Tm) : Tm := Tm.node H.impSym a b

/-- The `k`-th axiom schema (a dummy constant when `k` is out of range). -/
def axm (H : HilbertSystem) (k : Nat) : Tm := H.axioms.getD k (Tm.leaf 0)

end HilbertSystem

/-- The justification of one proof line: an instance of axiom schema `k`, or modus ponens from an
earlier line `a` (the minor premise `A`) and an earlier line `b` (the major premise `A → B`). -/
inductive Just where
  | ax : Nat → Just
  | mp : Nat → Nat → Just
  deriving DecidableEq, Repr

/-- Well-formedness of the justification of line `i`: axiom indices are in range and modus ponens
cites strictly earlier lines. -/
def JustWF (H : HilbertSystem) (i : Nat) : Just → Prop
  | .ax k => k < H.axioms.length
  | .mp a b => a < i ∧ b < i

/-- Well-formedness of a justification is decidable. -/
instance instDecidableJustWF (H : HilbertSystem) (i : Nat) (j : Just) : Decidable (JustWF H i j) :=
  match j with
  | .ax k => inferInstanceAs (Decidable (k < H.axioms.length))
  | .mp a b => inferInstanceAs (Decidable (a < i ∧ b < i))

/-- The justification at position `i` of a skeleton (a dummy past the end). -/
def jAt (S : List Just) (i : Nat) : Just := S.getD i (.ax 0)

/-- A proof skeleton is well formed when every line is. -/
def SkelWF (H : HilbertSystem) (S : List Just) : Prop :=
  ∀ i, i < S.length → JustWF H i (jAt S i)

/-- Well-formedness of a skeleton is decidable. -/
instance instDecidableSkelWF (H : HilbertSystem) (S : List Just) : Decidable (SkelWF H S) :=
  Nat.decidableBallLT _ _

/-- Validity of line `i` with formulas `fs` and axiom-instance substitutions `τs`. -/
def LineValid (H : HilbertSystem) (fs : Nat → Tm) (τs : Nat → Subst) (i : Nat) : Just → Prop
  | .ax k => k < H.axioms.length ∧ fs i = (H.axm k).subst (τs i)
  | .mp a b => a < i ∧ b < i ∧ fs b = H.imp (fs a) (fs i)

/-- A proof of `φ` with skeleton `S`: the formulas `fs 0, …, fs (k - 1)` (with `k = S.length`),
the substitutions `τs i` witnessing axiom instances, every line valid, and the last line `φ`. -/
structure Proves (H : HilbertSystem) (S : List Just) (fs : Nat → Tm) (τs : Nat → Subst)
    (φ : Tm) : Prop where
  -- The proof has at least one line.
  ne : S ≠ []
  -- Every line is valid.
  valid : ∀ i, i < S.length → LineValid H fs τs i (jAt S i)
  -- The last line is the conclusion.
  concl : fs (S.length - 1) = φ

/-- `φ` has a proof with skeleton `S`. -/
def ProvableWith (H : HilbertSystem) (S : List Just) (φ : Tm) : Prop :=
  ∃ (fs : Nat → Tm) (τs : Nat → Subst), Proves H S fs τs φ

/-- `φ` has a proof with exactly `k` lines. -/
def KLineProvable (H : HilbertSystem) (k : Nat) (φ : Tm) : Prop :=
  ∃ S : List Just, S.length = k ∧ ProvableWith H S φ

/-- `φ` is provable (with some number of lines). -/
def Provable (H : HilbertSystem) (φ : Tm) : Prop :=
  ∃ S : List Just, ProvableWith H S φ

/-- Provability is the union of `k`-line provability over all `k`. -/
theorem provable_iff_exists_kLine (H : HilbertSystem) (φ : Tm) :
    Provable H φ ↔ ∃ k : Nat, KLineProvable H k φ :=
  ⟨fun ⟨S, h⟩ => ⟨S.length, S, rfl, h⟩, fun ⟨_, S, _, h⟩ => ⟨S, h⟩⟩

/-- The number of lines of a proof (for any kind of line justification). -/
def lines {α : Type} (S : List α) : Nat := S.length

/-- The number of symbols of a proof: the total size of its lines. -/
def symLen {α : Type} (S : List α) (fs : Nat → Tm) : Nat :=
  ∑ i ∈ Finset.range S.length, (fs i).size

/-- **Lines never exceed symbols:** every line has at least one symbol. -/
theorem lines_le_symLen {α : Type} (S : List α) (fs : Nat → Tm) : lines S ≤ symLen S fs := by
  unfold lines symLen
  calc S.length = ∑ _i ∈ Finset.range S.length, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range S.length, (fs i).size :=
        Finset.sum_le_sum (fun i _ => Tm.one_le_size (fs i))

/-- Any single line of a proof contributes its size to the symbol length. -/
theorem size_line_le_symLen {α : Type} (S : List α) (fs : Nat → Tm) {i : Nat} (hi : i < S.length) :
    (fs i).size ≤ symLen S fs := by
  unfold symLen
  have hmem : i ∈ Finset.range S.length := Finset.mem_range.mpr hi
  exact Finset.single_le_sum (f := fun i => (fs i).size) (fun _ _ => Nat.zero_le _) hmem

/-- The last line of a proof contributes its size to the symbol length. -/
theorem size_concl_le_symLen {H : HilbertSystem} {S : List Just} {fs : Nat → Tm}
    {τs : Nat → Subst} {φ : Tm} (h : Proves H S fs τs φ) : φ.size ≤ symLen S fs := by
  rw [← h.concl]
  have : S.length ≠ 0 := fun h0 => h.ne (List.length_eq_zero_iff.mp h0)
  exact size_line_le_symLen S fs (by omega)

/-! ## Section 4: Skeleton constraints and the unification characterization -/

/-- The metavariable standing for the formula on line `i`. -/
def lv (i : Nat) : Tm := Tm.var (Nat.pair 0 i)

/-- Renaming the schema variables of line `i` apart: `v ↦ ⟨i + 1, v⟩`. -/
def rename (i : Nat) : Subst := fun v => Tm.var (Nat.pair (i + 1) v)

/-- The equations contributed by line `i` with justification `j`. -/
def lineEqns (H : HilbertSystem) (i : Nat) : Just → List Eqn
  | .ax k => [(lv i, (H.axm k).subst (rename i))]
  | .mp a b => [(lv b, H.imp (lv a) (lv i))]

/-- **Skeleton constraints:** the system of term equations induced by a skeleton `S` and a
target formula `φ`; the last line must be `φ` and every line must match its justification. -/
def skelEqns (H : HilbertSystem) (S : List Just) (φ : Tm) : List Eqn :=
  (lv (S.length - 1), φ) :: (List.range S.length).flatMap (fun i => lineEqns H i (jAt S i))

/-- Membership in the skeleton constraints. -/
theorem mem_skelEqns {H : HilbertSystem} {S : List Just} {φ : Tm} {e : Eqn} :
    e ∈ skelEqns H S φ ↔ e = (lv (S.length - 1), φ) ∨
      ∃ i, i < S.length ∧ e ∈ lineEqns H i (jAt S i) := by
  simp [skelEqns, List.mem_flatMap]

/-- The substitution built from a proof: line variables go to the lines, renamed schema
variables go to the axiom-instance substitutions. -/
def proofSubst (fs : Nat → Tm) (τs : Nat → Subst) : Subst := fun n =>
  if (Nat.unpair n).1 = 0 then fs (Nat.unpair n).2 else τs ((Nat.unpair n).1 - 1) (Nat.unpair n).2

/-- The proof substitution sends line variables to lines. -/
theorem proofSubst_lv (fs : Nat → Tm) (τs : Nat → Subst) (i : Nat) :
    (lv i).subst (proofSubst fs τs) = fs i := by
  simp [lv, Tm.subst, proofSubst, Nat.unpair_pair]

/-- The proof substitution composed with a renaming is the instance substitution. -/
theorem proofSubst_rename (fs : Nat → Tm) (τs : Nat → Subst) (i : Nat) :
    (proofSubst fs τs).comp (rename i) = τs i := by
  funext v
  simp [Subst.comp, rename, Tm.subst, proofSubst, Nat.unpair_pair]

/-- A proof yields a unifier of its skeleton constraints, namely `proofSubst`. -/
theorem unifies_of_proves {H : HilbertSystem} {S : List Just} {fs : Nat → Tm} {τs : Nat → Subst}
    {φ : Tm} (hφ : φ.Ground) (hp : Proves H S fs τs φ) :
    Unifies (proofSubst fs τs) (skelEqns H S φ) := by
  intro e he
  rcases mem_skelEqns.mp he with rfl | ⟨i, hi, hei⟩
  · show (lv (S.length - 1)).subst (proofSubst fs τs) = φ.subst (proofSubst fs τs)
    rw [proofSubst_lv, Tm.subst_ground hφ, hp.concl]
  · have hv := hp.valid i hi
    revert hei hv
    cases jAt S i with
    | ax k =>
      intro hei hv
      simp only [lineEqns, List.mem_singleton] at hei
      subst hei
      show (lv i).subst (proofSubst fs τs) = ((H.axm k).subst (rename i)).subst (proofSubst fs τs)
      rw [proofSubst_lv, Tm.subst_subst, proofSubst_rename, hv.2]
    | mp a b =>
      intro hei hv
      simp only [lineEqns, List.mem_singleton] at hei
      subst hei
      show (lv b).subst (proofSubst fs τs) = (H.imp (lv a) (lv i)).subst (proofSubst fs τs)
      simp only [HilbertSystem.imp, Tm.subst]
      rw [proofSubst_lv, proofSubst_lv, proofSubst_lv, hv.2.2]
      rfl

/-- A unifier of the skeleton constraints of a well-formed nonempty skeleton yields a proof: the
lines are the images of the line variables. -/
theorem proves_of_unifies {H : HilbertSystem} {S : List Just} {φ : Tm} (hφ : φ.Ground)
    (hne : S ≠ []) (hwf : SkelWF H S) {σ : Subst} (hσ : Unifies σ (skelEqns H S φ)) :
    Proves H S (fun i => (lv i).subst σ) (fun i => σ.comp (rename i)) φ := by
  refine ⟨hne, fun i hi => ?_, ?_⟩
  · have hw := hwf i hi
    have hmem : ∀ e ∈ lineEqns H i (jAt S i), e.1.subst σ = e.2.subst σ :=
      fun e he => hσ e (mem_skelEqns.mpr (Or.inr ⟨i, hi, he⟩))
    revert hw hmem
    cases jAt S i with
    | ax k =>
      intro hw hmem
      refine ⟨hw, ?_⟩
      have h1 : (lv i).subst σ = ((H.axm k).subst (rename i)).subst σ :=
        hmem _ (List.mem_singleton_self _)
      show (lv i).subst σ = (H.axm k).subst (σ.comp (rename i))
      rw [h1, Tm.subst_subst]
    | mp a b =>
      intro hw hmem
      refine ⟨hw.1, hw.2, ?_⟩
      have h1 : (lv b).subst σ = (H.imp (lv a) (lv i)).subst σ :=
        hmem _ (List.mem_singleton_self _)
      show (lv b).subst σ = H.imp ((lv a).subst σ) ((lv i).subst σ)
      rw [h1]
      rfl
  · have h1 : (lv (S.length - 1)).subst σ = φ.subst σ := hσ _ (mem_skelEqns.mpr (Or.inl rfl))
    show (lv (S.length - 1)).subst σ = φ
    rw [h1, Tm.subst_ground hφ]

/-- **Skeleton characterization (Krajíček–Pudlák, Buss):** a ground formula `φ` has a proof with
skeleton `S` iff `S` is a nonempty well-formed skeleton whose constraints are unifiable. -/
theorem provableWith_iff (H : HilbertSystem) (S : List Just) {φ : Tm} (hφ : φ.Ground) :
    ProvableWith H S φ ↔ S ≠ [] ∧ SkelWF H S ∧ ∃ σ : Subst, Unifies σ (skelEqns H S φ) := by
  constructor
  · rintro ⟨fs, τs, hp⟩
    refine ⟨hp.ne, fun i hi => ?_, proofSubst fs τs, unifies_of_proves hφ hp⟩
    have hv := hp.valid i hi
    revert hv
    cases jAt S i with
    | ax k => exact fun hv => hv.1
    | mp a b => exact fun hv => ⟨hv.1, hv.2.1⟩
  · rintro ⟨hne, hwf, σ, hσ⟩
    exact ⟨_, _, proves_of_unifies hφ hne hwf hσ⟩

/-- Provability with a given skeleton is decided by running unification on its constraints. -/
theorem provableWith_iff_unify (H : HilbertSystem) (S : List Just) {φ : Tm} (hφ : φ.Ground) :
    ProvableWith H S φ ↔ S ≠ [] ∧ SkelWF H S ∧ (unify (skelEqns H S φ)).isSome = true := by
  rw [provableWith_iff H S hφ, unify_isSome_iff]

/-- **Most general proof for a skeleton:** the most general unifier `μ` of the skeleton
constraints yields a proof with skeleton `S`, and every proof with that skeleton is a
substitution instance of it, line by line. -/
theorem mgu_proof (H : HilbertSystem) (S : List Just) {φ : Tm} (hφ : φ.Ground) {μ : Subst}
    (hμ : unify (skelEqns H S φ) = some μ) (hne : S ≠ []) (hwf : SkelWF H S) :
    Proves H S (fun i => (lv i).subst μ) (fun i => μ.comp (rename i)) φ ∧
      ∀ (fs : Nat → Tm) (τs : Nat → Subst), Proves H S fs τs φ →
        ∀ i, fs i = ((lv i).subst μ).subst (proofSubst fs τs) := by
  refine ⟨proves_of_unifies hφ hne hwf (unify_sound _ μ hμ), fun fs τs hp i => ?_⟩
  rw [(unify_most_general hμ (unifies_of_proves hφ hp)).2, proofSubst_lv]

/-! ## Section 5: Decidability of `k`-line provability -/

/-- Decode a number below `n + k * k` into a justification: `c < n` is the axiom `c`, otherwise
`n + a * k + b` is modus ponens from lines `a` and `b`. -/
def decodeJ (n k c : Nat) : Just :=
  if c < n then .ax c else .mp ((c - n) / k) ((c - n) % k)

/-- Encode a justification as a number (inverse of `decodeJ` on well-formed justifications). -/
def encodeJ (n k : Nat) : Just → Nat
  | .ax j => j
  | .mp a b => n + a * k + b

/-- Encoding a well-formed justification of a line below `k` stays below `n + k * k` and decodes
back to the same justification. -/
theorem decode_encode {H : HilbertSystem} {k i : Nat} (hi : i < k) {j : Just} (hj : JustWF H i j) :
    encodeJ H.axioms.length k j < H.axioms.length + k * k ∧
      decodeJ H.axioms.length k (encodeJ H.axioms.length k j) = j := by
  cases j with
  | ax c =>
    simp only [JustWF] at hj
    refine ⟨by simp only [encodeJ]; omega, ?_⟩
    simp [decodeJ, encodeJ, hj]
  | mp a b =>
    simp only [JustWF] at hj
    have hk : 0 < k := by omega
    have hab : a * k + b < k * k := by
      have h1 : a * k + b < (a + 1) * k := by rw [Nat.succ_mul]; omega
      have h2 : (a + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      omega
    refine ⟨by simp only [encodeJ]; omega, ?_⟩
    have hnlt : ¬ (H.axioms.length + a * k + b < H.axioms.length) := by omega
    have hsub : H.axioms.length + a * k + b - H.axioms.length = b + a * k := by omega
    simp only [decodeJ, encodeJ, hnlt, ite_false, hsub, Just.mp.injEq]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The skeleton described by a code assigning a number to each of the `k` lines. -/
def skelOfCode (H : HilbertSystem) (k : Nat) (c : Fin k → Fin (H.axioms.length + k * k)) :
    List Just :=
  List.ofFn (fun i => decodeJ H.axioms.length k (c i))

/-- The skeleton described by a code has `k` lines. -/
theorem skelOfCode_length (H : HilbertSystem) (k : Nat) (c : Fin k → Fin (H.axioms.length + k * k)) :
    (skelOfCode H k c).length = k := by
  simp [skelOfCode]

/-- The test run on a code: the skeleton is nonempty, well formed, and its constraints unify. -/
def codeTest (H : HilbertSystem) (k : Nat) (φ : Tm) (c : Fin k → Fin (H.axioms.length + k * k)) :
    Prop :=
  skelOfCode H k c ≠ [] ∧ SkelWF H (skelOfCode H k c) ∧
    (unify (skelEqns H (skelOfCode H k c) φ)).isSome = true

/-- The code test is decidable. -/
instance instDecidableCodeTest (H : HilbertSystem) (k : Nat) (φ : Tm) :
    DecidablePred (codeTest H k φ) := fun _ => by
  unfold codeTest
  infer_instance

/-- **Decision procedure for `k`-line provability:** enumerate all skeleton codes and run
unification on the constraints of each. -/
def decideKLine (H : HilbertSystem) (k : Nat) (φ : Tm) : Bool :=
  decide (∃ c : Fin k → Fin (H.axioms.length + k * k), codeTest H k φ c)

/-- Every well-formed skeleton of length `k` is described by some code. -/
theorem exists_code_of_wf {H : HilbertSystem} {S : List Just} {k : Nat} (hlen : S.length = k)
    (hwf : SkelWF H S) : ∃ c : Fin k → Fin (H.axioms.length + k * k), skelOfCode H k c = S := by
  subst hlen
  refine ⟨fun i => ⟨encodeJ H.axioms.length S.length (jAt S i),
    (decode_encode i.2 (hwf i i.2)).1⟩, ?_⟩
  apply List.ext_getElem (by simp [skelOfCode])
  intro i h1 h2
  simp only [skelOfCode, List.getElem_ofFn]
  rw [(decode_encode h2 (hwf i h2)).2]
  simp [jAt, List.getElem?_eq_getElem h2]

/-- **Correctness of the decision procedure:** for ground `φ`, `decideKLine` returns `true`
exactly when `φ` has a proof with exactly `k` lines. -/
theorem kLineProvable_iff_decide (H : HilbertSystem) (k : Nat) {φ : Tm} (hφ : φ.Ground) :
    KLineProvable H k φ ↔ decideKLine H k φ = true := by
  unfold decideKLine
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨S, hlen, hp⟩
    obtain ⟨hne, hwf, hu⟩ := (provableWith_iff_unify H S hφ).mp hp
    obtain ⟨c, hc⟩ := exists_code_of_wf hlen hwf
    exact ⟨c, by rw [codeTest, hc]; exact ⟨hne, hwf, hu⟩⟩
  · rintro ⟨c, hc⟩
    exact ⟨skelOfCode H k c, skelOfCode_length H k c, (provableWith_iff_unify H _ hφ).mpr hc⟩

/-- **Buss/Krajíček–Pudlák decidability of `k`-line provability:** for every schematic Hilbert
system, every number of lines `k`, and every ground formula `φ`, `k`-line provability of `φ` is
decidable (by a computable procedure built on unification). -/
def kLineDecidable (H : HilbertSystem) (k : Nat) {φ : Tm} (hφ : φ.Ground) :
    Decidable (KLineProvable H k φ) :=
  decidable_of_iff _ (kLineProvable_iff_decide H k hφ).symm

/-- Decision procedure for provability within at most `n` lines. -/
def decideLinesLe (H : HilbertSystem) (n : Nat) (φ : Tm) : Bool :=
  (List.range (n + 1)).any (fun k => decideKLine H k φ)

/-- Correctness of the bounded-lines decision procedure for ground formulas. -/
theorem linesLe_iff_decide (H : HilbertSystem) (n : Nat) {φ : Tm} (hφ : φ.Ground) :
    (∃ k, k ≤ n ∧ KLineProvable H k φ) ↔ decideLinesLe H n φ = true := by
  unfold decideLinesLe
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hp⟩
    exact ⟨k, List.mem_range.mpr (by omega), (kLineProvable_iff_decide H k hφ).mp hp⟩
  · rintro ⟨k, hk, hd⟩
    exact ⟨k, by have := List.mem_range.mp hk; omega, (kLineProvable_iff_decide H k hφ).mpr hd⟩

/-! ## Section 6: The Łukasiewicz system and the exponential line/symbol gap -/

/-- Implication `a → b` (function symbol `0`). -/
def I (a b : Tm) : Tm := Tm.node 0 a b

/-- Negation `¬ a` (function symbol `1`, second argument a dummy constant). -/
def N (a : Tm) : Tm := Tm.node 1 a (Tm.leaf 0)

/-- Axiom schema `K`: `X → (Y → X)`. -/
def axK : Tm := I (Tm.var 0) (I (Tm.var 1) (Tm.var 0))

/-- Axiom schema `S`: `(X → (Y → Z)) → ((X → Y) → (X → Z))`. -/
def axS : Tm :=
  I (I (Tm.var 0) (I (Tm.var 1) (Tm.var 2))) (I (I (Tm.var 0) (Tm.var 1)) (I (Tm.var 0) (Tm.var 2)))

/-- Axiom schema of contraposition: `(¬X → ¬Y) → (Y → X)`. -/
def axC : Tm := I (I (N (Tm.var 0)) (N (Tm.var 1))) (I (Tm.var 1) (Tm.var 0))

/-- The Łukasiewicz–Frege Hilbert system with schemas `K`, `S`, contraposition, and modus
ponens: a complete Frege system for implicational-negational propositional logic. -/
def luk : HilbertSystem := ⟨[axK, axS, axC], 0⟩

/-- Boolean evaluation of a term: constants are propositional atoms valued by `v`, metavariables
are valued by `w`, symbol `0` is implication, symbol `1` negation of the first argument. -/
def Tm.eval (v w : Nat → Bool) : Tm → Bool
  | var x => w x
  | leaf c => v c
  | node f a b => if f = 0 then (!a.eval v w || b.eval v w) else if f = 1 then !a.eval v w else false

/-- A term is a tautology when it evaluates to `true` under every valuation. -/
def Taut (φ : Tm) : Prop := ∀ v w : Nat → Bool, φ.eval v w = true

/-- Evaluation of a substitution instance. -/
theorem eval_subst (v w : Nat → Bool) (τ : Subst) (t : Tm) :
    (t.subst τ).eval v w = t.eval v (fun x => (τ x).eval v w) := by
  induction t with
  | var x => rfl
  | leaf c => rfl
  | node f l r ihl ihr => simp only [Tm.subst, Tm.eval, ihl, ihr]

/-- Evaluation of an implication. -/
theorem eval_I (v w : Nat → Bool) (a b : Tm) : (I a b).eval v w = (!a.eval v w || b.eval v w) := by
  simp [I, Tm.eval]

/-- Evaluation of a negation. -/
theorem eval_N (v w : Nat → Bool) (a : Tm) : (N a).eval v w = !a.eval v w := by
  simp [N, Tm.eval]

/-- The axiom schemas of `luk` are valid under every valuation of their metavariables. -/
theorem luk_axm_valid {k : Nat} (hk : k < luk.axioms.length) (v w : Nat → Bool) :
    (luk.axm k).eval v w = true := by
  have hk3 : k < 3 := hk
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · show axK.eval v w = true
    simp only [axK, eval_I, Tm.eval]
    cases w 0 <;> cases w 1 <;> rfl
  · show axS.eval v w = true
    simp only [axS, eval_I, Tm.eval]
    cases w 0 <;> cases w 1 <;> cases w 2 <;> rfl
  · show axC.eval v w = true
    simp only [axC, eval_I, eval_N, Tm.eval]
    cases w 0 <;> cases w 1 <;> rfl

/-- **Soundness of `luk`:** every line of a proof is a tautology. -/
theorem luk_lines_taut {S : List Just} {fs : Nat → Tm} {τs : Nat → Subst}
    (hv : ∀ i, i < S.length → LineValid luk fs τs i (jAt S i)) :
    ∀ i, i < S.length → Taut (fs i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hvi := hv i hi
    revert hvi
    cases jAt S i with
    | ax k =>
      rintro ⟨hk, he⟩ v w
      rw [he, eval_subst]
      exact luk_axm_valid hk v _
    | mp a b =>
      rintro ⟨ha, hb, he⟩ v w
      have h1 := ih a ha (by omega) v w
      have h2 := ih b hb (by omega) v w
      rw [he] at h2
      have h2' : (!(fs a).eval v w || (fs i).eval v w) = true := h2
      rw [h1] at h2'
      simpa using h2'

/-- **Soundness of `luk`:** every provable formula is a tautology. -/
theorem luk_sound {S : List Just} {fs : Nat → Tm} {τs : Nat → Subst} {φ : Tm}
    (h : Proves luk S fs τs φ) : Taut φ := by
  rw [← h.concl]
  have : S.length ≠ 0 := fun h0 => h.ne (List.length_eq_zero_iff.mp h0)
  exact luk_lines_taut h.valid _ (by omega)

/-- The propositional atom `p`. -/
def p0 : Tm := Tm.leaf 0

/-- The doubling tautologies: `dbl 0 = p → p` and `dbl (n + 1) = dbl n → dbl n`. -/
def dbl : Nat → Tm
  | 0 => I p0 p0
  | n + 1 => I (dbl n) (dbl n)

/-- The doubling tautologies are ground. -/
theorem dbl_ground (n : Nat) : (dbl n).Ground := by
  intro x
  induction n with
  | zero => rfl
  | succ n ih => simp [dbl, I, Tm.occurs, ih]

/-- The doubling tautologies have exponentially many symbols: `3 * 2 ^ n ≤ size (dbl n)`. -/
theorem dbl_size (n : Nat) : 3 * 2 ^ n ≤ (dbl n).size := by
  induction n with
  | zero => simp [dbl, I, p0, Tm.size]
  | succ n ih =>
    simp only [dbl, I, Tm.size, Nat.pow_succ]
    omega

/-- The first five lines of the proof of `p → p`. -/
def dblBase : Nat → Tm
  | 0 => I (I p0 (I (I p0 p0) p0)) (I (I p0 (I p0 p0)) (I p0 p0))
  | 1 => I p0 (I (I p0 p0) p0)
  | 2 => I (I p0 (I p0 p0)) (I p0 p0)
  | 3 => I p0 (I p0 p0)
  | _ => I p0 p0

/-- Justifications of the first five lines of the proof of `p → p`. -/
def dblJBase : Nat → Just
  | 0 => .ax 1
  | 1 => .ax 0
  | 2 => .mp 1 0
  | 3 => .ax 0
  | _ => .mp 3 2

/-- Axiom-instance substitutions of the first five lines. -/
def dblτBase : Nat → Subst
  | 0 => fun v => if v = 1 then I p0 p0 else p0
  | 1 => fun v => if v = 0 then p0 else I p0 p0
  | 3 => fun _ => p0
  | _ => Tm.var

/-- Lines of the proof of `dbl n`: five lines proving `p → p`, then two lines per doubling. -/
def dblFs (i : Nat) : Tm :=
  if i < 5 then dblBase i
  else if (i - 5) % 2 = 0 then I (dbl ((i - 5) / 2)) (I (dbl ((i - 5) / 2)) (dbl ((i - 5) / 2)))
  else dbl ((i - 5) / 2 + 1)

/-- Justifications of the proof of `dbl n`. -/
def dblJ (i : Nat) : Just :=
  if i < 5 then dblJBase i else if (i - 5) % 2 = 0 then .ax 0 else .mp (i - 2) (i - 1)

/-- Axiom-instance substitutions of the proof of `dbl n`. -/
def dblτ (i : Nat) : Subst :=
  if i < 5 then dblτBase i else fun _ => dbl ((i - 5) / 2)

/-- The skeleton of the `(5 + 2n)`-line proof of `dbl n`. -/
def dblSkel (n : Nat) : List Just := (List.range (5 + 2 * n)).map dblJ

/-- Line `5 + 2j`: the `K` instance `dbl j → (dbl j → dbl j)`. -/
theorem dblFs_even (j : Nat) : dblFs (5 + 2 * j) = I (dbl j) (I (dbl j) (dbl j)) := by
  have h1 : ¬ (5 + 2 * j < 5) := by omega
  have h2 : (5 + 2 * j - 5) % 2 = 0 := by omega
  have h3 : (5 + 2 * j - 5) / 2 = j := by omega
  simp only [dblFs, h1, h2, h3, ite_false, ite_true]

/-- Line `6 + 2j`: the doubling `dbl (j + 1)`. -/
theorem dblFs_odd (j : Nat) : dblFs (6 + 2 * j) = dbl (j + 1) := by
  have h1 : ¬ (6 + 2 * j < 5) := by omega
  have h2 : ¬ ((6 + 2 * j - 5) % 2 = 0) := by omega
  have h3 : (6 + 2 * j - 5) / 2 = j := by omega
  simp only [dblFs, h1, h2, h3, ite_false]

/-- Line `4 + 2j` is `dbl j`. -/
theorem dblFs_four (j : Nat) : dblFs (4 + 2 * j) = dbl j := by
  cases j with
  | zero => rfl
  | succ j =>
    have : 4 + 2 * (j + 1) = 6 + 2 * j := by omega
    rw [this, dblFs_odd]

/-- Justification of line `5 + 2j`. -/
theorem dblJ_even (j : Nat) : dblJ (5 + 2 * j) = .ax 0 := by
  have h1 : ¬ (5 + 2 * j < 5) := by omega
  have h2 : (5 + 2 * j - 5) % 2 = 0 := by omega
  simp only [dblJ, h1, h2, ite_false, ite_true]

/-- Justification of line `6 + 2j`. -/
theorem dblJ_odd (j : Nat) : dblJ (6 + 2 * j) = .mp (4 + 2 * j) (5 + 2 * j) := by
  have h1 : ¬ (6 + 2 * j < 5) := by omega
  have h2 : ¬ ((6 + 2 * j - 5) % 2 = 0) := by omega
  have h3 : 6 + 2 * j - 2 = 4 + 2 * j := by omega
  have h4 : 6 + 2 * j - 1 = 5 + 2 * j := by omega
  simp only [dblJ, h1, h2, h3, h4, ite_false]

/-- Substitution of line `5 + 2j`. -/
theorem dblτ_even (j : Nat) : dblτ (5 + 2 * j) = fun _ => dbl j := by
  have h1 : ¬ (5 + 2 * j < 5) := by omega
  have h3 : (5 + 2 * j - 5) / 2 = j := by omega
  simp only [dblτ, h1, h3, ite_false]

/-- Justifications of the skeleton `dblSkel n`. -/
theorem jAt_dblSkel {n i : Nat} (hi : i < 5 + 2 * n) : jAt (dblSkel n) i = dblJ i := by
  simp [jAt, dblSkel, List.getElem?_range hi]

/-- Every line of the proof of `dbl n` is valid in `luk`. -/
theorem dbl_lineValid (i : Nat) : LineValid luk dblFs dblτ i (dblJ i) := by
  by_cases hi : i < 5
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, rfl⟩
    · exact ⟨by decide, rfl⟩
    · exact ⟨by decide, by decide, rfl⟩
    · exact ⟨by decide, rfl⟩
    · exact ⟨by decide, by decide, rfl⟩
  · obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 5 + 2 * j ∨ i = 6 + 2 * j := ⟨(i - 5) / 2, by omega⟩
    · rw [dblJ_even]
      refine ⟨by decide, ?_⟩
      rw [dblFs_even, dblτ_even]
      rfl
    · rw [dblJ_odd]
      refine ⟨by omega, by omega, ?_⟩
      rw [dblFs_even, dblFs_four, dblFs_odd]
      rfl

/-- The explicit `(5 + 2n)`-line `luk` proof of `dbl n`. -/
theorem dbl_proves (n : Nat) : Proves luk (dblSkel n) dblFs dblτ (dbl n) := by
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    simp [dblSkel] at this
  · have hi' : i < 5 + 2 * n := by simpa [dblSkel] using hi
    rw [jAt_dblSkel hi']
    exact dbl_lineValid i
  · have : (dblSkel n).length - 1 = 4 + 2 * n := by
      simp only [dblSkel, List.length_map, List.length_range]; omega
    rw [this, dblFs_four]

/-- **Exponential separation of lines and symbols (Frege):** the tautologies `dbl n` have
`luk` proofs with exactly `5 + 2n` lines, while every `luk` proof of `dbl n` (with any skeleton)
has at least `3 * 2 ^ n` symbols. -/
theorem luk_exp_gap (n : Nat) :
    KLineProvable luk (5 + 2 * n) (dbl n) ∧ Taut (dbl n) ∧
      ∀ (S : List Just) (fs : Nat → Tm) (τs : Nat → Subst), Proves luk S fs τs (dbl n) →
        3 * 2 ^ n ≤ symLen S fs := by
  refine ⟨⟨dblSkel n, by simp [dblSkel], dblFs, dblτ, dbl_proves n⟩, luk_sound (dbl_proves n),
    fun S fs τs h => Nat.le_trans (dbl_size n) (size_concl_le_symLen h)⟩

/-! ## Section 7: Substitution Frege and the double-exponential line/symbol gap -/

/-- Substitute the formula `ψ` for the propositional atom `leaf p`. -/
def Tm.substAtom : Tm → Nat → Tm → Tm
  | var x, _, _ => var x
  | leaf c, p, ψ => if c = p then ψ else leaf c
  | node f l r, p, ψ => node f (l.substAtom p ψ) (r.substAtom p ψ)

/-- Justifications of Substitution Frege lines: a Hilbert justification, or the substitution of
the formula `ψ` for the atom `p` in an earlier line `a`. -/
inductive SFJust where
  | hil : Just → SFJust
  | sub : Nat → Nat → Tm → SFJust

/-- The justification at position `i` of a Substitution Frege skeleton. -/
def sfAt (S : List SFJust) (i : Nat) : SFJust := S.getD i (.hil (.ax 0))

/-- Validity of a Substitution Frege line. -/
def SFLineValid (H : HilbertSystem) (fs : Nat → Tm) (τs : Nat → Subst) (i : Nat) : SFJust → Prop
  | .hil j => LineValid H fs τs i j
  | .sub a p ψ => a < i ∧ fs i = (fs a).substAtom p ψ

/-- A Substitution Frege proof of `φ`. -/
structure SFProves (H : HilbertSystem) (S : List SFJust) (fs : Nat → Tm) (τs : Nat → Subst)
    (φ : Tm) : Prop where
  -- The proof has at least one line.
  ne : S ≠ []
  -- Every line is valid.
  valid : ∀ i, i < S.length → SFLineValid H fs τs i (sfAt S i)
  -- The last line is the conclusion.
  concl : fs (S.length - 1) = φ

/-- Evaluation after substituting for an atom. -/
theorem eval_substAtom (v w : Nat → Bool) (p : Nat) (ψ t : Tm) :
    (t.substAtom p ψ).eval v w = t.eval (fun c => if c = p then ψ.eval v w else v c) w := by
  induction t with
  | var x => rfl
  | leaf c =>
    by_cases hc : c = p
    · simp [Tm.substAtom, Tm.eval, hc]
    · simp [Tm.substAtom, Tm.eval, hc]
  | node f l r ihl ihr => simp only [Tm.substAtom, Tm.eval, ihl, ihr]

/-- Substitution for an atom preserves tautologies. -/
theorem taut_substAtom {t : Tm} (ht : Taut t) (p : Nat) (ψ : Tm) : Taut (t.substAtom p ψ) := by
  intro v w
  rw [eval_substAtom]
  exact ht _ w

/-- **Soundness of Substitution Frege over `luk`:** every provable formula is a tautology. -/
theorem sfLuk_sound {S : List SFJust} {fs : Nat → Tm} {τs : Nat → Subst} {φ : Tm}
    (h : SFProves luk S fs τs φ) : Taut φ := by
  have key : ∀ i, i < S.length → Taut (fs i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hvi := h.valid i hi
      revert hvi
      cases sfAt S i with
      | hil j =>
        cases j with
        | ax k =>
          rintro ⟨hk, he⟩ v w
          rw [he, eval_subst]
          exact luk_axm_valid hk v _
        | mp a b =>
          rintro ⟨ha, hb, he⟩ v w
          have h1 := ih a ha (by omega) v w
          have h2 := ih b hb (by omega) v w
          rw [he] at h2
          have h2' : (!(fs a).eval v w || (fs i).eval v w) = true := h2
          rw [h1] at h2'
          simpa using h2'
      | sub a p ψ =>
        rintro ⟨ha, he⟩
        rw [he]
        exact taut_substAtom (ih a ha (by omega)) p ψ
  rw [← h.concl]
  have : S.length ≠ 0 := fun h0 => h.ne (List.length_eq_zero_iff.mp h0)
  exact key _ (by omega)

/-- Number of occurrences of the atom `p` (`leaf 0`) in a term. -/
def occ : Tm → Nat
  | Tm.var _ => 0
  | Tm.leaf c => if c = 0 then 1 else 0
  | Tm.node _ l r => occ l + occ r

/-- Occurrences are bounded by size. -/
theorem occ_le_size (t : Tm) : occ t ≤ t.size := by
  induction t with
  | var x => simp [occ, Tm.size]
  | leaf c =>
    by_cases hc : c = 0
    · simp [occ, Tm.size, hc]
    · simp [occ, Tm.size, hc]
  | node f l r ihl ihr => simp only [occ, Tm.size]; omega

/-- Substituting `ψ` for `p` multiplies the number of occurrences of `p`. -/
theorem occ_substAtom (ψ t : Tm) : occ (t.substAtom 0 ψ) = occ t * occ ψ := by
  induction t with
  | var x => simp [occ, Tm.substAtom]
  | leaf c =>
    by_cases hc : c = 0
    · simp [occ, Tm.substAtom, hc]
    · simp [occ, Tm.substAtom, hc]
  | node f l r ihl ihr => simp only [Tm.substAtom, occ, ihl, ihr, Nat.add_mul]

/-- The squaring tautologies: `sq 0 = dbl 1` and `sq (j + 1) = sq j [p := sq j]`. -/
def sq : Nat → Tm
  | 0 => dbl 1
  | j + 1 => (sq j).substAtom 0 (sq j)

/-- The atom `p` occurs `2 ^ (2 ^ (j + 1))` times in `sq j`. -/
theorem occ_sq (j : Nat) : occ (sq j) = 2 ^ (2 ^ (j + 1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [sq, occ_substAtom, ih, ← Nat.pow_add, ← Nat.two_mul, Nat.pow_succ 2 (j + 1), Nat.mul_comm]

/-- The squaring tautologies have doubly exponentially many symbols. -/
theorem sq_size (j : Nat) : 2 ^ (2 ^ (j + 1)) ≤ (sq j).size := by
  rw [← occ_sq]
  exact occ_le_size _

/-- Lines of the Substitution Frege proof of `sq m`: the seven-line proof of `dbl 1`, then one
substitution line per squaring. -/
def sqFs (i : Nat) : Tm := if i < 7 then dblFs i else sq (i - 6)

/-- Justifications of the Substitution Frege proof of `sq m`. -/
def sqJ (i : Nat) : SFJust := if i < 7 then .hil (dblJ i) else .sub (i - 1) 0 (sq (i - 7))

/-- The skeleton of the `(7 + m)`-line Substitution Frege proof of `sq m`. -/
def sqSkel (m : Nat) : List SFJust := (List.range (7 + m)).map sqJ

/-- Line `6 + j` of the proof is `sq j`. -/
theorem sqFs_six (j : Nat) : sqFs (6 + j) = sq j := by
  cases j with
  | zero => rfl
  | succ j =>
    have h1 : ¬ (6 + (j + 1) < 7) := by omega
    have h2 : 6 + (j + 1) - 6 = j + 1 := by omega
    simp only [sqFs, h1, h2, ite_false]

/-- Line validity only depends on the formulas of the current and earlier lines. -/
theorem lineValid_congr {H : HilbertSystem} {fs gs : Nat → Tm} {τs : Nat → Subst} {i : Nat}
    {j : Just} (hfg : ∀ m, m ≤ i → fs m = gs m) (h : LineValid H fs τs i j) :
    LineValid H gs τs i j := by
  cases j with
  | ax k => exact ⟨h.1, by rw [← hfg i (Nat.le_refl i)]; exact h.2⟩
  | mp a b =>
    obtain ⟨ha, hb, he⟩ := h
    refine ⟨ha, hb, ?_⟩
    rw [← hfg a (by omega), ← hfg b (by omega), ← hfg i (Nat.le_refl i)]
    exact he

/-- The explicit `(7 + m)`-line Substitution Frege proof of `sq m` over `luk`. -/
theorem sq_proves (m : Nat) : SFProves luk (sqSkel m) sqFs dblτ (sq m) := by
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    simp [sqSkel] at this
  · have hi' : i < 7 + m := by simpa [sqSkel] using hi
    have hat : sfAt (sqSkel m) i = sqJ i := by
      simp [sfAt, sqSkel, List.getElem?_range hi']
    rw [hat]
    by_cases h7 : i < 7
    · simp only [sqJ, h7, ite_true, SFLineValid]
      refine lineValid_congr (fun k hk => ?_) (dbl_lineValid i)
      have : k < 7 := by omega
      simp [sqFs, this]
    · obtain ⟨j, rfl⟩ : ∃ j, i = 7 + j := ⟨i - 7, by omega⟩
      have h1 : 7 + j - 1 = 6 + j := by omega
      have h2 : 7 + j - 7 = j := by omega
      simp only [sqJ, h7, ite_false, SFLineValid, h1, h2]
      refine ⟨by omega, ?_⟩
      have h3 : 7 + j = 6 + (j + 1) := by omega
      rw [h3, sqFs_six, sqFs_six]
      rfl
  · have : (sqSkel m).length - 1 = 6 + m := by
      simp only [sqSkel, List.length_map, List.length_range]; omega
    rw [this, sqFs_six]

/-- **Double-exponential separation of lines and symbols (Substitution Frege):** the
tautologies `sq m` have Substitution Frege proofs over `luk` with exactly `7 + m` lines, while
every such proof of `sq m` has at least `2 ^ (2 ^ (m + 1))` symbols. -/
theorem sf_double_exp_gap (m : Nat) :
    (∃ (S : List SFJust) (fs : Nat → Tm) (τs : Nat → Subst),
      S.length = 7 + m ∧ SFProves luk S fs τs (sq m)) ∧ Taut (sq m) ∧
      ∀ (S : List SFJust) (fs : Nat → Tm) (τs : Nat → Subst), SFProves luk S fs τs (sq m) →
        2 ^ (2 ^ (m + 1)) ≤ symLen S fs := by
  refine ⟨⟨sqSkel m, sqFs, dblτ, by simp [sqSkel], sq_proves m⟩, sfLuk_sound (sq_proves m),
    fun S fs τs h => ?_⟩
  have hne : S.length ≠ 0 := fun h0 => h.ne (List.length_eq_zero_iff.mp h0)
  have := size_line_le_symLen S fs (i := S.length - 1) (by omega)
  rw [h.concl] at this
  exact Nat.le_trans (sq_size m) this

end PNP.GodelProofLengthAndSkeletonCore

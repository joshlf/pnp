/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Semiring
import Mathlib.Algebra.FreeMonoid.Basic
import PNP.CarninoL14WeightedTwoWayCore

/-!
# Slice Automaton and Unambiguous 2WA → 1WA Reduction (Carnino & Lombardy 2014, Section 3)

Formalizes Section 3 of Vincent Carnino and Sylvain Lombardy, *"On Determinism and Unambiguity
of Weighted Two-way Automata"*, *AFL 2014* / *EPTCS* 151, pp. 188–200
(`doi:10.4204/EPTCS.151.13`, `arXiv:1405.5602v1`; *IJFCS* 26(8):1127–1146, 2015,
`doi:10.1142/S0129054115400158`).

## Main Components

1. **Border-Crossing Slices (`sliceOfRun`, `signature`):**
   - Repairs Definition 7's off-by-one crossing predicate so border `j ∈ [1; |w| + 1]` records
     `(r = 0 ∧ j = 1) ∨ (0 < r ∧ (i_{r-1}, i_r) ∈ {(j - 1, j), (j, j - 1)})`, proving odd
     slice length (`sliceOfRun_length_odd`) and exact even/odd border decomposition.
2. **Slice Automaton (`thetaAux`, `etaAux`, `sliceInit`, `sliceFinal`, `sliceAutomaton`):**
   - Repairs Equation (3) over arbitrary `[CommSemiring K]` with multiplicative identity `1_K`
     and multiplication `⊗` (replacing the printed tropical `(0_K, +, yv)` typos).
   - Repairs Section 3.1's `T_C` acceptance weight via recursive peeling (`[p] ↦ T(p)`,
     `p :: q :: s' ↦ E(p, ⊣, -1, q) ⊗ T_C(s')` with `δ(p) = -1`), handling both `w = []` and
     non-unit final slices.
   - Proves **Proposition 3** (`sliceAutomaton_run_equiv`): exact weight-preserving bijection
     between computations of any `δ`-local 2WA and computations of its slice automaton.
3. **Reduced-Run Finite 1WA (`finiteSliceAuto`, `Proposition 4`) & `U2WA → U1WA` (`Proposition 5`):**
   - Repairs **Proposition 4** by adding the local parity-disjointness guard
     `List.Disjoint (evenElts u) (oddElts v)` alongside `u, v ∈ V`, restoring an exact iff
     bijection between reduced runs of any `δ`-local 2WA and runs of the finite 1WA
     `finiteSliceAuto A`.
   - Proves **Proposition 5** (`prop5_u2wa_to_u1wa`): over any commutative semiring `K`, every
     unambiguous two-way `K`-automaton is equivalent to an unambiguous finite one-way
     `K`-automaton.
4. **Non-Commutative Separation Witness (Section 3.2):**
   - Formalizes the semiring of languages `LangSemiring` over `{x, y}` and constructs a
     deterministic 2WA realizing `a^n ↦ {x^n y^n}`, proving by pumping that no finite 1WA over
     `LangSemiring` realizes `a^n ↦ {x^n y^n}`.
5. **Witnesses:** Example 4 (`ex4_signature`), the published Definition 7 mismatch (`NC4`), the
   empty-word bounce (`[E2]`, `[E3]`, `[E5]`), and the published Proposition 4 counterexample
   (`NC15`, `[E9]`).
-/

set_option autoImplicit false

namespace PNP.CarninoL14

open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Border-Crossing Slices and Parity Decomposition -/

/-- Auxiliary border-crossing scanner for border `j ≥ 1`. Given previous cell `none` (before
step `0`) or `some prevPos` and a remaining configuration list `cs`, extracts all states entering
cell `j` from `j - 1` (including step `0` when `j = 1`) or entering `j - 1` from `j`. -/
def sliceAux {Q : Type} (j : ℕ) : Option ℕ → List (Q × ℕ) → List Q
  | _, [] => []
  | none, (p, i) :: cs =>
      if j = 1 then p :: sliceAux j (some i) cs else sliceAux j (some i) cs
  | some prevPos, (p, i) :: cs =>
      if (prevPos + 1 = j ∧ i = j) ∨ (prevPos = j ∧ i + 1 = j) then
        p :: sliceAux j (some i) cs
      else
        sliceAux j (some i) cs

/-- The `j`-th slice (`1 ≤ j ≤ w.length + 1`) of a two-way run `ρ` (repaired Definition 7). -/
def sliceOfRun {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}
    (ρ : TwoWayRun A w) (j : ℕ) : List Q :=
  sliceAux j none ρ.configs

/-- The signature `S(ρ)` of `ρ`: the sequence of slices at borders `1 .. w.length + 1`. -/
def signature {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}
    (ρ : TwoWayRun A w) : Fin (w.length + 1) → List Q :=
  fun m => sliceOfRun ρ (m.val + 1)

/-- One-step unfolding of `sliceAux` at `none` when `j = 1`. -/
private theorem sliceAux_cons_none_pos {Q : Type} {j : ℕ} (h : j = 1) (p : Q) (i : ℕ)
    (cs : List (Q × ℕ)) :
    sliceAux j none ((p, i) :: cs) = p :: sliceAux j (some i) cs := by
  simp [sliceAux, h]

/-- One-step unfolding of `sliceAux` at `none` when `j ≠ 1`. -/
private theorem sliceAux_cons_none_neg {Q : Type} {j : ℕ} (h : j ≠ 1) (p : Q) (i : ℕ)
    (cs : List (Q × ℕ)) :
    sliceAux j none ((p, i) :: cs) = sliceAux j (some i) cs := by
  simp [sliceAux, h]

/-- One-step unfolding of `sliceAux` at `some prev` on a crossing step. -/
private theorem sliceAux_cons_some_pos {Q : Type} {j prev i : ℕ} (p : Q) (cs : List (Q × ℕ))
    (h : (prev + 1 = j ∧ i = j) ∨ (prev = j ∧ i + 1 = j)) :
    sliceAux j (some prev) ((p, i) :: cs) = p :: sliceAux j (some i) cs := by
  simp [sliceAux, h]

/-- One-step unfolding of `sliceAux` at `some prev` on a non-crossing step. -/
private theorem sliceAux_cons_some_neg {Q : Type} {j prev i : ℕ} (p : Q) (cs : List (Q × ℕ))
    (h : ¬ ((prev + 1 = j ∧ i = j) ∨ (prev = j ∧ i + 1 = j))) :
    sliceAux j (some prev) ((p, i) :: cs) = sliceAux j (some i) cs := by
  simp [sliceAux, h]

/-- `sliceAux` distributes over appending a nonempty prefix `xs` and suffix `ys`. -/
theorem sliceAux_append {Q : Type} (j : ℕ) (p₀ : Option ℕ)
    (xs : List (Q × ℕ)) (hxs : xs ≠ []) (ys : List (Q × ℕ)) :
    sliceAux j p₀ (xs ++ ys) =
      sliceAux j p₀ xs ++ sliceAux j (some (xs.getLast hxs).2) ys := by
  induction xs generalizing p₀ with
  | nil => exact absurd rfl hxs
  | cons c rest ih =>
      cases rest with
      | nil =>
          cases p₀ with
          | none =>
              by_cases hj : j = 1 <;> simp [sliceAux, hj]
          | some prev =>
              by_cases hcond : (prev + 1 = j ∧ c.2 = j) ∨ (prev = j ∧ c.2 + 1 = j) <;>
                simp [sliceAux, hcond]
      | cons c₂ rest' =>
          have hne : c₂ :: rest' ≠ [] := List.cons_ne_nil c₂ rest'
          have ih'' : sliceAux j (some c.2) (c₂ :: (rest' ++ ys)) =
              sliceAux j (some c.2) (c₂ :: rest') ++
                sliceAux j (some ((c₂ :: rest').getLast hne).2) ys := ih (some c.2) hne
          have hgl : (c :: c₂ :: rest').getLast hxs = (c₂ :: rest').getLast hne :=
            List.getLast_cons hne
          change sliceAux j p₀ (c :: (c₂ :: (rest' ++ ys))) =
            sliceAux j p₀ (c :: (c₂ :: rest')) ++
              sliceAux j (some ((c :: c₂ :: rest').getLast hxs).2) ys
          rw [hgl]
          cases p₀ with
          | none =>
              by_cases hj : j = 1
              · rw [sliceAux_cons_none_pos hj, sliceAux_cons_none_pos hj, List.cons_append, ih'']
              · rw [sliceAux_cons_none_neg hj, sliceAux_cons_none_neg hj, ih'']
          | some prev =>
              by_cases hcond : (prev + 1 = j ∧ c.2 = j) ∨ (prev = j ∧ c.2 + 1 = j)
              · rw [sliceAux_cons_some_pos c.1 _ hcond, sliceAux_cons_some_pos c.1 _ hcond,
                  List.cons_append, ih'']
              · rw [sliceAux_cons_some_neg c.1 _ hcond, sliceAux_cons_some_neg c.1 _ hcond, ih'']

/-- When previous position and all visited cells are strictly below `b + 1`, `sliceAux (b + 1)`
returns the empty list. -/
theorem sliceAux_eq_nil_of_le {Q : Type} (b : ℕ) :
    ∀ (prev : ℕ) (cs : List (Q × ℕ)),
      prev ≤ b →
      (∀ c ∈ cs, c.2 ≤ b) →
      sliceAux (b + 1) (some prev) cs = [] := by
  intro prev cs hp hcs
  induction cs generalizing prev with
  | nil => rfl
  | cons c rest ih =>
      have hc : c.2 ≤ b := hcs c (by simp)
      have hrest : ∀ c' ∈ rest, c'.2 ≤ b := fun c' hc' => hcs c' (by simp [hc'])
      have hnot : ¬ ((prev + 1 = b + 1 ∧ c.2 = b + 1) ∨ (prev = b + 1 ∧ c.2 + 1 = b + 1)) := by
        omega
      simp only [sliceAux, hnot, ↓reduceIte]
      exact ih c.2 hc hrest

/-- When previous position and all visited cells are at least `j`, `sliceAux j` returns `[]`. -/
theorem sliceAux_eq_nil_of_ge {Q : Type} (j : ℕ) :
    ∀ (prev : ℕ) (cs : List (Q × ℕ)),
      j ≤ prev →
      (∀ c ∈ cs, j ≤ c.2) →
      sliceAux j (some prev) cs = [] := by
  intro prev cs hp hcs
  induction cs generalizing prev with
  | nil => rfl
  | cons c rest ih =>
      have hc : j ≤ c.2 := hcs c (by simp)
      have hrest : ∀ c' ∈ rest, j ≤ c'.2 := fun c' hc' => hcs c' (by simp [hc'])
      have hnot : ¬ ((prev + 1 = j ∧ c.2 = j) ∨ (prev = j ∧ c.2 + 1 = j)) := by
        omega
      simp only [sliceAux, hnot, ↓reduceIte]
      exact ih c.2 hc hrest

/-- Elements at 0-based even indices (`0, 2, 4, ...`) of a list. -/
def evenElts {Q : Type} : List Q → List Q
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evenElts xs

/-- Elements at 0-based odd indices (`1, 3, 5, ...`) of a list. -/
def oddElts {Q : Type} : List Q → List Q
  | [] => []
  | [_] => []
  | _ :: y :: xs => y :: oddElts xs

/-- Joint parity-swapping helper for `evenElts` and `oddElts`. -/
private theorem evenElts_oddElts_cons {Q : Type} :
    ∀ (n : ℕ) (tl : List Q), tl.length = n → ∀ (a : Q),
      evenElts (a :: tl) = a :: oddElts tl ∧ oddElts (a :: tl) = evenElts tl := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro tl hlen a
      rcases tl with _ | ⟨b, _ | ⟨c, tl''⟩⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · have ih' := ih tl''.length (by simp only [← hlen, List.length_cons]; omega) tl'' rfl c
        refine ⟨?_, ?_⟩
        · change a :: evenElts (c :: tl'') = a :: c :: oddElts tl''
          rw [ih'.1]
        · change b :: oddElts (c :: tl'') = evenElts (b :: c :: tl'')
          rw [ih'.2]
          rfl

/-- Helper for `evenElts` of `a :: tl`: swaps parity. -/
@[simp] theorem evenElts_cons {Q : Type} (a : Q) (tl : List Q) :
    evenElts (a :: tl) = a :: oddElts tl :=
  (evenElts_oddElts_cons tl.length tl rfl a).1

/-- Helper for `oddElts` of `a :: tl`: swaps parity. -/
@[simp] theorem oddElts_cons {Q : Type} (a : Q) (tl : List Q) :
    oddElts (a :: tl) = evenElts tl :=
  (evenElts_oddElts_cons tl.length tl rfl a).2

/-- Sum of `evenElts` and `oddElts` lengths equals list length. -/
theorem evenElts_length_add_oddElts_length {Q : Type} (l : List Q) :
    (evenElts l).length + (oddElts l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [evenElts_cons, oddElts_cons, List.length_cons]
      omega

/-- Exact parity tracking for `sliceAux`: when adjacent positions change by at most `1`, the
length parity relative to `j` flips across every crossing of border `j`. -/
theorem sliceAux_parity_tail {Q : Type} (j : ℕ) (_hj : 1 ≤ j) :
    ∀ (prev : ℕ) (cs : List (Q × ℕ)) (hne : cs ≠ []),
      (match cs with
        | [] => True
        | c :: _ => c.2 + 1 = prev ∨ prev + 1 = c.2) →
      (∀ t (ht : t + 1 < cs.length),
        cs[t].2 + 1 = cs[t + 1].2 ∨ cs[t + 1].2 + 1 = cs[t].2) →
      ((prev < j ↔ (cs.getLast hne).2 ≥ j) ↔
        (sliceAux j (some prev) cs).length % 2 = 1) := by
  intro prev cs hne hfirst hadj
  induction cs generalizing prev with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
      have hc_step : c.2 + 1 = prev ∨ prev + 1 = c.2 := hfirst
      cases rest with
      | nil =>
          simp only [List.getLast_singleton]
          by_cases hcross : (prev + 1 = j ∧ c.2 = j) ∨ (prev = j ∧ c.2 + 1 = j)
          · rw [sliceAux_cons_some_pos c.1 [] hcross]
            simp only [sliceAux, List.length_singleton]
            by_cases hlt : prev < j <;> by_cases hge : c.2 ≥ j <;> simp [hlt, hge] <;> omega
          · rw [sliceAux_cons_some_neg c.1 [] hcross]
            simp only [sliceAux, List.length_nil]
            by_cases hlt : prev < j <;> by_cases hge : c.2 ≥ j <;> simp [hlt, hge] <;> omega
      | cons c₂ rest' =>
          have hne' : c₂ :: rest' ≠ [] := List.cons_ne_nil c₂ rest'
          have hfirst' : c₂.2 + 1 = c.2 ∨ c.2 + 1 = c₂.2 := by
            have := hadj 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
            rcases this with h | h
            · exact Or.inr h
            · exact Or.inl h
          have hadj' : ∀ t (ht : t + 1 < (c₂ :: rest').length),
              (c₂ :: rest')[t].2 + 1 = (c₂ :: rest')[t + 1].2 ∨
                (c₂ :: rest')[t + 1].2 + 1 = (c₂ :: rest')[t].2 := by
            intro t ht
            exact hadj (t + 1) (Nat.succ_lt_succ ht)
          have ih' := ih c.2 hne' hfirst' hadj'
          have hgl : (c :: c₂ :: rest').getLast hne = (c₂ :: rest').getLast hne' :=
            List.getLast_cons hne'
          rw [hgl]
          by_cases hcross : (prev + 1 = j ∧ c.2 = j) ∨ (prev = j ∧ c.2 + 1 = j)
          · rw [sliceAux_cons_some_pos c.1 (c₂ :: rest') hcross, List.length_cons]
            have hneq : (prev < j) = ¬ (c.2 < j) := propext (by
              rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro h <;> omega)
            have hmod : ((sliceAux j (some c.2) (c₂ :: rest')).length + 1) % 2 = 1 ↔
                ¬ ((sliceAux j (some c.2) (c₂ :: rest')).length % 2 = 1) := by omega
            rw [hneq, ← not_iff, hmod]
            exact not_congr ih'
          · rw [sliceAux_cons_some_neg c.1 (c₂ :: rest') hcross]
            have heq : (prev < j) = (c.2 < j) := propext (by
              rcases hc_step with hst | hst <;> constructor <;> intro h <;> omega)
            rw [heq]
            exact ih'

/-- Every slice of a valid `TwoWayRun` at border `j` (`1 ≤ j ≤ w.length + 1`) has odd length
(`sliceOfRun_length_odd`, repaired Definition 7 invariant). -/
theorem sliceOfRun_length_odd {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}
    (ρ : TwoWayRun A w) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ w.length + 1) :
    (sliceOfRun ρ j).length % 2 = 1 := by
  rcases ρ with ⟨configs, nonempty, head_pos, last_pos, _, _, valid_steps⟩
  unfold sliceOfRun
  cases configs with
  | nil => exact absurd rfl nonempty
  | cons c rest =>
      have hc0 : c.2 = 1 := by simpa using head_pos
      cases rest with
      | nil =>
          have hlast : c.2 = w.length + 1 := by simpa using last_pos
          have hj_eq : j = 1 := by omega
          simp [sliceAux, hj_eq]
      | cons c₂ rest' =>
          have hne : c₂ :: rest' ≠ [] := List.cons_ne_nil c₂ rest'
          have hfirst : c₂.2 + 1 = c.2 ∨ c.2 + 1 = c₂.2 := by
            obtain ⟨d, hd, _⟩ := valid_steps 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hd
            cases d <;> simp [stepRel] at hd <;> omega
          have hadj : ∀ t (ht : t + 1 < (c₂ :: rest').length),
              (c₂ :: rest')[t].2 + 1 = (c₂ :: rest')[t + 1].2 ∨
                (c₂ :: rest')[t + 1].2 + 1 = (c₂ :: rest')[t].2 := by
            intro t ht
            obtain ⟨d, hd, _⟩ := valid_steps (t + 1) (Nat.succ_lt_succ ht)
            change stepRel (c₂ :: rest')[t].2 d (c₂ :: rest')[t + 1].2 at hd
            cases d with
            | L => exact Or.inr hd.2
            | R => exact Or.inl hd.symm
          have hlast : ((c₂ :: rest').getLast hne).2 = w.length + 1 := by
            have hgl : (c :: c₂ :: rest').getLast nonempty = (c₂ :: rest').getLast hne :=
              List.getLast_cons hne
            rw [← hgl]
            exact last_pos
          have hp := sliceAux_parity_tail j hj1 c.2 (c₂ :: rest') hne hfirst hadj
          by_cases hj : j = 1
          · subst hj
            rw [sliceAux_cons_none_pos rfl, List.length_cons]
            have hge : ((c₂ :: rest').getLast hne).2 ≥ 1 := by omega
            have hnlt : ¬ (c.2 < 1) := by omega
            have hfalse : ¬ ((sliceAux 1 (some c.2) (c₂ :: rest')).length % 2 = 1) := by
              intro h1
              exact absurd ((hp.mpr h1).mpr hge) hnlt
            omega
          · rw [sliceAux_cons_none_neg hj]
            have hlt : c.2 < j := by omega
            have hge : ((c₂ :: rest').getLast hne).2 ≥ j := by omega
            exact hp.mp ⟨fun _ => hge, fun _ => hlt⟩

/-- Valid step chain (without boundary conditions on endpoints). -/
structure WalkSeg {K Q α : Type} (A : WeightedTwoWayAuto K Q α) (w : List α) where
  -- Sequence of configurations `(state, tapePos)`.
  configs : List (Q × ℕ)
  -- Nonemptiness of the configuration list.
  nonempty : configs ≠ []
  -- Valid single steps in `A`.
  valid_steps : ∀ j (hj : j + 1 < configs.length),
    ∃ d : Dir, stepRel (configs[j]'(Nat.lt_of_succ_lt hj)).2 d configs[j + 1].2 ∧
      A.HasTrans (configs[j]'(Nat.lt_of_succ_lt hj)).1
        (tapeAt w (configs[j]'(Nat.lt_of_succ_lt hj)).2) d configs[j + 1].1

namespace WalkSeg

variable {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}

/-- First configuration of a walk segment. -/
def head (s : WalkSeg A w) : Q × ℕ := s.configs.head s.nonempty

/-- Last configuration of a walk segment. -/
def last (s : WalkSeg A w) : Q × ℕ := s.configs.getLast s.nonempty

/-- Single-configuration walk segment. -/
def singleton (c : Q × ℕ) : WalkSeg A w where
  configs := [c]
  nonempty := List.cons_ne_nil c []
  valid_steps _ hj := by simp at hj

/-- `chainProd` decomposes multiplicatively across concatenating two nonempty lists. -/
theorem chainProd_append_nonempty [Semiring K] (A : WeightedTwoWayAuto K Q α) (w : List α)
    (xs : List (Q × ℕ)) (hxs : xs ≠ []) (ys : List (Q × ℕ)) (hys : ys ≠ []) :
    TwoWayRun.chainProd A w (xs ++ ys) =
      TwoWayRun.chainProd A w xs *
        TwoWayRun.stepWeight A w (xs.getLast hxs) (ys.head hys) *
        TwoWayRun.chainProd A w ys := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons x rest ih =>
      cases rest with
      | nil =>
          cases ys with
          | nil => exact absurd rfl hys
          | cons y ys' =>
              simp only [List.singleton_append, TwoWayRun.chainProd, List.getLast_singleton,
                List.head_cons, one_mul]
      | cons x₂ rest' =>
          have hne : x₂ :: rest' ≠ [] := List.cons_ne_nil x₂ rest'
          have ih' := ih hne
          have hgl : (x :: x₂ :: rest').getLast hxs = (x₂ :: rest').getLast hne :=
            List.getLast_cons hne
          rw [hgl]
          cases ys with
          | nil => exact absurd rfl hys
          | cons y ys' =>
              cases rest' with
              | nil =>
                  simp only [List.cons_append, List.nil_append, List.getLast_singleton,
                    List.head_cons, TwoWayRun.chainProd, mul_one, mul_assoc]
              | cons x₃ rest'' =>
                  have ih'' : TwoWayRun.chainProd A w (x₂ :: (x₃ :: rest'' ++ y :: ys')) =
                      TwoWayRun.chainProd A w (x₂ :: x₃ :: rest'') *
                        TwoWayRun.stepWeight A w ((x₂ :: x₃ :: rest'').getLast hne)
                          ((y :: ys').head hys) *
                        TwoWayRun.chainProd A w (y :: ys') := ih'
                  change TwoWayRun.stepWeight A w x x₂ *
                      TwoWayRun.chainProd A w (x₂ :: (x₃ :: rest'' ++ y :: ys')) =
                    TwoWayRun.stepWeight A w x x₂ * TwoWayRun.chainProd A w (x₂ :: x₃ :: rest'') *
                      TwoWayRun.stepWeight A w ((x₂ :: x₃ :: rest'').getLast hne)
                        ((y :: ys').head hys) *
                      TwoWayRun.chainProd A w (y :: ys')
                  rw [ih'']
                  simp only [mul_assoc]

/-- Concatenate two walk segments bridged by a valid step from `s₁.last` to `s₂.head`. -/
def append (s₁ s₂ : WalkSeg A w)
    (hbridge : ∃ d : Dir, stepRel s₁.last.2 d s₂.head.2 ∧
      A.HasTrans s₁.last.1 (tapeAt w s₁.last.2) d s₂.head.1) : WalkSeg A w where
  configs := s₁.configs ++ s₂.configs
  nonempty := List.append_ne_nil_of_left_ne_nil s₁.nonempty s₂.configs
  valid_steps j hj := by
    have hj_len : j + 1 < s₁.configs.length + s₂.configs.length := by
      simpa [List.length_append] using hj
    by_cases h1 : j + 1 < s₁.configs.length
    · have hj1 : j < s₁.configs.length := Nat.lt_of_succ_lt h1
      simpa [List.getElem_append_left hj1, List.getElem_append_left h1] using
        s₁.valid_steps j h1
    · by_cases heq : j + 1 = s₁.configs.length
      · have hj1 : j < s₁.configs.length := by omega
        have hhead : (s₁.configs ++ s₂.configs)[j + 1]'hj = s₂.head := by
          rw [List.getElem_append_right (by omega)]
          have hzero : j + 1 - s₁.configs.length = 0 := by omega
          simp [hzero, head, List.head_eq_getElem]
        have hlast : (s₁.configs ++ s₂.configs)[j]'(Nat.lt_of_succ_lt hj) = s₁.last := by
          rw [List.getElem_append_left hj1]
          have hidx : j = s₁.configs.length - 1 := by omega
          simp [hidx, last, List.getLast_eq_getElem]
        rw [hlast, hhead]
        exact hbridge
      · have hgt : s₁.configs.length ≤ j := by omega
        have hj2 : j - s₁.configs.length + 1 < s₂.configs.length := by omega
        have hge2 : s₁.configs.length ≤ j + 1 := by omega
        have hstep := s₂.valid_steps (j - s₁.configs.length) hj2
        rw [List.getElem_append_right hgt, List.getElem_append_right hge2]
        have hidx : j + 1 - s₁.configs.length = j - s₁.configs.length + 1 := by omega
        simpa [hidx] using hstep

/-- `append` computes `last = s₂.last`. -/
theorem append_last (s₁ s₂ : WalkSeg A w) (hbridge) :
    (s₁.append s₂ hbridge).last = s₂.last := by
  simp [append, last, List.getLast_append_right s₂.nonempty]

/-- `append` computes `head = s₁.head`. -/
theorem append_head (s₁ s₂ : WalkSeg A w) (hbridge) :
    (s₁.append s₂ hbridge).head = s₁.head := by
  simp [append, head, List.head_append_left s₁.nonempty]

/-- Step weight of a transition determined by `A.trans p s d q = some k` and `stepRel i d i'`. -/
theorem stepWeight_eq_of_trans [Semiring K] {p q : Q} {i i' : ℕ} {d : Dir} {k : K}
    (hs : stepRel i d i') (htr : A.trans p (tapeAt w i) d q = some k) :
    TwoWayRun.stepWeight A w (p, i) (q, i') = k := by
  unfold TwoWayRun.stepWeight
  cases d with
  | R =>
      simp only [stepRel] at hs
      simp [hs, htr]
  | L =>
      simp only [stepRel] at hs
      have hne : i' ≠ i + 1 := by omega
      simp [hne, htr]

end WalkSeg

/-! ## Section 2: Slice Automaton Construction and Proposition 3 -/

/-- Auxiliary tail product for initial slice `I_C(p :: rest)`: processes `(q, r)` pairs that
step `.L` from cell `1` into cell `0` (`⊢`) at `q` (`δ(q) = .R`) and return `.R` to `r` in cell `1`. -/
noncomputable def sliceInitTail {K Q α : Type} [Semiring K]
    (A : WeightedTwoWayAuto K Q α) : List Q → Option K
  | [] => some 1
  | [_] => none
  | q :: r :: rest =>
      match stateDir A q with
      | .R =>
          match A.trans q .leftEnd .R r, sliceInitTail A rest with
          | some w1, some w2 => some (w1 * w2)
          | _, _ => none
      | .L => none

/-- Initial weight `I_C(u)` of the slice automaton on slice `u` at border `1` (repaired for `K`). -/
noncomputable def sliceInit {K Q α : Type} [Semiring K]
    (A : WeightedTwoWayAuto K Q α) : List Q → Option K
  | [] => none
  | p :: rest =>
      match A.init p, sliceInitTail A rest with
      | some w0, some wt => some (w0 * wt)
      | _, _ => none

/-- Recursive final-slice weight `T_C(v)` at border `|w| + 1` (Section 3.1 repair `[E5]`):
- `T_C([p]) = T(p)` (handles `0`-step acceptance and final state acceptance regardless of `δ(p)`);
- `T_C(p :: q :: rest) = E(p, ⊣, -1, q) ⊗ T_C(rest)` requiring `δ(p) = .L`. -/
noncomputable def sliceFinal {K Q α : Type} [Semiring K]
    (A : WeightedTwoWayAuto K Q α) : List Q → Option K
  | [] => none
  | [p] => A.final p
  | p :: q :: rest =>
      match stateDir A p with
      | .L =>
          match A.trans p .rightEnd .L q, sliceFinal A rest with
          | some w1, some w2 => some (w1 * w2)
          | _, _ => none
      | .R => none

mutual
  /-- First mode `θ(a, u, v)` of Equation (3) over arbitrary semiring `K` (`[E3]`): head has just
  entered cell `a` from the left border (requiring `u` nonempty; `(u.length, v.length)` odd). -/
  noncomputable def thetaAux {K Q α : Type} [Semiring K]
      (A : WeightedTwoWayAuto K Q α) (a : α) (u v : List Q) : Option K :=
    match u with
    | [] => none
    | p :: u' =>
        match stateDir A p with
        | .L =>
            match u' with
            | [] => none
            | q :: u'' =>
                match A.trans p (.sym a) .L q, thetaAux A a u'' v with
                | some w1, some w2 => some (w1 * w2)
                | _, _ => none
        | .R =>
            match v with
            | [] => none
            | q :: v' =>
                match A.trans p (.sym a) .R q, etaAux A a u' v' with
                | some w1, some w2 => some (w1 * w2)
                | _, _ => none
  termination_by u.length + v.length

  /-- Second mode `η(a, u, v)` of Equation (3) over arbitrary semiring `K` (`[E3]`): head is
  outside cell `a` on the right (`(u.length, v.length)` even). -/
  noncomputable def etaAux {K Q α : Type} [Semiring K]
      (A : WeightedTwoWayAuto K Q α) (a : α) (u v : List Q) : Option K :=
    match u, v with
    | [], [] => some 1
    | _ :: _, [] => none
    | u, r :: v' =>
        match stateDir A r with
        | .R =>
            match v' with
            | [] => none
            | s :: v'' =>
                match A.trans r (.sym a) .R s, etaAux A a u v'' with
                | some w1, some w2 => some (w1 * w2)
                | _, _ => none
        | .L =>
            match u with
            | [] => none
            | q :: u' =>
                match A.trans r (.sym a) .L q, thetaAux A a u' v' with
                | some w1, some w2 => some (w1 * w2)
                | _, _ => none
  termination_by u.length + v.length
end

/-- Single-step unfolding of `thetaAux` on `.L` head state. -/
private theorem thetaAux_cons_L {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {a : α} {p q : Q} (u'' v : List Q)
    (hdir : stateDir A p = .L) :
    thetaAux A a (p :: q :: u'') v =
      match A.trans p (.sym a) .L q, thetaAux A a u'' v with
      | some w1, some w2 => some (w1 * w2)
      | _, _ => none := by
  rw [thetaAux.eq_def]
  simp [hdir]

/-- Single-step unfolding of `thetaAux` on `.R` head state. -/
private theorem thetaAux_cons_R {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {a : α} {p q : Q} (u' v' : List Q)
    (hdir : stateDir A p = .R) :
    thetaAux A a (p :: u') (q :: v') =
      match A.trans p (.sym a) .R q, etaAux A a u' v' with
      | some w1, some w2 => some (w1 * w2)
      | _, _ => none := by
  rw [thetaAux.eq_def]
  simp [hdir]

/-- Single-step unfolding of `etaAux` on `.R` right-entry state. -/
private theorem etaAux_cons_R {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {a : α} (u : List Q) {r s : Q} (v'' : List Q)
    (hdir : stateDir A r = .R) :
    etaAux A a u (r :: s :: v'') =
      match A.trans r (.sym a) .R s, etaAux A a u v'' with
      | some w1, some w2 => some (w1 * w2)
      | _, _ => none := by
  cases u <;> rw [etaAux.eq_def] <;> simp [hdir]

/-- Single-step unfolding of `etaAux` on `.L` right-entry state. -/
private theorem etaAux_cons_L {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {a : α} {q r : Q} (u' v' : List Q)
    (hdir : stateDir A r = .L) :
    etaAux A a (q :: u') (r :: v') =
      match A.trans r (.sym a) .L q, thetaAux A a u' v' with
      | some w1, some w2 => some (w1 * w2)
      | _, _ => none := by
  rw [etaAux.eq_def]
  simp [hdir]

/-- The infinite-state slice one-way automaton `sliceAutomaton A` over `List Q` (Proposition 3). -/
noncomputable def sliceAutomaton {K Q α : Type} [Semiring K]
    (A : WeightedTwoWayAuto K Q α) : WeightedOneWayAuto K (List Q) α where
  init := sliceInit A
  final := sliceFinal A
  trans := fun u a v => thetaAux A a u v

/-- Forward scan helper: product of all step weights leaving `cell` inside `cs`. -/
private def cellStepProd {K Q α : Type} [Semiring K]
    (A : WeightedTwoWayAuto K Q α) (w : List α) (cell : ℕ) : List (Q × ℕ) → K
  | [] => 1
  | [_] => 1
  | c₁ :: c₂ :: cs =>
      let rest := cellStepProd A w cell (c₂ :: cs)
      if c₁.2 = cell then TwoWayRun.stepWeight A w c₁ c₂ * rest else rest

/-- Single-step unfolding of `cellStepProd` on at least two configurations. -/
private theorem cellStepProd_cons_cons {K Q α : Type} [Semiring K]
    (A : WeightedTwoWayAuto K Q α) (w : List α) (cell : ℕ) (c₁ c₂ : Q × ℕ)
    (cs : List (Q × ℕ)) :
    cellStepProd A w cell (c₁ :: c₂ :: cs) =
      if c₁.2 = cell then
        TwoWayRun.stepWeight A w c₁ c₂ * cellStepProd A w cell (c₂ :: cs)
      else cellStepProd A w cell (c₂ :: cs) := rfl

/-- `chainProd` decomposes as the product of `cellStepProd` across all cells `0 .. B` in a
commutative semiring `K`. -/
private theorem chainProd_eq_prod_cellStepProd {K Q α : Type} [CommSemiring K]
    (A : WeightedTwoWayAuto K Q α) (w : List α) (B : ℕ) (cs : List (Q × ℕ))
    (hb : ∀ c ∈ cs, c.2 ≤ B) :
    TwoWayRun.chainProd A w cs =
      ∏ cell ∈ Finset.range (B + 1), cellStepProd A w cell cs := by
  induction cs with
  | nil =>
      simp [TwoWayRun.chainProd, cellStepProd]
  | cons c₁ rest ih =>
      cases rest with
      | nil =>
          simp [TwoWayRun.chainProd, cellStepProd]
      | cons c₂ cs' =>
          have h1 : c₁.2 ≤ B := hb c₁ (by simp)
          have hrest : ∀ c ∈ c₂ :: cs', c.2 ≤ B := fun c hc => hb c (by simp [hc])
          have ih' := ih hrest
          simp only [TwoWayRun.chainProd, ih']
          have hmem : c₁.2 ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le h1)
          have hprod :
              (∏ cell ∈ Finset.range (B + 1), cellStepProd A w cell (c₁ :: c₂ :: cs')) =
                TwoWayRun.stepWeight A w c₁ c₂ *
                  ∏ cell ∈ Finset.range (B + 1), cellStepProd A w cell (c₂ :: cs') := by
            conv_lhs => rw [← Finset.mul_prod_erase (Finset.range (B + 1)) _ hmem]
            conv_rhs => rw [← Finset.mul_prod_erase (Finset.range (B + 1)) _ hmem]
            simp only [cellStepProd, ↓reduceIte]
            rw [mul_assoc]
            congr 2
            apply Finset.prod_congr rfl
            intro cell hcell
            have hne : c₁.2 ≠ cell := (Finset.mem_erase.mp hcell).1.symm
            simp [hne]
          exact hprod.symm

/-- Tail scan lemma for border `1` (`cell = 0` bounces at `⊢`). -/
private theorem sliceInitTail_of_suffix {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α} :
    ∀ (prev : Q × ℕ) (cs : List (Q × ℕ)),
      1 ≤ prev.2 →
      (∀ c ∈ prev :: cs, c.2 ≤ w.length + 1) →
      (match cs with
        | [] => True
        | c :: _ => ∃ d : Dir, stepRel prev.2 d c.2 ∧
            A.HasTrans prev.1 (tapeAt w prev.2) d c.1) →
      (∀ t (ht : t + 1 < cs.length),
        ∃ d : Dir, stepRel (cs[t]'(Nat.lt_of_succ_lt ht)).2 d cs[t + 1].2 ∧
          A.HasTrans (cs[t]'(Nat.lt_of_succ_lt ht)).1
            (tapeAt w (cs[t]'(Nat.lt_of_succ_lt ht)).2) d cs[t + 1].1) →
      (∀ hne : prev :: cs ≠ [], 1 ≤ ((prev :: cs).getLast hne).2) →
      sliceInitTail A (sliceAux 1 (some prev.2) cs) =
        some (cellStepProd A w 0 (prev :: cs)) := by
  intro prev cs hp hle hfirst hadj hlast
  induction hlen : cs.length using Nat.strong_induction_on generalizing prev cs with
  | h n ih =>
      subst hlen
      cases cs with
      | nil =>
          simp [sliceAux, sliceInitTail, cellStepProd]
      | cons c rest =>
          obtain ⟨d, hd, htr⟩ := hfirst
          by_cases hc0 : c.2 = 0
          · have hp1 : prev.2 = 1 := by
              cases d <;> simp [stepRel] at hd <;> omega
            have hcross1 : (prev.2 + 1 = 1 ∧ c.2 = 1) ∨ (prev.2 = 1 ∧ c.2 + 1 = 1) :=
              Or.inr ⟨hp1, by omega⟩
            have hne_rest : rest ≠ [] := by
              intro hnil
              subst hnil
              have h1 := hlast (List.cons_ne_nil prev [c])
              simp [List.getLast_singleton] at h1
              omega
            cases rest with
            | nil => exact absurd rfl hne_rest
            | cons c₂ rest' =>
                obtain ⟨d₂, hd₂, htr₂⟩ := hadj 0 (by simp)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ, hc0] at hd₂ htr₂
                have ht0 : tapeAt w 0 = TapeSym.leftEnd := tapeAt_zero w
                rw [ht0] at htr₂
                have hd₂_R : d₂ = .R := by
                  cases d₂ with
                  | R => rfl
                  | L => exact absurd htr₂ (A.not_hasTrans_leftEnd_L _ _)
                subst hd₂_R
                have hc2_pos : c₂.2 = 1 := by
                  simp only [stepRel] at hd₂; omega
                have hcross2 : (c.2 + 1 = 1 ∧ c₂.2 = 1) ∨ (c.2 = 1 ∧ c₂.2 + 1 = 1) :=
                  Or.inl ⟨by omega, hc2_pos⟩
                have hdir : stateDir A c.1 = .R := (hL.hasTrans_dir_eq htr₂).symm
                obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.mp htr₂
                have hrec := ih rest'.length (by simp only [List.length_cons]; omega) c₂ rest'
                  (by omega)
                  (fun x hx => hle x (by simp at hx ⊢; rcases hx with rfl | hmem <;> simp_all))
                  (by
                    cases rest' with
                    | nil => trivial
                    | cons c₃ rest'' => exact hadj 1 (by simp))
                  (fun t ht => hadj (t + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ ht)))
                  (fun _ => by
                    have := hlast (List.cons_ne_nil prev (c :: c₂ :: rest'))
                    simpa [List.getLast_cons] using this) rfl
                have hsw : TwoWayRun.stepWeight A w c c₂ = k1 :=
                  WalkSeg.stepWeight_eq_of_trans (by simpa [hc0] using hd₂)
                    (by simpa [hc0, ht0] using hk1)
                have hne1 : prev.2 ≠ 0 := by omega
                rw [sliceAux_cons_some_pos c.1 _ hcross1, sliceAux_cons_some_pos c₂.1 _ hcross2]
                simp only [sliceInitTail, hdir, hk1, hrec, cellStepProd, hne1, hc0, hsw]
                rfl
          · have hnot : ¬ ((prev.2 + 1 = 1 ∧ c.2 = 1) ∨ (prev.2 = 1 ∧ c.2 + 1 = 1)) := by
              omega
            have hrec := ih rest.length (by simp only [List.length_cons]; omega) c rest (by omega)
              (fun x hx => hle x (by simp [hx]))
              (by
                cases rest with
                | nil => trivial
                | cons c₂ rest' => simpa using hadj 0 (by simp))
              (fun t ht => hadj (t + 1) (Nat.succ_lt_succ ht))
              (fun _ => by
                have := hlast (List.cons_ne_nil prev (c :: rest))
                simpa [List.getLast_cons] using this) rfl
            have hne1 : prev.2 ≠ 0 := by omega
            rw [sliceAux_cons_some_neg c.1 _ hnot, hrec]
            change _ = some (if prev.2 = 0 then TwoWayRun.stepWeight A w prev c *
              cellStepProd A w 0 (c :: rest) else cellStepProd A w 0 (c :: rest))
            simp [hne1]

/-- Initial-slice correctness for Proposition 3. -/
private theorem sliceInit_of_run {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α} (ρ : TwoWayRun A w) :
    sliceInit A (sliceOfRun ρ 1) =
      some ((A.init (ρ.configs.head ρ.nonempty).1).getD 0 * cellStepProd A w 0 ρ.configs) := by
  rcases ρ with ⟨configs, nonempty, head_pos, last_pos, head_init, last_final, valid_steps⟩
  unfold sliceOfRun
  cases configs with
  | nil => exact absurd rfl nonempty
  | cons p0 rest =>
      have hp0_pos : p0.2 = 1 := by simpa using head_pos
      have hp0_init : A.IsInit p0.1 := by simpa using head_init
      obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp hp0_init
      have hmem_le : ∀ c ∈ p0 :: rest, c.2 ≤ w.length + 1 :=
        fun _ hc => TwoWayRun.mem_pos_le ⟨p0 :: rest, nonempty, head_pos, last_pos,
          head_init, last_final, valid_steps⟩ hc
      have htail := sliceInitTail_of_suffix hL p0 rest (by omega) hmem_le
        (by
          cases rest with
          | nil => trivial
          | cons c₁ rest' => simpa using valid_steps 0 (by simp))
        (fun t ht => by simpa using valid_steps (t + 1) (Nat.succ_lt_succ ht))
        (fun _ => by
          omega)
      simp only [sliceAux, ↓reduceIte, sliceInit, hk0, htail]
      simp [hk0]

/-- Tail scan lemma for interior cell `j` (`1 ≤ j ≤ w.length`, letter `a = w[j - 1]`). -/
private theorem theta_eta_of_suffix {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α}
    (j : ℕ) (hj1 : 1 ≤ j) (hjw : j ≤ w.length) :
    ∀ (prev : Q × ℕ) (cs : List (Q × ℕ)),
      (∀ c ∈ prev :: cs, c.2 ≤ w.length + 1) →
      (match cs with
        | [] => True
        | c :: _ => ∃ d : Dir, stepRel prev.2 d c.2 ∧
            A.HasTrans prev.1 (tapeAt w prev.2) d c.1) →
      (∀ t (ht : t + 1 < cs.length),
        ∃ d : Dir, stepRel (cs[t]'(Nat.lt_of_succ_lt ht)).2 d cs[t + 1].2 ∧
          A.HasTrans (cs[t]'(Nat.lt_of_succ_lt ht)).1
            (tapeAt w (cs[t]'(Nat.lt_of_succ_lt ht)).2) d cs[t + 1].1) →
      (∀ hne : prev :: cs ≠ [], ((prev :: cs).getLast hne).2 = w.length + 1) →
      (prev.2 < j →
        thetaAux A (w[j - 1]'(by omega))
          (sliceAux j (some prev.2) cs) (sliceAux (j + 1) (some prev.2) cs) =
          some (cellStepProd A w j (prev :: cs))) ∧
      (j < prev.2 →
        etaAux A (w[j - 1]'(by omega))
          (sliceAux j (some prev.2) cs) (sliceAux (j + 1) (some prev.2) cs) =
          some (cellStepProd A w j (prev :: cs))) := by
  intro prev cs hle hfirst hadj hlast
  induction hlen : cs.length using Nat.strong_induction_on generalizing prev cs with
  | h n ih =>
      subst hlen
      constructor
      · intro hlt
        cases cs with
        | nil =>
            exfalso
            have hl := hlast (List.cons_ne_nil prev [])
            simp only [List.getLast_singleton] at hl
            omega
        | cons c rest =>
            obtain ⟨d, hd, htr⟩ := hfirst
            have hstep_adj : c.2 + 1 = prev.2 ∨ prev.2 + 1 = c.2 := by
              cases d <;> simp [stepRel] at hd <;> omega
            by_cases hcj : c.2 < j
            · have hnot1 : ¬ ((prev.2 + 1 = j ∧ c.2 = j) ∨ (prev.2 = j ∧ c.2 + 1 = j)) := by
                omega
              have hnot2 : ¬ ((prev.2 + 1 = j + 1 ∧ c.2 = j + 1) ∨
                  (prev.2 = j + 1 ∧ c.2 + 1 = j + 1)) := by omega
              have ih' := (ih rest.length (by simp only [List.length_cons]; omega) c rest
                (fun x hx => hle x (by simp [hx]))
                (by
                  cases rest with
                  | nil => trivial
                  | cons c₂ r' => simpa using hadj 0 (by simp))
                (fun t ht => hadj (t + 1) (Nat.succ_lt_succ ht))
                (fun _ => by
                  have hl := hlast (List.cons_ne_nil prev (c :: rest))
                  simpa [List.getLast_cons] using hl) rfl).1 hcj
              have hne_j : prev.2 ≠ j := by omega
              rw [sliceAux_cons_some_neg c.1 _ hnot1, sliceAux_cons_some_neg c.1 _ hnot2,
                ih', cellStepProd_cons_cons]
              simp [hne_j]
            · have hp_eq : prev.2 + 1 = j := by omega
              have hc_eq : c.2 = j := by omega
              have hcross1 : (prev.2 + 1 = j ∧ c.2 = j) ∨ (prev.2 = j ∧ c.2 + 1 = j) :=
                Or.inl ⟨hp_eq, hc_eq⟩
              have hnot2 : ¬ ((prev.2 + 1 = j + 1 ∧ c.2 = j + 1) ∨
                  (prev.2 = j + 1 ∧ c.2 + 1 = j + 1)) := by omega
              have hne_rest : rest ≠ [] := by
                intro hnil
                subst hnil
                have hl := hlast (List.cons_ne_nil prev [c])
                simp [List.getLast_singleton] at hl
                omega
              cases rest with
              | nil => exact absurd rfl hne_rest
              | cons c₂ rest' =>
                  obtain ⟨d₂, hd₂, htr₂⟩ := hadj 0 (by simp)
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hc_eq] at hd₂ htr₂
                  have htape : tapeAt w j = TapeSym.sym (w[j - 1]'(by omega)) := by
                    simpa [Nat.sub_add_cancel hj1] using tapeAt_succ_lt w (i := j - 1) (by omega)
                  rw [htape] at htr₂
                  obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.mp htr₂
                  have hdir := (hL.hasTrans_dir_eq htr₂).symm
                  have hne_pj : prev.2 ≠ j := by omega
                  cases d₂ with
                  | L =>
                      have hc2_eq : c₂.2 = j - 1 := by
                        simp only [stepRel] at hd₂; omega
                      have hcross_L : (c.2 + 1 = j ∧ c₂.2 = j) ∨ (c.2 = j ∧ c₂.2 + 1 = j) :=
                        Or.inr ⟨hc_eq, by omega⟩
                      have hnot_L2 : ¬ ((c.2 + 1 = j + 1 ∧ c₂.2 = j + 1) ∨
                          (c.2 = j + 1 ∧ c₂.2 + 1 = j + 1)) := by omega
                      have ih' := (ih rest'.length (by simp only [List.length_cons]; omega) c₂ rest'
                        (fun x hx => hle x (by simp [hx]))
                        (by
                          cases rest' with
                          | nil => trivial
                          | cons c₃ r'' => exact hadj 1 (by simp))
                        (fun t ht => hadj (t + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ ht)))
                        (fun _ => by
                          have hl := hlast (List.cons_ne_nil prev (c :: c₂ :: rest'))
                          simpa [List.getLast_cons] using hl) rfl).1 (by omega)
                      have hsw : TwoWayRun.stepWeight A w c c₂ = k1 :=
                        WalkSeg.stepWeight_eq_of_trans (by simpa [hc_eq] using hd₂)
                          (by simpa [hc_eq, htape] using hk1)
                      rw [sliceAux_cons_some_pos c.1 _ hcross1, sliceAux_cons_some_neg c.1 _ hnot2,
                        sliceAux_cons_some_pos c₂.1 _ hcross_L, sliceAux_cons_some_neg c₂.1 _ hnot_L2,
                        thetaAux_cons_L _ _ hdir, hk1, ih',
                        cellStepProd_cons_cons A w j prev c, cellStepProd_cons_cons A w j c c₂]
                      simp only [hne_pj, hc_eq, ↓reduceIte, hsw]
                  | R =>
                      have hc2_eq : c₂.2 = j + 1 := by
                        simp only [stepRel] at hd₂; omega
                      have hnot_R1 : ¬ ((c.2 + 1 = j ∧ c₂.2 = j) ∨
                          (c.2 = j ∧ c₂.2 + 1 = j)) := by omega
                      have hcross_R2 : (c.2 + 1 = j + 1 ∧ c₂.2 = j + 1) ∨
                          (c.2 = j + 1 ∧ c₂.2 + 1 = j + 1) := Or.inl ⟨by omega, hc2_eq⟩
                      have ih' := (ih rest'.length (by simp only [List.length_cons]; omega) c₂ rest'
                        (fun x hx => hle x (by simp [hx]))
                        (by
                          cases rest' with
                          | nil => trivial
                          | cons c₃ r'' => exact hadj 1 (by simp))
                        (fun t ht => hadj (t + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ ht)))
                        (fun _ => by
                          have hl := hlast (List.cons_ne_nil prev (c :: c₂ :: rest'))
                          simpa [List.getLast_cons] using hl) rfl).2 (by omega)
                      have hsw : TwoWayRun.stepWeight A w c c₂ = k1 :=
                        WalkSeg.stepWeight_eq_of_trans (by simpa [hc_eq] using hd₂)
                          (by simpa [hc_eq, htape] using hk1)
                      rw [sliceAux_cons_some_pos c.1 _ hcross1, sliceAux_cons_some_neg c.1 _ hnot2,
                        sliceAux_cons_some_neg c₂.1 _ hnot_R1, sliceAux_cons_some_pos c₂.1 _ hcross_R2,
                        thetaAux_cons_R _ _ hdir, hk1, ih',
                        cellStepProd_cons_cons A w j prev c, cellStepProd_cons_cons A w j c c₂]
                      simp only [hne_pj, hc_eq, ↓reduceIte, hsw]
      · intro hgt
        cases cs with
        | nil =>
            simp [sliceAux, etaAux, cellStepProd]
        | cons c rest =>
            obtain ⟨d, hd, htr⟩ := hfirst
            by_cases hcj : j < c.2
            · have hnot1 : ¬ ((prev.2 + 1 = j ∧ c.2 = j) ∨ (prev.2 = j ∧ c.2 + 1 = j)) := by
                omega
              have hnot2 : ¬ ((prev.2 + 1 = j + 1 ∧ c.2 = j + 1) ∨
                  (prev.2 = j + 1 ∧ c.2 + 1 = j + 1)) := by omega
              have ih' := (ih rest.length (by simp only [List.length_cons]; omega) c rest
                (fun x hx => hle x (by simp [hx]))
                (by
                  cases rest with
                  | nil => trivial
                  | cons c₂ r' => simpa using hadj 0 (by simp))
                (fun t ht => hadj (t + 1) (Nat.succ_lt_succ ht))
                (fun _ => by
                  have hl := hlast (List.cons_ne_nil prev (c :: rest))
                  simpa [List.getLast_cons] using hl) rfl).2 hcj
              have hne_pj : prev.2 ≠ j := by omega
              rw [sliceAux_cons_some_neg c.1 _ hnot1, sliceAux_cons_some_neg c.1 _ hnot2,
                ih', cellStepProd_cons_cons]
              simp [hne_pj]
            · have hp_eq : prev.2 = j + 1 := by
                cases d <;> simp [stepRel] at hd <;> omega
              have hc_eq : c.2 = j := by
                cases d <;> simp [stepRel] at hd <;> omega
              have hnot1 : ¬ ((prev.2 + 1 = j ∧ c.2 = j) ∨ (prev.2 = j ∧ c.2 + 1 = j)) := by
                omega
              have hcross2 : (prev.2 + 1 = j + 1 ∧ c.2 = j + 1) ∨
                  (prev.2 = j + 1 ∧ c.2 + 1 = j + 1) := Or.inr ⟨hp_eq, by omega⟩
              have hne_rest : rest ≠ [] := by
                intro hnil
                subst hnil
                have hl := hlast (List.cons_ne_nil prev [c])
                simp [List.getLast_singleton] at hl
                omega
              cases rest with
              | nil => exact absurd rfl hne_rest
              | cons c₂ rest' =>
                  obtain ⟨d₂, hd₂, htr₂⟩ := hadj 0 (by simp)
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hc_eq] at hd₂ htr₂
                  have htape : tapeAt w j = TapeSym.sym (w[j - 1]'(by omega)) := by
                    simpa [Nat.sub_add_cancel hj1] using tapeAt_succ_lt w (i := j - 1) (by omega)
                  rw [htape] at htr₂
                  obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.mp htr₂
                  have hdir := (hL.hasTrans_dir_eq htr₂).symm
                  have hne_pj : prev.2 ≠ j := by omega
                  cases d₂ with
                  | R =>
                      have hc2_eq : c₂.2 = j + 1 := by
                        simp only [stepRel] at hd₂; omega
                      have hnot_R1 : ¬ ((c.2 + 1 = j ∧ c₂.2 = j) ∨
                          (c.2 = j ∧ c₂.2 + 1 = j)) := by omega
                      have hcross_R2 : (c.2 + 1 = j + 1 ∧ c₂.2 = j + 1) ∨
                          (c.2 = j + 1 ∧ c₂.2 + 1 = j + 1) := Or.inl ⟨by omega, hc2_eq⟩
                      have ih' := (ih rest'.length (by simp only [List.length_cons]; omega) c₂ rest'
                        (fun x hx => hle x (by simp [hx]))
                        (by
                          cases rest' with
                          | nil => trivial
                          | cons c₃ r'' => exact hadj 1 (by simp))
                        (fun t ht => hadj (t + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ ht)))
                        (fun _ => by
                          have hl := hlast (List.cons_ne_nil prev (c :: c₂ :: rest'))
                          simpa [List.getLast_cons] using hl) rfl).2 (by omega)
                      have hsw : TwoWayRun.stepWeight A w c c₂ = k1 :=
                        WalkSeg.stepWeight_eq_of_trans (by simpa [hc_eq] using hd₂)
                          (by simpa [hc_eq, htape] using hk1)
                      rw [sliceAux_cons_some_neg c.1 _ hnot1, sliceAux_cons_some_pos c.1 _ hcross2,
                        sliceAux_cons_some_neg c₂.1 _ hnot_R1, sliceAux_cons_some_pos c₂.1 _ hcross_R2,
                        etaAux_cons_R _ _ hdir, hk1, ih',
                        cellStepProd_cons_cons A w j prev c, cellStepProd_cons_cons A w j c c₂]
                      simp only [hne_pj, hc_eq, ↓reduceIte, hsw]
                  | L =>
                      have hc2_eq : c₂.2 = j - 1 := by
                        simp only [stepRel] at hd₂; omega
                      have hcross_L1 : (c.2 + 1 = j ∧ c₂.2 = j) ∨ (c.2 = j ∧ c₂.2 + 1 = j) :=
                        Or.inr ⟨hc_eq, by omega⟩
                      have hnot_L2 : ¬ ((c.2 + 1 = j + 1 ∧ c₂.2 = j + 1) ∨
                          (c.2 = j + 1 ∧ c₂.2 + 1 = j + 1)) := by omega
                      have ih' := (ih rest'.length (by simp only [List.length_cons]; omega) c₂ rest'
                        (fun x hx => hle x (by simp [hx]))
                        (by
                          cases rest' with
                          | nil => trivial
                          | cons c₃ r'' => exact hadj 1 (by simp))
                        (fun t ht => hadj (t + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ ht)))
                        (fun _ => by
                          have hl := hlast (List.cons_ne_nil prev (c :: c₂ :: rest'))
                          simpa [List.getLast_cons] using hl) rfl).1 (by omega)
                      have hsw : TwoWayRun.stepWeight A w c c₂ = k1 :=
                        WalkSeg.stepWeight_eq_of_trans (by simpa [hc_eq] using hd₂)
                          (by simpa [hc_eq, htape] using hk1)
                      rw [sliceAux_cons_some_neg c.1 _ hnot1, sliceAux_cons_some_pos c.1 _ hcross2,
                        sliceAux_cons_some_pos c₂.1 _ hcross_L1, sliceAux_cons_some_neg c₂.1 _ hnot_L2,
                        etaAux_cons_L _ _ hdir, hk1, ih',
                        cellStepProd_cons_cons A w j prev c, cellStepProd_cons_cons A w j c c₂]
                      simp only [hne_pj, hc_eq, ↓reduceIte, hsw]

/-- Interior transition correctness for Proposition 3 at letter `m : Fin w.length`. -/
private theorem sliceTrans_of_run {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α} (ρ : TwoWayRun A w)
    (m : Fin w.length) :
    (sliceAutomaton A).trans (sliceOfRun ρ (m.val + 1)) (w[m.val]'m.isLt)
        (sliceOfRun ρ (m.val + 2)) =
      some (cellStepProd A w (m.val + 1) ρ.configs) := by
  rcases ρ with ⟨configs, nonempty, head_pos, last_pos, head_init, last_final, valid_steps⟩
  have hmem_le : ∀ c ∈ configs, c.2 ≤ w.length + 1 :=
    fun _ hc => TwoWayRun.mem_pos_le ⟨configs, nonempty, head_pos, last_pos,
      head_init, last_final, valid_steps⟩ hc
  unfold sliceAutomaton sliceOfRun
  dsimp only
  cases configs with
  | nil => exact absurd rfl nonempty
  | cons p0 rest =>
      have hp0_pos : p0.2 = 1 := by simpa using head_pos
      have hthm := theta_eta_of_suffix hL (m.val + 1) (by omega) m.isLt p0 rest hmem_le
        (by
          cases rest with
          | nil => trivial
          | cons c₁ r' => simpa using valid_steps 0 (by simp))
        (fun t ht => by simpa using valid_steps (t + 1) (Nat.succ_lt_succ ht))
        (fun _ => by simpa using last_pos)
      by_cases hm0 : m.val = 0
      · cases rest with
        | nil =>
            exfalso
            have hl := last_pos
            simp only [List.getLast_singleton] at hl
            omega
        | cons c₁ rest' =>
            obtain ⟨d₁, hd₁, htr₁⟩ := valid_steps 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, hp0_pos] at hd₁ htr₁
            have htape1 : tapeAt w 1 = TapeSym.sym (w[0]'(by omega)) := by
              simpa using tapeAt_succ_lt w (i := 0) (by omega)
            rw [htape1] at htr₁
            obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.mp htr₁
            have hdir := (hL.hasTrans_dir_eq htr₁).symm
            have hsub := theta_eta_of_suffix hL 1 (le_refl 1) (by omega) c₁ rest'
              (fun c hc => hmem_le c (by simp [hc]))
              (by
                cases rest' with
                | nil => trivial
                | cons c₂ r'' => exact valid_steps 1 (by simp))
              (fun t ht => by simpa using valid_steps (t + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ ht)))
              (fun _ => by simpa using last_pos)
            have hsw : TwoWayRun.stepWeight A w p0 c₁ = k1 :=
              WalkSeg.stepWeight_eq_of_trans (by simpa [hp0_pos] using hd₁)
                (by simpa [hp0_pos, htape1] using hk1)
            cases d₁ with
            | L =>
                have hc1 : c₁.2 = 0 := by simp [stepRel] at hd₁; omega
                have hcross1 : (p0.2 + 1 = 1 ∧ c₁.2 = 1) ∨ (p0.2 = 1 ∧ c₁.2 + 1 = 1) :=
                  Or.inr ⟨hp0_pos, by omega⟩
                have hnot2 : ¬ ((p0.2 + 1 = 2 ∧ c₁.2 = 2) ∨ (p0.2 = 2 ∧ c₁.2 + 1 = 2)) := by
                  omega
                have hrec := hsub.1 (by omega)
                simp only [hm0] at hrec ⊢
                rw [sliceAux_cons_none_pos rfl, sliceAux_cons_none_neg (by omega),
                  sliceAux_cons_some_pos c₁.1 _ hcross1, sliceAux_cons_some_neg c₁.1 _ hnot2,
                  thetaAux_cons_L _ _ hdir, hk1, hrec, cellStepProd_cons_cons]
                simp [hp0_pos, hsw]
            | R =>
                have hc1 : c₁.2 = 2 := by simp [stepRel] at hd₁; omega
                have hnot1 : ¬ ((p0.2 + 1 = 1 ∧ c₁.2 = 1) ∨ (p0.2 = 1 ∧ c₁.2 + 1 = 1)) := by
                  omega
                have hcross2 : (p0.2 + 1 = 2 ∧ c₁.2 = 2) ∨ (p0.2 = 2 ∧ c₁.2 + 1 = 2) :=
                  Or.inl ⟨by omega, hc1⟩
                have hrec := hsub.2 (by omega)
                simp only [hm0] at hrec ⊢
                rw [sliceAux_cons_none_pos rfl, sliceAux_cons_none_neg (by omega),
                  sliceAux_cons_some_neg c₁.1 _ hnot1, sliceAux_cons_some_pos c₁.1 _ hcross2,
                  thetaAux_cons_R _ _ hdir, hk1, hrec, cellStepProd_cons_cons]
                simp [hp0_pos, hsw]
      · have hlt : p0.2 < m.val + 1 := by omega
        have hneq1 : m.val + 1 ≠ 1 := by omega
        have hneq2 : m.val + 2 ≠ 1 := by omega
        have hres : thetaAux A (w[m.val]'m.isLt)
            (sliceAux (m.val + 1) (some p0.2) rest)
            (sliceAux (m.val + 2) (some p0.2) rest) =
          some (cellStepProd A w (m.val + 1) (p0 :: rest)) := hthm.1 hlt
        rw [sliceAux_cons_none_neg hneq1, sliceAux_cons_none_neg hneq2, hres]

/-- Tail scan lemma for the final border `B = w.length + 1`. -/
private theorem sliceFinal_of_suffix {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α} :
    ∀ (prev : Q × ℕ) (cs : List (Q × ℕ)),
      (∀ c ∈ prev :: cs, c.2 ≤ w.length + 1) →
      (match cs with
        | [] => True
        | c :: _ => ∃ d : Dir, stepRel prev.2 d c.2 ∧
            A.HasTrans prev.1 (tapeAt w prev.2) d c.1) →
      (∀ t (ht : t + 1 < cs.length),
        ∃ d : Dir, stepRel (cs[t]'(Nat.lt_of_succ_lt ht)).2 d cs[t + 1].2 ∧
          A.HasTrans (cs[t]'(Nat.lt_of_succ_lt ht)).1
            (tapeAt w (cs[t]'(Nat.lt_of_succ_lt ht)).2) d cs[t + 1].1) →
      (∀ hne : prev :: cs ≠ [], ((prev :: cs).getLast hne).2 = w.length + 1 ∧
        A.IsFinal ((prev :: cs).getLast hne).1) →
      (prev.2 < w.length + 1 →
        sliceFinal A (sliceAux (w.length + 1) (some prev.2) cs) =
          some (cellStepProd A w (w.length + 1) (prev :: cs) *
            (A.final ((prev :: cs).getLast (List.cons_ne_nil prev cs)).1).getD 0)) ∧
      (prev.2 = w.length + 1 →
        sliceFinal A (prev.1 :: sliceAux (w.length + 1) (some prev.2) cs) =
          some (cellStepProd A w (w.length + 1) (prev :: cs) *
            (A.final ((prev :: cs).getLast (List.cons_ne_nil prev cs)).1).getD 0)) := by
  intro prev cs hle hfirst hadj hlast
  induction hlen : cs.length using Nat.strong_induction_on generalizing prev cs with
  | h n ih =>
      subst hlen
      constructor
      · intro hlt
        cases cs with
        | nil =>
            exfalso
            have hl := (hlast (List.cons_ne_nil prev [])).1
            simp only [List.getLast_singleton] at hl
            omega
        | cons c rest =>
            obtain ⟨d, hd, _⟩ := hfirst
            by_cases hcB : c.2 < w.length + 1
            · have hnot : ¬ ((prev.2 + 1 = w.length + 1 ∧ c.2 = w.length + 1) ∨
                  (prev.2 = w.length + 1 ∧ c.2 + 1 = w.length + 1)) := by omega
              have ih' := (ih rest.length (by simp only [List.length_cons]; omega) c rest
                (fun x hx => hle x (by simp [hx]))
                (by
                  cases rest with
                  | nil => trivial
                  | cons c₂ r' => simpa using hadj 0 (by simp))
                (fun t ht => hadj (t + 1) (Nat.succ_lt_succ ht))
                (fun _ => by
                  have hl := hlast (List.cons_ne_nil prev (c :: rest))
                  simpa [List.getLast_cons] using hl) rfl).1 hcB
              have hne : prev.2 ≠ w.length + 1 := by omega
              rw [sliceAux_cons_some_neg c.1 _ hnot]
              simp only [ih', cellStepProd, hne]
              simp [List.getLast_cons (List.cons_ne_nil c rest)]
            · have hc_le := hle c (by simp)
              have hc_eq : c.2 = w.length + 1 := by omega
              have hp_eq : prev.2 + 1 = w.length + 1 := by
                cases d <;> simp [stepRel] at hd <;> omega
              have hcross : (prev.2 + 1 = w.length + 1 ∧ c.2 = w.length + 1) ∨
                  (prev.2 = w.length + 1 ∧ c.2 + 1 = w.length + 1) := Or.inl ⟨hp_eq, hc_eq⟩
              have ih' := (ih rest.length (by simp only [List.length_cons]; omega) c rest
                (fun x hx => hle x (by simp [hx]))
                (by
                  cases rest with
                  | nil => trivial
                  | cons c₂ r' => simpa using hadj 0 (by simp))
                (fun t ht => hadj (t + 1) (Nat.succ_lt_succ ht))
                (fun _ => by
                  have hl := hlast (List.cons_ne_nil prev (c :: rest))
                  simpa [List.getLast_cons] using hl) rfl).2 hc_eq
              have hne : prev.2 ≠ w.length + 1 := by omega
              rw [sliceAux_cons_some_pos c.1 _ hcross]
              simp only [ih', cellStepProd, hne]
              simp [List.getLast_cons (List.cons_ne_nil c rest)]
      · intro hp_eq
        cases cs with
        | nil =>
            have hfin := (hlast (List.cons_ne_nil prev [])).2
            obtain ⟨kf, hkf⟩ := Option.isSome_iff_exists.mp hfin
            simp only [List.getLast_singleton] at hkf
            simp [sliceAux, sliceFinal, hkf, cellStepProd, List.getLast_singleton, one_mul]
        | cons c rest =>
            obtain ⟨d, hd, htr⟩ := hfirst
            rw [hp_eq] at htr
            have htapeR : tapeAt w (w.length + 1) = TapeSym.rightEnd := tapeAt_last w
            rw [htapeR] at htr
            have hd_L : d = .L := by
              cases d with
              | L => rfl
              | R => exact absurd htr (A.not_hasTrans_rightEnd_R _ _)
            subst hd_L
            have hc_eq : c.2 = w.length := by
              simp only [stepRel] at hd; omega
            have hcross : (prev.2 + 1 = w.length + 1 ∧ c.2 = w.length + 1) ∨
                (prev.2 = w.length + 1 ∧ c.2 + 1 = w.length + 1) :=
              Or.inr ⟨hp_eq, by omega⟩
            have hdir : stateDir A prev.1 = .L := (hL.hasTrans_dir_eq htr).symm
            obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.mp htr
            have hsw : TwoWayRun.stepWeight A w prev c = k1 :=
              WalkSeg.stepWeight_eq_of_trans hd (by simpa [hp_eq, htapeR] using hk1)
            have ih' := (ih rest.length (by simp only [List.length_cons]; omega) c rest
              (fun x hx => hle x (by simp [hx]))
              (by
                cases rest with
                | nil => trivial
                | cons c₂ r' => simpa using hadj 0 (by simp))
              (fun t ht => hadj (t + 1) (Nat.succ_lt_succ ht))
              (fun _ => by
                have hl := hlast (List.cons_ne_nil prev (c :: rest))
                simpa [List.getLast_cons] using hl) rfl).1 (by omega)
            rw [sliceAux_cons_some_pos c.1 _ hcross]
            simp only [sliceFinal, hdir, hk1]
            rw [ih']
            simp only [cellStepProd, hp_eq, ↓reduceIte, hsw,
              List.getLast_cons (List.cons_ne_nil c rest), mul_assoc]

/-- Final-slice correctness for Proposition 3. -/
private theorem sliceFinal_of_run {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α} (ρ : TwoWayRun A w) :
    sliceFinal A (sliceOfRun ρ (w.length + 1)) =
      some (cellStepProd A w (w.length + 1) ρ.configs *
        (A.final (ρ.configs.getLast ρ.nonempty).1).getD 0) := by
  rcases ρ with ⟨configs, nonempty, head_pos, last_pos, head_init, last_final, valid_steps⟩
  have hmem_le : ∀ c ∈ configs, c.2 ≤ w.length + 1 :=
    fun _ hc => TwoWayRun.mem_pos_le ⟨configs, nonempty, head_pos, last_pos,
      head_init, last_final, valid_steps⟩ hc
  unfold sliceOfRun
  cases configs with
  | nil => exact absurd rfl nonempty
  | cons p0 rest =>
      have hp0_pos : p0.2 = 1 := by simpa using head_pos
      have hthm := sliceFinal_of_suffix hL p0 rest hmem_le
        (by
          cases rest with
          | nil => trivial
          | cons c₁ r' => simpa using valid_steps 0 (by simp))
        (fun t ht => by simpa using valid_steps (t + 1) (Nat.succ_lt_succ ht))
        (fun _ => ⟨last_pos, last_final⟩)
      by_cases hw : w.length = 0
      · have hB : w.length + 1 = 1 := by omega
        have h := hthm.2 (by omega)
        rwa [sliceAux_cons_none_pos hB]
      · have hB : w.length + 1 ≠ 1 := by omega
        have h := hthm.1 (by omega)
        rwa [sliceAux_cons_none_neg hB]

/-- Forward map of Proposition 3: converts any two-way run `ρ` of a `δ`-local automaton `A`
into a one-way run of `sliceAutomaton A` whose state sequence is `signature ρ`. -/
noncomputable def runToSlices {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α}
    (ρ : TwoWayRun A w) : OneWayRun (sliceAutomaton A) w where
  states := signature ρ
  init_mem := by
    change ((sliceAutomaton A).init (sliceOfRun ρ 1)).isSome = true
    simp [sliceAutomaton, sliceInit_of_run hL ρ]
  step_mem m := by
    change ((sliceAutomaton A).trans (sliceOfRun ρ (m.val + 1)) (w[m.val]'m.isLt)
      (sliceOfRun ρ (m.val + 2))).isSome = true
    rw [sliceTrans_of_run hL ρ m]
    rfl
  final_mem := by
    change ((sliceAutomaton A).final (sliceOfRun ρ (w.length + 1))).isSome = true
    simp [sliceAutomaton, sliceFinal_of_run hL ρ]

/-- Helper converting `(List.finRange n).map (fun i => f i.val)` product to `Finset.range n`. -/
private theorem prod_finRange_eq_prod_range {K : Type} [CommMonoid K] (n : ℕ) (f : ℕ → K) :
    ((List.finRange n).map fun i : Fin n => f i.val).prod = ∏ i ∈ Finset.range n, f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      simp only [Function.comp_def, Fin.val_zero, Fin.val_succ]
      rw [ih (fun i => f (i + 1)), Finset.prod_range_succ', mul_comm]

/-- `runToSlices` preserves exact computation weights over any commutative semiring `K`. -/
theorem runToSlices_weight {K Q α : Type} [CommSemiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α}
    (ρ : TwoWayRun A w) :
    (runToSlices hL ρ).weight = ρ.weight := by
  unfold OneWayRun.weight TwoWayRun.weight
  change (sliceInit A (sliceOfRun ρ 1)).getD 0 *
      OneWayRun.edgeProd (sliceAutomaton A) w (signature ρ) *
      (sliceFinal A (sliceOfRun ρ (w.length + 1))).getD 0 =
    (A.init (ρ.configs.head ρ.nonempty).1).getD 0 *
      TwoWayRun.chainProd A w ρ.configs *
      (A.final (ρ.configs.getLast ρ.nonempty).1).getD 0
  rw [sliceInit_of_run hL ρ, sliceFinal_of_run hL ρ]
  have hedge : OneWayRun.edgeProd (sliceAutomaton A) w (signature ρ) =
      ∏ i ∈ Finset.range w.length, cellStepProd A w (i + 1) ρ.configs := by
    unfold OneWayRun.edgeProd
    have hmap :
        (List.finRange w.length).map (fun i : Fin w.length =>
          ((sliceAutomaton A).trans (signature ρ i.castSucc) (w[i.val]'i.isLt)
            (signature ρ i.succ)).getD 0) =
          (List.finRange w.length).map (fun i : Fin w.length =>
            cellStepProd A w (i.val + 1) ρ.configs) := by
      apply List.map_congr_left
      intro m _
      have ht := sliceTrans_of_run hL ρ m
      change ((sliceAutomaton A).trans (sliceOfRun ρ (m.val + 1)) (w[m.val]'m.isLt)
        (sliceOfRun ρ (m.val + 2))).getD 0 = _
      rw [ht]
      rfl
    rw [hmap]
    exact prod_finRange_eq_prod_range w.length (fun i => cellStepProd A w (i + 1) ρ.configs)
  rw [hedge]
  have hchain : TwoWayRun.chainProd A w ρ.configs =
      cellStepProd A w 0 ρ.configs *
        (∏ i ∈ Finset.range w.length, cellStepProd A w (i + 1) ρ.configs) *
        cellStepProd A w (w.length + 1) ρ.configs := by
    rw [chainProd_eq_prod_cellStepProd A w (w.length + 1) ρ.configs (fun _ hc => ρ.mem_pos_le hc)]
    have hsplit : (∏ cell ∈ Finset.range (w.length + 1 + 1), cellStepProd A w cell ρ.configs) =
        cellStepProd A w 0 ρ.configs *
          ∏ i ∈ Finset.range (w.length + 1), cellStepProd A w (i + 1) ρ.configs := by
      rw [Finset.prod_range_succ', mul_comm]
    rw [hsplit, Finset.prod_range_succ (fun i => cellStepProd A w (i + 1) ρ.configs) w.length,
      mul_assoc]
  rw [hchain]
  simp only [Option.getD_some, mul_assoc]

/-- For a `δ`-local automaton `A`, the map `ρ ↦ signature ρ` (`runToSlices`) is injective. -/
theorem signature_injective {K Q α : Type} {A : WeightedTwoWayAuto K Q α}
    (hL : IsDeltaLocal A) {w : List α} {ρ₁ ρ₂ : TwoWayRun A w}
    (hsig : signature ρ₁ = signature ρ₂) :
    ρ₁ = ρ₂ := by
  have htake : ∀ k : ℕ, ρ₁.configs.take (k + 1) = ρ₂.configs.take (k + 1) := by
    intro k
    induction k with
    | zero =>
        cases h1 : ρ₁.configs with
        | nil => exact absurd h1 ρ₁.nonempty
        | cons c₁ r₁ =>
            cases h2 : ρ₂.configs with
            | nil => exact absurd h2 ρ₂.nonempty
            | cons c₂ r₂ =>
                have hp1 : c₁.2 = 1 := by simpa [h1] using ρ₁.head_pos
                have hp2 : c₂.2 = 1 := by simpa [h2] using ρ₂.head_pos
                have hs1 := congrFun hsig ⟨0, Nat.zero_lt_succ _⟩
                simp only [signature, sliceOfRun, h1, h2, sliceAux, ↓reduceIte] at hs1
                have hq : c₁.1 = c₂.1 := (List.cons.inj hs1).1
                have hc : c₁ = c₂ := Prod.ext hq (hp1.trans hp2.symm)
                simp [hc]
    | succ k ih =>
        by_cases h1 : k + 1 < ρ₁.configs.length
        · by_cases h2 : k + 1 < ρ₂.configs.length
          · have hk1 : k < ρ₁.configs.length := Nat.lt_of_succ_lt h1
            have hk2 : k < ρ₂.configs.length := Nat.lt_of_succ_lt h2
            have hck : ρ₁.configs[k]'hk1 = ρ₂.configs[k]'hk2 := by
              have hlen : k < (ρ₁.configs.take (k + 1)).length := by simp [hk1]
              have he1 : (ρ₁.configs.take (k + 1))[k]'hlen = ρ₁.configs[k]'hk1 :=
                List.getElem_take
              have he2 : (ρ₂.configs.take (k + 1))[k]'(by rw [← ih]; exact hlen) = ρ₂.configs[k]'hk2 :=
                List.getElem_take
              rw [← he1, ← he2]
              simp [ih]
            obtain ⟨d₁, hd₁, htr₁⟩ := ρ₁.valid_steps k h1
            obtain ⟨d₂, hd₂, htr₂⟩ := ρ₂.valid_steps k h2
            rw [hck] at htr₁ hd₁
            have hdir1 := hL.hasTrans_dir_eq htr₁
            have hdir2 := hL.hasTrans_dir_eq htr₂
            have hd_eq : d₁ = d₂ := hdir1.trans hdir2.symm
            subst hd_eq
            have hpos_eq : (ρ₁.configs[k + 1]'h1).2 = (ρ₂.configs[k + 1]'h2).2 :=
              stepRel_pos_unique hd₁ hd₂
            let j : ℕ := match d₁ with
              | .R => (ρ₂.configs[k]'hk2).2 + 1
              | .L => (ρ₂.configs[k]'hk2).2
            have hj1 : 1 ≤ j := by
              cases d₁ with
              | R => change 1 ≤ (ρ₂.configs[k]'hk2).2 + 1; omega
              | L =>
                  change 1 ≤ (ρ₂.configs[k]'hk2).2
                  simp only [stepRel] at hd₂
                  omega
            have hj2 : j ≤ w.length + 1 := by
              cases d₁ with
              | R =>
                  change (ρ₂.configs[k]'hk2).2 + 1 ≤ w.length + 1
                  simp only [stepRel] at hd₂
                  have hm : (ρ₂.configs[k + 1]'h2).2 ≤ w.length + 1 :=
                    ρ₂.mem_pos_le (List.getElem_mem h2)
                  omega
              | L =>
                  change (ρ₂.configs[k]'hk2).2 ≤ w.length + 1
                  exact ρ₂.mem_pos_le (List.getElem_mem hk2)
            have hsj := congrFun hsig ⟨j - 1, by omega⟩
            simp only [signature, Nat.sub_add_cancel hj1, sliceOfRun] at hsj
            have hsplit1 : ρ₁.configs = ρ₁.configs.take (k + 1) ++
                (ρ₁.configs[k + 1]'h1 :: ρ₁.configs.drop (k + 2)) := by
              conv_lhs => rw [← List.take_append_drop (k + 1) ρ₁.configs]
              congr 1
              exact List.drop_eq_getElem_cons h1
            have hsplit2 : ρ₂.configs = ρ₂.configs.take (k + 1) ++
                (ρ₂.configs[k + 1]'h2 :: ρ₂.configs.drop (k + 2)) := by
              conv_lhs => rw [← List.take_append_drop (k + 1) ρ₂.configs]
              congr 1
              exact List.drop_eq_getElem_cons h2
            have htne1 : ρ₁.configs.take (k + 1) ≠ [] := by
              intro hnil
              have := congrArg List.length hnil
              simp at this
              exact ρ₁.nonempty this
            have htne2 : ρ₂.configs.take (k + 1) ≠ [] := by
              intro hnil
              have := congrArg List.length hnil
              simp at this
              exact ρ₂.nonempty this
            have hlast1 : ((ρ₁.configs.take (k + 1)).getLast htne1).2 = (ρ₂.configs[k]'hk2).2 := by
              rw [List.getLast_eq_getElem]
              have hlen : (ρ₁.configs.take (k + 1)).length = k + 1 :=
                List.length_take_of_le (Nat.le_of_lt h1)
              have hidx : (ρ₁.configs.take (k + 1))[(ρ₁.configs.take (k + 1)).length - 1] =
                  ρ₁.configs[k]'hk1 := by
                simp only [hlen, Nat.add_sub_cancel, List.getElem_take]
              rw [hidx, hck]
            have hlast2 : ((ρ₂.configs.take (k + 1)).getLast htne2).2 = (ρ₂.configs[k]'hk2).2 := by
              rw [List.getLast_eq_getElem]
              have hlen : (ρ₂.configs.take (k + 1)).length = k + 1 :=
                List.length_take_of_le (Nat.le_of_lt h2)
              simp only [hlen, Nat.add_sub_cancel, List.getElem_take]
            have hcond1 : ((ρ₂.configs[k]'hk2).2 + 1 = j ∧ (ρ₁.configs[k + 1]'h1).2 = j) ∨
                ((ρ₂.configs[k]'hk2).2 = j ∧ (ρ₁.configs[k + 1]'h1).2 + 1 = j) := by
              cases d₁ with
              | R =>
                  have hj_eq : j = (ρ₂.configs[k]'hk2).2 + 1 := rfl
                  rw [hj_eq]
                  simp only [stepRel] at hd₁
                  exact Or.inl ⟨rfl, hd₁⟩
              | L =>
                  have hj_eq : j = (ρ₂.configs[k]'hk2).2 := rfl
                  rw [hj_eq]
                  simp only [stepRel] at hd₁
                  exact Or.inr ⟨rfl, hd₁.2⟩
            have hcond2 : ((ρ₂.configs[k]'hk2).2 + 1 = j ∧ (ρ₂.configs[k + 1]'h2).2 = j) ∨
                ((ρ₂.configs[k]'hk2).2 = j ∧ (ρ₂.configs[k + 1]'h2).2 + 1 = j) := by
              cases d₁ with
              | R =>
                  have hj_eq : j = (ρ₂.configs[k]'hk2).2 + 1 := rfl
                  rw [hj_eq]
                  simp only [stepRel] at hd₂
                  exact Or.inl ⟨rfl, hd₂⟩
              | L =>
                  have hj_eq : j = (ρ₂.configs[k]'hk2).2 := rfl
                  rw [hj_eq]
                  simp only [stepRel] at hd₂
                  exact Or.inr ⟨rfl, hd₂.2⟩
            conv_lhs at hsj => rw [hsplit1, sliceAux_append j none _ htne1, hlast1]
            conv_rhs at hsj => rw [hsplit2, sliceAux_append j none _ htne2, hlast2]
            rw [ih] at hsj
            have hrest_eq := List.append_cancel_left hsj
            rw [sliceAux_cons_some_pos (ρ₁.configs[k + 1]'h1).1 _ hcond1,
              sliceAux_cons_some_pos (ρ₂.configs[k + 1]'h2).1 _ hcond2] at hrest_eq
            have hst_eq : (ρ₁.configs[k + 1]'h1).1 = (ρ₂.configs[k + 1]'h2).1 :=
              (List.cons.inj hrest_eq).1
            have hc_eq : ρ₁.configs[k + 1]'h1 = ρ₂.configs[k + 1]'h2 :=
              Prod.ext hst_eq hpos_eq
            rw [List.take_succ_eq_append_getElem h1, List.take_succ_eq_append_getElem h2, ih,
              hc_eq]
          · -- `k + 1 < ρ₁.configs.length` and `ρ₂.configs.length ≤ k + 1` -> contradiction
            exfalso
            have hlen2 : ρ₂.configs.length ≤ k + 1 := by omega
            have htake2 : ρ₂.configs.take (k + 1) = ρ₂.configs := List.take_of_length_le hlen2
            have hlen_eq : (ρ₁.configs.take (k + 1)).length = ρ₂.configs.length := by
              rw [ih, htake2]
            have hmin : (ρ₁.configs.take (k + 1)).length = k + 1 :=
              List.length_take_of_le (Nat.le_of_lt h1)
            have hlen2_exact : ρ₂.configs.length = k + 1 := by omega
            have hk1 : k < ρ₁.configs.length := Nat.lt_of_succ_lt h1
            have hk2 : k < ρ₂.configs.length := by omega
            have hlast2 : (ρ₂.configs[k]'hk2).2 = w.length + 1 := by
              have hgl : ρ₂.configs.getLast ρ₂.nonempty = ρ₂.configs[k]'hk2 := by
                rw [List.getLast_eq_getElem]; simp [hlen2_exact]
              rw [← hgl]; exact ρ₂.last_pos
            obtain ⟨d₁, hd₁, htr₁⟩ := ρ₁.valid_steps k h1
            have hck : ρ₁.configs[k]'hk1 = ρ₂.configs[k]'hk2 := by
              have hopt : (ρ₁.configs.take (k + 1))[k]? = (ρ₂.configs.take (k + 1))[k]? :=
                congrArg (·[k]?) ih
              simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte,
                List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.some.injEq] at hopt
              exact hopt
            rw [hck, hlast2, tapeAt_last] at htr₁
            have hd_L : d₁ = .L := by
              cases d₁ with
              | L => rfl
              | R => exact absurd htr₁ (A.not_hasTrans_rightEnd_R _ _)
            subst hd_L
            rw [hck, hlast2] at hd₁
            have hc1_pos : (ρ₁.configs[k + 1]'h1).2 = w.length := by
              simp only [stepRel] at hd₁; omega
            have hsplit1 : ρ₁.configs = ρ₂.configs ++
                (ρ₁.configs[k + 1]'h1 :: ρ₁.configs.drop (k + 2)) := by
              conv_lhs => rw [← List.take_append_drop (k + 1) ρ₁.configs]
              rw [ih, htake2, List.drop_eq_getElem_cons h1]
            have hsB := congrFun hsig ⟨w.length, Nat.lt_succ_self w.length⟩
            simp only [signature, sliceOfRun] at hsB
            conv_lhs at hsB =>
              rw [hsplit1, sliceAux_append (w.length + 1) none ρ₂.configs ρ₂.nonempty,
                ρ₂.last_pos]
            have hcross : (w.length + 1 + 1 = w.length + 1 ∧ (ρ₁.configs[k + 1]'h1).2 = w.length + 1) ∨
                (w.length + 1 = w.length + 1 ∧ (ρ₁.configs[k + 1]'h1).2 + 1 = w.length + 1) :=
              Or.inr ⟨rfl, by omega⟩
            rw [sliceAux_cons_some_pos (ρ₁.configs[k + 1]'h1).1 _ hcross] at hsB
            have hlenB := congrArg List.length hsB
            simp at hlenB
        · by_cases h2 : k + 1 < ρ₂.configs.length
          · -- `ρ₁.configs.length ≤ k + 1` and `k + 1 < ρ₂.configs.length` -> symmetric contradiction
            exfalso
            have hlen1 : ρ₁.configs.length ≤ k + 1 := by omega
            have htake1 : ρ₁.configs.take (k + 1) = ρ₁.configs := List.take_of_length_le hlen1
            have hlen_eq : ρ₁.configs.length = (ρ₂.configs.take (k + 1)).length := by
              rw [← htake1, ih]
            have hmin : (ρ₂.configs.take (k + 1)).length = k + 1 :=
              List.length_take_of_le (Nat.le_of_lt h2)
            have hlen1_exact : ρ₁.configs.length = k + 1 := by omega
            have hk1 : k < ρ₁.configs.length := by omega
            have hk2 : k < ρ₂.configs.length := Nat.lt_of_succ_lt h2
            have hlast1 : (ρ₁.configs[k]'hk1).2 = w.length + 1 := by
              have hgl : ρ₁.configs.getLast ρ₁.nonempty = ρ₁.configs[k]'hk1 := by
                rw [List.getLast_eq_getElem]; simp [hlen1_exact]
              rw [← hgl]; exact ρ₁.last_pos
            obtain ⟨d₂, hd₂, htr₂⟩ := ρ₂.valid_steps k h2
            have hck : ρ₂.configs[k]'hk2 = ρ₁.configs[k]'hk1 := by
              have hopt : (ρ₂.configs.take (k + 1))[k]? = (ρ₁.configs.take (k + 1))[k]? :=
                congrArg (·[k]?) ih.symm
              simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte,
                List.getElem?_eq_getElem hk2, List.getElem?_eq_getElem hk1, Option.some.injEq] at hopt
              exact hopt
            rw [hck, hlast1, tapeAt_last] at htr₂
            have hd_L : d₂ = .L := by
              cases d₂ with
              | L => rfl
              | R => exact absurd htr₂ (A.not_hasTrans_rightEnd_R _ _)
            subst hd_L
            rw [hck, hlast1] at hd₂
            have hc2_pos : (ρ₂.configs[k + 1]'h2).2 = w.length := by
              simp only [stepRel] at hd₂; omega
            have hsplit2 : ρ₂.configs = ρ₁.configs ++
                (ρ₂.configs[k + 1]'h2 :: ρ₂.configs.drop (k + 2)) := by
              conv_lhs => rw [← List.take_append_drop (k + 1) ρ₂.configs]
              rw [← ih, htake1, List.drop_eq_getElem_cons h2]
            have hsB := congrFun hsig ⟨w.length, Nat.lt_succ_self w.length⟩
            simp only [signature, sliceOfRun] at hsB
            conv_rhs at hsB =>
              rw [hsplit2, sliceAux_append (w.length + 1) none ρ₁.configs ρ₁.nonempty,
                ρ₁.last_pos]
            have hcross : (w.length + 1 + 1 = w.length + 1 ∧ (ρ₂.configs[k + 1]'h2).2 = w.length + 1) ∨
                (w.length + 1 = w.length + 1 ∧ (ρ₂.configs[k + 1]'h2).2 + 1 = w.length + 1) :=
              Or.inr ⟨rfl, by omega⟩
            rw [sliceAux_cons_some_pos (ρ₂.configs[k + 1]'h2).1 _ hcross] at hsB
            have hlenB := congrArg List.length hsB
            simp at hlenB
          · have hlen1 : ρ₁.configs.length ≤ k + 1 := by omega
            have hlen2 : ρ₂.configs.length ≤ k + 1 := by omega
            rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
            rw [← List.take_of_length_le hlen1, ← List.take_of_length_le hlen2]
            exact ih
  apply TwoWayRun.ext
  have hmax := htake (max ρ₁.configs.length ρ₂.configs.length)
  rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hmax

/-- `runToSlices` is injective on runs of a `δ`-local automaton. -/
theorem runToSlices_injective {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α} :
    Function.Injective (runToSlices hL (w := w)) := by
  intro ρ₁ ρ₂ h
  exact signature_injective hL (congrArg OneWayRun.states h)

/-! ## Section 3: Rebuilding Two-Way Runs from Slice Sequences (Proposition 3, converse) -/

/-- One step of a left trace at border `b`. From a cell `< b` it must be a genuine transition of
`A`. From cell `b` it is a placeholder jump to cell `b - 1`: in the eventual run this jump is
replaced by an excursion through the cells `≥ b`, which a later extension fills in. -/
def LeftStepOK {K Q α : Type} (A : WeightedTwoWayAuto K Q α) (w : List α) (b : ℕ)
    (c c' : Q × ℕ) : Prop :=
  (c.2 < b ∧ ∃ d : Dir, stepRel c.2 d c'.2 ∧ A.HasTrans c.1 (tapeAt w c.2) d c'.1) ∨
    (c.2 = b ∧ c'.2 + 1 = b)

/-- Every adjacent pair of a configuration list satisfies `LeftStepOK` at border `b`. -/
def LeftChain {K Q α : Type} (A : WeightedTwoWayAuto K Q α) (w : List α) (b : ℕ) :
    List (Q × ℕ) → Prop
  | [] => True
  | [_] => True
  | c :: c' :: cs => LeftStepOK A w b c c' ∧ LeftChain A w b (c' :: cs)

/-- Every adjacent pair of a configuration list is a genuine transition of `A`. -/
def RealChain {K Q α : Type} (A : WeightedTwoWayAuto K Q α) (w : List α) :
    List (Q × ℕ) → Prop
  | [] => True
  | [_] => True
  | c :: c' :: cs =>
      (∃ d : Dir, stepRel c.2 d c'.2 ∧ A.HasTrans c.1 (tapeAt w c.2) d c'.1) ∧
        RealChain A w (c' :: cs)

/-- The last configuration of a list sits at cell `b` (vacuous on the empty list). -/
def EndsAt {Q : Type} (b : ℕ) : List (Q × ℕ) → Prop
  | [] => True
  | [c] => c.2 = b
  | _ :: c' :: cs => EndsAt b (c' :: cs)

/-- `LeftChain` on `x :: cs` splits into a condition on the first step and the tail chain. -/
theorem leftChain_cons_iff {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α} {b : ℕ}
    (x : Q × ℕ) (cs : List (Q × ℕ)) :
    LeftChain A w b (x :: cs) ↔
      (∀ y ∈ cs.head?, LeftStepOK A w b x y) ∧ LeftChain A w b cs := by
  cases cs with
  | nil => simp [LeftChain]
  | cons y cs => simp [LeftChain]

/-- `EndsAt` passes to the tail of a list. -/
theorem EndsAt.tail {Q : Type} {b : ℕ} {x : Q × ℕ} {cs : List (Q × ℕ)}
    (h : EndsAt b (x :: cs)) : EndsAt b cs := by
  cases cs with
  | nil => trivial
  | cons y cs => exact h

/-- `EndsAt` for `x :: cs` follows from `EndsAt` for `cs`, plus `x` at `b` when `cs = []`. -/
theorem EndsAt.cons {Q : Type} {b : ℕ} {x : Q × ℕ} {cs : List (Q × ℕ)}
    (hx : cs = [] → x.2 = b) (h : EndsAt b cs) : EndsAt b (x :: cs) := by
  cases cs with
  | nil => exact hx rfl
  | cons y cs => exact h

/-- On a nonempty list, `EndsAt b` says that the last configuration sits at cell `b`. -/
theorem EndsAt.getLast_snd {Q : Type} {b : ℕ} :
    ∀ {L : List (Q × ℕ)}, EndsAt b L → ∀ h : L ≠ [], (L.getLast h).2 = b
  | [], _, h => absurd rfl h
  | [_], hE, _ => hE
  | _ :: c' :: cs, hE, _ => by
      rw [List.getLast_cons (List.cons_ne_nil c' cs)]
      exact EndsAt.getLast_snd (L := c' :: cs) hE (List.cons_ne_nil c' cs)

/-- A `RealChain` provides exactly the `valid_steps` field of a `TwoWayRun`. -/
theorem RealChain.valid_steps {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α} :
    ∀ {L : List (Q × ℕ)}, RealChain A w L →
      ∀ j (hj : j + 1 < L.length),
        ∃ d : Dir, stepRel (L[j]'(Nat.lt_of_succ_lt hj)).2 d L[j + 1].2 ∧
          A.HasTrans (L[j]'(Nat.lt_of_succ_lt hj)).1
            (tapeAt w (L[j]'(Nat.lt_of_succ_lt hj)).2) d L[j + 1].1
  | [], _, _, hj => by simp at hj
  | [_], _, _, hj => by simp at hj
  | _ :: _ :: _, h, 0, _ => h.1
  | _ :: c' :: cs, h, j + 1, hj =>
      RealChain.valid_steps (L := c' :: cs) h.2 j (by simpa using hj)

/-- `sliceAux` of `c :: X` depends on `X` only through `sliceAux j (some c.2) X`. -/
private theorem sliceAux_cons_congr {Q : Type} {j : ℕ} (p₀ : Option ℕ) (c : Q × ℕ)
    {X Y : List (Q × ℕ)} (h : sliceAux j (some c.2) X = sliceAux j (some c.2) Y) :
    sliceAux j p₀ (c :: X) = sliceAux j p₀ (c :: Y) := by
  rcases c with ⟨q, i⟩
  dsimp only at h
  cases p₀ <;> simp only [sliceAux, h]

/-- For borders `j ≥ 1`, a list starting at cell `1` has the same slice whether it is scanned
from the start or from a virtual predecessor at cell `0`. -/
private theorem sliceAux_none_eq_some_zero {Q : Type} {j : ℕ} (hj : 1 ≤ j) (p : Q)
    (cs : List (Q × ℕ)) :
    sliceAux j none ((p, 1) :: cs) = sliceAux j (some 0) ((p, 1) :: cs) := by
  by_cases h : j = 1
  · rw [sliceAux_cons_none_pos h, sliceAux_cons_some_pos p cs (Or.inl ⟨by omega, by omega⟩)]
  · rw [sliceAux_cons_none_neg h, sliceAux_cons_some_neg p cs (by omega)]

section ThetaEtaSupport

variable {K Q α : Type} [Semiring K] {A : WeightedTwoWayAuto K Q α} {a : α}

/-- `θ` rejects an empty left slice. -/
private theorem thetaAux_nil (v : List Q) : thetaAux A a [] v = none := by
  rw [thetaAux.eq_def]

/-- `θ` rejects a leftward state with no matching return state. -/
private theorem thetaAux_single_L {p : Q} (v : List Q) (hdir : stateDir A p = .L) :
    thetaAux A a [p] v = none := by
  rw [thetaAux.eq_def]
  simp [hdir]

/-- `θ` rejects a rightward state when the right slice is exhausted. -/
private theorem thetaAux_R_nil {p : Q} (u' : List Q) (hdir : stateDir A p = .R) :
    thetaAux A a (p :: u') [] = none := by
  rw [thetaAux.eq_def]
  simp [hdir]

/-- `η` rejects leftover left-slice states once the right slice is exhausted. -/
private theorem etaAux_cons_nil (q : Q) (u : List Q) : etaAux A a (q :: u) [] = none := by
  rw [etaAux.eq_def]

/-- `η` rejects a rightward right-entry state with no matching exit state. -/
private theorem etaAux_R_single (u : List Q) {r : Q} (hdir : stateDir A r = .R) :
    etaAux A a u [r] = none := by
  cases u <;> rw [etaAux.eq_def] <;> simp [hdir]

/-- `η` rejects a leftward right-entry state when the left slice is exhausted. -/
private theorem etaAux_L_nil {r : Q} (v' : List Q) (hdir : stateDir A r = .L) :
    etaAux A a [] (r :: v') = none := by
  rw [etaAux.eq_def]
  simp [hdir]

/-- Support extraction for `θ` on a leftward head state. -/
private theorem thetaAux_cons_L_ne_none {p q : Q} {u'' v : List Q}
    (hdir : stateDir A p = .L) (h : thetaAux A a (p :: q :: u'') v ≠ none) :
    A.HasTrans p (.sym a) .L q ∧ thetaAux A a u'' v ≠ none := by
  rw [thetaAux_cons_L _ _ hdir] at h
  split at h
  · rename_i w1 w2 h1 h2
    exact ⟨by simp [WeightedTwoWayAuto.HasTrans, h1], by simp [h2]⟩
  · exact absurd rfl h

/-- Support extraction for `θ` on a rightward head state. -/
private theorem thetaAux_cons_R_ne_none {p q : Q} {u' v' : List Q}
    (hdir : stateDir A p = .R) (h : thetaAux A a (p :: u') (q :: v') ≠ none) :
    A.HasTrans p (.sym a) .R q ∧ etaAux A a u' v' ≠ none := by
  rw [thetaAux_cons_R _ _ hdir] at h
  split at h
  · rename_i w1 w2 h1 h2
    exact ⟨by simp [WeightedTwoWayAuto.HasTrans, h1], by simp [h2]⟩
  · exact absurd rfl h

/-- Support extraction for `η` on a rightward right-entry state. -/
private theorem etaAux_cons_R_ne_none {r s : Q} {u v'' : List Q}
    (hdir : stateDir A r = .R) (h : etaAux A a u (r :: s :: v'') ≠ none) :
    A.HasTrans r (.sym a) .R s ∧ etaAux A a u v'' ≠ none := by
  rw [etaAux_cons_R _ _ hdir] at h
  split at h
  · rename_i w1 w2 h1 h2
    exact ⟨by simp [WeightedTwoWayAuto.HasTrans, h1], by simp [h2]⟩
  · exact absurd rfl h

/-- Support extraction for `η` on a leftward right-entry state. -/
private theorem etaAux_cons_L_ne_none {q r : Q} {u' v' : List Q}
    (hdir : stateDir A r = .L) (h : etaAux A a (q :: u') (r :: v') ≠ none) :
    A.HasTrans r (.sym a) .L q ∧ thetaAux A a u' v' ≠ none := by
  rw [etaAux_cons_L _ _ hdir] at h
  split at h
  · rename_i w1 w2 h1 h2
    exact ⟨by simp [WeightedTwoWayAuto.HasTrans, h1], by simp [h2]⟩
  · exact absurd rfl h

end ThetaEtaSupport

/-- **Extension step of the converse of Proposition 3.** Let `b` be an interior border whose
cell holds letter `a`. A left trace at border `b` (a configuration list whose genuine steps stay
in cells `< b`) can be extended, guided by an accepting `θ`/`η` evaluation on its slice `u` at
border `b` and the next slice `v`, to a left trace at border `b + 1` whose slice at `b + 1` is
`v` while all slices at borders `≤ b` are unchanged.

The first conjunct handles a suffix `c :: tl` scanned after a predecessor at cell `pp < b`
(mode `θ`); the second handles the suffix `rest` following a configuration at cell `b` that has
just stepped right into cell `b + 1` (mode `η`). Both are proved by strong induction on the
combined length of the remaining suffix and the remaining right slice. -/
private theorem leftTrace_extend_aux {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {w : List α} (b : ℕ) (hb1 : 1 ≤ b) (a : α)
    (htape : tapeAt w b = .sym a) :
    ∀ N : ℕ,
      (∀ (pp : ℕ) (c : Q × ℕ) (tl : List (Q × ℕ)) (v : List Q),
        tl.length + v.length < N →
        pp < b → (c.2 + 1 = pp ∨ pp + 1 = c.2) →
        LeftChain A w b (c :: tl) → (∀ x ∈ c :: tl, x.2 ≤ b) → EndsAt b (c :: tl) →
        thetaAux A a (sliceAux b (some pp) (c :: tl)) v ≠ none →
        ∃ tl' : List (Q × ℕ), LeftChain A w (b + 1) (c :: tl') ∧
          (∀ x ∈ c :: tl', x.2 ≤ b + 1) ∧ EndsAt (b + 1) (c :: tl') ∧
          sliceAux (b + 1) (some pp) (c :: tl') = v ∧
          ∀ j ≤ b, sliceAux j (some pp) (c :: tl') = sliceAux j (some pp) (c :: tl)) ∧
      (∀ (rest : List (Q × ℕ)) (v : List Q),
        rest.length + v.length < N →
        LeftChain A w b rest → (∀ y ∈ rest.head?, y.2 + 1 = b) →
        (∀ x ∈ rest, x.2 ≤ b) → EndsAt b rest →
        etaAux A a (sliceAux b (some b) rest) v ≠ none →
        ∃ cs : List (Q × ℕ), LeftChain A w (b + 1) cs ∧ (∀ y ∈ cs.head?, y.2 = b) ∧
          (∀ x ∈ cs, x.2 ≤ b + 1) ∧ EndsAt (b + 1) cs ∧
          sliceAux (b + 1) (some (b + 1)) cs = v ∧
          ∀ j ≤ b, sliceAux j (some (b + 1)) cs = sliceAux j (some b) rest) := by
  intro N
  induction N with
  | zero =>
      exact ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
      refine ⟨?_, ?_⟩
      · intro pp c tl v hN hpp hadj hch hle hend hθ
        by_cases hcb : c.2 < b
        · -- `c` stays strictly left of border `b`: copy it and recurse.
          cases tl with
          | nil => exact absurd (show c.2 = b from hend) (by omega)
          | cons c₂ tl₂ =>
              have hnot : ¬ ((pp + 1 = b ∧ c.2 = b) ∨ (pp = b ∧ c.2 + 1 = b)) := by omega
              rw [sliceAux_cons_some_neg c.1 _ hnot] at hθ
              have hch2 : LeftStepOK A w b c c₂ ∧ LeftChain A w b (c₂ :: tl₂) := hch
              have hreal : ∃ d : Dir, stepRel c.2 d c₂.2 ∧
                  A.HasTrans c.1 (tapeAt w c.2) d c₂.1 := by
                rcases hch2.1 with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · omega
              have hadj₂ : c₂.2 + 1 = c.2 ∨ c.2 + 1 = c₂.2 := by
                obtain ⟨d, hd, _⟩ := hreal
                cases d <;> simp [stepRel] at hd <;> omega
              obtain ⟨tl', h1, h2, h3, h4, h5⟩ := ih.1 c.2 c₂ tl₂ v
                (by simp only [List.length_cons] at hN; omega) hcb hadj₂ hch2.2
                (fun x hx => hle x (List.mem_cons_of_mem _ hx)) hend hθ
              refine ⟨c₂ :: tl', ⟨Or.inl ⟨by omega, hreal⟩, h1⟩, ?_, h3, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · omega
                · exact h2 x hx
              · rw [sliceAux_cons_some_neg (j := b + 1) (prev := pp) (i := c.2) c.1 _
                  (by omega)]
                exact h4
              · intro j hj
                exact sliceAux_cons_congr _ c (h5 j hj)
        · -- `c` has just entered cell `b` from cell `b - 1`.
          have hcb' : c.2 = b := by
            have := hle c List.mem_cons_self
            omega
          have hcross : (pp + 1 = b ∧ c.2 = b) ∨ (pp = b ∧ c.2 + 1 = b) :=
            Or.inl ⟨by omega, hcb'⟩
          rw [sliceAux_cons_some_pos c.1 _ hcross] at hθ
          have htapec : tapeAt w c.2 = .sym a := by rw [hcb']; exact htape
          cases hdir : stateDir A c.1 with
          | L =>
              -- `c` steps back into cell `b - 1`: the placeholder jump becomes genuine.
              cases tl with
              | nil =>
                  exact absurd (thetaAux_single_L v hdir) (by simpa [sliceAux] using hθ)
              | cons y tl₂ =>
                  have hch2 : LeftStepOK A w b c y ∧ LeftChain A w b (y :: tl₂) := hch
                  have hy : y.2 + 1 = b := by
                    rcases hch2.1 with ⟨h, _⟩ | ⟨_, h⟩
                    · omega
                    · exact h
                  have hcy : (c.2 + 1 = b ∧ y.2 = b) ∨ (c.2 = b ∧ y.2 + 1 = b) :=
                    Or.inr ⟨hcb', hy⟩
                  rw [sliceAux_cons_some_pos y.1 _ hcy] at hθ
                  obtain ⟨htr, hθ'⟩ := thetaAux_cons_L_ne_none hdir hθ
                  cases tl₂ with
                  | nil => exact absurd (show y.2 = b from hend) (by omega)
                  | cons c' tl₃ =>
                      have hch3 : LeftStepOK A w b y c' ∧ LeftChain A w b (c' :: tl₃) :=
                        hch2.2
                      have hreal : ∃ d : Dir, stepRel y.2 d c'.2 ∧
                          A.HasTrans y.1 (tapeAt w y.2) d c'.1 := by
                        rcases hch3.1 with ⟨_, h⟩ | ⟨h, _⟩
                        · exact h
                        · omega
                      have hadj' : c'.2 + 1 = y.2 ∨ y.2 + 1 = c'.2 := by
                        obtain ⟨d, hd, _⟩ := hreal
                        cases d <;> simp [stepRel] at hd <;> omega
                      obtain ⟨tl', h1, h2, h3, h4, h5⟩ := ih.1 y.2 c' tl₃ v
                        (by simp only [List.length_cons] at hN; omega) (by omega) hadj' hch3.2
                        (fun x hx => hle x (by simp [hx])) hend hθ'
                      have hstep : LeftStepOK A w (b + 1) c y :=
                        Or.inl ⟨by omega, .L, ⟨by omega, by omega⟩, by rw [htapec]; exact htr⟩
                      refine ⟨y :: c' :: tl', ⟨hstep, Or.inl ⟨by omega, hreal⟩, h1⟩, ?_, h3,
                        ?_, ?_⟩
                      · intro x hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · omega
                        rcases List.mem_cons.mp hx with rfl | hx
                        · omega
                        exact h2 x hx
                      · rw [sliceAux_cons_some_neg c.1 _ (by omega),
                          sliceAux_cons_some_neg y.1 _ (by omega)]
                        exact h4
                      · intro j hj
                        exact sliceAux_cons_congr _ c (sliceAux_cons_congr _ y (h5 j hj))
          | R =>
              -- `c` steps right into cell `b + 1`: open an excursion handled by mode `η`.
              cases v with
              | nil => exact absurd (thetaAux_R_nil _ hdir) hθ
              | cons q v' =>
                  obtain ⟨htr, hη⟩ := thetaAux_cons_R_ne_none hdir hθ
                  rw [hcb'] at hη
                  have hsplit := (leftChain_cons_iff c tl).mp hch
                  have hhead : ∀ y ∈ tl.head?, y.2 + 1 = b := by
                    intro y hy
                    rcases hsplit.1 y hy with ⟨h, _⟩ | ⟨_, h⟩
                    · omega
                    · exact h
                  obtain ⟨cs, h1, h2, h3, h4, h5, h6⟩ := ih.2 tl v'
                    (by simp only [List.length_cons] at hN; omega) hsplit.2 hhead
                    (fun x hx => hle x (List.mem_cons_of_mem _ hx)) hend.tail hη
                  have hstep : LeftStepOK A w (b + 1) c (q, b + 1) :=
                    Or.inl ⟨by omega, .R, by show b + 1 = c.2 + 1; omega,
                      by rw [htapec]; exact htr⟩
                  have hchq : LeftChain A w (b + 1) ((q, b + 1) :: cs) :=
                    (leftChain_cons_iff _ _).mpr
                      ⟨fun y hy => Or.inr ⟨rfl, by have := h2 y hy; omega⟩, h1⟩
                  refine ⟨(q, b + 1) :: cs, ⟨hstep, hchq⟩, ?_,
                    EndsAt.cons (fun h => by simp at h) (EndsAt.cons (fun _ => rfl) h4), ?_, ?_⟩
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx
                    · omega
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact le_rfl
                    exact h3 x hx
                  · rw [sliceAux_cons_some_neg c.1 _ (by omega),
                      sliceAux_cons_some_pos q _ (Or.inl ⟨by omega, rfl⟩), h5]
                  · intro j hj
                    refine sliceAux_cons_congr _ c ?_
                    rw [sliceAux_cons_some_neg q _ (by omega), hcb']
                    exact h6 j hj
      · intro rest v hN hch hhead hle hend hη
        cases v with
        | nil =>
            cases rest with
            | nil => exact ⟨[], trivial, by simp, by simp, trivial, rfl, fun _ _ => rfl⟩
            | cons y rest' =>
                have hy : y.2 + 1 = b := hhead y rfl
                rw [sliceAux_cons_some_pos y.1 _ (Or.inr ⟨rfl, hy⟩)] at hη
                exact absurd (etaAux_cons_nil _ _) hη
        | cons r v₁ =>
            cases hdir : stateDir A r with
            | R =>
                -- `r` re-enters cell `b` from the right and immediately returns right.
                cases v₁ with
                | nil => exact absurd (etaAux_R_single _ hdir) hη
                | cons s v₂ =>
                    obtain ⟨htr, hη'⟩ := etaAux_cons_R_ne_none hdir hη
                    obtain ⟨cs, h1, h2, h3, h4, h5, h6⟩ := ih.2 rest v₂
                      (by simp only [List.length_cons] at hN; omega) hch hhead hle hend hη'
                    have htr' : A.HasTrans r (tapeAt w b) .R s := by
                      rw [htape]
                      exact htr
                    have hstep : LeftStepOK A w (b + 1) (r, b) (s, b + 1) :=
                      Or.inl ⟨by omega, .R, rfl, htr'⟩
                    have hchs : LeftChain A w (b + 1) ((s, b + 1) :: cs) :=
                      (leftChain_cons_iff _ _).mpr
                        ⟨fun y hy => Or.inr ⟨rfl, by have := h2 y hy; omega⟩, h1⟩
                    refine ⟨(r, b) :: (s, b + 1) :: cs, ⟨hstep, hchs⟩, by simp, ?_,
                      EndsAt.cons (fun h => by simp at h) (EndsAt.cons (fun _ => rfl) h4),
                      ?_, ?_⟩
                    · intro x hx
                      rcases List.mem_cons.mp hx with rfl | hx
                      · show b ≤ b + 1
                        omega
                      rcases List.mem_cons.mp hx with rfl | hx
                      · exact le_rfl
                      exact h3 x hx
                    · rw [sliceAux_cons_some_pos r _ (Or.inr ⟨rfl, rfl⟩),
                        sliceAux_cons_some_pos s _ (Or.inl ⟨rfl, rfl⟩), h5]
                    · intro j hj
                      rw [sliceAux_cons_some_neg r _ (by omega),
                        sliceAux_cons_some_neg s _ (by omega)]
                      exact h6 j hj
            | L =>
                -- `r` re-enters cell `b` from the right and steps back into cell `b - 1`.
                cases rest with
                | nil => exact absurd (etaAux_L_nil _ hdir) (by simpa [sliceAux] using hη)
                | cons y rest₂ =>
                    have hy : y.2 + 1 = b := hhead y rfl
                    rw [sliceAux_cons_some_pos y.1 _ (Or.inr ⟨rfl, hy⟩)] at hη
                    obtain ⟨htr, hθ'⟩ := etaAux_cons_L_ne_none hdir hη
                    cases rest₂ with
                    | nil => exact absurd (show y.2 = b from hend) (by omega)
                    | cons c' tl =>
                        have hch2 : LeftStepOK A w b y c' ∧ LeftChain A w b (c' :: tl) := hch
                        have hreal : ∃ d : Dir, stepRel y.2 d c'.2 ∧
                            A.HasTrans y.1 (tapeAt w y.2) d c'.1 := by
                          rcases hch2.1 with ⟨_, h⟩ | ⟨h, _⟩
                          · exact h
                          · omega
                        have hadj' : c'.2 + 1 = y.2 ∨ y.2 + 1 = c'.2 := by
                          obtain ⟨d, hd, _⟩ := hreal
                          cases d <;> simp [stepRel] at hd <;> omega
                        obtain ⟨tl', h1, h2, h3, h4, h5⟩ := ih.1 y.2 c' tl v₁
                          (by simp only [List.length_cons] at hN; omega) (by omega) hadj'
                          hch2.2 (fun x hx => hle x (by simp [hx])) hend hθ'
                        have htr' : A.HasTrans r (tapeAt w b) .L y.1 := by
                          rw [htape]
                          exact htr
                        have hstep : LeftStepOK A w (b + 1) (r, b) y :=
                          Or.inl ⟨by omega, .L, ⟨by omega, hy⟩, htr'⟩
                        refine ⟨(r, b) :: y :: c' :: tl', ⟨hstep, Or.inl ⟨by omega, hreal⟩, h1⟩,
                          by simp, ?_, h3, ?_, ?_⟩
                        · intro x hx
                          rcases List.mem_cons.mp hx with rfl | hx
                          · show b ≤ b + 1
                            omega
                          rcases List.mem_cons.mp hx with rfl | hx
                          · omega
                          exact h2 x hx
                        · rw [sliceAux_cons_some_pos r _ (Or.inr ⟨rfl, rfl⟩),
                            sliceAux_cons_some_neg y.1 _ (by omega), h4]
                        · intro j hj
                          rw [sliceAux_cons_some_neg r _ (by omega)]
                          exact sliceAux_cons_congr _ y (h5 j hj)

/-- Support extraction for the initial-slice tail `I_C` on a `⊢`-bounce pair `q, r`. -/
private theorem sliceInitTail_cons_cons_ne_none {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {q r : Q} {rest : List Q}
    (h : sliceInitTail A (q :: r :: rest) ≠ none) :
    A.HasTrans q .leftEnd .R r ∧ sliceInitTail A rest ≠ none := by
  simp only [sliceInitTail] at h
  cases hd : stateDir A q with
  | L => simp [hd] at h
  | R =>
      simp only [hd] at h
      split at h
      · rename_i w1 w2 h1 h2
        exact ⟨by simp [WeightedTwoWayAuto.HasTrans, h1], by simp [h2]⟩
      · exact absurd rfl h

/-- Support extraction for the final-slice weight `T_C` on a `⊣`-bounce pair `p, q`. -/
private theorem sliceFinal_cons_cons_ne_none {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {p q : Q} {rest : List Q}
    (h : sliceFinal A (p :: q :: rest) ≠ none) :
    A.HasTrans p .rightEnd .L q ∧ sliceFinal A rest ≠ none := by
  simp only [sliceFinal] at h
  cases hd : stateDir A p with
  | R => simp [hd] at h
  | L =>
      simp only [hd] at h
      split at h
      · rename_i w1 w2 h1 h2
        exact ⟨by simp [WeightedTwoWayAuto.HasTrans, h1], by simp [h2]⟩
      · exact absurd rfl h

/-- The `⊢`-bounce tail of an accepted initial slice yields a left trace suffix at border `1`. -/
private theorem leftTrace_initTail {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {w : List α} :
    ∀ (N : ℕ) (rest : List Q), rest.length < N → sliceInitTail A rest ≠ none →
      ∃ cs : List (Q × ℕ), LeftChain A w 1 cs ∧ (∀ y ∈ cs.head?, y.2 + 1 = 1) ∧
        (∀ x ∈ cs, x.2 ≤ 1) ∧ EndsAt 1 cs ∧ sliceAux 1 (some 1) cs = rest := by
  intro N
  induction N with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ N ih =>
      intro rest hN h
      match rest, hN, h with
      | [], _, _ => exact ⟨[], trivial, by simp, by simp, trivial, rfl⟩
      | [q], _, h => exact absurd (by simp [sliceInitTail]) h
      | q :: r :: rest', hN, h =>
          obtain ⟨htr, h'⟩ := sliceInitTail_cons_cons_ne_none h
          obtain ⟨cs, h1, h2, h3, h4, h5⟩ := ih rest'
            (by simp only [List.length_cons] at hN; omega) h'
          have hstep : LeftStepOK A w 1 (q, 0) (r, 1) := Or.inl ⟨by omega, .R, rfl, htr⟩
          have hchr : LeftChain A w 1 ((r, 1) :: cs) :=
            (leftChain_cons_iff _ _).mpr ⟨fun y hy => Or.inr ⟨rfl, h2 y hy⟩, h1⟩
          refine ⟨(q, 0) :: (r, 1) :: cs, ⟨hstep, hchr⟩, by simp, ?_,
            EndsAt.cons (fun h => by simp at h) (EndsAt.cons (fun _ => rfl) h4), ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · show 0 ≤ 1
              omega
            rcases List.mem_cons.mp hx with rfl | hx
            · exact le_rfl
            exact h3 x hx
          · rw [sliceAux_cons_some_pos q _ (Or.inr ⟨rfl, rfl⟩),
              sliceAux_cons_some_pos r _ (Or.inl ⟨rfl, rfl⟩), h5]

/-- An accepted initial slice `u` yields a left trace at border `1` whose slice there is `u`. -/
private theorem leftTrace_init {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {w : List α} (u : List Q) (h : sliceInit A u ≠ none) :
    ∃ (p : Q) (cs : List (Q × ℕ)), A.IsInit p ∧ LeftChain A w 1 ((p, 1) :: cs) ∧
      (∀ x ∈ (p, 1) :: cs, x.2 ≤ 1) ∧ EndsAt 1 ((p, 1) :: cs) ∧
      sliceAux 1 none ((p, 1) :: cs) = u := by
  cases u with
  | nil => exact absurd rfl h
  | cons p rest =>
      simp only [sliceInit] at h
      split at h
      · rename_i w0 wt h0 ht
        obtain ⟨cs, h1, h2, h3, h4, h5⟩ :=
          leftTrace_initTail (A := A) (w := w) (rest.length + 1) rest (Nat.lt_succ_self _)
            (by simp [ht])
        refine ⟨p, cs, by simp [WeightedTwoWayAuto.IsInit, h0],
          (leftChain_cons_iff _ _).mpr ⟨fun y hy => Or.inr ⟨rfl, h2 y hy⟩, h1⟩, ?_,
          EndsAt.cons (fun _ => rfl) h4, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          exact h3 x hx
        · rw [sliceAux_cons_none_pos rfl, h5]
      · exact absurd rfl h

/-- At the final border `|w| + 1`, an accepted final slice turns every placeholder jump of a left
trace into a genuine `⊣`-bounce and certifies that the last state is final. -/
private theorem leftTrace_final {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {w : List α} :
    ∀ (cs : List (Q × ℕ)) (prev : Q × ℕ),
      LeftChain A w (w.length + 1) (prev :: cs) → EndsAt (w.length + 1) (prev :: cs) →
      (prev.2 < w.length + 1 →
        sliceFinal A (sliceAux (w.length + 1) (some prev.2) cs) ≠ none →
        RealChain A w (prev :: cs) ∧ ∀ h, A.IsFinal ((prev :: cs).getLast h).1) ∧
      (prev.2 = w.length + 1 →
        sliceFinal A (prev.1 :: sliceAux (w.length + 1) (some prev.2) cs) ≠ none →
        RealChain A w (prev :: cs) ∧ ∀ h, A.IsFinal ((prev :: cs).getLast h).1) := by
  intro cs
  induction cs with
  | nil =>
      intro prev _ hend
      refine ⟨fun hlt _ => absurd (show prev.2 = w.length + 1 from hend) (by omega), ?_⟩
      intro _ hfin
      refine ⟨trivial, fun _ => ?_⟩
      simp only [sliceAux, sliceFinal] at hfin
      exact Option.ne_none_iff_isSome.mp hfin
  | cons c rest ih =>
      intro prev hch hend
      have hch2 : LeftStepOK A w (w.length + 1) prev c ∧
          LeftChain A w (w.length + 1) (c :: rest) := hch
      have hlast : ∀ h, A.IsFinal ((c :: rest).getLast (List.cons_ne_nil c rest)).1 →
          A.IsFinal ((prev :: c :: rest).getLast h).1 := by
        intro h hf
        rw [List.getLast_cons (List.cons_ne_nil c rest)]
        exact hf
      refine ⟨?_, ?_⟩
      · intro hlt hfin
        have hreal : ∃ d : Dir, stepRel prev.2 d c.2 ∧
            A.HasTrans prev.1 (tapeAt w prev.2) d c.1 := by
          rcases hch2.1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · omega
        have hcle : c.2 ≤ w.length + 1 := by
          obtain ⟨d, hd, _⟩ := hreal
          cases d <;> simp [stepRel] at hd <;> omega
        by_cases hcB : c.2 < w.length + 1
        · rw [sliceAux_cons_some_neg c.1 _ (by omega)] at hfin
          obtain ⟨hr, hf⟩ := (ih c hch2.2 hend).1 hcB hfin
          exact ⟨⟨hreal, hr⟩, fun h => hlast h (hf _)⟩
        · have hcB' : c.2 = w.length + 1 := by omega
          have hpB : prev.2 + 1 = w.length + 1 := by
            obtain ⟨d, hd, _⟩ := hreal
            cases d <;> simp [stepRel] at hd <;> omega
          rw [sliceAux_cons_some_pos c.1 _ (Or.inl ⟨hpB, hcB'⟩)] at hfin
          obtain ⟨hr, hf⟩ := (ih c hch2.2 hend).2 hcB' hfin
          exact ⟨⟨hreal, hr⟩, fun h => hlast h (hf _)⟩
      · intro hpB hfin
        have hc : c.2 + 1 = w.length + 1 := by
          rcases hch2.1 with ⟨h, _⟩ | ⟨_, h⟩
          · omega
          · exact h
        rw [sliceAux_cons_some_pos c.1 _ (Or.inr ⟨hpB, hc⟩)] at hfin
        obtain ⟨htr, hfin'⟩ := sliceFinal_cons_cons_ne_none hfin
        have hreal : ∃ d : Dir, stepRel prev.2 d c.2 ∧
            A.HasTrans prev.1 (tapeAt w prev.2) d c.1 :=
          ⟨.L, ⟨by omega, by omega⟩, by rw [hpB, tapeAt_last]; exact htr⟩
        obtain ⟨hr, hf⟩ := (ih c hch2.2 hend).1 (by omega) hfin'
        exact ⟨⟨hreal, hr⟩, fun h => hlast h (hf _)⟩

/-- Iterating `leftTrace_extend_aux` along the letters of `w`: for every `k ≤ |w|` there is a
left trace at border `k + 1` whose slices at borders `1 .. k + 1` are the states of `π`. -/
private theorem leftTrace_exists {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {w : List α} (π : OneWayRun (sliceAutomaton A) w) :
    ∀ k : ℕ, (hk : k ≤ w.length) →
      ∃ (p : Q) (cs : List (Q × ℕ)), A.IsInit p ∧ LeftChain A w (k + 1) ((p, 1) :: cs) ∧
        (∀ x ∈ (p, 1) :: cs, x.2 ≤ k + 1) ∧ EndsAt (k + 1) ((p, 1) :: cs) ∧
        ∀ (m : ℕ) (hm : m ≤ k), sliceAux (m + 1) none ((p, 1) :: cs) = π.states ⟨m, by omega⟩ := by
  intro k
  induction k with
  | zero =>
      intro _
      have hinit : sliceInit A (π.states 0) ≠ none :=
        Option.ne_none_iff_isSome.mpr π.init_mem
      obtain ⟨p, cs, h0, h1, h2, h3, h4⟩ := leftTrace_init (w := w) _ hinit
      refine ⟨p, cs, h0, h1, h2, h3, fun m hm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      exact h4
  | succ k ih =>
      intro hk
      obtain ⟨p, cs, h0, h1, h2, h3, h4⟩ := ih (by omega)
      have htape : tapeAt w (k + 1) = .sym (w[k]'(by omega)) := tapeAt_succ_lt w (by omega)
      have hstep := π.step_mem ⟨k, by omega⟩
      have hθ : thetaAux A (w[k]'(by omega)) (sliceAux (k + 1) (some 0) ((p, 1) :: cs))
          (π.states ⟨k + 1, by omega⟩) ≠ none := by
        rw [← sliceAux_none_eq_some_zero (by omega), h4 k le_rfl]
        exact Option.ne_none_iff_isSome.mpr hstep
      obtain ⟨tl', g1, g2, g3, g4, g5⟩ :=
        (leftTrace_extend_aux (k + 1) (by omega) _ htape
          (cs.length + (π.states ⟨k + 1, by omega⟩).length + 1)).1
          0 (p, 1) cs _ (by omega) (by omega) (Or.inr rfl) h1 h2 h3 hθ
      refine ⟨p, tl', h0, g1, g2, g3, fun m hm => ?_⟩
      rw [sliceAux_none_eq_some_zero (by omega)]
      by_cases hmk : m = k + 1
      · subst hmk
        exact g4
      · rw [g5 (m + 1) (by omega), ← sliceAux_none_eq_some_zero (by omega)]
        exact h4 m (by omega)

/-- Every run of the slice automaton of a `δ`-local automaton is the signature of a two-way run
(the converse half of Proposition 3). -/
theorem exists_run_of_sliceRun {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {w : List α} (π : OneWayRun (sliceAutomaton A) w) :
    ∃ ρ : TwoWayRun A w, signature ρ = π.states := by
  obtain ⟨p, cs, hinit, hch, _, hend, hsl⟩ := leftTrace_exists π w.length le_rfl
  have hfin : sliceFinal A (π.states (Fin.last w.length)) ≠ none :=
    Option.ne_none_iff_isSome.mpr π.final_mem
  have hslB : sliceAux (w.length + 1) none ((p, 1) :: cs) = π.states (Fin.last w.length) :=
    hsl w.length le_rfl
  have hreal : RealChain A w ((p, 1) :: cs) ∧ ∀ h, A.IsFinal (((p, 1) :: cs).getLast h).1 := by
    by_cases hw : w.length = 0
    · refine (leftTrace_final cs (p, 1) hch hend).2 (by show 1 = w.length + 1; omega) ?_
      show sliceFinal A (p :: sliceAux (w.length + 1) (some 1) cs) ≠ none
      rw [← sliceAux_cons_none_pos (by omega), hslB]
      exact hfin
    · refine (leftTrace_final cs (p, 1) hch hend).1 (by show 1 < w.length + 1; omega) ?_
      show sliceFinal A (sliceAux (w.length + 1) (some 1) cs) ≠ none
      rw [← sliceAux_cons_none_neg (by omega), hslB]
      exact hfin
  refine ⟨⟨(p, 1) :: cs, List.cons_ne_nil _ _, rfl, hend.getLast_snd _, hinit, hreal.2 _,
    hreal.1.valid_steps⟩, ?_⟩
  funext m
  exact hsl m.val (Nat.le_of_lt_succ m.isLt)

/-- `runToSlices` is surjective onto the runs of the slice automaton. -/
theorem runToSlices_surjective {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α} :
    Function.Surjective (runToSlices hL (w := w)) := by
  intro π
  obtain ⟨ρ, hρ⟩ := exists_run_of_sliceRun π
  exact ⟨ρ, OneWayRun.ext hρ⟩

/-- **Proposition 3:** for every `δ`-local two-way automaton `A`, mapping a run to its signature
is a bijection between the computations of `A` on `w` and those of the slice automaton. -/
noncomputable def sliceAutomaton_run_equiv {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) (w : List α) :
    TwoWayRun A w ≃ OneWayRun (sliceAutomaton A) w :=
  Equiv.ofBijective (runToSlices hL) ⟨runToSlices_injective hL, runToSlices_surjective hL⟩

/-- Inverse of the signature map: rebuilds the two-way run with a prescribed signature. -/
noncomputable def slicesToRun {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α}
    (π : OneWayRun (sliceAutomaton A) w) : TwoWayRun A w :=
  (sliceAutomaton_run_equiv hL w).symm π

/-- The rebuilt run has exactly the prescribed slices at every border. -/
theorem runToSlices_slicesToRun {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α}
    (π : OneWayRun (sliceAutomaton A) w) (j : Fin (w.length + 1)) :
    sliceOfRun (slicesToRun hL π) (j.val + 1) = π.states j := by
  have h : runToSlices hL (slicesToRun hL π) = π :=
    (sliceAutomaton_run_equiv hL w).apply_symm_apply π
  exact congrFun (congrArg OneWayRun.states h) j

/-- **Proposition 3 (weights):** over a commutative semiring the bijection preserves weights. -/
theorem sliceAutomaton_run_equiv_weight {K Q α : Type} [CommSemiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) (w : List α) (ρ : TwoWayRun A w) :
    (sliceAutomaton_run_equiv hL w ρ).weight = ρ.weight :=
  runToSlices_weight hL ρ

/-- **Proposition 3 (unambiguity):** a `δ`-local automaton is unambiguous iff its slice
automaton is. -/
theorem sliceAutomaton_unambiguous_iff {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) :
    IsUnambiguousTwoWay A ↔ IsUnambiguousOneWay (sliceAutomaton A) := by
  constructor
  · intro hU w
    refine ⟨fun π₁ π₂ => ?_⟩
    apply (sliceAutomaton_run_equiv hL w).symm.injective
    exact (hU w).elim _ _
  · intro hU w
    refine ⟨fun ρ₁ ρ₂ => ?_⟩
    apply (sliceAutomaton_run_equiv hL w).injective
    exact (hU w).elim _ _

/-! ## Section 4: Cell Visits, Reduced Runs, and Proposition 4 -/

/-- States of the configurations in `cs` that enter cell `j` from cell `j - 1`, scanning after a
predecessor at cell `prev`. -/
def enterRight {Q : Type} (j : ℕ) : ℕ → List (Q × ℕ) → List Q
  | _, [] => []
  | prev, c :: cs =>
      if prev + 1 = j ∧ c.2 = j then c.1 :: enterRight j c.2 cs else enterRight j c.2 cs

/-- States of the configurations in `cs` that enter cell `j - 1` from cell `j`, scanning after a
predecessor at cell `prev`. -/
def enterLeft {Q : Type} (j : ℕ) : ℕ → List (Q × ℕ) → List Q
  | _, [] => []
  | prev, c :: cs =>
      if prev = j ∧ c.2 + 1 = j then c.1 :: enterLeft j c.2 cs else enterLeft j c.2 cs

/-- Consecutive positions (starting from `prev`) differ by exactly one. -/
def StepAdj {Q : Type} : ℕ → List (Q × ℕ) → Prop
  | _, [] => True
  | prev, c :: cs => (c.2 + 1 = prev ∨ prev + 1 = c.2) ∧ StepAdj c.2 cs

/-- One-step unfolding of `enterRight` when the step enters cell `j` from the left. -/
private theorem enterRight_cons_pos {Q : Type} {j prev : ℕ} (c : Q × ℕ) (cs : List (Q × ℕ))
    (h : prev + 1 = j ∧ c.2 = j) : enterRight j prev (c :: cs) = c.1 :: enterRight j c.2 cs := by
  simp [enterRight, h]

/-- One-step unfolding of `enterRight` on any other step. -/
private theorem enterRight_cons_neg {Q : Type} {j prev : ℕ} (c : Q × ℕ) (cs : List (Q × ℕ))
    (h : ¬ (prev + 1 = j ∧ c.2 = j)) : enterRight j prev (c :: cs) = enterRight j c.2 cs := by
  simp [enterRight, h]

/-- One-step unfolding of `enterLeft` when the step enters cell `j - 1` from the right. -/
private theorem enterLeft_cons_pos {Q : Type} {j prev : ℕ} (c : Q × ℕ) (cs : List (Q × ℕ))
    (h : prev = j ∧ c.2 + 1 = j) : enterLeft j prev (c :: cs) = c.1 :: enterLeft j c.2 cs := by
  simp [enterLeft, h]

/-- One-step unfolding of `enterLeft` on any other step. -/
private theorem enterLeft_cons_neg {Q : Type} {j prev : ℕ} (c : Q × ℕ) (cs : List (Q × ℕ))
    (h : ¬ (prev = j ∧ c.2 + 1 = j)) : enterLeft j prev (c :: cs) = enterLeft j c.2 cs := by
  simp [enterLeft, h]

/-- Crossings of border `j` alternate in direction, so the even-indexed entries of a slice are the
entries from the side the head starts on, and the odd-indexed ones are those from the other side. -/
theorem evenElts_oddElts_sliceAux {Q : Type} (j : ℕ) :
    ∀ (cs : List (Q × ℕ)) (prev : ℕ), StepAdj prev cs →
      (prev < j → evenElts (sliceAux j (some prev) cs) = enterRight j prev cs ∧
        oddElts (sliceAux j (some prev) cs) = enterLeft j prev cs) ∧
      (j ≤ prev → evenElts (sliceAux j (some prev) cs) = enterLeft j prev cs ∧
        oddElts (sliceAux j (some prev) cs) = enterRight j prev cs) := by
  intro cs
  induction cs with
  | nil => intro _ _; exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | cons c cs ih =>
      intro prev hadj
      have ih' := ih c.2 hadj.2
      by_cases hR : prev + 1 = j ∧ c.2 = j
      · rw [sliceAux_cons_some_pos c.1 _ (Or.inl hR), enterRight_cons_pos c cs hR,
          enterLeft_cons_neg c cs (by omega), evenElts_cons, oddElts_cons]
        obtain ⟨h1, h2⟩ := ih'.2 (by omega)
        exact ⟨fun _ => ⟨by rw [h2], h1⟩, fun _ => absurd hR.1 (by omega)⟩
      · by_cases hLft : prev = j ∧ c.2 + 1 = j
        · rw [sliceAux_cons_some_pos c.1 _ (Or.inr hLft), enterRight_cons_neg c cs hR,
            enterLeft_cons_pos c cs hLft, evenElts_cons, oddElts_cons]
          obtain ⟨h1, h2⟩ := ih'.1 (by omega)
          exact ⟨fun _ => absurd hLft.1 (by omega), fun _ => ⟨by rw [h2], h1⟩⟩
        · rw [sliceAux_cons_some_neg c.1 _ (by omega), enterRight_cons_neg c cs hR,
            enterLeft_cons_neg c cs hLft]
          have hside : prev < j ↔ c.2 < j := by
            rcases hadj.1 with h | h <;> constructor <;> intro h' <;> omega
          exact ⟨fun h => ih'.1 (hside.mp h), fun h => ih'.2 (by omega)⟩

/-- The states visiting cell `i` along `cs` are, up to order, those entering it from the left
followed by those entering it from the right. -/
theorem visits_perm {Q : Type} (i : ℕ) :
    ∀ (cs : List (Q × ℕ)) (prev : ℕ), StepAdj prev cs →
      ((cs.filter (fun c => c.2 = i)).map Prod.fst).Perm
        (enterRight i prev cs ++ enterLeft (i + 1) prev cs) := by
  intro cs
  induction cs with
  | nil => intro _ _; simp [enterRight, enterLeft]
  | cons c cs ih =>
      intro prev hadj
      have ih' := ih c.2 hadj.2
      by_cases hci : c.2 = i
      · rw [List.filter_cons_of_pos (by simp [hci]), List.map_cons]
        rcases hadj.1 with h | h
        · rw [enterRight_cons_neg c cs (by omega), enterLeft_cons_pos c cs ⟨by omega, by omega⟩]
          exact (List.Perm.cons _ ih').trans List.perm_middle.symm
        · rw [enterRight_cons_pos c cs ⟨by omega, hci⟩, enterLeft_cons_neg c cs (by omega),
            List.cons_append]
          exact List.Perm.cons _ ih'
      · rw [List.filter_cons_of_neg (by simp [hci]), enterRight_cons_neg c cs (by omega),
          enterLeft_cons_neg c cs (by omega)]
        exact ih'

/-- A configuration list has no repeats iff, for every cell, the visiting states have no repeats. -/
theorem nodup_iff_visits_nodup {Q : Type} :
    ∀ L : List (Q × ℕ), L.Nodup ↔ ∀ i, ((L.filter (fun c => c.2 = i)).map Prod.fst).Nodup := by
  intro L
  induction L with
  | nil => simp
  | cons c L ih =>
      rw [List.nodup_cons, ih]
      constructor
      · rintro ⟨hc, hL⟩ i
        by_cases hci : c.2 = i
        · rw [List.filter_cons_of_pos (by simp [hci]), List.map_cons, List.nodup_cons]
          refine ⟨?_, hL i⟩
          intro hmem
          obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hmem
          have hx' := List.mem_filter.mp hx
          have hx2 : x.2 = i := by simpa using hx'.2
          have hxc : x = c := Prod.ext hx1 (hx2.trans hci.symm)
          exact hc (hxc ▸ hx'.1)
        · rw [List.filter_cons_of_neg (by simp [hci])]
          exact hL i
      · intro h
        refine ⟨?_, fun i => ?_⟩
        · intro hc
          have hci := h c.2
          rw [List.filter_cons_of_pos (by simp), List.map_cons, List.nodup_cons] at hci
          exact hci.1 (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp⟩, rfl⟩)
        · have hi := h i
          by_cases hci : c.2 = i
          · rw [List.filter_cons_of_pos (by simp [hci]), List.map_cons] at hi
            exact hi.of_cons
          · rwa [List.filter_cons_of_neg (by simp [hci])] at hi

/-- `enterLeft j` is empty when neither the starting cell nor any visited cell is `j`. -/
private theorem enterLeft_eq_nil {Q : Type} (j : ℕ) :
    ∀ (cs : List (Q × ℕ)) (prev : ℕ), prev ≠ j → (∀ c ∈ cs, c.2 ≠ j) → enterLeft j prev cs = []
  | [], _, _, _ => rfl
  | c :: cs, prev, hp, hcs => by
      rw [enterLeft_cons_neg c cs (by omega)]
      exact enterLeft_eq_nil j cs c.2 (hcs c List.mem_cons_self)
        (fun x hx => hcs x (List.mem_cons_of_mem _ hx))

/-- `enterRight 0` is always empty: nothing enters cell `0` from the left. -/
private theorem enterRight_zero {Q : Type} :
    ∀ (cs : List (Q × ℕ)) (prev : ℕ), enterRight 0 prev cs = []
  | [], _ => rfl
  | c :: cs, _ => by
      rw [enterRight_cons_neg c cs (by omega)]
      exact enterRight_zero cs c.2

/-- Adjacency of consecutive positions, read off from index-form adjacency. -/
private theorem stepAdj_of_getElem {Q : Type} :
    ∀ (cs : List (Q × ℕ)) (c : Q × ℕ),
      (∀ t (ht : t + 1 < (c :: cs).length),
        (c :: cs)[t].2 + 1 = (c :: cs)[t + 1].2 ∨ (c :: cs)[t + 1].2 + 1 = (c :: cs)[t].2) →
      StepAdj c.2 cs
  | [], _, _ => trivial
  | c' :: cs, c, h => by
      refine ⟨?_, stepAdj_of_getElem cs c' (fun t ht => h (t + 1) (by simpa using ht))⟩
      rcases h 0 (by simp) with h0 | h0
      · exact Or.inr h0
      · exact Or.inl h0

/-- The configurations of any run, preceded by a virtual cell `0`, move by single cells. -/
theorem TwoWayRun.stepAdj_zero {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}
    (ρ : TwoWayRun A w) : StepAdj 0 ρ.configs := by
  rcases ρ with ⟨configs, nonempty, head_pos, _, _, _, valid_steps⟩
  cases configs with
  | nil => exact absurd rfl nonempty
  | cons c rest =>
      have hc : c.2 = 1 := by simpa using head_pos
      refine ⟨Or.inr hc.symm, stepAdj_of_getElem rest c (fun t ht => ?_)⟩
      obtain ⟨d, hd, _⟩ := valid_steps t ht
      cases d with
      | L => exact Or.inr hd.2
      | R => exact Or.inl hd.symm

/-- Slices of a run at borders `j ≥ 1` can be computed from a virtual predecessor at cell `0`. -/
theorem sliceOfRun_eq_some_zero {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}
    (ρ : TwoWayRun A w) {j : ℕ} (hj : 1 ≤ j) :
    sliceOfRun ρ j = sliceAux j (some 0) ρ.configs := by
  rcases ρ with ⟨configs, nonempty, head_pos, _, _, _, _⟩
  cases configs with
  | nil => exact absurd rfl nonempty
  | cons c rest =>
      have hc : c.2 = 1 := by simpa using head_pos
      rcases c with ⟨p, i⟩
      dsimp only at hc
      subst hc
      exact sliceAux_none_eq_some_zero hj p rest

/-- Even-indexed entries of the slice at border `j ≥ 1` are the states entering cell `j`. -/
theorem evenElts_sliceOfRun {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}
    (ρ : TwoWayRun A w) {j : ℕ} (hj : 1 ≤ j) :
    evenElts (sliceOfRun ρ j) = enterRight j 0 ρ.configs := by
  rw [sliceOfRun_eq_some_zero ρ hj]
  exact ((evenElts_oddElts_sliceAux j ρ.configs 0 ρ.stepAdj_zero).1 (by omega)).1

/-- Odd-indexed entries of the slice at border `j ≥ 1` are the states entering cell `j - 1`. -/
theorem oddElts_sliceOfRun {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}
    (ρ : TwoWayRun A w) {j : ℕ} (hj : 1 ≤ j) :
    oddElts (sliceOfRun ρ j) = enterLeft j 0 ρ.configs := by
  rw [sliceOfRun_eq_some_zero ρ hj]
  exact ((evenElts_oddElts_sliceAux j ρ.configs 0 ρ.stepAdj_zero).1 (by omega)).2

/-- Two lists have no common element (stated with `List.Disjoint`) iff their concatenation's
membership condition from `List.nodup_append` holds. -/
private theorem disjoint_iff_forall_ne {β : Type} (l₁ l₂ : List β) :
    List.Disjoint l₁ l₂ ↔ ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := by
  constructor
  · intro h a ha b hb hab
    exact h ha (hab ▸ hb)
  · intro h a ha hb
    exact h a ha a hb rfl

/-- Visits to cell `i` of a run are, up to order, the even entries of slice `i` followed by the
odd entries of slice `i + 1` (repaired visit decomposition behind Proposition 4). -/
theorem visits_perm_slices {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}
    (ρ : TwoWayRun A w) {i : ℕ} (hi : 1 ≤ i) :
    ((ρ.configs.filter (fun c => c.2 = i)).map Prod.fst).Perm
      (evenElts (sliceOfRun ρ i) ++ oddElts (sliceOfRun ρ (i + 1))) := by
  rw [evenElts_sliceOfRun ρ hi, oddElts_sliceOfRun ρ (by omega)]
  exact visits_perm i ρ.configs 0 ρ.stepAdj_zero

/-- **Proposition 4 (repaired reducedness criterion):** a run is reduced iff each slice has
repetition-free even and odd entries and, for every letter cell `i`, the even entries of slice
`i` are disjoint from the odd entries of slice `i + 1`. -/
theorem isReduced_iff_slices {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}
    (ρ : TwoWayRun A w) :
    ρ.IsReduced ↔
      (∀ j, 1 ≤ j → j ≤ w.length + 1 →
        (evenElts (sliceOfRun ρ j)).Nodup ∧ (oddElts (sliceOfRun ρ j)).Nodup) ∧
      (∀ j, 1 ≤ j → j ≤ w.length →
        List.Disjoint (evenElts (sliceOfRun ρ j)) (oddElts (sliceOfRun ρ (j + 1)))) := by
  have hpos : ∀ c ∈ ρ.configs, c.2 ≤ w.length + 1 := fun c hc => ρ.mem_pos_le hc
  have hvis0 : ((ρ.configs.filter (fun c => c.2 = 0)).map Prod.fst).Perm
      (oddElts (sliceOfRun ρ 1)) := by
    have h := visits_perm 0 ρ.configs 0 ρ.stepAdj_zero
    rwa [enterRight_zero, List.nil_append, ← oddElts_sliceOfRun ρ le_rfl] at h
  have hvisB : ((ρ.configs.filter (fun c => c.2 = w.length + 1)).map Prod.fst).Perm
      (evenElts (sliceOfRun ρ (w.length + 1))) := by
    have h := visits_perm (w.length + 1) ρ.configs 0 ρ.stepAdj_zero
    rwa [enterLeft_eq_nil (w.length + 1 + 1) ρ.configs 0 (by omega)
      (fun c hc => by have := hpos c hc; omega), List.append_nil,
      ← evenElts_sliceOfRun ρ (by omega)] at h
  have hvisBig : ∀ i, w.length + 1 < i → (ρ.configs.filter (fun c => c.2 = i)) = [] := by
    intro i hi
    rw [List.filter_eq_nil_iff]
    intro c hc
    have := hpos c hc
    simp only [decide_eq_true_eq]
    omega
  unfold TwoWayRun.IsReduced
  rw [nodup_iff_visits_nodup]
  constructor
  · intro h
    refine ⟨fun j hj1 hj2 => ⟨?_, ?_⟩, fun j hj1 hj2 => ?_⟩
    · rcases Nat.lt_or_eq_of_le hj2 with hlt | heq
      · have := (visits_perm_slices ρ hj1).nodup_iff.mp (h j)
        exact (List.nodup_append.mp this).1
      · subst heq
        exact hvisB.nodup_iff.mp (h _)
    · by_cases hj : j = 1
      · subst hj
        exact hvis0.nodup_iff.mp (h 0)
      · have := (visits_perm_slices ρ (i := j - 1) (by omega)).nodup_iff.mp (h (j - 1))
        rw [Nat.sub_add_cancel hj1] at this
        exact (List.nodup_append.mp this).2.1
    · have := (visits_perm_slices ρ hj1).nodup_iff.mp (h j)
      exact (disjoint_iff_forall_ne _ _).mpr (List.nodup_append.mp this).2.2
  · rintro ⟨hnd, hdis⟩ i
    rcases Nat.lt_trichotomy i (w.length + 1) with hlt | heq | hgt
    · by_cases hi0 : i = 0
      · subst hi0
        exact hvis0.nodup_iff.mpr (hnd 1 le_rfl (by omega)).2
      · refine (visits_perm_slices ρ (i := i) (by omega)).nodup_iff.mpr ?_
        exact List.nodup_append.mpr ⟨(hnd i (by omega) (by omega)).1,
          (hnd (i + 1) (by omega) (by omega)).2,
          (disjoint_iff_forall_ne _ _).mp (hdis i (by omega) (by omega))⟩
    · subst heq
      exact hvisB.nodup_iff.mpr (hnd _ (by omega) le_rfl).1
    · rw [hvisBig i hgt]
      exact List.nodup_nil

/-! ## Section 5: Finite Slice Automaton (Proposition 4) and `U2WA → U1WA` (Proposition 5) -/

/-- A slice is valid when it has odd length and repetition-free even and odd entries. -/
def IsValidSlice {Q : Type} (v : List Q) : Prop :=
  v.length % 2 = 1 ∧ (evenElts v).Nodup ∧ (oddElts v).Nodup

/-- The finite state set `V` of valid slices over `Q`. -/
def FiniteSlice (Q : Type) : Type := { v : List Q // IsValidSlice v }

/-- Decidable equality on valid slices. -/
instance instDecidableEqFiniteSlice {Q : Type} [DecidableEq Q] : DecidableEq (FiniteSlice Q) :=
  inferInstanceAs (DecidableEq { v : List Q // IsValidSlice v })

/-- A valid slice has at most `2 |Q|` entries. -/
theorem IsValidSlice.length_le {Q : Type} [Fintype Q] {v : List Q} (h : IsValidSlice v) :
    v.length ≤ 2 * Fintype.card Q := by
  have hsum := evenElts_length_add_oddElts_length v
  have h1 := h.2.1.length_le_card
  have h2 := h.2.2.length_le_card
  omega

/-- There are finitely many valid slices over a finite state set (bounded length). -/
@[instance_reducible]
noncomputable def instFintypeFiniteSlice {Q : Type} [Fintype Q] : Fintype (FiniteSlice Q) :=
  Fintype.ofInjective
    (fun v : FiniteSlice Q => fun i : Fin (2 * Fintype.card Q + 1) => v.1[i.val]?)
    (by
      intro x y hxy
      apply Subtype.ext
      apply List.ext_getElem?
      intro n
      by_cases hn : n < 2 * Fintype.card Q + 1
      · exact congrFun hxy ⟨n, hn⟩
      · have hx := x.2.length_le
        have hy := y.2.length_le
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])

attribute [instance] instFintypeFiniteSlice

/-- Head directions form a two-element finite type. -/
instance instFintypeDirCarninoL14 : Fintype Dir where
  elems := {.L, .R}
  complete x := by cases x <;> simp

open Classical in
/-- The finite one-way automaton `B` of Proposition 4 over valid slices, with the repaired local
guard `[E9]`: a transition `u --a--> v` additionally requires the even entries of `u` (states
entering the cell from the left) to be disjoint from the odd entries of `v` (states entering
it from the right). -/
noncomputable def finiteSliceAuto {K Q α : Type} [Semiring K] (A : WeightedTwoWayAuto K Q α) :
    WeightedOneWayAuto K (FiniteSlice Q) α where
  init u := sliceInit A u.1
  final u := sliceFinal A u.1
  trans u a v := if List.Disjoint (evenElts u.1) (oddElts v.1) then thetaAux A a u.1 v.1 else none

/-- Every slice of a reduced run is valid. -/
theorem sliceOfRun_valid {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}
    {ρ : TwoWayRun A w} (hred : ρ.IsReduced) (j : Fin (w.length + 1)) :
    IsValidSlice (signature ρ j) :=
  ⟨sliceOfRun_length_odd ρ (by omega) (by omega),
    ((isReduced_iff_slices ρ).mp hred).1 (j.val + 1) (by omega) (by omega)⟩

/-- Forward map of Proposition 4: the valid-slice signature of a reduced run. -/
noncomputable def reducedRunToFiniteSlices {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α}
    (ρ : { ρ : TwoWayRun A w // ρ.IsReduced }) : OneWayRun (finiteSliceAuto A) w where
  states j := ⟨signature ρ.1 j, sliceOfRun_valid ρ.2 j⟩
  init_mem := (runToSlices hL ρ.1).init_mem
  step_mem i := by
    have hdis : List.Disjoint (evenElts (signature ρ.1 i.castSucc))
        (oddElts (signature ρ.1 i.succ)) :=
      ((isReduced_iff_slices ρ.1).mp ρ.2).2 (i.val + 1) (by omega) (by omega)
    have h := (runToSlices hL ρ.1).step_mem i
    simp only [WeightedOneWayAuto.HasTrans, finiteSliceAuto, hdis, ↓reduceIte]
    exact h
  final_mem := (runToSlices hL ρ.1).final_mem

/-- Forgetting validity turns a run of the finite slice automaton into one of the slice
automaton. -/
def finiteSliceRunToSliceRun {K Q α : Type} [Semiring K] {A : WeightedTwoWayAuto K Q α}
    {w : List α} (π : OneWayRun (finiteSliceAuto A) w) : OneWayRun (sliceAutomaton A) w where
  states j := (π.states j).1
  init_mem := π.init_mem
  step_mem i := by
    have h := π.step_mem i
    simp only [WeightedOneWayAuto.HasTrans, finiteSliceAuto] at h
    split at h
    · exact h
    · simp at h
  final_mem := π.final_mem

/-- Every transition taken by a run of the finite slice automaton satisfies the guard `[E9]`. -/
theorem finiteSliceRun_disjoint {K Q α : Type} [Semiring K] {A : WeightedTwoWayAuto K Q α}
    {w : List α} (π : OneWayRun (finiteSliceAuto A) w) (i : Fin w.length) :
    List.Disjoint (evenElts (π.states i.castSucc).1) (oddElts (π.states i.succ).1) := by
  have h := π.step_mem i
  simp only [WeightedOneWayAuto.HasTrans, finiteSliceAuto] at h
  split at h
  · assumption
  · simp at h

/-- The forward map of Proposition 4 is injective. -/
theorem reducedRunToFiniteSlices_injective {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α} :
    Function.Injective (reducedRunToFiniteSlices hL (w := w)) := by
  intro ρ₁ ρ₂ h
  apply Subtype.ext
  apply signature_injective hL
  funext j
  exact congrArg Subtype.val (congrFun (congrArg OneWayRun.states h) j)

/-- The forward map of Proposition 4 is surjective: the run rebuilt from the slices of a finite
slice run is reduced, thanks to slice validity and the guard `[E9]`. -/
theorem reducedRunToFiniteSlices_surjective {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) {w : List α} :
    Function.Surjective (reducedRunToFiniteSlices hL (w := w)) := by
  intro π
  obtain ⟨ρ, hρ⟩ := exists_run_of_sliceRun (finiteSliceRunToSliceRun π)
  have hsl : ∀ j : Fin (w.length + 1), sliceOfRun ρ (j.val + 1) = (π.states j).1 :=
    fun j => congrFun hρ j
  have hred : ρ.IsReduced := by
    rw [isReduced_iff_slices]
    refine ⟨fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_⟩
    · have h := hsl ⟨j - 1, by omega⟩
      simp only [Nat.sub_add_cancel hj1] at h
      rw [h]
      exact (π.states ⟨j - 1, by omega⟩).2.2
    · have h1 := hsl ⟨j - 1, by omega⟩
      have h2 := hsl ⟨j, by omega⟩
      simp only [Nat.sub_add_cancel hj1] at h1
      rw [h1, h2]
      have h3 := finiteSliceRun_disjoint π ⟨j - 1, by omega⟩
      have hsucc : (⟨j - 1, by omega⟩ : Fin w.length).succ = ⟨j, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hsucc] at h3
      exact h3
  refine ⟨⟨ρ, hred⟩, ?_⟩
  apply OneWayRun.ext
  funext j
  exact Subtype.ext (hsl j)

/-- **Proposition 4 (repaired, `[E9]`):** for every `δ`-local two-way automaton `A`, the
valid-slice signature is a bijection between the reduced runs of `A` on `w` and the runs of the
finite one-way automaton `finiteSliceAuto A` on `w`. -/
noncomputable def finiteSlice_reduced_run_equiv {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) (w : List α) :
    { ρ : TwoWayRun A w // ρ.IsReduced } ≃ OneWayRun (finiteSliceAuto A) w :=
  Equiv.ofBijective (reducedRunToFiniteSlices hL)
    ⟨reducedRunToFiniteSlices_injective hL, reducedRunToFiniteSlices_surjective hL⟩

/-- **Proposition 4 (weights):** over a commutative semiring the bijection preserves weights. -/
theorem finiteSlice_reduced_run_equiv_weight {K Q α : Type} [CommSemiring K]
    {A : WeightedTwoWayAuto K Q α} (hL : IsDeltaLocal A) (w : List α)
    (ρ : { ρ : TwoWayRun A w // ρ.IsReduced }) :
    (finiteSlice_reduced_run_equiv hL w ρ).weight = ρ.1.weight := by
  rw [← runToSlices_weight hL ρ.1]
  have hedge : OneWayRun.edgeProd (finiteSliceAuto A) w
      (reducedRunToFiniteSlices hL ρ).states =
      OneWayRun.edgeProd (sliceAutomaton A) w (runToSlices hL ρ.1).states := by
    unfold OneWayRun.edgeProd
    congr 1
    apply List.map_congr_left
    intro i _
    have hdis : List.Disjoint (evenElts (signature ρ.1 i.castSucc))
        (oddElts (signature ρ.1 i.succ)) :=
      ((isReduced_iff_slices ρ.1).mp ρ.2).2 (i.val + 1) (by omega) (by omega)
    simp only [reducedRunToFiniteSlices, finiteSliceAuto, hdis, ↓reduceIte]
    rfl
  unfold OneWayRun.weight
  rw [show (finiteSlice_reduced_run_equiv hL w ρ) = reducedRunToFiniteSlices hL ρ from rfl, hedge]
  rfl

/-- **Proposition 5:** over a commutative semiring, every unambiguous two-way automaton with
finitely many states is equivalent to an unambiguous finite one-way automaton. The witness is
`finiteSliceAuto (localInCovering A)`, whose runs on `w` correspond bijectively and
weight-preservingly to the runs of `A` on `w`. -/
theorem prop5_u2wa_to_u1wa {K Q α : Type} [CommSemiring K] [Fintype Q] [DecidableEq Q]
    (A : WeightedTwoWayAuto K Q α) (hU : IsUnambiguousTwoWay A) :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (B : WeightedOneWayAuto K R α),
      IsUnambiguousOneWay B ∧ ∀ w, B.behavior w = A.behaviorOfUnambig w := by
  classical
  obtain ⟨hloc, hcov, _⟩ := prop2_localInCovering A
  have hU' : IsUnambiguousTwoWay (localInCovering A) := hcov.unambiguous hU
  let e : ∀ w, TwoWayRun (localInCovering A) w ≃ OneWayRun (finiteSliceAuto (localInCovering A)) w :=
    fun w => (Equiv.subtypeUnivEquiv (fun ρ => hU'.all_reduced ρ)).symm.trans
      (finiteSlice_reduced_run_equiv hloc w)
  have he_weight : ∀ w (ρ : TwoWayRun (localInCovering A) w), (e w ρ).weight = ρ.weight :=
    fun w ρ => finiteSlice_reduced_run_equiv_weight hloc w ⟨ρ, hU'.all_reduced ρ⟩
  have hUB : IsUnambiguousOneWay (finiteSliceAuto (localInCovering A)) := by
    intro w
    refine ⟨fun π₁ π₂ => ?_⟩
    apply (e w).symm.injective
    exact (hU' w).elim _ _
  refine ⟨FiniteSlice (LocalState A), inferInstance, inferInstance,
    finiteSliceAuto (localInCovering A), hUB, fun w => ?_⟩
  by_cases hne : Nonempty (OneWayRun (finiteSliceAuto (localInCovering A)) w)
  · obtain ⟨π⟩ := hne
    rw [WeightedOneWayAuto.behavior_eq_of_unambig_run hUB π,
      A.behaviorOfUnambig_eq_of_run hU (hcov.runEquiv w ((e w).symm π)),
      hcov.runEquiv_weight, ← he_weight, Equiv.apply_symm_apply]
  · have hB : IsEmpty (OneWayRun (finiteSliceAuto (localInCovering A)) w) :=
      not_nonempty_iff.mp hne
    have hA : IsEmpty (TwoWayRun A w) :=
      ⟨fun ρ => hne ⟨e w ((hcov.runEquiv w).symm ρ)⟩⟩
    rw [WeightedOneWayAuto.behavior_eq_zero _ hB, A.behaviorOfUnambig_eq_zero hA]

/-! ## Section 6: Witnesses for Slices, Repairs `[E2]–[E5]`, and `[E9]` -/

/-- **Example 4 (repaired Definition 7, `[E4]`):** the signature of the Example 2 run of `A₁` on
`abaaba` is exactly the printed sequence `(psq, qrp, p, q, p, psq, qrp)`. -/
theorem ex4_signature :
    (List.finRange 7).map (signature ex2RunAbaaba) =
      [[.p, .s, .q], [.q, .r, .p], [.p], [.q], [.p], [.p, .s, .q], [.q, .r, .p]] := by
  decide

/-- Published Definition 7 scanner: records `p_r` when `(i_r, i_{r+1}) = (j, j + 1)` or
`(i_{r-1}, i_r) = (j, j - 1)`. -/
def publishedSliceAux {Q : Type} (j : ℕ) : Option ℕ → List (Q × ℕ) → List Q
  | _, [] => []
  | prev, c :: cs =>
      if (c.2 = j ∧ (cs.head?.map Prod.snd) = some (j + 1)) ∨ (prev = some j ∧ c.2 + 1 = j) then
        c.1 :: publishedSliceAux j (some c.2) cs
      else publishedSliceAux j (some c.2) cs

/-- **`NC4` (`[E4]`):** the published crossing predicate yields `rp` instead of the printed second
slice `qrp` of Example 4, whereas the repaired `sliceOfRun` reproduces it. -/
theorem nc4_published_slice_mismatch :
    publishedSliceAux 2 none ex2RunAbaaba.configs = [.r, .p] ∧
      sliceOfRun ex2RunAbaaba 2 = [.q, .r, .p] := by
  decide

/-- `epsBounceAuto` is `δ`-local: state `0` only moves left, states `1` and `2` only right. -/
theorem epsBounceAuto_deltaLocal : IsDeltaLocal epsBounceAuto := by
  intro p s₁ d₁ q₁ s₂ d₂ q₂ h₁ h₂
  have key : ∀ (s : TapeSym Bool) (d : Dir) (q : Fin 3), epsBounceAuto.HasTrans p s d q →
      d = if p = 0 then .L else .R := by
    intro s d q h
    unfold WeightedTwoWayAuto.HasTrans at h
    unfold epsBounceAuto at h
    dsimp only at h
    split at h <;> simp_all
  rw [key s₁ d₁ q₁ h₁, key s₂ d₂ q₂ h₂]

/-- **Empty word `[E2]`, multiplicative `θ/η` `[E3]`, recursive `T_C` `[E5]`:** the bounce run on
`[]` has the single slice `[0, 1, 2]` (a non-unit final slice), and its slice-automaton image has
weight `2 · 3 · 5 · 11 = 330` in `ℕ` (not the additive `2 + 3 + 5 + 11` of the printed
tropical formulas). -/
theorem epsBounce_slice_witness :
    signature epsBounceRun 0 = [0, 1, 2] ∧
      (runToSlices epsBounceAuto_deltaLocal epsBounceRun).weight = 330 := by
  refine ⟨by decide, ?_⟩
  rw [runToSlices_weight]
  exact epsBounceRun_weight

/-- `nc3OffByOneAuto` is `δ`-local: state `1` only moves left, states `0` and `2` only right. -/
theorem nc3OffByOneAuto_deltaLocal : IsDeltaLocal nc3OffByOneAuto := by
  intro p s₁ d₁ q₁ s₂ d₂ q₂ h₁ h₂
  have key : ∀ (s : TapeSym Unit) (d : Dir) (q : Fin 3), nc3OffByOneAuto.HasTrans p s d q →
      d = if p = 1 then .L else .R := by
    intro s d q h
    unfold WeightedTwoWayAuto.HasTrans at h
    unfold nc3OffByOneAuto at h
    dsimp only at h
    split at h <;> simp_all
  rw [key s₁ d₁ q₁ h₁, key s₂ d₂ q₂ h₂]

/-- **`NC15` (`[E9]`, published Proposition 4 falsified):** on the `δ`-local automaton
`nc3OffByOneAuto`, the run `((0,1),(1,2),(0,1),(2,2))` has every slice in `V` (slices `[0]` and
`[1, 0, 2]`), yet it is not reduced; the repaired guard rejects its only transition because the
even entries `[0]` of slice `1` meet the odd entries `[0]` of slice `2`. -/
theorem nc15_published_prop4_fails :
    IsDeltaLocal nc3OffByOneAuto ∧
      (∀ j, IsValidSlice (signature nc3WitnessRun j)) ∧
      ¬ nc3WitnessRun.IsReduced ∧
      ¬ List.Disjoint (evenElts (signature nc3WitnessRun 0))
        (oddElts (signature nc3WitnessRun 1)) := by
  refine ⟨nc3OffByOneAuto_deltaLocal, ?_, nc3_falsifies_one_based_circuit.1, ?_⟩
  · unfold IsValidSlice
    decide
  · intro h
    exact h (a := 0) (by decide) (by decide)

/-! ## Section 7: Non-Commutative Separation over Languages (Section 3.2) -/

/-- The semiring of languages over `{x, y}` (`false = x`, `true = y`): union is addition and
concatenation is multiplication. -/
abbrev LangSemiring : Type := SetSemiring (FreeMonoid Bool)

/-- The word `x^n y^n`. -/
def xnynWord (n : ℕ) : List Bool := List.replicate n false ++ List.replicate n true

/-- The singleton language `{x^n y^n}`. -/
def xnyn (n : ℕ) : LangSemiring := Set.up {FreeMonoid.ofList (xnynWord n)}

/-- Edge product along a list of states of a one-way automaton over the unary alphabet. -/
def unaryChainProd {K R : Type} [Semiring K] (B : WeightedOneWayAuto K R Unit) : List R → K
  | [] => 1
  | [_] => 1
  | p :: q :: l => (B.trans p () q).getD 0 * unaryChainProd B (q :: l)

/-- Consecutive states along a list are joined by transitions of `B`. -/
def UnaryChainOK {K R : Type} (B : WeightedOneWayAuto K R Unit) : List R → Prop
  | [] => True
  | [_] => True
  | p :: q :: l => B.HasTrans p () q ∧ UnaryChainOK B (q :: l)

section UnaryChains

variable {K R : Type} {B : WeightedOneWayAuto K R Unit}

/-- `unaryChainProd` splits multiplicatively at a shared middle state. -/
theorem unaryChainProd_append_mid [Semiring K] (xs : List R) (m : R) (ys : List R) :
    unaryChainProd B (xs ++ m :: ys) =
      unaryChainProd B (xs ++ [m]) * unaryChainProd B (m :: ys) := by
  induction xs with
  | nil => simp [unaryChainProd]
  | cons x xs ih =>
      cases xs with
      | nil => simp [unaryChainProd]
      | cons x₂ xs' =>
          simp only [List.cons_append] at ih ⊢
          change (B.trans x () x₂).getD 0 * unaryChainProd B (x₂ :: (xs' ++ m :: ys)) =
            ((B.trans x () x₂).getD 0 * unaryChainProd B (x₂ :: (xs' ++ [m]))) *
              unaryChainProd B (m :: ys)
          rw [ih, mul_assoc]

/-- `UnaryChainOK` splits at a shared middle state. -/
theorem unaryChainOK_append_mid (xs : List R) (m : R) (ys : List R) :
    UnaryChainOK B (xs ++ m :: ys) ↔ UnaryChainOK B (xs ++ [m]) ∧ UnaryChainOK B (m :: ys) := by
  induction xs with
  | nil => simp [UnaryChainOK]
  | cons x xs ih =>
      cases xs with
      | nil => simp [UnaryChainOK]
      | cons x₂ xs' =>
          simp only [List.cons_append] at ih ⊢
          change (B.HasTrans x () x₂ ∧ UnaryChainOK B (x₂ :: (xs' ++ m :: ys))) ↔
            (B.HasTrans x () x₂ ∧ UnaryChainOK B (x₂ :: (xs' ++ [m]))) ∧
              UnaryChainOK B (m :: ys)
          rw [ih, and_assoc]

/-- Index-form transitions give `UnaryChainOK`. -/
theorem unaryChainOK_of_getElem :
    ∀ L : List R, (∀ t (ht : t + 1 < L.length), B.HasTrans (L[t]'(by omega)) () L[t + 1]) →
      UnaryChainOK B L
  | [], _ => trivial
  | [_], _ => trivial
  | p :: q :: l, h =>
      ⟨h 0 (by simp), unaryChainOK_of_getElem (q :: l) (fun t ht => h (t + 1) (by simpa using ht))⟩

/-- `UnaryChainOK` gives index-form transitions. -/
theorem UnaryChainOK.getElem :
    ∀ {L : List R}, UnaryChainOK B L →
      ∀ t (ht : t + 1 < L.length), B.HasTrans (L[t]'(by omega)) () L[t + 1]
  | [], _, _, ht => by simp at ht
  | [_], _, _, ht => by simp at ht
  | _ :: _ :: _, h, 0, _ => h.1
  | _ :: q :: l, h, t + 1, ht => UnaryChainOK.getElem (L := q :: l) h.2 t (by simpa using ht)

/-- The edge product of a one-way run over a unary word is the chain product of its states. -/
theorem edgeProd_eq_unaryChainProd [Semiring K] :
    ∀ (w : List Unit) (L : List R) (hL : L.length = w.length + 1),
      OneWayRun.edgeProd B w (fun i => L[i.val]'(by omega)) = unaryChainProd B L := by
  intro w
  induction w with
  | nil =>
      intro L hL
      match L, hL with
      | [_], _ => simp [unaryChainProd]
  | cons a v ih =>
      intro L hL
      match L, hL with
      | x :: y :: L'', hL =>
          rw [OneWayRun.edgeProd_cons]
          exact congrArg _ (ih (y :: L'') (by simpa using hL))

/-- A one-way run over a unary word built from a list of states. -/
def runOfList (w : List Unit) (L : List R) (hL : L.length = w.length + 1)
    (hinit : B.IsInit (L[0]'(by omega))) (hchain : UnaryChainOK B L)
    (hfin : B.IsFinal (L[w.length]'(by omega))) : OneWayRun B w where
  states i := L[i.val]'(by omega)
  init_mem := hinit
  step_mem i := hchain.getElem i.val (by omega)
  final_mem := hfin

end UnaryChains

/-- A list with a repeated entry splits around two occurrences of it. -/
theorem exists_split_of_not_nodup {β : Type} :
    ∀ {L : List β}, ¬ L.Nodup → ∃ xs q cs ys, L = xs ++ q :: (cs ++ q :: ys)
  | [], h => absurd List.nodup_nil h
  | x :: L, h => by
      rw [List.nodup_cons] at h
      by_cases hx : x ∈ L
      · obtain ⟨cs, ys, rfl⟩ := List.append_of_mem hx
        exact ⟨[], x, cs, ys, rfl⟩
      · obtain ⟨xs, q, cs, ys, rfl⟩ := exists_split_of_not_nodup (fun hn => h ⟨hx, hn⟩)
        exact ⟨x :: xs, q, cs, ys, rfl⟩

/-- In a word of the form `x^k y^l`, no `y` occurs before an `x`. -/
theorem replicate_ne_true_before_false :
    ∀ (X : List Bool) (k l : ℕ) (Y Z : List Bool),
      List.replicate k false ++ List.replicate l true ≠ X ++ true :: (Y ++ false :: Z)
  | X, 0, l, Y, Z, h => by
      have hmem : false ∈ List.replicate l true := by
        simp only [List.replicate_zero, List.nil_append] at h
        rw [h]
        simp
      simp at hmem
  | [], k + 1, l, Y, Z, h => by simp [List.replicate_succ] at h
  | x :: X, k + 1, l, Y, Z, h => by
      rw [List.replicate_succ, List.cons_append, List.cons_append] at h
      exact replicate_ne_true_before_false X k l Y Z (List.cons.inj h).2

/-- A finite sum in the language semiring contains a word iff some summand does. -/
theorem mem_down_sum {ι : Type} (s : Finset ι) (f : ι → LangSemiring) (u : FreeMonoid Bool) :
    u ∈ (∑ i ∈ s, f i).down ↔ ∃ i ∈ s, u ∈ (f i).down := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SetSemiring.down_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, SetSemiring.down_add, Set.mem_union, ih]
      simp

/-- A product in the language semiring contains exactly the concatenations of its factors. -/
theorem mem_down_mul (X Y : LangSemiring) (u : FreeMonoid Bool) :
    u ∈ (X * Y).down ↔ ∃ x ∈ X.down, ∃ y ∈ Y.down, x * y = u := by
  rw [SetSemiring.down_mul, Set.mem_mul]

/-- **Section 3.2 separation:** no finite one-way automaton over the semiring of languages maps
every `a^n` to `{x^n y^n}`. Pumping a repeated state in a run on `a^{|R|}` that produces
`x^n y^n = p c s` yields a run producing `p c c s`; counting letters forces `c` to contain both
`x` and `y`, so `p c c s` has a `y` before an `x`. -/
theorem no_finite_1wa_xnyn :
    ¬ ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (B : WeightedOneWayAuto LangSemiring R Unit),
      ∀ w : List Unit, B.behavior w = xnyn w.length := by
  rintro ⟨R, _, _, B, hB⟩
  let w : List Unit := List.replicate (Fintype.card R) ()
  have hwlen : w.length = Fintype.card R := List.length_replicate
  have hu : FreeMonoid.ofList (xnynWord w.length) ∈ (B.behavior w).down := by
    rw [hB]
    simp [xnyn]
  obtain ⟨π, -, hπ⟩ := (mem_down_sum _ _ _).mp hu
  -- The state list of `π` repeats a state.
  set L := List.ofFn π.states with hLdef
  have hLlen : L.length = w.length + 1 := List.length_ofFn
  have hLget : ∀ i : Fin (w.length + 1), L[i.val]'(by omega) = π.states i := fun i => by
    simp only [hLdef, List.getElem_ofFn]
  have hL0 : L[0]'(by omega) = π.states 0 := by
    simp only [hLdef, List.getElem_ofFn]
    exact congrArg π.states (Fin.ext (by simp))
  have hLlast : L[w.length]'(by omega) = π.states (Fin.last w.length) := by
    simp only [hLdef, List.getElem_ofFn]
    rfl
  have hstates : π.states = fun i => L[i.val]'(by omega) := funext fun i => (hLget i).symm
  have hnd : ¬ L.Nodup := fun h => by
    have := h.length_le_card
    omega
  obtain ⟨xs, q, cs, ys, hsplit⟩ := exists_split_of_not_nodup hnd
  have hchain : UnaryChainOK B L := by
    refine unaryChainOK_of_getElem L (fun t ht => ?_)
    have h1 := hLget ⟨t, by omega⟩
    have h2 := hLget ⟨t + 1, by omega⟩
    have hs := π.step_mem ⟨t, by omega⟩
    rw [h1, h2]
    exact hs
  -- Factor the weight of `π` as `P * C * S` around the repeated state.
  let hd := π.states 0
  let lst := π.states (Fin.last w.length)
  let P : LangSemiring := (B.init hd).getD 0 * unaryChainProd B (xs ++ [q])
  let C : LangSemiring := unaryChainProd B ((q :: cs) ++ [q])
  let S : LangSemiring := unaryChainProd B (q :: ys) * (B.final lst).getD 0
  have hLprod : unaryChainProd B L = unaryChainProd B (xs ++ [q]) * (C * unaryChainProd B (q :: ys)) := by
    rw [hsplit, unaryChainProd_append_mid xs q (cs ++ q :: ys),
      show q :: (cs ++ q :: ys) = (q :: cs) ++ q :: ys from rfl,
      unaryChainProd_append_mid (q :: cs) q ys]
  have hweight : π.weight = P * C * S := by
    unfold OneWayRun.weight
    rw [hstates, edgeProd_eq_unaryChainProd w L hLlen, hLprod, ← hstates]
    simp only [P, S, hd, lst, mul_assoc]
  rw [hweight] at hπ
  obtain ⟨pc, hpc, s, hs, hpcs⟩ := (mem_down_mul _ _ _).mp hπ
  obtain ⟨p, hp, c, hc, rfl⟩ := (mem_down_mul _ _ _).mp hpc
  -- The pumped state list.
  let L' := xs ++ q :: (cs ++ q :: (cs ++ q :: ys))
  have hL'len : L'.length = (w.length + cs.length + 1) + 1 := by
    have h := congrArg List.length hsplit
    simp only [List.length_append, List.length_cons] at h ⊢
    simp only [L', List.length_append, List.length_cons]
    omega
  let w' : List Unit := List.replicate (w.length + cs.length + 1) ()
  have hw'len : w'.length = w.length + cs.length + 1 := List.length_replicate
  have hL'len' : L'.length = w'.length + 1 := by rw [hw'len]; exact hL'len
  have hhead : L'[0]'(by omega) = L[0]'(by omega) := by
    simp only [L', hsplit]
    cases xs <;> rfl
  have hlast : L'[w'.length]'(by omega) = L[w.length]'(by omega) := by
    have e1 : L' = (xs ++ q :: (cs ++ q :: cs)) ++ q :: ys := by simp [L']
    have e2 : L = (xs ++ q :: cs) ++ q :: ys := by rw [hsplit]; simp
    have g1 : L'[w'.length]'(by omega) = L'.getLast (by simp [L']) := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    have g2 : L[w.length]'(by omega) = L.getLast (by rw [hsplit]; simp) := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    rw [g1, g2]
    simp only [e1, e2, List.getLast_append_of_ne_nil _ (List.cons_ne_nil q ys)]
  have hchain' : UnaryChainOK B L' := by
    have hL := hchain
    rw [hsplit, unaryChainOK_append_mid xs q (cs ++ q :: ys),
      show q :: (cs ++ q :: ys) = (q :: cs) ++ q :: ys from rfl,
      unaryChainOK_append_mid (q :: cs) q ys] at hL
    show UnaryChainOK B (xs ++ q :: (cs ++ q :: (cs ++ q :: ys)))
    rw [unaryChainOK_append_mid xs q (cs ++ q :: (cs ++ q :: ys)),
      show q :: (cs ++ q :: (cs ++ q :: ys)) = (q :: cs) ++ q :: (cs ++ q :: ys) from rfl,
      unaryChainOK_append_mid (q :: cs) q (cs ++ q :: ys),
      show q :: (cs ++ q :: ys) = (q :: cs) ++ q :: ys from rfl,
      unaryChainOK_append_mid (q :: cs) q ys]
    exact ⟨hL.1, hL.2.1, hL.2.1, hL.2.2⟩
  have hinit' : B.IsInit (L'[0]'(by omega)) := by
    rw [hhead, hL0]
    exact π.init_mem
  have hfin' : B.IsFinal (L'[w'.length]'(by omega)) := by
    rw [hlast, hLlast]
    exact π.final_mem
  let π' := runOfList w' L' hL'len' hinit' hchain' hfin'
  have hweight' : π'.weight = P * C * C * S := by
    unfold OneWayRun.weight
    change (B.init (L'[0]'(by omega))).getD 0 *
        OneWayRun.edgeProd B w' (fun i => L'[i.val]'(by omega)) *
        (B.final (L'[w'.length]'(by omega))).getD 0 = _
    rw [edgeProd_eq_unaryChainProd w' L' hL'len', hhead, hlast, hL0, hLlast]
    have hL'prod : unaryChainProd B L' =
        unaryChainProd B (xs ++ [q]) * (C * (C * unaryChainProd B (q :: ys))) := by
      show unaryChainProd B (xs ++ q :: (cs ++ q :: (cs ++ q :: ys))) = _
      rw [unaryChainProd_append_mid xs q (cs ++ q :: (cs ++ q :: ys)),
        show q :: (cs ++ q :: (cs ++ q :: ys)) = (q :: cs) ++ q :: (cs ++ q :: ys) from rfl,
        unaryChainProd_append_mid (q :: cs) q (cs ++ q :: ys),
        show q :: (cs ++ q :: ys) = (q :: cs) ++ q :: ys from rfl,
        unaryChainProd_append_mid (q :: cs) q ys]
    rw [hL'prod]
    simp only [P, S, hd, lst, mul_assoc]
  have hmem' : p * c * c * s ∈ (B.behavior w').down := by
    refine (mem_down_sum _ _ _).mpr ⟨π', Finset.mem_univ _, ?_⟩
    rw [hweight']
    exact (mem_down_mul _ _ _).mpr ⟨p * c * c,
      (mem_down_mul _ _ _).mpr ⟨p * c, (mem_down_mul _ _ _).mpr ⟨p, hp, c, hc, rfl⟩, c, hc, rfl⟩,
      s, hs, rfl⟩
  rw [hB] at hmem'
  simp only [xnyn, SetSemiring.down_up, Set.mem_singleton_iff] at hmem'
  -- Count letters.
  have e1 := congrArg FreeMonoid.toList hpcs
  have e2 := congrArg FreeMonoid.toList hmem'
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at e1 e2
  have cf1 := congrArg (List.count false) e1
  have cf2 := congrArg (List.count false) e2
  have ct1 := congrArg (List.count true) e1
  have ct2 := congrArg (List.count true) e2
  simp only [xnynWord, List.count_append, List.count_replicate, hw'len] at cf1 cf2 ct1 ct2
  simp at cf1 cf2 ct1 ct2
  have hfc : false ∈ FreeMonoid.toList c := List.count_pos_iff.mp (by omega)
  have htc : true ∈ FreeMonoid.toList c := List.count_pos_iff.mp (by omega)
  obtain ⟨c1, c2, hc12⟩ := List.append_of_mem htc
  obtain ⟨d1, d2, hd12⟩ := List.append_of_mem hfc
  apply replicate_ne_true_before_false (FreeMonoid.toList p ++ c1) (w.length + cs.length + 1)
    (w.length + cs.length + 1) (c2 ++ d1) (d2 ++ FreeMonoid.toList s)
  have e2' : xnynWord (w.length + cs.length + 1) =
      FreeMonoid.toList p ++ FreeMonoid.toList c ++ FreeMonoid.toList c ++ FreeMonoid.toList s := by
    rw [← hw'len]
    exact e2.symm
  unfold xnynWord at e2'
  have hsplit2 : FreeMonoid.toList p ++ FreeMonoid.toList c ++ FreeMonoid.toList c ++
      FreeMonoid.toList s =
      FreeMonoid.toList p ++ (c1 ++ true :: c2) ++ (d1 ++ false :: d2) ++ FreeMonoid.toList s := by
    rw [← hc12, ← hd12]
  rw [e2', hsplit2]
  simp

/-- The one-letter languages `{x}` and `{y}`. -/
def langLetter (b : Bool) : LangSemiring := Set.up {FreeMonoid.ofList [b]}

/-- Deterministic two-way automaton over languages realizing `a^n ↦ {x^n y^n}`: state `0` scans
right emitting `x`, state `1` rewinds to `⊢`, and state `2` scans right again emitting `y`. -/
noncomputable def sepDet2WA : WeightedTwoWayAuto LangSemiring (Fin 3) Unit where
  init p := if p = 0 then some 1 else none
  final p := if p = 2 then some 1 else none
  trans p s d q :=
    match p, s, d, q with
    | 0, .sym (), .R, 0 => some (langLetter false)
    | 0, .rightEnd, .L, 1 => some 1
    | 1, .sym (), .L, 1 => some 1
    | 1, .leftEnd, .R, 2 => some 1
    | 2, .sym (), .R, 2 => some (langLetter true)
    | _, _, _, _ => none
  endmark_left_wf p q := by
    split <;> simp_all
  endmark_right_wf p q := by
    split <;> simp_all

/-- The unique move of `sepDet2WA` from state `p` on symbol `s`. -/
def sepMove : Fin 3 → TapeSym Unit → Dir × Fin 3
  | 0, .sym _ => (.R, 0)
  | 0, _ => (.L, 1)
  | 1, .sym _ => (.L, 1)
  | 1, _ => (.R, 2)
  | _, _ => (.R, 2)

/-- Every transition of `sepDet2WA` is the unique move `sepMove`, and state `2` never moves on `⊣`. -/
theorem sepDet2WA_hasTrans {p : Fin 3} {s : TapeSym Unit} {d : Dir} {q : Fin 3}
    (h : sepDet2WA.HasTrans p s d q) : (d, q) = sepMove p s ∧ (p = 2 → s ≠ .rightEnd) := by
  unfold WeightedTwoWayAuto.HasTrans sepDet2WA at h
  dsimp only at h
  split at h <;> simp_all [sepMove]

/-- `sepDet2WA` is deterministic (Definition 9). -/
theorem sepDet2WA_isDeterministic : IsDeterministic sepDet2WA where
  init_unique {p q} hp hq := by
    simp only [WeightedTwoWayAuto.IsInit, sepDet2WA] at hp hq
    split at hp <;> split at hq <;> simp_all
  trans_det h₁ h₂ := by
    have e := (sepDet2WA_hasTrans h₁).1.trans (sepDet2WA_hasTrans h₂).1.symm
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  final_no_rightEnd {p} hp d q h := by
    simp only [WeightedTwoWayAuto.IsFinal, sepDet2WA] at hp
    split at hp
    · exact (sepDet2WA_hasTrans h).2 (by assumption) rfl
    · simp at hp

/-- Rightward scan `[(s, start), (s, start + 1), …]` of `k` configurations. -/
def upSeg (s : Fin 3) : ℕ → ℕ → List (Fin 3 × ℕ)
  | _, 0 => []
  | start, k + 1 => (s, start) :: upSeg s (start + 1) k

/-- Leftward rewind `[(1, k), (1, k - 1), …, (1, 0)]`. -/
def downSeg : ℕ → List (Fin 3 × ℕ)
  | 0 => [(1, 0)]
  | k + 1 => (1, k + 1) :: downSeg k

/-- `RealChain` across a concatenation joined by a genuine step. -/
theorem RealChain.append {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α} :
    ∀ {xs ys : List (Q × ℕ)}, RealChain A w xs → RealChain A w ys →
      (∀ a ∈ xs.getLast?, ∀ b ∈ ys.head?,
        ∃ d : Dir, stepRel a.2 d b.2 ∧ A.HasTrans a.1 (tapeAt w a.2) d b.1) →
      RealChain A w (xs ++ ys)
  | [], _, _, hy, _ => hy
  | [a], [], _, _, _ => trivial
  | [a], b :: ys, _, hy, hj => ⟨hj a rfl b rfl, hy⟩
  | a :: a' :: xs, ys, hx, hy, hj =>
      ⟨hx.1, RealChain.append (xs := a' :: xs) hx.2 hy (fun x hx' y hy' => hj x
        (by simpa [List.getLast?_cons_cons] using hx') y hy')⟩

section SepRun

variable (w : List Unit)

/-- Cells `1 .. |w|` hold the letter `()`. -/
private theorem tapeAt_unit {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ w.length) : tapeAt w i = .sym () := by
  have := tapeAt_succ_lt w (i := i - 1) (by omega)
  rwa [Nat.sub_add_cancel h1] at this

/-- `langLetter b ^ k` is the singleton language `{b^k}`. -/
theorem langLetter_pow (b : Bool) (k : ℕ) :
    langLetter b ^ k = Set.up {FreeMonoid.ofList (List.replicate k b)} := by
  induction k with
  | zero =>
      rw [pow_zero, SetSemiring.one_def, ← Set.singleton_one]
      rfl
  | succ k ih =>
      rw [pow_succ, ih, langLetter, ← Set.up_mul, Set.singleton_mul_singleton,
        List.replicate_succ']
      rfl

/-- The rightward scans of `sepDet2WA` are genuine and multiply out to `letter ^ k`. -/
theorem upSeg_chain (s : Fin 3) (b : Bool) (hs : s = 0 ∨ s = 2) (hb : b = decide (s = 2)) :
    ∀ k start, 1 ≤ start → start + k ≤ w.length + 1 →
      RealChain sepDet2WA w (upSeg s start (k + 1)) ∧
        TwoWayRun.chainProd sepDet2WA w (upSeg s start (k + 1)) = langLetter b ^ k := by
  intro k
  induction k with
  | zero => intro _ _ _; exact ⟨trivial, by simp [upSeg, TwoWayRun.chainProd]⟩
  | succ k ih =>
      intro start h1 h2
      obtain ⟨hr, hp⟩ := ih (start + 1) (by omega) (by omega)
      have htape := tapeAt_unit w h1 (by omega)
      have htr : sepDet2WA.trans s (tapeAt w start) .R s = some (langLetter b) := by
        rw [htape]
        rcases hs with rfl | rfl <;> subst hb <;> rfl
      have hstep : ∃ d : Dir, stepRel start d (start + 1) ∧
          sepDet2WA.HasTrans s (tapeAt w start) d s :=
        ⟨.R, rfl, by simp [WeightedTwoWayAuto.HasTrans, htr]⟩
      refine ⟨⟨hstep, hr⟩, ?_⟩
      change TwoWayRun.stepWeight sepDet2WA w (s, start) (s, start + 1) *
        TwoWayRun.chainProd sepDet2WA w (upSeg s (start + 1) (k + 1)) = _
      rw [WalkSeg.stepWeight_eq_of_trans (d := .R) rfl htr, hp, pow_succ']

/-- The rewind of `sepDet2WA` is genuine and has weight `1`. -/
theorem downSeg_chain : ∀ k, k ≤ w.length →
    RealChain sepDet2WA w (downSeg k) ∧ TwoWayRun.chainProd sepDet2WA w (downSeg k) = 1
  | 0, _ => ⟨trivial, rfl⟩
  | k + 1, hk => by
      obtain ⟨hr, hp⟩ := downSeg_chain k (by omega)
      have htr : sepDet2WA.trans 1 (tapeAt w (k + 1)) .L 1 = some 1 := by
        rw [tapeAt_unit w (by omega) hk]
        rfl
      have hhead : ∀ b ∈ (downSeg k).head?, b = (1, k) := by
        cases k <;> simp [downSeg]
      refine ⟨?_, ?_⟩
      · cases k with
        | zero => exact ⟨⟨.L, ⟨by omega, rfl⟩, by simp [WeightedTwoWayAuto.HasTrans, htr]⟩, hr⟩
        | succ k => exact ⟨⟨.L, ⟨by omega, rfl⟩, by simp [WeightedTwoWayAuto.HasTrans, htr]⟩, hr⟩
      · cases k with
        | zero =>
            change TwoWayRun.stepWeight sepDet2WA w (1, 1) (1, 0) * 1 = 1
            rw [WalkSeg.stepWeight_eq_of_trans (d := .L) ⟨by omega, rfl⟩ htr, mul_one]
        | succ k =>
            change TwoWayRun.stepWeight sepDet2WA w (1, k + 2) (1, k + 1) *
              TwoWayRun.chainProd sepDet2WA w (downSeg (k + 1)) = 1
            rw [WalkSeg.stepWeight_eq_of_trans (d := .L) ⟨by omega, rfl⟩ htr, hp, mul_one]

end SepRun

/-- A rightward scan of positive length is nonempty. -/
theorem upSeg_ne_nil (s : Fin 3) (start k : ℕ) : upSeg s start (k + 1) ≠ [] :=
  List.cons_ne_nil _ _

/-- Last configuration of a nonempty rightward scan. -/
theorem upSeg_getLast (s : Fin 3) :
    ∀ k start (h : upSeg s start (k + 1) ≠ []), (upSeg s start (k + 1)).getLast h = (s, start + k)
  | 0, _, _ => rfl
  | k + 1, start, _ => by
      show ((s, start) :: upSeg s (start + 1) (k + 1)).getLast (List.cons_ne_nil _ _) = _
      rw [List.getLast_cons (upSeg_ne_nil s (start + 1) k), upSeg_getLast s k (start + 1)]
      congr 1
      omega

/-- The rewind is nonempty. -/
theorem downSeg_ne_nil (k : ℕ) : downSeg k ≠ [] := by
  cases k <;> exact List.cons_ne_nil _ _

/-- The rewind starts at cell `k`. -/
theorem downSeg_append_head? (k : ℕ) (X : List (Fin 3 × ℕ)) :
    (downSeg k ++ X).head? = some (1, k) := by
  cases k <;> rfl

/-- Last configuration of the rewind. -/
theorem downSeg_getLast : ∀ k (h : downSeg k ≠ []), (downSeg k).getLast h = (1, 0)
  | 0, _ => rfl
  | k + 1, _ => by
      show ((1, k + 1) :: downSeg k).getLast (List.cons_ne_nil _ _) = _
      rw [List.getLast_cons (downSeg_ne_nil k), downSeg_getLast k]

/-- The full run of `sepDet2WA` on `w`: scan right, rewind, scan right again. -/
noncomputable def sepRun (w : List Unit) : TwoWayRun sepDet2WA w :=
  have hup0 := upSeg_chain w 0 false (Or.inl rfl) rfl w.length 1 le_rfl (by omega)
  have hup2 := upSeg_chain w 2 true (Or.inr rfl) rfl w.length 1 le_rfl (by omega)
  have hdown := downSeg_chain w w.length le_rfl
  have hne0 : upSeg 0 1 (w.length + 1) ≠ [] := upSeg_ne_nil 0 1 w.length
  have hne2 : upSeg 2 1 (w.length + 1) ≠ [] := upSeg_ne_nil 2 1 w.length
  have hneD : downSeg w.length ≠ [] := downSeg_ne_nil _
  have hneDU : downSeg w.length ++ upSeg 2 1 (w.length + 1) ≠ [] :=
    List.append_ne_nil_of_left_ne_nil hneD _
  have hchain : RealChain sepDet2WA w
      (upSeg 0 1 (w.length + 1) ++ (downSeg w.length ++ upSeg 2 1 (w.length + 1))) := by
    refine RealChain.append hup0.1 (RealChain.append hdown.1 hup2.1 ?_) ?_
    · intro a ha b hb
      rw [List.getLast?_eq_some_getLast hneD, downSeg_getLast] at ha
      simp only [upSeg, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
      subst ha hb
      exact ⟨.R, rfl, by simp [WeightedTwoWayAuto.HasTrans, sepDet2WA]⟩
    · intro a ha b hb
      rw [List.getLast?_eq_some_getLast hne0, upSeg_getLast] at ha
      rw [downSeg_append_head?] at hb
      have hb' : b = (1, w.length) := (Option.some.inj hb).symm
      simp only [Option.mem_def, Option.some.injEq] at ha
      subst ha hb'
      refine ⟨.L, ⟨by omega, by omega⟩, ?_⟩
      rw [show 1 + w.length = w.length + 1 by omega, tapeAt_last]
      simp [WeightedTwoWayAuto.HasTrans, sepDet2WA]
  { configs := upSeg 0 1 (w.length + 1) ++ (downSeg w.length ++ upSeg 2 1 (w.length + 1))
    nonempty := List.append_ne_nil_of_left_ne_nil hne0 _
    head_pos := rfl
    last_pos := by
      rw [List.getLast_append_of_ne_nil _ hneDU, List.getLast_append_of_ne_nil _ hne2,
        upSeg_getLast]
      dsimp only
      omega
    head_init := by simp [WeightedTwoWayAuto.IsInit, upSeg, sepDet2WA]
    last_final := by
      rw [List.getLast_append_of_ne_nil _ hneDU, List.getLast_append_of_ne_nil _ hne2,
        upSeg_getLast]
      simp [WeightedTwoWayAuto.IsFinal, sepDet2WA]
    valid_steps := hchain.valid_steps }

/-- **Section 3.2 realization:** `sepDet2WA` is deterministic and maps every `a^n` to `{x^n y^n}`;
together with `no_finite_1wa_xnyn`, two-way automata over a non-commutative semiring are strictly
more expressive than finite one-way automata. -/
theorem sepDet2WA_realizes_xnyn :
    IsDeterministic sepDet2WA ∧ ∀ w : List Unit, sepDet2WA.behaviorOfUnambig w = xnyn w.length := by
  refine ⟨sepDet2WA_isDeterministic, fun w => ?_⟩
  rw [WeightedTwoWayAuto.behaviorOfUnambig_eq_of_run sepDet2WA_isDeterministic.isUnambiguous
    (sepRun w)]
  have hup0 := upSeg_chain w 0 false (Or.inl rfl) rfl w.length 1 le_rfl (by omega)
  have hup2 := upSeg_chain w 2 true (Or.inr rfl) rfl w.length 1 le_rfl (by omega)
  have hdown := downSeg_chain w w.length le_rfl
  have hne0 : upSeg 0 1 (w.length + 1) ≠ [] := upSeg_ne_nil 0 1 w.length
  have hne2 : upSeg 2 1 (w.length + 1) ≠ [] := upSeg_ne_nil 2 1 w.length
  have hneD : downSeg w.length ≠ [] := downSeg_ne_nil _
  have hneDU : downSeg w.length ++ upSeg 2 1 (w.length + 1) ≠ [] :=
    List.append_ne_nil_of_left_ne_nil hneD _
  have hheadD : (downSeg w.length ++ upSeg 2 1 (w.length + 1)).head hneDU = (1, w.length) := by
    have h := downSeg_append_head? w.length (upSeg 2 1 (w.length + 1))
    rw [List.head?_eq_some_head hneDU] at h
    exact Option.some.inj h
  have hw1 : sepDet2WA.trans 0 (tapeAt w (1 + w.length)) .L 1 = some 1 := by
    rw [show 1 + w.length = w.length + 1 by omega, tapeAt_last]
    rfl
  have hw2 : sepDet2WA.trans 1 (tapeAt w 0) .R 2 = some 1 := rfl
  have hhead2 : (upSeg 2 1 (w.length + 1)).head hne2 = (2, 1) := rfl
  unfold TwoWayRun.weight
  change (sepDet2WA.init 0).getD 0 *
      TwoWayRun.chainProd sepDet2WA w
        (upSeg 0 1 (w.length + 1) ++ (downSeg w.length ++ upSeg 2 1 (w.length + 1))) *
      (sepDet2WA.final ((upSeg 0 1 (w.length + 1) ++
        (downSeg w.length ++ upSeg 2 1 (w.length + 1))).getLast
          (List.append_ne_nil_of_left_ne_nil hne0 _)).1).getD 0 = _
  rw [WalkSeg.chainProd_append_nonempty _ _ _ hne0 _ hneDU,
    WalkSeg.chainProd_append_nonempty _ _ _ hneD _ hne2, upSeg_getLast, hheadD, downSeg_getLast,
    List.getLast_append_of_ne_nil _ hneDU, List.getLast_append_of_ne_nil _ hne2,
    upSeg_getLast, hup0.2, hup2.2, hdown.2,
    WalkSeg.stepWeight_eq_of_trans (d := .L) ⟨by omega, by omega⟩ hw1,
    hhead2, WalkSeg.stepWeight_eq_of_trans (show stepRel 0 .R 1 from rfl) hw2]
  simp only [sepDet2WA, ↓reduceIte, Option.getD_some, one_mul, mul_one]
  rw [langLetter_pow, langLetter_pow, ← Set.up_mul, Set.singleton_mul_singleton]
  rfl

end PNP.CarninoL14

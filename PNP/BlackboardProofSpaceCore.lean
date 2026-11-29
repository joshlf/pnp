/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BoundedDepthFregeAndInterpolation
import PNP.DAGResolutionWidthSize
import PNP.PolynomialCalculusPHPCore

/-!
# Configurational Blackboard Proof Space Core (`CP`, `Res`, `PCR`)

This module formalizes configurational blackboard propositional proof systems and their space
measures over `CNF n`:

1. **Cutting Planes Line Space (`CPSpaceProof`, `cpLineSpace`):**
   - Sequential blackboard configurations `𝕄₀ = []`, transitions via `axiomNonneg`, `axiomUpper`,
     `axiomClause`, `add`, `scale`, `div`, and `erase`, culminating in a syntactic contradiction
     `0 ≥ rhs` (`rhs ≥ 1`).
   - Exact line-space measure `cpLineSpace π := max_t |𝕄_t|` counting distinct `CPLineq n` lines,
     choice-free soundness (`cpSpace_sound`), and size-preserving compilation `cpSpace_to_cpProof`
     with `(cpSpace_to_cpProof π).size ≤ π.steps.length`.

2. **Blackboard Resolution Clause & Total Space (`ResSpaceProof`, `resClauseSpace`,
   `resTotalSpace`):**
   - Sequential configurations over `Clause n` with `axiomClause`, `weaken`, `resolve`, and `erase`,
     deriving `[]`.
   - Exact deduplicated clause space `resClauseSpace π` (`Finset (Finset (Lit n))` cardinality) and
     total literal space `resTotalSpace π` (`∑_{C ∈ 𝕄_t} |C|`), choice-free soundness
     (`resSpace_sound`), and size-preserving compilation `resSpace_to_dagRes` with
     `(resSpace_to_dagRes π).size ≤ π.steps.length`.

3. **Polynomial Calculus Resolution Term & Monomial Space (`PCRSpaceProof`, `pcrTermSpace`,
   `pcrMonomialSpace`):**
   - Sequential configurations over `2 * n` twin-literal variables (`x_0 .. x_{n-1}` for `x_v` and
     `x_n .. x_{2n-1}` for `x̄_v = 1 - x_v`) over an arbitrary field `[Field F]`, where each CNF
     clause `C ∈ cnf` downloads in one step as the single twin-literal monomial
     `pcrClauseMonomial F C = ∏_{l ∈ C} litFalseTwin(l)` (`1` monomial).
   - Both `pcrTermSpace` (distinct multilinear term supports unioned across `𝕄_t`, following
     Galesi–Kołodziejczyk–Thapen 2025 Definition 2.2) and `pcrMonomialSpace` (sum of distinct
     monomial counts across polynomials in `𝕄_t`, following Filmus–Lauria–Nordström–Noga
     Ron-Zewi–Thapen 2015), together with `pcrTermSpace_le_pcrMonomialSpace`, `pcrSpace_sound`, and
     compilation `pcrSpace_to_pcrProof` into `PCRProof F (cnfToPolySystem F cnf)`.

4. **Space-Preserving Simulations & Worst-Case Linear Upper Bounds (ABRW02, FLNRT15):**
   - `cp_simulates_res_preserving_space`: every `ResSpaceProof` simulates into a `CPSpaceProof`
     with `cpLineSpace ≤ resClauseSpace + 2` (choice-free).
   - `pcr_simulates_res_preserving_space`: every `ResSpaceProof` simulates into a `PCRSpaceProof`
     over any `[Field F]` with `pcrMonomialSpace ≤ resClauseSpace + 6` (accounting for add-only
     `Inference` followed by `Erasure` when multiplying `x_v + x̄_v - 1`).
   - `res_worst_case_linear_clause_space`: every unsatisfiable `cnf : CNF n` has a
     `ResSpaceProof` with `resClauseSpace ≤ n + 2` (choice-free).
   - `pcr_worst_case_linear_monomial_space`: every unsatisfiable `cnf : CNF n` has a
     `PCRSpaceProof F cnf` over any `[Field F]` with `pcrMonomialSpace ≤ n + 8` and
     `pcrTermSpace ≤ n + 8`.

## Prior-Art Attribution

Propositional Resolution clause space, total space, and the Atserias–Dalmau width-space relation
were studied independently in the external `cslib-frontier` repository
(`CslibFrontier/Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,PigeonholeSpace,TseitinSpace}.lean`).
The present development is disjoint in scope: we formalize Cutting Planes line space, Polynomial
Calculus Resolution (`PCR`) term and monomial space over arbitrary fields `[Field F]`, and
blackboard configurations targeting the native `CPProof`, `DAGResProof`, and `PCRProof`
structures of this codebase.

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2002),
  *Space complexity in propositional calculus*, SIAM J. Comput. 31(4), 1184–1207.
- Yuval Filmus, Massimo Lauria, Jakob Nordström, Noga Ron-Zewi, and Neil Thapen (2015),
  *Space complexity in polynomial calculus*, SIAM J. Comput. 44(4), 1119–1153.
- Nicola Galesi, Pavel Pudlák, and Neil Thapen (2015/2017),
  *The space complexity of cutting planes refutations*, IEEE CCC 2015 / Theor. Comput. Sci. 2017.
- Nicola Galesi, Leszek A. Kołodziejczyk, and Neil Thapen (2025),
  *Polynomial calculus term space and resolution width*, Theory of Computing 21(6), 1–29.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP.BlackboardProofSpaceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.DAGResolutionWidthSize
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP

/-! ## Section 1: Common Blackboard Utilities & Computable `CPLineq` Equality -/

private def cpCoeffsEqBool {n : Nat} (f g : Fin n → Int) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk => cpCoeffsEqBool f g k (Nat.le_of_lt hk) &&
      match Int.decEq (f ⟨k, hk⟩) (g ⟨k, hk⟩) with | isTrue _ => true | isFalse _ => false

private theorem cpCoeffsEqBool_true {n : Nat} {f g : Fin n → Int} :
    ∀ k (hk : k ≤ n), cpCoeffsEqBool f g k hk = true → ∀ v : Fin n, v.val < k → f v = g v
  | 0, _, _, v, hv => absurd hv (Nat.not_lt_zero _)
  | k + 1, hk, h, v, hv => by
      rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
      cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with
      | inl hlt => exact cpCoeffsEqBool_true k (Nat.le_of_lt hk) h1 v hlt
      | inr heq =>
          have hveq : v = ⟨k, hk⟩ := Fin.ext heq
          rw [hveq]
          cases hd : Int.decEq (f ⟨k, hk⟩) (g ⟨k, hk⟩) with
          | isTrue hh => exact hh
          | isFalse _ => rw [hd] at h2; cases h2

private theorem cpCoeffsEqBool_refl {n : Nat} (f : Fin n → Int) :
    ∀ k (hk : k ≤ n), cpCoeffsEqBool f f k hk = true
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [cpCoeffsEqBool]
      rw [cpCoeffsEqBool_refl f k (Nat.le_of_lt hk)]
      cases hd : Int.decEq (f ⟨k, hk⟩) (f ⟨k, hk⟩) with
      | isTrue _ => rfl
      | isFalse hn => exact absurd rfl hn

/-- Decidable extensional equality on `CPLineq n` (computable and choice-free). -/
instance instDecidableEqCPLineq {n : Nat} : DecidableEq (CPLineq n) := fun l₁ l₂ =>
  match h1 : cpCoeffsEqBool l₁.coeffs l₂.coeffs n (Nat.le_refl n),
    h2 : Int.decEq l₁.rhs l₂.rhs with
  | true, isTrue hr =>
      isTrue (by
        rcases l₁ with ⟨c₁, r₁⟩
        rcases l₂ with ⟨c₂, r₂⟩
        dsimp only at hr
        subst hr
        congr 1
        funext v
        exact cpCoeffsEqBool_true n (Nat.le_refl n) h1 v v.isLt)
  | false, _ =>
      isFalse (fun heq => by
        subst heq
        rw [cpCoeffsEqBool_refl l₁.coeffs n (Nat.le_refl n)] at h1
        cases h1)
  | _, isFalse hn =>
      isFalse (fun heq => hn (congrArg CPLineq.rhs heq))

/-- Extract an in-bounds element equality between `xs.getD i d` and `xs[i]'hi`. -/
theorem bbGetD_eq_getElem {α : Type*} (xs : List α) {i : Nat}
    (hi : i < xs.length) (d : α) :
    xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Prefix indexing invariance for `List.getD` under right concatenation. -/
theorem bbGetD_append_left {α : Type*} (xs ys : List α) {i : Nat}
    (hi : i < xs.length) (d : α) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Indexing at `xs.length` inside `xs ++ y :: ys` yields `y`. -/
theorem bbGetD_append_self {α : Type*} (xs : List α) (y : α) (ys : List α) (d : α) :
    (xs ++ y :: ys).getD xs.length d = y := by
  simp [List.getD_eq_getElem?_getD]

/-- Canonical `ceilDiv (1 - d * k) d = 1 - k` for positive `d : Nat` and any `k : Int`. -/
theorem ceilDiv_one_sub_mul {d : Nat} (hd : 0 < d) (k : Int) :
    ceilDiv (1 - (d : Int) * k) d = 1 - k := by
  dsimp only [ceilDiv]
  have hdPos : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have hne : (d : Int) ≠ 0 := ne_of_gt hdPos
  have hdecomp : -(1 - (d : Int) * k) = ((d : Int) - 1) + (d : Int) * (k - 1) := by ring
  have hlt0 : (0 : Int) ≤ (d : Int) - 1 := by omega
  have hlt1 : (d : Int) - 1 < (d : Int) := by omega
  rw [hdecomp, Int.add_mul_ediv_left ((d : Int) - 1) (k - 1) hne,
    Int.ediv_eq_zero_of_lt hlt0 hlt1]
  omega

/-- Map a sequence of steps through `foldl max init`. -/
private theorem foldl_max_le_of_init_and_all {α : Type*} (f : α → Nat) (xs : List α)
    (init bound : Nat) (hinit : init ≤ bound) (hall : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun m x => max m (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      apply ih (max init (f x))
      · exact max_le hinit (hall x List.mem_cons_self)
      · exact fun y hy => hall y (List.mem_cons_of_mem x hy)

/-- `init ≤ xs.foldl (fun m x => max m (f x)) init`. -/
private theorem init_le_foldl_max {α : Type*} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun m x => max m (f x)) init := by
  induction xs generalizing init with
  | nil => exact le_refl _
  | cons x xs ih =>
      exact le_trans (le_max_left init (f x)) (ih (max init (f x)))

/-- Any `x ∈ xs` satisfies `f x ≤ xs.foldl (fun m x => max m (f x)) init`. -/
private theorem mem_le_foldl_max {α : Type*} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun m x => max m (f x)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right init (f x)) (init_le_foldl_max f ys (max init (f x)))
      · exact ih hmem (max init (f y))

/-- Distinct elements in a list via computable `dedupLits` length (100% choice-free when `[DecidableEq α]`). -/
def distinctCount {α : Type} [DecidableEq α] (xs : List α) : Nat :=
  (dedupLits xs).length

/-- Any `Nodup` list included in `ys` has length at most `ys.length` (choice-free). -/
private theorem nodup_len_le_of_subset {α : Type} {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hxNot, hndXs⟩
      rcases List.append_of_mem (hsub x List.mem_cons_self) with ⟨ys₁, ys₂, rfl⟩
      have hsub' : ∀ z ∈ xs, z ∈ ys₁ ++ ys₂ := by
        intro z hz
        have hne : z ≠ x := fun heq => hxNot (heq ▸ hz)
        have hmem := hsub z (List.mem_cons_of_mem x hz)
        rcases List.mem_append.mp hmem with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with heq | h2'
          · exact False.elim (hne heq)
          · exact List.mem_append_right _ h2'
      have hle := ih hndXs hsub'
      simp only [List.length_cons, List.length_append] at hle ⊢
      omega

/-- Distinct element count is never larger than `xs.length`. -/
theorem distinctCount_le_length {α : Type} [DecidableEq α] (xs : List α) :
    distinctCount xs ≤ xs.length :=
  length_dedupLits_le xs

/-- Distinct element count is monotone under list inclusion. -/
theorem distinctCount_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hsub : ∀ x ∈ xs, x ∈ ys) :
    distinctCount xs ≤ distinctCount ys :=
  nodup_len_le_of_subset (nodup_dedupLits xs) fun x hx =>
    mem_dedupLits.mpr (hsub x (mem_dedupLits.mp hx))

/-- Removing duplicates of `keep` from `xs` respects `distinctCount (keep.map _) ≤ distinctCount xs`. -/
theorem distinctCount_map_getD_le {α : Type} [DecidableEq α] (xs : List α) (dflt : α)
    (keep : List Nat) (hk : ∀ i ∈ keep, i < xs.length) :
    distinctCount (keep.map fun i => xs.getD i dflt) ≤ distinctCount xs := by
  apply distinctCount_le_of_subset
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  have hiLt := hk i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
  exact List.getElem_mem hiLt

/-- Mapping `List.getElem` through `erase` indices gives elements in `xs`. -/
theorem mem_map_getD_of_lt {α : Type*} {xs : List α} {dflt : α} {keep : List Nat}
    (hk : ∀ i ∈ keep, i < xs.length) {y : α}
    (hy : y ∈ keep.map fun i => xs.getD i dflt) :
    y ∈ xs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  have hiLt := hk i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
  exact List.getElem_mem hiLt

/-! ## Section 2: Cutting Planes Blackboard Proof Space (`CPSpaceProof`, `cpLineSpace`) -/

/-- A single configuration transition step in a Cutting Planes blackboard proof over `Fin n`. -/
inductive CPSpaceStep (n : Nat) where
  | axiomNonneg (v : Fin n)
  | axiomUpper (v : Fin n)
  | axiomClause (c : Clause n)
  | add (i j : Nat)
  | scale (k : Nat) (i : Nat)
  | div (d : Nat) (i : Nat)
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Apply a `CPSpaceStep` to a blackboard configuration `cfg : List (CPLineq n)`. -/
def CPSpaceStep.next {n : Nat} (cfg : List (CPLineq n)) : CPSpaceStep n → List (CPLineq n)
  | .axiomNonneg v => cfg ++ [⟨fun w => if w == v then 1 else 0, 0⟩]
  | .axiomUpper v => cfg ++ [⟨fun w => if w == v then -1 else 0, -1⟩]
  | .axiomClause c => cfg ++ [clauseToCPLineq c]
  | .add i j => cfg ++ [(cfg.getD i (.zero n)).add (cfg.getD j (.zero n))]
  | .scale k i => cfg ++ [(cfg.getD i (.zero n)).scale k]
  | .div d i => cfg ++ [(cfg.getD i (.zero n)).div d]
  | .erase keep => keep.map (fun i => cfg.getD i (.zero n))

/-- Computable validity predicate for a single `CPSpaceStep` relative to `cnf` and `cfg`. -/
def CPSpaceStep.isValid {n : Nat} (cnf : CNF n) (cfg : List (CPLineq n)) : CPSpaceStep n → Bool
  | .axiomNonneg _ => true
  | .axiomUpper _ => true
  | .axiomClause c => decide (c ∈ cnf)
  | .add i j => decide (i < cfg.length) && decide (j < cfg.length)
  | .scale _ i => decide (i < cfg.length)
  | .div d i =>
      decide (i < cfg.length) && decide (0 < d) &&
      (List.finRange n).all (fun v => (cfg.getD i (.zero n)).coeffs v % (d : Int) == 0)
  | .erase keep => decide (keep.Nodup) && keep.all (fun i => decide (i < cfg.length))

/-- Final blackboard configuration reached after executing `steps` from `cfg`. -/
def cpSpaceRun {n : Nat} (cfg : List (CPLineq n)) : List (CPSpaceStep n) → List (CPLineq n)
  | [] => cfg
  | s :: ss => cpSpaceRun (s.next cfg) ss

/-- List of all blackboard configurations `[𝕄₀, 𝕄₁, ..., 𝕄_T]` starting from `cfg`. -/
def cpSpaceTrace {n : Nat} (cfg : List (CPLineq n)) :
    List (CPSpaceStep n) → List (List (CPLineq n))
  | [] => [cfg]
  | s :: ss => cfg :: cpSpaceTrace (s.next cfg) ss

/-- Check sequential validity of a list of `CPSpaceStep`s starting from `cfg`. -/
def cpSpaceValid {n : Nat} (cnf : CNF n) (cfg : List (CPLineq n)) :
    List (CPSpaceStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf cfg && cpSpaceValid cnf (s.next cfg) ss

/-- `cpSpaceRun` distributes over step list concatenation. -/
theorem cpSpaceRun_append {n : Nat} (cfg : List (CPLineq n)) (s₁ s₂ : List (CPSpaceStep n)) :
    cpSpaceRun cfg (s₁ ++ s₂) = cpSpaceRun (cpSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, cpSpaceRun, ih]

/-- `cpSpaceValid` splits across step list concatenation. -/
theorem cpSpaceValid_append {n : Nat} (cnf : CNF n) (cfg : List (CPLineq n))
    (s₁ s₂ : List (CPSpaceStep n)) :
    cpSpaceValid cnf cfg (s₁ ++ s₂) =
      (cpSpaceValid cnf cfg s₁ && cpSpaceValid cnf (cpSpaceRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, cpSpaceValid, cpSpaceRun, ih, Bool.and_assoc]

/-- The final configuration `cpSpaceRun cfg ss` belongs to `cpSpaceTrace cfg ss`. -/
theorem cpSpaceRun_mem_trace {n : Nat} (cfg : List (CPLineq n)) (ss : List (CPSpaceStep n)) :
    cpSpaceRun cfg ss ∈ cpSpaceTrace cfg ss := by
  induction ss generalizing cfg with
  | nil => exact List.mem_cons_self
  | cons s ss ih => exact List.mem_cons_of_mem _ (ih (s.next cfg))

/-- Splitting `cpSpaceTrace` along `s₁ ++ s₂`. -/
theorem mem_cpSpaceTrace_append {n : Nat} (cfg : List (CPLineq n))
    (s₁ s₂ : List (CPSpaceStep n)) {m : List (CPLineq n)}
    (hm : m ∈ cpSpaceTrace cfg (s₁ ++ s₂)) :
    m ∈ cpSpaceTrace cfg s₁ ∨ m ∈ cpSpaceTrace (cpSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, cpSpaceTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Maximum distinct-line count attained along `cpSpaceTrace cfg ss`. -/
def cpTraceLineSpace {n : Nat} (cfg : List (CPLineq n)) (ss : List (CPSpaceStep n)) : Nat :=
  (cpSpaceTrace cfg ss).foldl (fun acc m => max acc (distinctCount m)) 0

/-- Bound `cpTraceLineSpace cfg ss` by proving `distinctCount m ≤ B` on all trace configs. -/
theorem cpTraceLineSpace_le {n : Nat} (cfg : List (CPLineq n)) (ss : List (CPSpaceStep n))
    (B : Nat) (h : ∀ m ∈ cpSpaceTrace cfg ss, distinctCount m ≤ B) :
    cpTraceLineSpace cfg ss ≤ B :=
  foldl_max_le_of_init_and_all distinctCount (cpSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Composition bound for `cpTraceLineSpace` across `s₁ ++ s₂`. -/
theorem cpTraceLineSpace_append_le {n : Nat} (cfg : List (CPLineq n))
    (s₁ s₂ : List (CPSpaceStep n)) {B : Nat}
    (h1 : cpTraceLineSpace cfg s₁ ≤ B)
    (h2 : cpTraceLineSpace (cpSpaceRun cfg s₁) s₂ ≤ B) :
    cpTraceLineSpace cfg (s₁ ++ s₂) ≤ B := by
  apply cpTraceLineSpace_le
  intro m hm
  rcases mem_cpSpaceTrace_append cfg s₁ s₂ hm with hL | hR
  · exact le_trans (mem_le_foldl_max distinctCount hL 0) h1
  · exact le_trans (mem_le_foldl_max distinctCount hR 0) h2

/-- Bounding `cpTraceLineSpace` via raw configuration lengths `m.length ≤ B`. -/
theorem cpTraceLineSpace_le_of_length {n : Nat} (cfg : List (CPLineq n))
    (ss : List (CPSpaceStep n)) (B : Nat)
    (h : ∀ m ∈ cpSpaceTrace cfg ss, m.length ≤ B) :
    cpTraceLineSpace cfg ss ≤ B :=
  cpTraceLineSpace_le cfg ss B fun m hm => le_trans (distinctCount_le_length m) (h m hm)

/-- A configurational blackboard Cutting Planes refutation of `cnf` starting from `𝕄₀ = []`. -/
structure CPSpaceProof {n : Nat} (cnf : CNF n) where
  steps : List (CPSpaceStep n)
  valid : cpSpaceValid cnf [] steps = true
  derives_contra : ∃ l ∈ cpSpaceRun [] steps, l.isContradiction = true

/-- Exact Cutting Planes line space of a blackboard refutation (`max_t |𝕄_t|`). -/
def cpLineSpace {n : Nat} {cnf : CNF n} (π : CPSpaceProof cnf) : Nat :=
  cpTraceLineSpace [] π.steps

/-- Number of transition steps in a `CPSpaceProof`. -/
def CPSpaceProof.size {n : Nat} {cnf : CNF n} (π : CPSpaceProof cnf) : Nat :=
  π.steps.length

/-- Every line in `s.next cfg` satisfies any assignment `a` that satisfies `cnf` and `cfg`. -/
theorem cpSpaceStep_sound {n : Nat} {cnf : CNF n} {cfg : List (CPLineq n)} {s : CPSpaceStep n}
    (hs : s.isValid cnf cfg = true) {a : Assignment n} (ha : cnf.eval a = true)
    (hcfg : ∀ l ∈ cfg, l.eval a = true) :
    ∀ l ∈ s.next cfg, l.eval a = true := by
  intro l hl
  cases s with
  | axiomNonneg v =>
      rcases List.mem_append.mp hl with h1 | h2
      · exact hcfg l h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact CPStep.sound (s := .axiomNonneg v) (cnf := cnf) (prev := []) rfl ha
          (fun _ hi => by simp at hi)
  | axiomUpper v =>
      rcases List.mem_append.mp hl with h1 | h2
      · exact hcfg l h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact CPStep.sound (s := .axiomUpper v) (cnf := cnf) (prev := []) rfl ha
          (fun _ hi => by simp at hi)
  | axiomClause c =>
      rcases List.mem_append.mp hl with h1 | h2
      · exact hcfg l h1
      · simp only [List.mem_singleton] at h2
        subst h2
        have hc : c ∈ cnf := of_decide_eq_true hs
        exact clauseToCPLineq_sound c a ((CNF.eval_eq_true_iff cnf a).mp ha c hc)
  | add i j =>
      simp only [CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases List.mem_append.mp hl with h1 | h2
      · exact hcfg l h1
      · simp only [List.mem_singleton] at h2
        subst h2
        have hi : (cfg.getD i (.zero n)).eval a = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.1, Option.getD_some]
          exact hcfg _ (List.getElem_mem hs.1)
        have hj : (cfg.getD j (.zero n)).eval a = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2, Option.getD_some]
          exact hcfg _ (List.getElem_mem hs.2)
        exact CPLineq.add_sound hi hj
  | scale k i =>
      simp only [CPSpaceStep.isValid, decide_eq_true_eq] at hs
      rcases List.mem_append.mp hl with h1 | h2
      · exact hcfg l h1
      · simp only [List.mem_singleton] at h2
        subst h2
        have hi : (cfg.getD i (.zero n)).eval a = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
          exact hcfg _ (List.getElem_mem hs)
        exact CPLineq.scale_sound k hi
  | div d i =>
      simp only [CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      rcases List.mem_append.mp hl with h1 | h2
      · exact hcfg l h1
      · simp only [List.mem_singleton] at h2
        subst h2
        have hi : (cfg.getD i (.zero n)).eval a = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.1.1, Option.getD_some]
          exact hcfg _ (List.getElem_mem hs.1.1)
        exact CPLineq.div_sound hs.1.2 hs.2 hi
  | erase keep =>
      simp only [CPSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hs
      exact hcfg l (mem_map_getD_of_lt hs.2 hl)

/-- Soundness of `CPSpaceProof` (choice-free `[propext, Quot.sound]`). -/
theorem cpSpace_sound {n : Nat} {cnf : CNF n} (π : CPSpaceProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hrun : ∀ (cfg : List (CPLineq n)) (ss : List (CPSpaceStep n)),
          cpSpaceValid cnf cfg ss = true →
          (∀ l ∈ cfg, l.eval a = true) →
          ∀ l ∈ cpSpaceRun cfg ss, l.eval a = true := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ hcfg l hl; exact hcfg l hl
        | cons s ss ih =>
            intro hval hcfg l hl
            simp only [cpSpaceValid, Bool.and_eq_true] at hval
            exact ih (s.next cfg) hval.2 (cpSpaceStep_sound hval.1 ha hcfg) l hl
      obtain ⟨l, hlMem, hlContra⟩ := π.derives_contra
      have hlEval := hrun [] π.steps π.valid (fun _ hx => by simp at hx) l hlMem
      rw [CPLineq.isContradiction_unsat hlContra a] at hlEval
      cases hlEval

private def cpInv {n : Nat} (cfg dagPrev : List (CPLineq n)) (idxMap : List Nat) : Prop :=
  idxMap.length = cfg.length ∧
  ∀ k : Nat, k < cfg.length →
    idxMap.getD k 0 < dagPrev.length ∧
    dagPrev.getD (idxMap.getD k 0) (.zero n) = cfg.getD k (.zero n)

private theorem cpInv_lookup {n : Nat} {cfg dagPrev : List (CPLineq n)} {idxMap : List Nat}
    (hinv : cpInv cfg dagPrev idxMap) {i : Nat} (hi : i < cfg.length) :
    idxMap.getD i 0 < dagPrev.length ∧
    dagPrev.getD (idxMap.getD i 0) (.zero n) = cfg.getD i (.zero n) :=
  hinv.2 i hi

private theorem cpInv_append_step {n : Nat} {cfg dagPrev : List (CPLineq n)} {idxMap : List Nat}
    (hinv : cpInv cfg dagPrev idxMap) (sDAG : CPStep n) {newIneq : CPLineq n}
    (heq : sDAG.ineq dagPrev = newIneq) :
    cpInv (cfg ++ [newIneq]) (dagPrev ++ [sDAG.ineq dagPrev]) (idxMap ++ [dagPrev.length]) := by
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < cfg.length
  · have hstep := hinv.2 k hlt
    have hkMap : k < idxMap.length := hinv.1.symm ▸ hlt
    rw [bbGetD_append_left idxMap [dagPrev.length] hkMap 0]
    refine ⟨Nat.lt_of_lt_of_le hstep.1 (by simp), ?_⟩
    rw [bbGetD_append_left dagPrev [sDAG.ineq dagPrev] hstep.1 (.zero n),
      bbGetD_append_left cfg [newIneq] hlt (.zero n), hstep.2]
  · have hkeq : k = cfg.length := by omega
    subst hkeq
    have hkMap : idxMap.length = cfg.length := hinv.1
    have hidx : (idxMap ++ [dagPrev.length]).getD cfg.length 0 = dagPrev.length := by
      rw [← hkMap]
      exact bbGetD_append_self idxMap dagPrev.length [] 0
    rw [hidx]
    refine ⟨by simp, ?_⟩
    rw [bbGetD_append_self dagPrev (sDAG.ineq dagPrev) [] (.zero n),
      bbGetD_append_self cfg newIneq [] (.zero n), heq]

private theorem cpInv_erase {n : Nat} {cfg dagPrev : List (CPLineq n)} {idxMap : List Nat}
    (hinv : cpInv cfg dagPrev idxMap) (keep : List Nat) (hkeep : ∀ i ∈ keep, i < cfg.length) :
    cpInv (keep.map fun i => cfg.getD i (.zero n)) dagPrev
      (keep.map fun i => idxMap.getD i 0) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [List.length_map] at hk
  have hkMem : keep[k]'hk ∈ keep := List.getElem_mem hk
  have hiLt := hkeep _ hkMem
  have hstep := hinv.2 (keep[k]'hk) hiLt
  have hmap1 : (keep.map fun i => idxMap.getD i 0).getD k 0 = idxMap.getD (keep[k]'hk) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  have hmap2 : (keep.map fun i => cfg.getD i (.zero n)).getD k (.zero n) =
      cfg.getD (keep[k]'hk) (.zero n) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rw [hmap1, hmap2]
  exact hstep

private structure CPDAGOut (n : Nat) (cnf : CNF n)
    (cfg : List (CPLineq n)) (ss : List (CPSpaceStep n)) (dagPrev : List (CPLineq n)) where
  extra : List (CPStep n)
  valid : cpStepsValid cnf dagPrev extra = true
  sizeLe : extra.length ≤ ss.length
  outMap : List Nat
  inv : cpInv (cpSpaceRun cfg ss) (cpRun dagPrev extra) outMap

private def cpCompileAux {n : Nat} (cnf : CNF n) :
    ∀ (cfg : List (CPLineq n)) (ss : List (CPSpaceStep n))
      (dagPrev : List (CPLineq n)) (idxMap : List Nat),
      cpInv cfg dagPrev idxMap →
      cpSpaceValid cnf cfg ss = true →
      CPDAGOut n cnf cfg ss dagPrev
  | cfg, [], dagPrev, idxMap, hinv, _ =>
      { extra := []
        valid := rfl
        sizeLe := le_refl 0
        outMap := idxMap
        inv := by simpa [cpSpaceRun, cpRun] using hinv }
  | cfg, s :: ss, dagPrev, idxMap, hinv, hval =>
      let hvalParts := Bool.and_eq_true _ _ |>.mp hval
      let hs := hvalParts.1
      let hrest := hvalParts.2
      match hstep : s with
      | .axiomNonneg v =>
          let sDAG : CPStep n := .axiomNonneg v
          let hinv' := cpInv_append_step hinv sDAG rfl
          let tail := cpCompileAux cnf (CPSpaceStep.next cfg (.axiomNonneg v)) ss
            (dagPrev ++ [sDAG.ineq dagPrev]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨rfl, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := tail.inv }
      | .axiomUpper v =>
          let sDAG : CPStep n := .axiomUpper v
          let hinv' := cpInv_append_step hinv sDAG rfl
          let tail := cpCompileAux cnf (CPSpaceStep.next cfg (.axiomUpper v)) ss
            (dagPrev ++ [sDAG.ineq dagPrev]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨rfl, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := tail.inv }
      | .axiomClause c =>
          let sDAG : CPStep n := .axiomClause c
          let hinv' := cpInv_append_step hinv sDAG rfl
          let tail := cpCompileAux cnf (CPSpaceStep.next cfg (.axiomClause c)) ss
            (dagPrev ++ [sDAG.ineq dagPrev]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr
              ⟨by rw [hstep] at hs; exact hs, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := tail.inv }
      | .add i j =>
          let hs' : (CPSpaceStep.add i j).isValid cnf cfg = true := hstep ▸ hs
          let hiLt : i < cfg.length := by
            simp only [CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs'; exact hs'.1
          let hjLt : j < cfg.length := by
            simp only [CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs'; exact hs'.2
          let pi := cpInv_lookup hinv hiLt
          let pj := cpInv_lookup hinv hjLt
          let sDAG : CPStep n := .add (idxMap.getD i 0) (idxMap.getD j 0)
          let hsDAG : sDAG.isValid cnf dagPrev = true := by
            simp only [sDAG, CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨pi.1, pj.1⟩
          let heq : sDAG.ineq dagPrev = (cfg.getD i (.zero n)).add (cfg.getD j (.zero n)) := by
            dsimp only [sDAG, CPStep.ineq]
            rw [pi.2, pj.2]
          let hinv' := cpInv_append_step hinv sDAG heq
          let tail := cpCompileAux cnf (CPSpaceStep.next cfg (.add i j)) ss
            (dagPrev ++ [sDAG.ineq dagPrev]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨hsDAG, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := tail.inv }
      | .scale k i =>
          let hs' : (CPSpaceStep.scale k i).isValid cnf cfg = true := hstep ▸ hs
          let hiLt : i < cfg.length := by
            simp only [CPSpaceStep.isValid, decide_eq_true_eq] at hs'; exact hs'
          let pi := cpInv_lookup hinv hiLt
          let sDAG : CPStep n := .scale k (idxMap.getD i 0)
          let hsDAG : sDAG.isValid cnf dagPrev = true := by
            simp only [sDAG, CPStep.isValid, decide_eq_true_eq]; exact pi.1
          let heq : sDAG.ineq dagPrev = (cfg.getD i (.zero n)).scale k := by
            dsimp only [sDAG, CPStep.ineq]; rw [pi.2]
          let hinv' := cpInv_append_step hinv sDAG heq
          let tail := cpCompileAux cnf (CPSpaceStep.next cfg (.scale k i)) ss
            (dagPrev ++ [sDAG.ineq dagPrev]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨hsDAG, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := tail.inv }
      | .div d i =>
          let hs' : (CPSpaceStep.div d i).isValid cnf cfg = true := hstep ▸ hs
          let hiLt : i < cfg.length := by
            simp only [CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs'; exact hs'.1.1
          let hdPos : 0 < d := by
            simp only [CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs'; exact hs'.1.2
          let hdiv : (List.finRange n).all (fun v => (cfg.getD i (.zero n)).coeffs v % (d : Int) == 0) =
              true := by
            simp only [CPSpaceStep.isValid, Bool.and_eq_true] at hs'; exact hs'.2
          let pi := cpInv_lookup hinv hiLt
          let sDAG : CPStep n := .div d (idxMap.getD i 0)
          let hsDAG : sDAG.isValid cnf dagPrev = true := by
            simp only [sDAG, CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨pi.1, hdPos⟩, ?_⟩
            rw [pi.2]
            exact hdiv
          let heq : sDAG.ineq dagPrev = (cfg.getD i (.zero n)).div d := by
            dsimp only [sDAG, CPStep.ineq]; rw [pi.2]
          let hinv' := cpInv_append_step hinv sDAG heq
          let tail := cpCompileAux cnf (CPSpaceStep.next cfg (.div d i)) ss
            (dagPrev ++ [sDAG.ineq dagPrev]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨hsDAG, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := tail.inv }
      | .erase keep =>
          let hs' : (CPSpaceStep.erase keep).isValid cnf cfg = true := hstep ▸ hs
          let hkeep : ∀ i ∈ keep, i < cfg.length := by
            simp only [CPSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hs'
            exact hs'.2
          let hinv' := cpInv_erase hinv keep hkeep
          let tail := cpCompileAux cnf (CPSpaceStep.next cfg (.erase keep)) ss
            dagPrev (keep.map fun i => idxMap.getD i 0) hinv'
            (by simpa [hstep] using hrest)
          { extra := tail.extra
            valid := tail.valid
            sizeLe := Nat.le_trans tail.sizeLe (Nat.le_succ _)
            outMap := tail.outMap
            inv := tail.inv }

private def cpFirstContraIndex {n : Nat} :
    List (CPLineq n) → Nat → Option Nat
  | [], _ => none
  | l :: ls, k => if l.isContradiction then some k else cpFirstContraIndex ls (k + 1)

private theorem cpFirstContraIndex_some {n : Nat} (xs : List (CPLineq n)) (k : Nat) :
    (∃ l ∈ xs, l.isContradiction = true) →
    ∃ j : Nat, cpFirstContraIndex xs k = some j ∧
      k ≤ j ∧ j - k < xs.length ∧ (xs.getD (j - k) (.zero n)).isContradiction = true := by
  intro hex
  induction xs generalizing k with
  | nil => obtain ⟨l, hl, _⟩ := hex; cases hl
  | cons l ls ih =>
      by_cases hl : l.isContradiction = true
      · refine ⟨k, ?_, le_refl _, by simp, ?_⟩
        · simp [cpFirstContraIndex, hl]
        · simp [hl]
      · have hex' : ∃ x ∈ ls, x.isContradiction = true := by
          obtain ⟨x, hx, hxc⟩ := hex
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact False.elim (hl hxc)
          · exact ⟨x, hmem, hxc⟩
        obtain ⟨j, hjEq, hkj, hjLen, hjContra⟩ := ih (k + 1) hex'
        refine ⟨j, ?_, by omega, by simp; omega, ?_⟩
        · have hbf : l.isContradiction = false := Bool.eq_false_iff.mpr hl
          simp [cpFirstContraIndex, hbf, hjEq]
        · have hsub : j - k = (j - (k + 1)) + 1 := by omega
          rw [hsub]
          simpa using hjContra

private def cpSpaceToCPProofPair {n : Nat} {cnf : CNF n} (π : CPSpaceProof cnf) :
    { p : CPProof cnf // p.size ≤ π.steps.length + 1 } :=
  let res := cpCompileAux cnf [] π.steps [] [] ⟨rfl, fun _ hk => by simp at hk⟩ π.valid
  let finCfg := cpSpaceRun [] π.steps
  have hex : ∃ l ∈ finCfg, l.isContradiction = true := π.derives_contra
  match hfc : cpFirstContraIndex finCfg 0 with
  | none =>
      False.elim (by
        obtain ⟨j, hj, _⟩ := cpFirstContraIndex_some finCfg 0 hex
        rw [hfc] at hj
        cases hj)
  | some k =>
      let hkSpec : k < finCfg.length ∧ (finCfg.getD k (.zero n)).isContradiction = true := by
        obtain ⟨j, hjEq, _, hjLen, hjContra⟩ := cpFirstContraIndex_some finCfg 0 hex
        rw [hfc] at hjEq
        injection hjEq with hkj
        subst hkj
        exact ⟨hjLen, by simpa using hjContra⟩
      let pk := cpInv_lookup res.inv hkSpec.1
      let finalIdx := res.outMap.getD k 0
      let finalStep : CPStep n := .scale 1 finalIdx
      let steps := res.extra ++ [finalStep]
      have hfinLt : finalIdx < (cpRun [] res.extra).length := pk.1
      have hvalFinal : finalStep.isValid cnf (cpRun [] res.extra) = true := by
        simp only [finalStep, CPStep.isValid, decide_eq_true_eq]; exact hfinLt
      have hvalid : cpStepsValid cnf [] steps = true := by
        rw [cpStepsValid_append, Bool.and_eq_true]
        exact ⟨res.valid, Bool.and_eq_true _ _ |>.mpr ⟨hvalFinal, rfl⟩⟩
      have hcontra : ((cpRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true := by
        have hlenRun : (cpRun [] res.extra).length = res.extra.length := by
          rw [cpRun_length, List.length_nil, Nat.zero_add]
        have hlenSteps : steps.length = res.extra.length + 1 := by
          simp [steps]
        rw [hlenSteps, Nat.add_sub_cancel]
        simp only [steps, cpRun_append, cpRun]
        rw [← hlenRun, bbGetD_append_self (cpRun [] res.extra) (finalStep.ineq (cpRun [] res.extra)) [] (.zero n)]
        have hscale1 : (finalStep.ineq (cpRun [] res.extra)) =
            (cpRun [] res.extra).getD finalIdx (.zero n) := by
          dsimp only [finalStep, CPStep.ineq, CPLineq.scale]
          rcases (cpRun [] res.extra).getD finalIdx (.zero n) with ⟨cs, r⟩
          simp
        rw [hscale1, pk.2]
        exact hkSpec.2
      ⟨{ steps := steps
         valid := hvalid
         nonempty := by simp [steps]
         last_contra := hcontra }, by
        dsimp only [CPProof.size, steps]
        rw [List.length_append, List.length_singleton]
        exact Nat.add_le_add_right res.sizeLe 1⟩

/-- Compile any blackboard `CPSpaceProof cnf` into a linear DAG `CPProof cnf` with
`(cpSpace_to_cpProof π).size ≤ π.steps.length + 1`. -/
def cpSpace_to_cpProof {n : Nat} {cnf : CNF n} (π : CPSpaceProof cnf) : CPProof cnf :=
  (cpSpaceToCPProofPair π).1

/-- Step count bound on `cpSpace_to_cpProof`: `(cpSpace_to_cpProof π).size ≤ π.steps.length + 1`. -/
theorem cpSpace_to_cpProof_size_le {n : Nat} {cnf : CNF n} (π : CPSpaceProof cnf) :
    (cpSpace_to_cpProof π).size ≤ π.steps.length + 1 :=
  (cpSpaceToCPProofPair π).2

/-! ## Section 3: Blackboard Resolution Proof Space (`ResSpaceProof`, `resClauseSpace`, `resTotalSpace`) -/

/-- Normalize a `Clause n` as a deduplicated `Finset (Lit n)` for set-based clause counting. -/
def clauseSet {n : Nat} (c : Clause n) : Finset (Lit n) :=
  c.toFinset

/-- Distinct clause count of a Resolution configuration `cfg : List (Clause n)`. -/
def cfgResClauseSpace {n : Nat} (cfg : List (Clause n)) : Nat :=
  (cfg.map clauseSet).toFinset.card

/-- Total literal space of a Resolution configuration `cfg : List (Clause n)`:
the sum of deduplicated widths `|C|` over distinct clauses `C` in `cfg`. -/
def cfgResTotalSpace {n : Nat} (cfg : List (Clause n)) : Nat :=
  ∑ s ∈ (cfg.map clauseSet).toFinset, s.card

/-- `cfgResClauseSpace cfg` is always at most `cfg.length`. -/
theorem cfgResClauseSpace_le_length {n : Nat} (cfg : List (Clause n)) :
    cfgResClauseSpace cfg ≤ cfg.length := by
  dsimp only [cfgResClauseSpace]
  calc
    (cfg.map clauseSet).toFinset.card ≤ (cfg.map clauseSet).length := List.toFinset_card_le _
    _ = cfg.length := List.length_map _

/-- `cfgResClauseSpace` is monotone under subset inclusion of configurations. -/
theorem cfgResClauseSpace_le_of_subset {n : Nat} {cfg₁ cfg₂ : List (Clause n)}
    (hsub : ∀ c ∈ cfg₁, c ∈ cfg₂) :
    cfgResClauseSpace cfg₁ ≤ cfgResClauseSpace cfg₂ := by
  apply Finset.card_le_card
  intro s hs
  rw [List.mem_toFinset, List.mem_map] at hs ⊢
  obtain ⟨c, hc, rfl⟩ := hs
  exact ⟨c, hsub c hc, rfl⟩

/-- `clauseSet c` has the exact cardinality `clauseWidth c`. -/
theorem card_clauseSet_eq_clauseWidth {n : Nat} (c : Clause n) :
    (clauseSet c).card = clauseWidth c := by
  have hto : clauseSet c = (dedupLits c).toFinset := by
    ext l
    simp only [clauseSet, List.mem_toFinset, mem_dedupLits]
  rw [hto, List.toFinset_card_of_nodup (nodup_dedupLits c)]
  rfl

/-- `cfgResTotalSpace` is bounded by `∑ c ∈ cfg, clauseWidth c`. -/
theorem cfgResTotalSpace_le_sum_width {n : Nat} (cfg : List (Clause n)) :
    cfgResTotalSpace cfg ≤ (cfg.map clauseWidth).sum := by
  dsimp only [cfgResTotalSpace]
  induction cfg with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.toFinset_cons, List.sum_cons]
      by_cases hmem : clauseSet c ∈ (cs.map clauseSet).toFinset
      · rw [Finset.insert_eq_of_mem hmem]
        exact le_trans ih (Nat.le_add_left _ _)
      · rw [Finset.sum_insert hmem, card_clauseSet_eq_clauseWidth]
        exact Nat.add_le_add_left ih (clauseWidth c)

/-- `cfgResTotalSpace` is monotone under configuration inclusion. -/
theorem cfgResTotalSpace_le_of_subset {n : Nat} {cfg₁ cfg₂ : List (Clause n)}
    (hsub : ∀ c ∈ cfg₁, c ∈ cfg₂) :
    cfgResTotalSpace cfg₁ ≤ cfgResTotalSpace cfg₂ := by
  apply Finset.sum_le_sum_of_subset
  intro s hs
  rw [List.mem_toFinset, List.mem_map] at hs ⊢
  obtain ⟨c, hc, rfl⟩ := hs
  exact ⟨c, hsub c hc, rfl⟩

/-- `cfgResClauseSpace cfg ≤ cfgResTotalSpace cfg + 1` (at most one empty clause). -/
theorem cfgResClauseSpace_le_total_add_one {n : Nat} (cfg : List (Clause n)) :
    cfgResClauseSpace cfg ≤ cfgResTotalSpace cfg + 1 := by
  classical
  dsimp only [cfgResClauseSpace, cfgResTotalSpace]
  let S := (cfg.map clauseSet).toFinset
  change S.card ≤ (∑ s ∈ S, s.card) + 1
  have hpart : S.card ≤ (S.erase ∅).card + 1 := by
    by_cases h0 : (∅ : Finset (Lit n)) ∈ S
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨∅, h0⟩
      rw [Finset.card_erase_of_mem h0]; omega
    · rw [Finset.erase_eq_of_notMem h0]; omega
  have hsum : (S.erase ∅).card ≤ ∑ s ∈ S, s.card := by
    have h1 : (S.erase ∅).card = ∑ _ ∈ S.erase ∅, 1 := by simp
    rw [h1]
    calc
      ∑ _ ∈ S.erase ∅, 1 ≤ ∑ s ∈ S.erase ∅, s.card := by
        apply Finset.sum_le_sum
        intro s hs
        exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs))
      _ ≤ ∑ s ∈ S, s.card := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  omega

/-- A single configuration transition step in Blackboard Resolution over `Fin n`. -/
inductive ResSpaceStep (n : Nat) where
  | axiomClause (c : Clause n)
  | weaken (idx : Nat) (c : Clause n)
  | resolve (v : Fin n) (iL iR : Nat) (c : Clause n)
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Apply a `ResSpaceStep` to a Resolution blackboard configuration `cfg : List (Clause n)`. -/
def ResSpaceStep.next {n : Nat} (cfg : List (Clause n)) : ResSpaceStep n → List (Clause n)
  | .axiomClause c => cfg ++ [c]
  | .weaken _ c => cfg ++ [c]
  | .resolve _ _ _ c => cfg ++ [c]
  | .erase keep => keep.map (fun i => cfg.getD i [])

/-- Computable validity predicate for a single `ResSpaceStep`. -/
def ResSpaceStep.isValid {n : Nat} (cnf : CNF n) (cfg : List (Clause n)) :
    ResSpaceStep n → Bool
  | .axiomClause c => decide (c ∈ cnf)
  | .weaken idx c =>
      match cfg[idx]? with
      | none => false
      | some c₀ => c₀.all (fun lt => decide (lt ∈ c))
  | .resolve v iL iR c =>
      match cfg[iL]?, cfg[iR]? with
      | some cL, some cR =>
          decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR) &&
          cL.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
          cR.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))
      | _, _ => false
  | .erase keep => decide (keep.Nodup) && keep.all (fun i => decide (i < cfg.length))

/-- Final configuration reached after executing `steps` from `cfg`. -/
def resSpaceRun {n : Nat} (cfg : List (Clause n)) : List (ResSpaceStep n) → List (Clause n)
  | [] => cfg
  | s :: ss => resSpaceRun (s.next cfg) ss

/-- List of all Resolution configurations `[𝕄₀, 𝕄₁, ..., 𝕄_T]` from `cfg`. -/
def resSpaceTrace {n : Nat} (cfg : List (Clause n)) :
    List (ResSpaceStep n) → List (List (Clause n))
  | [] => [cfg]
  | s :: ss => cfg :: resSpaceTrace (s.next cfg) ss

/-- Sequential validity checker for `ResSpaceStep` sequences. -/
def resSpaceValid {n : Nat} (cnf : CNF n) (cfg : List (Clause n)) :
    List (ResSpaceStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf cfg && resSpaceValid cnf (s.next cfg) ss

/-- `resSpaceRun` distributes over step concatenation. -/
theorem resSpaceRun_append {n : Nat} (cfg : List (Clause n)) (s₁ s₂ : List (ResSpaceStep n)) :
    resSpaceRun cfg (s₁ ++ s₂) = resSpaceRun (resSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, resSpaceRun, ih]

/-- `resSpaceValid` splits across step concatenation. -/
theorem resSpaceValid_append {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
    (s₁ s₂ : List (ResSpaceStep n)) :
    resSpaceValid cnf cfg (s₁ ++ s₂) =
      (resSpaceValid cnf cfg s₁ && resSpaceValid cnf (resSpaceRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, resSpaceValid, resSpaceRun, ih, Bool.and_assoc]

/-- Splitting `resSpaceTrace` along `s₁ ++ s₂`. -/
theorem mem_resSpaceTrace_append {n : Nat} (cfg : List (Clause n))
    (s₁ s₂ : List (ResSpaceStep n)) {m : List (Clause n)}
    (hm : m ∈ resSpaceTrace cfg (s₁ ++ s₂)) :
    m ∈ resSpaceTrace cfg s₁ ∨ m ∈ resSpaceTrace (resSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, resSpaceTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Maximum clause space attained along `resSpaceTrace cfg ss`. -/
def resTraceClauseSpace {n : Nat} (cfg : List (Clause n)) (ss : List (ResSpaceStep n)) : Nat :=
  (resSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgResClauseSpace m)) 0

/-- Maximum total literal space attained along `resSpaceTrace cfg ss`. -/
def resTraceTotalSpace {n : Nat} (cfg : List (Clause n)) (ss : List (ResSpaceStep n)) : Nat :=
  (resSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgResTotalSpace m)) 0

/-- Bound `resTraceClauseSpace` uniformly across all trace configurations. -/
theorem resTraceClauseSpace_le {n : Nat} (cfg : List (Clause n)) (ss : List (ResSpaceStep n))
    (B : Nat) (h : ∀ m ∈ resSpaceTrace cfg ss, cfgResClauseSpace m ≤ B) :
    resTraceClauseSpace cfg ss ≤ B :=
  foldl_max_le_of_init_and_all cfgResClauseSpace (resSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Bound `resTraceTotalSpace` uniformly across all trace configurations. -/
theorem resTraceTotalSpace_le {n : Nat} (cfg : List (Clause n)) (ss : List (ResSpaceStep n))
    (B : Nat) (h : ∀ m ∈ resSpaceTrace cfg ss, cfgResTotalSpace m ≤ B) :
    resTraceTotalSpace cfg ss ≤ B :=
  foldl_max_le_of_init_and_all cfgResTotalSpace (resSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Composition bound for `resTraceClauseSpace` along `s₁ ++ s₂`. -/
theorem resTraceClauseSpace_append_le {n : Nat} (cfg : List (Clause n))
    (s₁ s₂ : List (ResSpaceStep n)) {B : Nat}
    (h1 : resTraceClauseSpace cfg s₁ ≤ B)
    (h2 : resTraceClauseSpace (resSpaceRun cfg s₁) s₂ ≤ B) :
    resTraceClauseSpace cfg (s₁ ++ s₂) ≤ B := by
  apply resTraceClauseSpace_le
  intro m hm
  rcases mem_resSpaceTrace_append cfg s₁ s₂ hm with hL | hR
  · exact le_trans (mem_le_foldl_max cfgResClauseSpace hL 0) h1
  · exact le_trans (mem_le_foldl_max cfgResClauseSpace hR 0) h2

/-- A configurational blackboard Resolution refutation of `cnf` starting from `𝕄₀ = []`. -/
structure ResSpaceProof {n : Nat} (cnf : CNF n) where
  steps : List (ResSpaceStep n)
  valid : resSpaceValid cnf [] steps = true
  derives_nil : [] ∈ resSpaceRun [] steps

/-- Clause space of a `ResSpaceProof` (`max_t |𝕄_t|`). -/
def resClauseSpace {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) : Nat :=
  resTraceClauseSpace [] π.steps

/-- Total literal space of a `ResSpaceProof` (`max_t ∑_{C ∈ 𝕄_t} |C|`). -/
def resTotalSpace {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) : Nat :=
  resTraceTotalSpace [] π.steps

/-- Every configuration in the trace has clause space `≤ resClauseSpace π`. -/
theorem cfgResClauseSpace_le_resClauseSpace {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf)
    {m : List (Clause n)} (hm : m ∈ resSpaceTrace [] π.steps) :
    cfgResClauseSpace m ≤ resClauseSpace π :=
  mem_le_foldl_max cfgResClauseSpace hm 0

/-- Every configuration in the trace has total space `≤ resTotalSpace π`. -/
theorem cfgResTotalSpace_le_resTotalSpace {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf)
    {m : List (Clause n)} (hm : m ∈ resSpaceTrace [] π.steps) :
    cfgResTotalSpace m ≤ resTotalSpace π :=
  mem_le_foldl_max cfgResTotalSpace hm 0

/-- `resClauseSpace π ≤ resTotalSpace π + 1`. -/
theorem resClauseSpace_le_resTotalSpace_add_one {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    resClauseSpace π ≤ resTotalSpace π + 1 := by
  apply resTraceClauseSpace_le
  intro m hm
  exact le_trans (cfgResClauseSpace_le_total_add_one m)
    (Nat.add_le_add_right (cfgResTotalSpace_le_resTotalSpace π hm) 1)

/-- Soundness of a single `ResSpaceStep`. -/
theorem resSpaceStep_sound {n : Nat} {cnf : CNF n} {cfg : List (Clause n)} {s : ResSpaceStep n}
    (hs : s.isValid cnf cfg = true) {a : Assignment n} (ha : cnf.eval a = true)
    (hcfg : ∀ c ∈ cfg, c.eval a = true) :
    ∀ c ∈ s.next cfg, c.eval a = true := by
  intro c hc
  cases s with
  | axiomClause c₀ =>
      rcases List.mem_append.mp hc with h1 | h2
      · exact hcfg c h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact (CNF.eval_eq_true_iff cnf a).mp ha c (of_decide_eq_true hs)
  | weaken idx c₀ =>
      rcases List.mem_append.mp hc with h1 | h2
      · exact hcfg c h1
      · simp only [List.mem_singleton] at h2
        subst h2
        dsimp only [ResSpaceStep.isValid] at hs
        rcases hget : cfg[idx]? with _ | d
        · rw [hget] at hs; cases hs
        · rw [hget] at hs
          have hsub : ∀ lt ∈ d, lt ∈ c := fun lt hlt =>
            of_decide_eq_true (List.all_eq_true.mp hs lt hlt)
          obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff d a).mp
            (hcfg d (List.mem_of_getElem? hget))
          exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hsub lt hlt, hev⟩
  | resolve v iL iR c₀ =>
      rcases List.mem_append.mp hc with h1 | h2
      · exact hcfg c h1
      · simp only [List.mem_singleton] at h2
        subst h2
        dsimp only [ResSpaceStep.isValid] at hs
        rcases hL : cfg[iL]? with _ | cL
        · rw [hL] at hs; cases hs
        · rcases hR : cfg[iR]? with _ | cR
          · rw [hL, hR] at hs; cases hs
          · rw [hL, hR] at hs
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
            obtain ⟨⟨⟨_, _⟩, hLall⟩, hRall⟩ := hs
            have hLsat := hcfg cL (List.mem_of_getElem? hL)
            have hRsat := hcfg cR (List.mem_of_getElem? hR)
            cases hav : a v with
            | false =>
                obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff cL a).mp hLsat
                have hne : lt ≠ ⟨v, true⟩ := by
                  intro heq; subst heq; simp [Lit.eval, hav] at hlev
                have hmem : lt ∈ c := by
                  rcases hLall lt hlt with hbad | hok
                  · exact False.elim (hne hbad)
                  · exact hok
                exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hmem, hlev⟩
            | true =>
                obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff cR a).mp hRsat
                have hne : lt ≠ ⟨v, false⟩ := by
                  intro heq; subst heq; simp [Lit.eval, hav] at hlev
                have hmem : lt ∈ c := by
                  rcases hRall lt hlt with hbad | hok
                  · exact False.elim (hne hbad)
                  · exact hok
                exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hmem, hlev⟩
  | erase keep =>
      simp only [ResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hs
      exact hcfg c (mem_map_getD_of_lt hs.2 hc)

/-- Soundness of `ResSpaceProof` (choice-free `[propext, Quot.sound]`). -/
theorem resSpace_sound {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hrun : ∀ (cfg : List (Clause n)) (ss : List (ResSpaceStep n)),
          resSpaceValid cnf cfg ss = true →
          (∀ c ∈ cfg, c.eval a = true) →
          ∀ c ∈ resSpaceRun cfg ss, c.eval a = true := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ hcfg c hc; exact hcfg c hc
        | cons s ss ih =>
            intro hval hcfg c hc
            simp only [resSpaceValid, Bool.and_eq_true] at hval
            exact ih (s.next cfg) hval.2 (resSpaceStep_sound hval.1 ha hcfg) c hc
      have hnil := hrun [] π.steps π.valid (fun _ hc => by simp at hc) [] π.derives_nil
      simp at hnil

private def resInv {n : Nat} (cfg dagPrev : List (Clause n)) (idxMap : List Nat) : Prop :=
  idxMap.length = cfg.length ∧
  ∀ k : Nat, k < cfg.length →
    idxMap.getD k 0 < dagPrev.length ∧ dagPrev.getD (idxMap.getD k 0) [] = cfg.getD k []

private theorem resInv_append_step {n : Nat} {cfg dagPrev : List (Clause n)} {idxMap : List Nat}
    (hinv : resInv cfg dagPrev idxMap) (sDAG : DAGResStep n) :
    resInv (cfg ++ [sDAG.clause]) (dagPrev ++ [sDAG.clause]) (idxMap ++ [dagPrev.length]) := by
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < cfg.length
  · have hstep := hinv.2 k hlt
    have hkMap : k < idxMap.length := hinv.1.symm ▸ hlt
    rw [bbGetD_append_left idxMap [dagPrev.length] hkMap 0]
    refine ⟨Nat.lt_of_lt_of_le hstep.1 (by simp), ?_⟩
    rw [bbGetD_append_left dagPrev [sDAG.clause] hstep.1 [],
      bbGetD_append_left cfg [sDAG.clause] hlt [], hstep.2]
  · have hkeq : k = cfg.length := by omega
    subst hkeq
    have hkMap : idxMap.length = cfg.length := hinv.1
    have hidx : (idxMap ++ [dagPrev.length]).getD cfg.length 0 = dagPrev.length := by
      rw [← hkMap]
      exact bbGetD_append_self idxMap dagPrev.length [] 0
    rw [hidx]
    refine ⟨by simp, ?_⟩
    rw [bbGetD_append_self dagPrev sDAG.clause [] [],
      bbGetD_append_self cfg sDAG.clause [] []]

private theorem resInv_erase {n : Nat} {cfg dagPrev : List (Clause n)} {idxMap : List Nat}
    (hinv : resInv cfg dagPrev idxMap) (keep : List Nat) (hkeep : ∀ i ∈ keep, i < cfg.length) :
    resInv (keep.map fun i => cfg.getD i []) dagPrev (keep.map fun i => idxMap.getD i 0) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [List.length_map] at hk
  have hiLt := hkeep _ (List.getElem_mem hk)
  have hstep := hinv.2 (keep[k]'hk) hiLt
  have hmap1 : (keep.map fun i => idxMap.getD i 0).getD k 0 = idxMap.getD (keep[k]'hk) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  have hmap2 : (keep.map fun i => cfg.getD i []).getD k [] = cfg.getD (keep[k]'hk) [] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rw [hmap1, hmap2]
  exact hstep

private structure ResDAGOut (n : Nat) (cnf : CNF n)
    (cfg : List (Clause n)) (ss : List (ResSpaceStep n)) (dagPrev : List (Clause n)) where
  extra : List (DAGResStep n)
  valid : dagStepsValid cnf dagPrev extra = true
  sizeLe : extra.length ≤ ss.length
  outMap : List Nat
  inv : resInv (resSpaceRun cfg ss) (dagPrev ++ extra.map DAGResStep.clause) outMap

private theorem dagStepsValid_cons_clause {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (s : DAGResStep n) (ss : List (DAGResStep n)) :
    dagStepsValid cnf prev (s :: ss) =
      (s.isValid cnf prev && dagStepsValid cnf (prev ++ [s.clause]) ss) := rfl

private theorem resCompileAux_aux_append {n : Nat} (prev : List (Clause n))
    (s : DAGResStep n) (extra : List (DAGResStep n)) :
    (prev ++ [s.clause]) ++ extra.map DAGResStep.clause =
      prev ++ (s :: extra).map DAGResStep.clause := by
  simp [List.append_assoc]

private def resCompileAux {n : Nat} (cnf : CNF n) :
    ∀ (cfg : List (Clause n)) (ss : List (ResSpaceStep n))
      (dagPrev : List (Clause n)) (idxMap : List Nat),
      resInv cfg dagPrev idxMap →
      resSpaceValid cnf cfg ss = true →
      ResDAGOut n cnf cfg ss dagPrev
  | cfg, [], dagPrev, idxMap, hinv, _ =>
      { extra := []
        valid := rfl
        sizeLe := le_refl 0
        outMap := idxMap
        inv := by simpa [resSpaceRun, List.map_nil, List.append_nil] using hinv }
  | cfg, s :: ss, dagPrev, idxMap, hinv, hval =>
      let hvalParts := Bool.and_eq_true _ _ |>.mp hval
      let hs := hvalParts.1
      let hrest := hvalParts.2
      match hstep : s with
      | .axiomClause c =>
          let sDAG : DAGResStep n := .axiomClause c
          let hinv' := resInv_append_step hinv sDAG
          let tail := resCompileAux cnf (ResSpaceStep.next cfg (.axiomClause c)) ss
            (dagPrev ++ [sDAG.clause]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr
              ⟨by rw [hstep] at hs; exact hs, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := by rw [← resCompileAux_aux_append]; exact tail.inv }
      | .weaken idx c =>
          let hs' : (ResSpaceStep.weaken idx c).isValid cnf cfg = true := hstep ▸ hs
          let hkOpt : ∃ (hidx : idx < cfg.length),
              (cfg[idx]'hidx).all (fun lt => decide (lt ∈ c)) = true := by
            dsimp only [ResSpaceStep.isValid] at hs'
            cases hq : cfg[idx]? with
            | none => rw [hq] at hs'; cases hs'
            | some c₀ =>
                rw [hq] at hs'
                have hlt : idx < cfg.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq
                  cases hq
                have hc₀ : cfg[idx]'hlt = c₀ :=
                  Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hq)
                exact ⟨hlt, hc₀.symm ▸ hs'⟩
          let p := hinv.2 idx hkOpt.1
          let sDAG : DAGResStep n := .weaken (idxMap.getD idx 0) c
          let hsDAG : sDAG.isValid cnf dagPrev = true := by
            dsimp only [sDAG, DAGResStep.isValid]
            rw [List.getElem?_eq_getElem p.1]
            have heq : dagPrev[idxMap.getD idx 0]'p.1 = cfg[idx]'hkOpt.1 := by
              rw [← bbGetD_eq_getElem dagPrev p.1 [], ← bbGetD_eq_getElem cfg hkOpt.1 []]
              exact p.2
            rw [heq]
            exact hkOpt.2
          let hinv' := resInv_append_step hinv sDAG
          let tail := resCompileAux cnf (ResSpaceStep.next cfg (.weaken idx c)) ss
            (dagPrev ++ [sDAG.clause]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨hsDAG, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := by rw [← resCompileAux_aux_append]; exact tail.inv }
      | .resolve v iL iR c =>
          let hs' : (ResSpaceStep.resolve v iL iR c).isValid cnf cfg = true := hstep ▸ hs
          let hkOpt : ∃ (hiL : iL < cfg.length) (hiR : iR < cfg.length),
              (decide (⟨v, true⟩ ∈ cfg[iL]'hiL) && decide (⟨v, false⟩ ∈ cfg[iR]'hiR) &&
              (cfg[iL]'hiL).all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
              (cfg[iR]'hiR).all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))) = true := by
            dsimp only [ResSpaceStep.isValid] at hs'
            cases hL : cfg[iL]? with
            | none => rw [hL] at hs'; cases hs'
            | some cL =>
                cases hR : cfg[iR]? with
                | none => rw [hL, hR] at hs'; cases hs'
                | some cR =>
                    rw [hL, hR] at hs'
                    have hiL : iL < cfg.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                    have hiR : iR < cfg.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                    have hcL : cfg[iL]'hiL = cL :=
                      Option.some.inj ((List.getElem?_eq_getElem hiL).symm.trans hL)
                    have hcR : cfg[iR]'hiR = cR :=
                      Option.some.inj ((List.getElem?_eq_getElem hiR).symm.trans hR)
                    exact ⟨hiL, hiR, hcL.symm ▸ hcR.symm ▸ hs'⟩
          let pL := hinv.2 iL hkOpt.1
          let pR := hinv.2 iR hkOpt.2.1
          let sDAG : DAGResStep n := .resolve v (idxMap.getD iL 0) (idxMap.getD iR 0) c
          let hsDAG : sDAG.isValid cnf dagPrev = true := by
            dsimp only [sDAG, DAGResStep.isValid]
            rw [List.getElem?_eq_getElem pL.1, List.getElem?_eq_getElem pR.1]
            have h1 : dagPrev[idxMap.getD iL 0]'pL.1 = cfg[iL]'hkOpt.1 := by
              rw [← bbGetD_eq_getElem dagPrev pL.1 [], ← bbGetD_eq_getElem cfg hkOpt.1 []]
              exact pL.2
            have h2 : dagPrev[idxMap.getD iR 0]'pR.1 = cfg[iR]'hkOpt.2.1 := by
              rw [← bbGetD_eq_getElem dagPrev pR.1 [], ← bbGetD_eq_getElem cfg hkOpt.2.1 []]
              exact pR.2
            rw [h1, h2]
            exact hkOpt.2.2
          let hinv' := resInv_append_step hinv sDAG
          let tail := resCompileAux cnf (ResSpaceStep.next cfg (.resolve v iL iR c)) ss
            (dagPrev ++ [sDAG.clause]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨hsDAG, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := by rw [← resCompileAux_aux_append]; exact tail.inv }
      | .erase keep =>
          let hs' : (ResSpaceStep.erase keep).isValid cnf cfg = true := hstep ▸ hs
          let hkeep : ∀ i ∈ keep, i < cfg.length := by
            simp only [ResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hs'
            exact hs'.2
          let hinv' := resInv_erase hinv keep hkeep
          let tail := resCompileAux cnf (ResSpaceStep.next cfg (.erase keep)) ss
            dagPrev (keep.map fun i => idxMap.getD i 0) hinv'
            (by simpa [hstep] using hrest)
          { extra := tail.extra
            valid := tail.valid
            sizeLe := Nat.le_trans tail.sizeLe (Nat.le_succ _)
            outMap := tail.outMap
            inv := tail.inv }

private def findNilIndex {n : Nat} : List (Clause n) → Nat → Option Nat
  | [], _ => none
  | c :: cs, k => if c.isEmpty then some k else findNilIndex cs (k + 1)

private theorem findNilIndex_some {n : Nat} (xs : List (Clause n)) (k : Nat) :
    ([] ∈ xs) →
    ∃ j : Nat, findNilIndex xs k = some j ∧ k ≤ j ∧ j - k < xs.length ∧ xs.getD (j - k) [] = [] := by
  intro hnil
  induction xs generalizing k with
  | nil => cases hnil
  | cons c cs ih =>
      by_cases hc : c = []
      · subst hc
        exact ⟨k, by simp [findNilIndex], le_refl _, by simp, by simp⟩
      · have hnil' : [] ∈ cs := by
          rcases List.mem_cons.mp hnil with heq | hmem
          · exact False.elim (hc heq.symm)
          · exact hmem
        obtain ⟨j, hjEq, hkj, hjLen, hjNil⟩ := ih (k + 1) hnil'
        have hne : c.isEmpty = false := by cases c with | nil => exact False.elim (hc rfl) | cons _ _ => rfl
        refine ⟨j, ?_, by omega, by simp; omega, ?_⟩
        · simp [findNilIndex, hne, hjEq]
        · have hsub : j - k = (j - (k + 1)) + 1 := by omega
          rw [hsub]; simpa using hjNil

private def resSpaceToDAGResPair {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    { p : DAGResProof cnf // p.size ≤ π.steps.length + 1 } :=
  let res := resCompileAux cnf [] π.steps [] [] ⟨rfl, fun _ hk => by simp at hk⟩ π.valid
  let finCfg := resSpaceRun [] π.steps
  match hfn : findNilIndex finCfg 0 with
  | none =>
      False.elim (by
        obtain ⟨j, hj, _⟩ := findNilIndex_some finCfg 0 π.derives_nil
        rw [hfn] at hj
        cases hj)
  | some k =>
      let hkSpec : k < finCfg.length ∧ finCfg.getD k [] = [] := by
        obtain ⟨j, hjEq, _, hjLen, hjNil⟩ := findNilIndex_some finCfg 0 π.derives_nil
        rw [hfn] at hjEq
        injection hjEq with hkj
        subst hkj
        exact ⟨hjLen, by simpa using hjNil⟩
      let pk := res.inv.2 k hkSpec.1
      let finalIdx := res.outMap.getD k 0
      let finalStep : DAGResStep n := .weaken finalIdx []
      let steps := res.extra ++ [finalStep]
      let extraClauses := res.extra.map DAGResStep.clause
      have hfinLt : finalIdx < extraClauses.length := pk.1
      have hvalFinal : finalStep.isValid cnf extraClauses = true := by
        dsimp only [finalStep, DAGResStep.isValid]
        rw [List.getElem?_eq_getElem hfinLt]
        have heq : extraClauses[finalIdx]'hfinLt = [] := by
          rw [← bbGetD_eq_getElem extraClauses hfinLt []]
          exact (pk.2.trans hkSpec.2)
        rw [heq]
        rfl
      have hdagAppend : ∀ (prev : List (Clause n)) (s₁ s₂ : List (DAGResStep n)),
          dagStepsValid cnf prev (s₁ ++ s₂) =
            (dagStepsValid cnf prev s₁ &&
              dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
        intro prev s₁ s₂
        induction s₁ generalizing prev with
        | nil => simp [dagStepsValid]
        | cons s ss ih =>
            simp only [List.cons_append, dagStepsValid, List.map_cons]
            rw [ih (prev ++ [s.clause]), List.append_assoc, List.singleton_append, Bool.and_assoc]
      have hvalid : dagStepsValid cnf [] steps = true := by
        rw [hdagAppend, Bool.and_eq_true]
        refine ⟨res.valid, Bool.and_eq_true _ _ |>.mpr ⟨hvalFinal, rfl⟩⟩
      ⟨{ steps := steps
         valid := hvalid
         nonempty := by simp [steps]
         last_nil := by simp [steps, finalStep, DAGResStep.clause] }, by
        dsimp only [DAGResProof.size, steps]
        rw [List.length_append, List.length_singleton]
        exact Nat.add_le_add_right res.sizeLe 1⟩

/-- Compile any blackboard `ResSpaceProof cnf` into a `DAGResProof cnf` with
`(resSpace_to_dagRes π).size ≤ π.steps.length + 1`. -/
def resSpace_to_dagRes {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) : DAGResProof cnf :=
  (resSpaceToDAGResPair π).1

/-- Step count bound on `resSpace_to_dagRes`: `(resSpace_to_dagRes π).size ≤ π.steps.length + 1`. -/
theorem resSpace_to_dagRes_size_le {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    (resSpace_to_dagRes π).size ≤ π.steps.length + 1 :=
  (resSpaceToDAGResPair π).2


/-! ## Section 4: Blackboard `PCR` Proof Space (`PCRSpaceProof`, `pcrTermSpace`, `pcrMonomialSpace`) -/

/-- Twin-literal variable index in `Fin (2 * n)`: `n + v` for positive literal `x_v`
(whose falsity condition is `x̄_v = 1 - x_v = 1`) and `v` for negative literal `¬x_v`
(whose falsity condition is `x_v = 1`). -/
def pcrTwinLitVar {n : Nat} (l : Lit n) : Fin (2 * n) :=
  if l.sign then ⟨n + l.var.val, by have := l.var.isLt; omega⟩
  else ⟨l.var.val, by have := l.var.isLt; omega⟩

/-- Single-monomial `PCR` falsity encoding of a CNF clause `c` over `[Field F]`. -/
def pcrClausePoly (F : Type) [CommRing F] {n : Nat} (c : Clause n) : SparsePoly F (2 * n) :=
  [(1, c.map pcrTwinLitVar)]

/-- Extend a Boolean assignment `a : Assignment n` to twin variables `Fin (2 * n)` over `F`:
`x_v ↦ boolToRing a v` for `v < n` and `x̄_v ↦ 1 - boolToRing a v` for `v ≥ n`. -/
def pcrBoolAssign (F : Type) [CommRing F] {n : Nat} (a : Assignment n) : Fin (2 * n) → F :=
  fun v =>
    if hv : v.val < n then
      if a ⟨v.val, hv⟩ then 1 else 0
    else
      if a ⟨v.val - n, by omega⟩ then 0 else 1

/-- Booleanity holds on every twin coordinate of `pcrBoolAssign F a`. -/
theorem pcrBoolAssign_sq_sub {F : Type} [CommRing F] {n : Nat} (a : Assignment n)
    (v : Fin (2 * n)) :
    (pcrBoolAssign F a v) ^ 2 - pcrBoolAssign F a v = 0 := by
  dsimp only [pcrBoolAssign]
  split_ifs <;> simp

/-- Complementarity holds on every twin pair of `pcrBoolAssign F a`. -/
theorem pcrBoolAssign_twin {F : Type} [CommRing F] {n : Nat} (a : Assignment n) (v : Fin n) :
    pcrBoolAssign F a ⟨v.val, by have := v.isLt; omega⟩ +
      pcrBoolAssign F a ⟨n + v.val, by have := v.isLt; omega⟩ - 1 = 0 := by
  dsimp only [pcrBoolAssign]
  have h1 : (⟨v.val, by have := v.isLt; omega⟩ : Fin (2 * n)).val < n := v.isLt
  have h2 : ¬ (⟨n + v.val, by have := v.isLt; omega⟩ : Fin (2 * n)).val < n := by dsimp; omega
  simp only [h1, ↓reduceDIte, h2]
  have hv1 : (⟨v.val, h1⟩ : Fin n) = v := Fin.ext rfl
  have hv2 : (⟨n + v.val - n, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
  rw [hv1, hv2]
  cases a v <;> simp

/-- `pcrBoolAssign` evaluates `X (pcrTwinLitVar l)` to `0` if `l.eval a` else `1`. -/
theorem pcrBoolAssign_twinLitVar {F : Type} [CommRing F] {n : Nat} (a : Assignment n) (l : Lit n) :
    pcrBoolAssign F a (pcrTwinLitVar l) = if l.eval a then 0 else 1 := by
  dsimp only [pcrTwinLitVar, pcrBoolAssign, Lit.eval]
  by_cases hs : l.sign = true
  · have hnot : ¬ n + l.var.val < n := by omega
    simp only [hs, ↓reduceIte, hnot, ↓reduceDIte]
    have heq : (⟨n + l.var.val - n, by have := l.var.isLt; omega⟩ : Fin n) = l.var :=
      Fin.ext (by dsimp; omega)
    rw [heq]
    cases a l.var <;> simp
  · have hbf : l.sign = false := Bool.eq_false_iff.mpr hs
    have hlt : l.var.val < n := l.var.isLt
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
    have heq : (⟨l.var.val, hlt⟩ : Fin n) = l.var := Fin.ext rfl
    rw [heq]
    cases a l.var <;> simp

/-- Evaluating `pcrClausePoly F c` on `pcrBoolAssign F a` yields `0` if `c.eval a = true` else `1`. -/
theorem eval_pcrClausePoly {F : Type} [CommRing F] {n : Nat} (c : Clause n) (a : Assignment n) :
    SparsePoly.evalHom (RingHom.id F) (pcrClausePoly F c) (pcrBoolAssign F a) =
      if c.eval a then 0 else 1 := by
  simp only [pcrClausePoly, SparsePoly.evalHom, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, RingHom.id_apply, one_mul, List.map_map]
  induction c with
  | nil => simp [Clause.eval]
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, pcrBoolAssign_twinLitVar,
        Clause.eval_cons]
      rw [ih]
      by_cases h1 : l.eval a = true <;> by_cases h2 : Clause.eval ls a = true <;> simp [h1, h2]

/-- `sparsePolyToMvPoly (pcrClausePoly F c)` equals `∏ l ∈ c, X (pcrTwinLitVar l)`. -/
theorem sparsePolyToMvPoly_pcrClausePoly {F : Type} [CommRing F] {n : Nat} (c : Clause n) :
    sparsePolyToMvPoly (pcrClausePoly F c) = (c.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod := by
  dsimp only [pcrClausePoly, sparsePolyToMvPoly, SparsePoly.evalHom]
  simp [List.map_map, Function.comp_def]

/-- Distinct monomial exponent vectors appearing in `sparsePolyToMvPoly p`. -/
noncomputable def pcrPolyMonomials {F : Type} [CommRing F] {m : Nat} (p : SparsePoly F m) :
    Finset (Fin m →₀ Nat) :=
  (sparsePolyToMvPoly p).support

/-- Distinct multilinear term supports (`Finsupp.support`) appearing in `sparsePolyToMvPoly p`
(GKT25 Definition 2.2). -/
noncomputable def pcrPolyTerms {F : Type} [CommRing F] {m : Nat} (p : SparsePoly F m) :
    Finset (Finset (Fin m)) :=
  by
    classical
    exact (pcrPolyMonomials p).image Finsupp.support

/-- Term space of a `PCR` configuration: distinct multilinear term supports across `cfg`
(GKT25 Definition 2.2). -/
noncomputable def cfgPCRTermSpace {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) : Nat :=
  by
    classical
    exact (cfg.foldr (fun p acc => pcrPolyTerms p ∪ acc) ∅).card

/-- Monomial space of a `PCR` configuration: sum of distinct monomial counts across polynomials
in `cfg` (FLNRT15 Definition 2.7 / 2.9). -/
noncomputable def cfgPCRMonomialSpace {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) : Nat :=
  (cfg.map (fun p => (pcrPolyMonomials p).card)).sum

/-- Monomial count of `sparsePolyToMvPoly p` is at most the list length `p.length`. -/
theorem card_pcrPolyMonomials_le_length {F : Type} [CommRing F] {m : Nat}
    (p : SparsePoly F m) :
    (pcrPolyMonomials p).card ≤ p.length := by
  classical
  dsimp only [pcrPolyMonomials, sparsePolyToMvPoly]
  induction p with
  | nil => simp [SparsePoly.evalHom]
  | cons term ps ih =>
      simp only [SparsePoly.evalHom, List.map_cons, List.sum_cons, List.length_cons]
      have hprod : MvPolynomial.C term.1 * (term.2.map MvPolynomial.X).prod =
          MvPolynomial.monomial (term.2.foldr (fun v acc => acc + Finsupp.single v 1) 0) term.1 := by
        clear ih
        have hmon : ((term.2.map MvPolynomial.X).prod : MvPolynomial (Fin m) F) =
            MvPolynomial.monomial (term.2.foldr (fun v acc => acc + Finsupp.single v 1) 0) 1 := by
          induction term.2 with
          | nil => simp
          | cons v vs ihv =>
              simp only [List.map_cons, List.prod_cons, List.foldr_cons, ihv]
              rw [← pow_one (MvPolynomial.X v : MvPolynomial (Fin m) F),
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
                add_comm]
        rw [hmon, MvPolynomial.C_mul_monomial, mul_one]
      have hsup := MvPolynomial.support_add
        (p := MvPolynomial.C term.1 * (term.2.map MvPolynomial.X).prod)
        (q := SparsePoly.evalHom MvPolynomial.C ps MvPolynomial.X)
      have hsingle : (MvPolynomial.C term.1 * (term.2.map MvPolynomial.X).prod).support.card ≤ 1 := by
        rw [hprod]
        exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
      change (MvPolynomial.C term.1 * (term.2.map MvPolynomial.X).prod +
          SparsePoly.evalHom MvPolynomial.C ps MvPolynomial.X).support.card ≤ ps.length + 1
      have hcardAdd := le_trans (Finset.card_le_card hsup) (Finset.card_union_le _ _)
      omega

/-- `cfgPCRTermSpace cfg` is always bounded above by `cfgPCRMonomialSpace cfg`. -/
theorem cfgPCRTermSpace_le_cfgPCRMonomialSpace {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) :
    cfgPCRTermSpace cfg ≤ cfgPCRMonomialSpace cfg := by
  classical
  dsimp only [cfgPCRTermSpace, cfgPCRMonomialSpace]
  induction cfg with
  | nil => simp
  | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hcard : (pcrPolyTerms p).card ≤ (pcrPolyMonomials p).card :=
        Finset.card_image_le
      calc
        (pcrPolyTerms p ∪ ps.foldr (fun p acc => pcrPolyTerms p ∪ acc) ∅).card
            ≤ (pcrPolyTerms p).card +
                (ps.foldr (fun p acc => pcrPolyTerms p ∪ acc) ∅).card :=
              Finset.card_union_le _ _
        _ ≤ (pcrPolyMonomials p).card + (ps.map (fun p => (pcrPolyMonomials p).card)).sum :=
              Nat.add_le_add hcard ih

/-- `cfgPCRTermSpace` is monotone under subset inclusion of configurations. -/
theorem cfgPCRTermSpace_le_of_subset {F : Type} [CommRing F] {m : Nat}
    {cfg₁ cfg₂ : List (SparsePoly F m)} (hsub : ∀ p ∈ cfg₁, p ∈ cfg₂) :
    cfgPCRTermSpace cfg₁ ≤ cfgPCRTermSpace cfg₂ := by
  classical
  dsimp only [cfgPCRTermSpace]
  have hmem : ∀ (xs : List (SparsePoly F m)) t,
      t ∈ xs.foldr (fun p acc => pcrPolyTerms p ∪ acc) ∅ ↔ ∃ p ∈ xs, t ∈ pcrPolyTerms p := by
    intro xs t
    induction xs with
    | nil => simp
    | cons p ps ih =>
        simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
        constructor
        · rintro (hp | ⟨q, hq, ht⟩)
          · exact ⟨p, Or.inl rfl, hp⟩
          · exact ⟨q, Or.inr hq, ht⟩
        · rintro ⟨q, rfl | hq, ht⟩
          · exact Or.inl ht
          · exact Or.inr ⟨q, hq, ht⟩
  apply Finset.card_le_card
  intro t ht
  rw [hmem] at ht ⊢
  obtain ⟨p, hp, htp⟩ := ht
  exact ⟨p, hsub p hp, htp⟩

/-- `cfgPCRMonomialSpace` is monotone under subset inclusion with duplicate removal (`erase`). -/
theorem cfgPCRMonomialSpace_map_getD_le {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) (keep : List Nat) (hnodup : keep.Nodup)
    (hk : ∀ i ∈ keep, i < cfg.length) :
    cfgPCRMonomialSpace (keep.map fun i => cfg.getD i []) ≤ cfgPCRMonomialSpace cfg := by
  dsimp only [cfgPCRMonomialSpace]
  have hsubSum : ∀ (is : List Nat), is.Nodup → (∀ i ∈ is, i < cfg.length) →
      (is.map fun i => (pcrPolyMonomials (cfg.getD i [])).card).sum ≤
        (cfg.map fun p => (pcrPolyMonomials p).card).sum := by
    intro is hnd his
    let f : Nat → Nat := fun i => (pcrPolyMonomials (cfg.getD i [])).card
    have hfinset : (is.map f).sum = ∑ i ∈ is.toFinset, f i := by
      rw [← List.sum_toFinset f hnd]
    rw [hfinset]
    have hrange : (cfg.map fun p => (pcrPolyMonomials p).card).sum =
        ∑ i ∈ Finset.range cfg.length, f i := by
      clear hnd his is hfinset
      suffices h : ∀ (l : List (SparsePoly F m)) (g : Nat → Nat),
          (l.map fun p => (pcrPolyMonomials p).card).sum =
            ∑ i ∈ Finset.range l.length, (pcrPolyMonomials (l.getD i [])).card from
        h cfg f
      intro l _
      induction l with
      | nil => simp
      | cons x xs ih =>
          rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
          simp [add_comm]
    rw [hrange]
    apply Finset.sum_le_sum_of_subset
    intro i hi
    exact Finset.mem_range.mpr (his i (List.mem_toFinset.mp hi))
  simpa [List.map_map, Function.comp_def] using hsubSum keep hnodup hk

/-- A single configuration transition step in Blackboard `PCR` over `[Field F]`. -/
inductive PCRSpaceStep (F : Type) (n : Nat) where
  | zeroStep
  | axiomClause (c : Clause n) (p : SparsePoly F (2 * n))
  | boolStep (v : Fin (2 * n)) (p : SparsePoly F (2 * n))
  | twinStep (v : Fin n) (p : SparsePoly F (2 * n))
  | linCombStep (a b : F) (i j : Nat) (p : SparsePoly F (2 * n))
  | mulVarStep (v : Fin (2 * n)) (i : Nat) (p : SparsePoly F (2 * n))
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Apply a `PCRSpaceStep` to a `PCR` blackboard configuration. -/
def PCRSpaceStep.next {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n))) :
    PCRSpaceStep F n → List (SparsePoly F (2 * n))
  | .zeroStep => cfg ++ [[]]
  | .axiomClause _ p => cfg ++ [p]
  | .boolStep _ p => cfg ++ [p]
  | .twinStep _ p => cfg ++ [p]
  | .linCombStep _ _ _ _ p => cfg ++ [p]
  | .mulVarStep _ _ p => cfg ++ [p]
  | .erase keep => keep.map (fun i => cfg.getD i [])

/-- Semantic validity predicate for a single `PCRSpaceStep` relative to `cnf` and `cfg`. -/
noncomputable def PCRSpaceStep.Valid {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (cfg : List (SparsePoly F (2 * n))) : PCRSpaceStep F n → Prop
  | .zeroStep => True
  | .axiomClause c p =>
      c ∈ cnf ∧ sparsePolyToMvPoly p = sparsePolyToMvPoly (pcrClausePoly F c)
  | .boolStep v p =>
      sparsePolyToMvPoly p = MvPolynomial.X v ^ 2 - MvPolynomial.X v
  | .twinStep v p =>
      sparsePolyToMvPoly p =
        MvPolynomial.X ⟨v.val, by have := v.isLt; omega⟩ +
        MvPolynomial.X ⟨n + v.val, by have := v.isLt; omega⟩ - 1
  | .linCombStep a b i j p =>
      ∃ (hi : i < cfg.length) (hj : j < cfg.length),
        sparsePolyToMvPoly p =
          MvPolynomial.C a * sparsePolyToMvPoly (cfg[i]'hi) +
          MvPolynomial.C b * sparsePolyToMvPoly (cfg[j]'hj)
  | .mulVarStep v i p =>
      ∃ hi : i < cfg.length,
        sparsePolyToMvPoly p = MvPolynomial.X v * sparsePolyToMvPoly (cfg[i]'hi)
  | .erase keep => keep.Nodup ∧ ∀ i ∈ keep, i < cfg.length

/-- Final `PCR` configuration reached after executing `steps` from `cfg`. -/
def pcrSpaceRun {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n))) :
    List (PCRSpaceStep F n) → List (SparsePoly F (2 * n))
  | [] => cfg
  | s :: ss => pcrSpaceRun (s.next cfg) ss

/-- Trace `[𝕄₀, 𝕄₁, ..., 𝕄_T]` of `PCR` configurations along `steps`. -/
def pcrSpaceTrace {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n))) :
    List (PCRSpaceStep F n) → List (List (SparsePoly F (2 * n)))
  | [] => [cfg]
  | s :: ss => cfg :: pcrSpaceTrace (s.next cfg) ss

/-- Sequential validity of a `PCRSpaceStep` sequence starting from `cfg`. -/
noncomputable def pcrSpaceValid {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (cfg : List (SparsePoly F (2 * n))) : List (PCRSpaceStep F n) → Prop
  | [] => True
  | s :: ss => s.Valid cnf cfg ∧ pcrSpaceValid cnf (s.next cfg) ss

/-- `pcrSpaceRun` distributes over step list concatenation. -/
theorem pcrSpaceRun_append {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n)))
    (s₁ s₂ : List (PCRSpaceStep F n)) :
    pcrSpaceRun cfg (s₁ ++ s₂) = pcrSpaceRun (pcrSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, pcrSpaceRun, ih]

/-- `pcrSpaceValid` splits across step list concatenation. -/
theorem pcrSpaceValid_append {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (cfg : List (SparsePoly F (2 * n))) (s₁ s₂ : List (PCRSpaceStep F n)) :
    pcrSpaceValid cnf cfg (s₁ ++ s₂) ↔
      pcrSpaceValid cnf cfg s₁ ∧ pcrSpaceValid cnf (pcrSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => simp [pcrSpaceValid, pcrSpaceRun]
  | cons s ss ih =>
      simp only [List.cons_append, pcrSpaceValid, pcrSpaceRun, ih, and_assoc]

/-- Splitting `pcrSpaceTrace` along `s₁ ++ s₂`. -/
theorem mem_pcrSpaceTrace_append {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n)))
    (s₁ s₂ : List (PCRSpaceStep F n)) {m : List (SparsePoly F (2 * n))}
    (hm : m ∈ pcrSpaceTrace cfg (s₁ ++ s₂)) :
    m ∈ pcrSpaceTrace cfg s₁ ∨ m ∈ pcrSpaceTrace (pcrSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, pcrSpaceTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Maximum term space attained along `pcrSpaceTrace cfg ss`. -/
noncomputable def pcrTraceTermSpace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n)) : Nat :=
  (pcrSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgPCRTermSpace m)) 0

/-- Maximum monomial space attained along `pcrSpaceTrace cfg ss`. -/
noncomputable def pcrTraceMonomialSpace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n)) : Nat :=
  (pcrSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgPCRMonomialSpace m)) 0

/-- Bound `pcrTraceTermSpace` uniformly across all trace configurations. -/
theorem pcrTraceTermSpace_le {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n)) (B : Nat)
    (h : ∀ m ∈ pcrSpaceTrace cfg ss, cfgPCRTermSpace m ≤ B) :
    pcrTraceTermSpace cfg ss ≤ B :=
  foldl_max_le_of_init_and_all cfgPCRTermSpace (pcrSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Bound `pcrTraceMonomialSpace` uniformly across all trace configurations. -/
theorem pcrTraceMonomialSpace_le {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n)) (B : Nat)
    (h : ∀ m ∈ pcrSpaceTrace cfg ss, cfgPCRMonomialSpace m ≤ B) :
    pcrTraceMonomialSpace cfg ss ≤ B :=
  foldl_max_le_of_init_and_all cfgPCRMonomialSpace (pcrSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Composition bound for `pcrTraceMonomialSpace` along `s₁ ++ s₂`. -/
theorem pcrTraceMonomialSpace_append_le {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (s₁ s₂ : List (PCRSpaceStep F n)) {B : Nat}
    (h1 : pcrTraceMonomialSpace cfg s₁ ≤ B)
    (h2 : pcrTraceMonomialSpace (pcrSpaceRun cfg s₁) s₂ ≤ B) :
    pcrTraceMonomialSpace cfg (s₁ ++ s₂) ≤ B := by
  apply pcrTraceMonomialSpace_le
  intro m hm
  rcases mem_pcrSpaceTrace_append cfg s₁ s₂ hm with hL | hR
  · exact le_trans (mem_le_foldl_max cfgPCRMonomialSpace hL 0) h1
  · exact le_trans (mem_le_foldl_max cfgPCRMonomialSpace hR 0) h2

/-- A configurational blackboard `PCR` refutation of `cnf` over field `F` starting from `𝕄₀ = []`. -/
structure PCRSpaceProof (F : Type) [Field F] {n : Nat} (cnf : CNF n) where
  steps : List (PCRSpaceStep F n)
  valid : pcrSpaceValid cnf [] steps
  derives_one : ∃ p ∈ pcrSpaceRun [] steps, sparsePolyToMvPoly p = 1

/-- Term space of a `PCRSpaceProof` (`max_t |terms(𝕄_t)|`, GKT25 Definition 2.2). -/
noncomputable def pcrTermSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) : Nat :=
  pcrTraceTermSpace [] π.steps

/-- Monomial space of a `PCRSpaceProof` (`max_t ∑_{p ∈ 𝕄_t} |monomials(p)|`, FLNRT15). -/
noncomputable def pcrMonomialSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) : Nat :=
  pcrTraceMonomialSpace [] π.steps

/-- Every configuration in the trace has term space `≤ pcrTermSpace π`. -/
theorem cfgPCRTermSpace_le_pcrTermSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) {m : List (SparsePoly F (2 * n))}
    (hm : m ∈ pcrSpaceTrace [] π.steps) :
    cfgPCRTermSpace m ≤ pcrTermSpace π :=
  mem_le_foldl_max cfgPCRTermSpace hm 0

/-- Every configuration in the trace has monomial space `≤ pcrMonomialSpace π`. -/
theorem cfgPCRMonomialSpace_le_pcrMonomialSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) {m : List (SparsePoly F (2 * n))}
    (hm : m ∈ pcrSpaceTrace [] π.steps) :
    cfgPCRMonomialSpace m ≤ pcrMonomialSpace π :=
  mem_le_foldl_max cfgPCRMonomialSpace hm 0

/-- Term space is always bounded above by monomial space: `pcrTermSpace π ≤ pcrMonomialSpace π`. -/
theorem pcrTermSpace_le_pcrMonomialSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) :
    pcrTermSpace π ≤ pcrMonomialSpace π := by
  apply pcrTraceTermSpace_le
  intro m hm
  exact le_trans (cfgPCRTermSpace_le_cfgPCRMonomialSpace m)
    (cfgPCRMonomialSpace_le_pcrMonomialSpace π hm)

/-- Soundness of a single `PCRSpaceStep` under any satisfying Boolean assignment `a`. -/
theorem pcrSpaceStep_sound {F : Type} [CommRing F] {n : Nat} {cnf : CNF n}
    {cfg : List (SparsePoly F (2 * n))} {s : PCRSpaceStep F n}
    (hs : s.Valid cnf cfg) {a : Assignment n} (ha : cnf.eval a = true)
    (hcfg : ∀ p ∈ cfg, SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F a) = 0) :
    ∀ p ∈ s.next cfg, SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F a) = 0 := by
  intro p hp
  cases s with
  | zeroStep =>
      rcases List.mem_append.mp hp with h1 | h2
      · exact hcfg p h1
      · simp only [List.mem_singleton] at h2
        subst h2
        rfl
  | axiomClause c q =>
      rcases List.mem_append.mp hp with h1 | h2
      · exact hcfg p h1
      · simp only [List.mem_singleton] at h2
        subst h2
        rcases hs with ⟨hc, hq⟩
        rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hq,
          eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly,
          (CNF.eval_eq_true_iff cnf a).mp ha c hc]
        rfl
  | boolStep v q =>
      rcases List.mem_append.mp hp with h1 | h2
      · exact hcfg p h1
      · simp only [List.mem_singleton] at h2
        subst h2
        rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hs]
        simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X']
        exact pcrBoolAssign_sq_sub a v
  | twinStep v q =>
      rcases List.mem_append.mp hp with h1 | h2
      · exact hcfg p h1
      · simp only [List.mem_singleton] at h2
        subst h2
        rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hs]
        simp only [map_sub, map_add, map_one, MvPolynomial.eval₂Hom_X']
        exact pcrBoolAssign_twin a v
  | linCombStep c₁ c₂ i j q =>
      rcases List.mem_append.mp hp with h1 | h2
      · exact hcfg p h1
      · simp only [List.mem_singleton] at h2
        subst h2
        obtain ⟨hi, hj, hq⟩ := hs
        rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hq]
        simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C, eval₂Hom_sparsePolyToMvPoly]
        rw [hcfg _ (List.getElem_mem hi), hcfg _ (List.getElem_mem hj), mul_zero, mul_zero, add_zero]
  | mulVarStep v i q =>
      rcases List.mem_append.mp hp with h1 | h2
      · exact hcfg p h1
      · simp only [List.mem_singleton] at h2
        subst h2
        obtain ⟨hi, hq⟩ := hs
        rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hq]
        simp only [map_mul, MvPolynomial.eval₂Hom_X', eval₂Hom_sparsePolyToMvPoly]
        rw [hcfg _ (List.getElem_mem hi), mul_zero]
  | erase keep =>
      exact hcfg p (mem_map_getD_of_lt hs.2 hp)

/-- Soundness of `PCRSpaceProof` over any `[Field F]`. -/
theorem pcrSpace_sound {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hrun : ∀ (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n)),
          pcrSpaceValid cnf cfg ss →
          (∀ p ∈ cfg, SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F a) = 0) →
          ∀ p ∈ pcrSpaceRun cfg ss,
            SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F a) = 0 := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ hcfg p hp; exact hcfg p hp
        | cons s ss ih =>
            intro hval hcfg p hp
            exact ih (s.next cfg) hval.2 (pcrSpaceStep_sound hval.1 ha hcfg) p hp
      obtain ⟨p, hpMem, hpOne⟩ := π.derives_one
      have hev := hrun [] π.steps π.valid (fun _ hx => by simp at hx) p hpMem
      rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hpOne, map_one] at hev
      exact one_ne_zero hev

private def pcrInv {F : Type} [CommRing F] {n : Nat} (cfg : List (SparsePoly F (2 * n)))
    (dagPrev : List (SparsePoly F (2 * n))) (idxMap : List Nat) : Prop :=
  idxMap.length = cfg.length ∧
  ∀ k : Nat, k < cfg.length →
    idxMap.getD k 0 < dagPrev.length ∧
    sparsePolyToMvPoly (dagPrev.getD (idxMap.getD k 0) []) =
      sparsePolyToMvPoly (cfg.getD k [])

private theorem pcrInv_append_step {F : Type} [CommRing F] {n : Nat}
    {cfg dagPrev : List (SparsePoly F (2 * n))} {idxMap : List Nat}
    (hinv : pcrInv cfg dagPrev idxMap) (pNew : SparsePoly F (2 * n))
    (lDAG : PCRLine F n)
    (heq : sparsePolyToMvPoly lDAG.poly = sparsePolyToMvPoly pNew) :
    pcrInv (cfg ++ [pNew]) (dagPrev ++ [lDAG.poly]) (idxMap ++ [dagPrev.length]) := by
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < cfg.length
  · have hstep := hinv.2 k hlt
    have hkMap : k < idxMap.length := hinv.1.symm ▸ hlt
    rw [bbGetD_append_left idxMap [dagPrev.length] hkMap 0]
    refine ⟨Nat.lt_of_lt_of_le hstep.1 (by simp), ?_⟩
    rw [bbGetD_append_left dagPrev [lDAG.poly] hstep.1 [],
      bbGetD_append_left cfg [pNew] hlt [], hstep.2]
  · have hkeq : k = cfg.length := by omega
    subst hkeq
    have hkMap : idxMap.length = cfg.length := hinv.1
    have hidx : (idxMap ++ [dagPrev.length]).getD cfg.length 0 = dagPrev.length := by
      rw [← hkMap]
      exact bbGetD_append_self idxMap dagPrev.length [] 0
    rw [hidx]
    refine ⟨by simp, ?_⟩
    rw [bbGetD_append_self dagPrev lDAG.poly [] [],
      bbGetD_append_self cfg pNew [] [], heq]

private theorem pcrInv_erase {F : Type} [CommRing F] {n : Nat}
    {cfg dagPrev : List (SparsePoly F (2 * n))} {idxMap : List Nat}
    (hinv : pcrInv cfg dagPrev idxMap) (keep : List Nat) (hkeep : ∀ i ∈ keep, i < cfg.length) :
    pcrInv (keep.map fun i => cfg.getD i []) dagPrev (keep.map fun i => idxMap.getD i 0) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [List.length_map] at hk
  have hiLt := hkeep _ (List.getElem_mem hk)
  have hstep := hinv.2 (keep[k]'hk) hiLt
  have hmap1 : (keep.map fun i => idxMap.getD i 0).getD k 0 = idxMap.getD (keep[k]'hk) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  have hmap2 : (keep.map fun i => cfg.getD i []).getD k [] = cfg.getD (keep[k]'hk) [] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rw [hmap1, hmap2]
  exact hstep

private theorem pcrValid_append {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) :
    ∀ (prev : List (SparsePoly R (2 * n))) (l₁ l₂ : List (PCRLine R n)),
      PCRValid axioms prev (l₁ ++ l₂) ↔
        PCRValid axioms prev l₁ ∧ PCRValid axioms (prev ++ l₁.map PCRLine.poly) l₂
  | prev, [], _ => by simp [PCRValid]
  | prev, l :: ls, l₂ => by
      simp only [List.cons_append, PCRValid, List.map_cons]
      rw [pcrValid_append axioms (prev ++ [l.poly]) ls l₂, List.append_assoc,
        List.singleton_append, and_assoc]

private theorem toMvPoly_clauseToCircuit {R : Type} [CommRing R] {n : Nat} (c : Clause n) :
    (clauseToCircuit R c).toMvPoly =
      (c.map (fun l => if l.sign then 1 - MvPolynomial.X l.var else MvPolynomial.X l.var)).prod := by
  unfold AlgCircuit.toMvPoly
  exact evalHom_clauseToCircuit MvPolynomial.C c MvPolynomial.X

private structure PCRLitSwapOut (F : Type) [CommRing F] {n : Nat}
    (axioms : List (AlgCircuit F n)) (prev : List (SparsePoly F (2 * n)))
    (target : MvPolynomial (Fin (2 * n)) F) where
  extra : List (PCRLine F n)
  valid : PCRValid axioms prev extra
  outIdx : Nat
  outLt : outIdx < (prev ++ extra.map PCRLine.poly).length
  outEq : sparsePolyToMvPoly ((prev ++ extra.map PCRLine.poly).getD outIdx []) = target

private noncomputable def pcrMulByLitList {F : Type} [CommRing F] {n : Nat}
    (axioms : List (AlgCircuit F n)) (prev : List (SparsePoly F (2 * n)))
    (seedIdx : Nat) (seedPoly : MvPolynomial (Fin (2 * n)) F)
    (hseed : seedIdx < prev.length)
    (hseedEq : sparsePolyToMvPoly (prev.getD seedIdx []) = seedPoly)
    (lits : List (Lit n)) :
    PCRLitSwapOut F axioms prev
      ((lits.map (fun l =>
        if l.sign then 1 - MvPolynomial.X ⟨l.var.val, by have := l.var.isLt; omega⟩
        else MvPolynomial.X ⟨l.var.val, by have := l.var.isLt; omega⟩)).prod * seedPoly) := by
  induction lits generalizing prev seedIdx seedPoly with
  | nil =>
      refine ⟨[], trivial, seedIdx, by simpa using hseed, ?_⟩
      simpa using hseedEq
  | cons l ls ih =>
      let v : Fin (2 * n) := ⟨l.var.val, by have := l.var.isLt; omega⟩
      cases hsgn : l.sign with
      | false =>
          let p1 := mvPolyToSparsePoly (MvPolynomial.X v * seedPoly)
          let line1 : PCRLine F n := { rule := .mulVarStep v seedIdx, poly := p1 }
          have hv1 : line1.Valid axioms prev := ⟨hseed, by
            simp only [p1, line1, sparsePolyToMvPoly_mvPolyToSparsePoly, ← hseedEq,
              bbGetD_eq_getElem prev hseed []]⟩
          have hidx1 : prev.length < (prev ++ [line1.poly]).length := by simp
          have heq1 : sparsePolyToMvPoly ((prev ++ [line1.poly]).getD prev.length []) =
              MvPolynomial.X v * seedPoly := by
            rw [bbGetD_append_self prev line1.poly [] []]
            simp [p1, line1, sparsePolyToMvPoly_mvPolyToSparsePoly]
          let tail := ih (prev ++ [line1.poly]) prev.length (MvPolynomial.X v * seedPoly) hidx1 heq1
          refine ⟨line1 :: tail.extra, ⟨hv1, tail.valid⟩, tail.outIdx, ?_, ?_⟩
          · simpa [List.append_assoc] using tail.outLt
          · have heq := tail.outEq
            simp only [List.map_cons, List.prod_cons, hsgn, Bool.false_eq_true, ↓reduceIte]
            rw [mul_assoc]
            simpa [List.append_assoc, v, mul_left_comm] using heq
      | true =>
          let p1 := mvPolyToSparsePoly (MvPolynomial.X v * seedPoly)
          let line1 : PCRLine F n := { rule := .mulVarStep v seedIdx, poly := p1 }
          have hv1 : line1.Valid axioms prev := ⟨hseed, by
            simp only [p1, line1, sparsePolyToMvPoly_mvPolyToSparsePoly, ← hseedEq,
              bbGetD_eq_getElem prev hseed []]⟩
          let prev1 := prev ++ [line1.poly]
          let p2 := mvPolyToSparsePoly ((1 - MvPolynomial.X v) * seedPoly)
          let line2 : PCRLine F n := { rule := .linCombStep 1 (-1) seedIdx prev.length, poly := p2 }
          have hseed1 : seedIdx < prev1.length := by simp [prev1]; omega
          have hlast1 : prev.length < prev1.length := by simp [prev1]
          have hv2 : line2.Valid axioms prev1 := by
            refine ⟨hseed1, hlast1, ?_⟩
            have hgetSeed : sparsePolyToMvPoly (prev1[seedIdx]'hseed1) = seedPoly := by
              rw [← bbGetD_eq_getElem prev1 hseed1 [],
                bbGetD_append_left prev [line1.poly] hseed [], hseedEq]
            have hgetLast : sparsePolyToMvPoly (prev1[prev.length]'hlast1) =
                MvPolynomial.X v * seedPoly := by
              rw [← bbGetD_eq_getElem prev1 hlast1 [], bbGetD_append_self prev line1.poly [] []]
              simp [p1, line1, sparsePolyToMvPoly_mvPolyToSparsePoly]
            simp only [line2, p2, sparsePolyToMvPoly_mvPolyToSparsePoly, hgetSeed, hgetLast,
              map_one, map_neg, one_mul, neg_mul]
            ring
          let prev2 := prev1 ++ [line2.poly]
          have hidx2 : prev1.length < prev2.length := by simp [prev2]
          have heq2 : sparsePolyToMvPoly (prev2.getD prev1.length []) =
              (1 - MvPolynomial.X v) * seedPoly := by
            rw [bbGetD_append_self prev1 line2.poly [] []]
            simp [p2, line2, sparsePolyToMvPoly_mvPolyToSparsePoly]
          let tail := ih prev2 prev1.length ((1 - MvPolynomial.X v) * seedPoly) hidx2 heq2
          refine ⟨line1 :: line2 :: tail.extra, ⟨hv1, hv2, tail.valid⟩, tail.outIdx, ?_, ?_⟩
          · simpa [prev1, prev2, List.append_assoc] using tail.outLt
          · have heq := tail.outEq
            simp only [List.map_cons, List.prod_cons, hsgn, ↓reduceIte]
            rw [mul_assoc]
            simpa [prev1, prev2, List.append_assoc, v, mul_left_comm] using heq

private noncomputable def pcrMulByTwinVars {F : Type} [CommRing F] {n : Nat}
    (axioms : List (AlgCircuit F n)) (prev : List (SparsePoly F (2 * n)))
    (seedIdx : Nat) (seedPoly : MvPolynomial (Fin (2 * n)) F)
    (hseed : seedIdx < prev.length)
    (hseedEq : sparsePolyToMvPoly (prev.getD seedIdx []) = seedPoly)
    (lits : List (Lit n)) :
    PCRLitSwapOut F axioms prev
      ((lits.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod * seedPoly) := by
  induction lits generalizing prev seedIdx seedPoly with
  | nil =>
      refine ⟨[], trivial, seedIdx, by simpa using hseed, ?_⟩
      simpa using hseedEq
  | cons l ls ih =>
      let p1 := mvPolyToSparsePoly (MvPolynomial.X (pcrTwinLitVar l) * seedPoly)
      let line1 : PCRLine F n := { rule := .mulVarStep (pcrTwinLitVar l) seedIdx, poly := p1 }
      have hv1 : line1.Valid axioms prev := ⟨hseed, by
        simp only [p1, line1, sparsePolyToMvPoly_mvPolyToSparsePoly, ← hseedEq,
          bbGetD_eq_getElem prev hseed []]⟩
      have hidx1 : prev.length < (prev ++ [line1.poly]).length := by simp
      have heq1 : sparsePolyToMvPoly ((prev ++ [line1.poly]).getD prev.length []) =
          MvPolynomial.X (pcrTwinLitVar l) * seedPoly := by
        rw [bbGetD_append_self prev line1.poly [] []]
        simp [p1, line1, sparsePolyToMvPoly_mvPolyToSparsePoly]
      let tail := ih (prev ++ [line1.poly]) prev.length
        (MvPolynomial.X (pcrTwinLitVar l) * seedPoly) hidx1 heq1
      refine ⟨line1 :: tail.extra, ⟨hv1, tail.valid⟩, tail.outIdx, ?_, ?_⟩
      · simpa [List.append_assoc] using tail.outLt
      · have heq := tail.outEq
        simp only [List.map_cons, List.prod_cons]
        rw [mul_assoc]
        simpa [List.append_assoc, mul_left_comm] using heq

private noncomputable def pcrSwapClauseAux {F : Type} [CommRing F] {n : Nat}
    (axioms : List (AlgCircuit F n)) (prev : List (SparsePoly F (2 * n)))
    (curIdx : Nat) (pfx rhs : List (Lit n))
    (hcur : curIdx < prev.length)
    (hcurEq : sparsePolyToMvPoly (prev.getD curIdx []) =
      (pfx.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod *
      (rhs.map (fun l =>
        if l.sign then 1 - MvPolynomial.X ⟨l.var.val, by have := l.var.isLt; omega⟩
        else MvPolynomial.X ⟨l.var.val, by have := l.var.isLt; omega⟩)).prod) :
    PCRLitSwapOut F axioms prev
      (((pfx ++ rhs).map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod) := by
  induction rhs generalizing prev curIdx pfx with
  | nil =>
      refine ⟨[], trivial, curIdx, by simpa using hcur, ?_⟩
      simpa using hcurEq
  | cons l ls ih =>
      cases hsgn : l.sign with
      | false =>
          have hlitEq : MvPolynomial.X (pcrTwinLitVar l) =
              (MvPolynomial.X (⟨l.var.val, by have := l.var.isLt; omega⟩ : Fin (2 * n)) :
                MvPolynomial (Fin (2 * n)) F) := by
            simp [pcrTwinLitVar, hsgn]
          have hcurEq' : sparsePolyToMvPoly (prev.getD curIdx []) =
              ((pfx ++ [l]).map (fun u => MvPolynomial.X (pcrTwinLitVar u))).prod *
              (ls.map (fun u =>
                if u.sign then 1 - MvPolynomial.X ⟨u.var.val, by have := u.var.isLt; omega⟩
                else MvPolynomial.X ⟨u.var.val, by have := u.var.isLt; omega⟩)).prod := by
            rw [hcurEq]
            simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
              List.prod_cons, List.prod_nil, mul_one, hsgn, Bool.false_eq_true, ↓reduceIte,
              hlitEq]
            ring
          have hnext := ih prev curIdx (pfx ++ [l]) hcur hcurEq'
          refine ⟨hnext.extra, hnext.valid, hnext.outIdx, hnext.outLt, ?_⟩
          simpa [List.append_assoc] using hnext.outEq
      | true =>
          let twinP : SparsePoly F (2 * n) := mvPolyToSparsePoly
            ((MvPolynomial.X ⟨l.var.val, by have := l.var.isLt; omega⟩ : MvPolynomial (Fin (2 * n)) F) +
             MvPolynomial.X ⟨n + l.var.val, by have := l.var.isLt; omega⟩ - 1)
          let lineT : PCRLine F n := { rule := .twinStep l.var, poly := twinP }
          have hvT : lineT.Valid axioms prev := by
            simp only [PCRLine.Valid, lineT, twinP, sparsePolyToMvPoly_mvPolyToSparsePoly]
            rfl
          let prev1 := prev ++ [lineT.poly]
          have htLt : prev.length < prev1.length := by simp [prev1]
          have htEq : sparsePolyToMvPoly (prev1.getD prev.length []) =
              MvPolynomial.X ⟨l.var.val, by have := l.var.isLt; omega⟩ +
              MvPolynomial.X ⟨n + l.var.val, by have := l.var.isLt; omega⟩ - 1 := by
            rw [bbGetD_append_self prev lineT.poly [] []]
            simp [lineT, twinP, sparsePolyToMvPoly_mvPolyToSparsePoly]
          let stepA := pcrMulByTwinVars axioms prev1 prev.length _ htLt htEq pfx
          let prev2 := prev1 ++ stepA.extra.map PCRLine.poly
          let stepB := pcrMulByLitList axioms prev2 stepA.outIdx _ stepA.outLt stepA.outEq ls
          let prev3 := prev2 ++ stepB.extra.map PCRLine.poly
          have hcur3 : curIdx < prev3.length := by
            have hle : prev.length ≤ prev3.length := by
              simp [prev3, prev2, prev1, List.length_append]
            exact Nat.lt_of_lt_of_le hcur hle
          let targetRHS : MvPolynomial (Fin (2 * n)) F :=
            ((pfx ++ [l]).map (fun u => MvPolynomial.X (pcrTwinLitVar u))).prod *
            (ls.map (fun u =>
              if u.sign then 1 - MvPolynomial.X ⟨u.var.val, by have := u.var.isLt; omega⟩
              else MvPolynomial.X ⟨u.var.val, by have := u.var.isLt; omega⟩)).prod
          let lineC : PCRLine F n :=
            { rule := .linCombStep 1 1 curIdx stepB.outIdx
              poly := mvPolyToSparsePoly targetRHS }
          have hvC : lineC.Valid axioms prev3 := by
            refine ⟨hcur3, stepB.outLt, ?_⟩
            have hgetCur : sparsePolyToMvPoly (prev3[curIdx]'hcur3) =
                sparsePolyToMvPoly (prev.getD curIdx []) := by
              rw [← bbGetD_eq_getElem prev3 hcur3 []]
              have hpre : prev3 = prev ++ ([lineT.poly] ++ stepA.extra.map PCRLine.poly ++
                  stepB.extra.map PCRLine.poly) := by
                simp only [prev3, prev2, prev1, List.append_assoc]
              rw [hpre, bbGetD_append_left prev _ hcur []]
            have hgetB : sparsePolyToMvPoly (prev3[stepB.outIdx]'stepB.outLt) =
                (ls.map (fun u =>
                  if u.sign then 1 - MvPolynomial.X ⟨u.var.val, by have := u.var.isLt; omega⟩
                  else MvPolynomial.X ⟨u.var.val, by have := u.var.isLt; omega⟩)).prod *
                ((pfx.map (fun u => MvPolynomial.X (pcrTwinLitVar u))).prod *
                  (MvPolynomial.X ⟨l.var.val, by have := l.var.isLt; omega⟩ +
                   MvPolynomial.X ⟨n + l.var.val, by have := l.var.isLt; omega⟩ - 1)) := by
              rw [← bbGetD_eq_getElem prev3 stepB.outLt []]
              exact stepB.outEq
            simp only [lineC, sparsePolyToMvPoly_mvPolyToSparsePoly, hgetCur, hgetB,
              hcurEq, map_one, one_mul]
            have htwinLit : pcrTwinLitVar l = ⟨n + l.var.val, by have := l.var.isLt; omega⟩ := by
              simp [pcrTwinLitVar, hsgn]
            simp only [targetRHS, List.map_append, List.map_cons, List.map_nil, List.prod_append,
              List.prod_cons, List.prod_nil, mul_one, hsgn, ↓reduceIte, htwinLit]
            ring
          let prev4 := prev3 ++ [lineC.poly]
          have hcur4 : prev3.length < prev4.length := by simp [prev4]
          have hcur4Eq : sparsePolyToMvPoly (prev4.getD prev3.length []) = targetRHS := by
            rw [bbGetD_append_self prev3 lineC.poly [] []]
            simp [lineC, sparsePolyToMvPoly_mvPolyToSparsePoly]
          let tail := ih prev4 prev3.length (pfx ++ [l]) hcur4 hcur4Eq
          let mid := lineT :: (stepA.extra ++ (stepB.extra ++ [lineC]))
          have hmidVal : PCRValid axioms prev mid := by
            refine ⟨hvT, ?_⟩
            rw [pcrValid_append]
            refine ⟨stepA.valid, ?_⟩
            rw [pcrValid_append]
            exact ⟨stepB.valid, hvC, trivial⟩
          refine ⟨mid ++ tail.extra, (pcrValid_append axioms prev mid tail.extra).mpr ⟨hmidVal, ?_⟩,
            tail.outIdx, ?_, ?_⟩
          · have hmap : prev ++ mid.map PCRLine.poly = prev4 := by
              simp [mid, prev4, prev3, prev2, prev1, List.map_append, List.append_assoc]
            rw [hmap]
            exact tail.valid
          · have hmap : prev ++ (mid ++ tail.extra).map PCRLine.poly =
                prev4 ++ tail.extra.map PCRLine.poly := by
              simp [mid, prev4, prev3, prev2, prev1, List.map_append, List.append_assoc]
            rw [hmap]
            exact tail.outLt
          · have hmap : prev ++ (mid ++ tail.extra).map PCRLine.poly =
                prev4 ++ tail.extra.map PCRLine.poly := by
              simp [mid, prev4, prev3, prev2, prev1, List.map_append, List.append_assoc]
            rw [hmap]
            simpa [List.append_assoc] using tail.outEq

private structure PCRDAGOut (F : Type) [CommRing F] {n : Nat} (cnf : CNF n)
    (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n))
    (dagPrev : List (SparsePoly F (2 * n))) where
  extra : List (PCRLine F n)
  valid : PCRValid (cnfToPolySystem F cnf) dagPrev extra
  outMap : List Nat
  inv : pcrInv (pcrSpaceRun cfg ss) (dagPrev ++ extra.map PCRLine.poly) outMap

private noncomputable def pcrRenameEmbed {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin n) F) : MvPolynomial (Fin (2 * n)) F :=
  MvPolynomial.rename (fun v => ⟨v.val, by have := v.isLt; omega⟩) p

private theorem pcrRenameEmbed_prod {F : Type} [CommRing F] {n : Nat}
    (ps : List (MvPolynomial (Fin n) F)) :
    pcrRenameEmbed ps.prod = (ps.map pcrRenameEmbed).prod := by
  induction ps with
  | nil => simp [pcrRenameEmbed]
  | cons p ps ih =>
      simp only [List.prod_cons, List.map_cons]
      rw [← ih]
      exact map_mul (MvPolynomial.rename _) p ps.prod

private noncomputable def pcrCompileAux {F : Type} [CommRing F] {n : Nat} (cnf : CNF n) :
    ∀ (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n))
      (dagPrev : List (SparsePoly F (2 * n))) (idxMap : List Nat),
      pcrInv cfg dagPrev idxMap →
      pcrSpaceValid cnf cfg ss →
      PCRDAGOut F cnf cfg ss dagPrev
  | cfg, [], dagPrev, idxMap, hinv, _ =>
      { extra := []
        valid := trivial
        outMap := idxMap
        inv := by simpa [pcrSpaceRun, List.map_nil, List.append_nil] using hinv }
  | cfg, s :: ss, dagPrev, idxMap, hinv, hval =>
      match hstep : s with
      | .zeroStep =>
          let line : PCRLine F n := { rule := .zeroStep, poly := [] }
          have hv : line.Valid (cnfToPolySystem F cnf) dagPrev := by simp [PCRLine.Valid, line]
          let hinv' := pcrInv_append_step hinv [] line rfl
          let tail := pcrCompileAux cnf (PCRSpaceStep.next cfg .zeroStep) ss
            (dagPrev ++ [line.poly]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hval.2)
          { extra := line :: tail.extra
            valid := ⟨hv, tail.valid⟩
            outMap := tail.outMap
            inv := by
              change pcrInv (pcrSpaceRun (PCRSpaceStep.next cfg .zeroStep) ss) _ tail.outMap
              rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]
              exact tail.inv }
      | .axiomClause c p =>
          let hvalidAx : (PCRSpaceStep.axiomClause c p).Valid cnf cfg := hstep ▸ hval.1
          let hcMem : c ∈ cnf := hvalidAx.1
          let hpEq : sparsePolyToMvPoly p = sparsePolyToMvPoly (pcrClausePoly F c) := hvalidAx.2
          have hidxEx : ∃ k : Nat, ∃ hk : k < cnf.length, cnf[k]'hk = c :=
            List.mem_iff_getElem.mp hcMem
          let idx := Classical.choose hidxEx
          have hidxSpec : ∃ hk : idx < cnf.length, cnf[idx]'hk = c :=
            Classical.choose_spec hidxEx
          have hidxLt : idx < cnf.length := hidxSpec.1
          have hidxEq : cnf[idx]'hidxLt = c := hidxSpec.2
          have haxLen : idx < (cnfToPolySystem F cnf).length := by
            simp [cnfToPolySystem, hidxLt]
          let cSys := cnfToPolySystem F cnf
          let lineAx : PCRLine F n :=
            { rule := .axiomStep idx
              poly := mvPolyToSparsePoly (pcrRenameEmbed (cSys[idx]'haxLen).toMvPoly) }
          have hvAx : lineAx.Valid cSys dagPrev :=
            ⟨haxLen, by simp [lineAx, pcrRenameEmbed, sparsePolyToMvPoly_mvPolyToSparsePoly]; rfl⟩
          let dag1 := dagPrev ++ [lineAx.poly]
          have hcur1 : dagPrev.length < dag1.length := by simp [dag1]
          have hcur1Eq : sparsePolyToMvPoly (dag1.getD dagPrev.length []) =
              (([] : List (Lit n)).map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod *
              (c.map (fun l =>
                if l.sign then 1 - MvPolynomial.X ⟨l.var.val, by have := l.var.isLt; omega⟩
                else MvPolynomial.X ⟨l.var.val, by have := l.var.isLt; omega⟩)).prod := by
            rw [bbGetD_append_self dagPrev lineAx.poly [] []]
            simp only [lineAx, sparsePolyToMvPoly_mvPolyToSparsePoly, List.map_nil,
              List.prod_nil, one_mul]
            have hcEq : cSys[idx]'haxLen = clauseToCircuit F c := by
              simp [cSys, cnfToPolySystem, hidxEq]
            rw [hcEq, toMvPoly_clauseToCircuit, pcrRenameEmbed_prod, List.map_map]
            congr 1
            refine List.map_congr_left fun l _ => ?_
            cases hsgn : l.sign with
            | false => simp [Function.comp_def, pcrRenameEmbed, hsgn]
            | true => simp [Function.comp_def, pcrRenameEmbed, hsgn, map_sub, map_one]
          let swap := pcrSwapClauseAux cSys dag1 dagPrev.length [] c hcur1 hcur1Eq
          let dag2 := dag1 ++ swap.extra.map PCRLine.poly
          let lineFin : PCRLine F n :=
            { rule := .linCombStep 1 0 swap.outIdx swap.outIdx, poly := p }
          have hvFin : lineFin.Valid cSys dag2 := by
            refine ⟨swap.outLt, swap.outLt, ?_⟩
            have hget : sparsePolyToMvPoly (dag2[swap.outIdx]'swap.outLt) =
                sparsePolyToMvPoly (pcrClausePoly F c) := by
              rw [← bbGetD_eq_getElem dag2 swap.outLt [], swap.outEq]
              simp [sparsePolyToMvPoly_pcrClausePoly]
            simp only [lineFin, hget, hpEq, map_one, map_zero, one_mul, zero_mul, add_zero]
          let stepLines := lineAx :: (swap.extra ++ [lineFin])
          have hvalStep : PCRValid cSys dagPrev stepLines := by
            refine ⟨hvAx, ?_⟩
            rw [pcrValid_append]
            exact ⟨swap.valid, hvFin, trivial⟩
          let dagNext := dagPrev ++ stepLines.map PCRLine.poly
          have hinv' : pcrInv (cfg ++ [p]) dagNext (idxMap ++ [dag2.length]) := by
            refine ⟨by simp [hinv.1], fun k hk => ?_⟩
            rw [List.length_append, List.length_singleton] at hk
            by_cases hlt : k < cfg.length
            · have hstepInv := hinv.2 k hlt
              have hkMap : k < idxMap.length := hinv.1.symm ▸ hlt
              rw [bbGetD_append_left idxMap [dag2.length] hkMap 0]
              refine ⟨Nat.lt_of_lt_of_le hstepInv.1 (by simp [dagNext]), ?_⟩
              rw [bbGetD_append_left dagPrev (stepLines.map PCRLine.poly) hstepInv.1 [],
                bbGetD_append_left cfg [p] hlt [], hstepInv.2]
            · have hkeq : k = cfg.length := by omega
              subst hkeq
              have hkMap : idxMap.length = cfg.length := hinv.1
              have hidx2 : (idxMap ++ [dag2.length]).getD cfg.length 0 = dag2.length := by
                rw [← hkMap]
                exact bbGetD_append_self idxMap dag2.length [] 0
              have hdagEq : dagNext = dag2 ++ [lineFin.poly] := by
                simp [dagNext, dag2, dag1, stepLines, List.map_append, List.append_assoc]
              rw [hidx2, hdagEq]
              refine ⟨by simp, ?_⟩
              rw [bbGetD_append_self dag2 lineFin.poly [] [],
                bbGetD_append_self cfg p [] []]
          let tail := pcrCompileAux cnf (PCRSpaceStep.next cfg (.axiomClause c p)) ss
            dagNext (idxMap ++ [dag2.length]) hinv' (by simpa [hstep] using hval.2)
          { extra := stepLines ++ tail.extra
            valid := (pcrValid_append cSys dagPrev stepLines tail.extra).mpr ⟨hvalStep, tail.valid⟩
            outMap := tail.outMap
            inv := by
              change pcrInv (pcrSpaceRun (PCRSpaceStep.next cfg (.axiomClause c p)) ss) _ tail.outMap
              rw [List.map_append, ← List.append_assoc]
              exact tail.inv }
      | .boolStep v p =>
          let hs' : (PCRSpaceStep.boolStep v p).Valid cnf cfg := hstep ▸ hval.1
          let line : PCRLine F n := { rule := .boolStep v, poly := p }
          have hv : line.Valid (cnfToPolySystem F cnf) dagPrev := hs'
          let hinv' := pcrInv_append_step hinv p line rfl
          let tail := pcrCompileAux cnf (PCRSpaceStep.next cfg (.boolStep v p)) ss
            (dagPrev ++ [line.poly]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hval.2)
          { extra := line :: tail.extra
            valid := ⟨hv, tail.valid⟩
            outMap := tail.outMap
            inv := by
              change pcrInv (pcrSpaceRun (PCRSpaceStep.next cfg (.boolStep v p)) ss) _ tail.outMap
              rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]
              exact tail.inv }
      | .twinStep v p =>
          let hs' : (PCRSpaceStep.twinStep v p).Valid cnf cfg := hstep ▸ hval.1
          let line : PCRLine F n := { rule := .twinStep v, poly := p }
          have hv : line.Valid (cnfToPolySystem F cnf) dagPrev := hs'
          let hinv' := pcrInv_append_step hinv p line rfl
          let tail := pcrCompileAux cnf (PCRSpaceStep.next cfg (.twinStep v p)) ss
            (dagPrev ++ [line.poly]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hval.2)
          { extra := line :: tail.extra
            valid := ⟨hv, tail.valid⟩
            outMap := tail.outMap
            inv := by
              change pcrInv (pcrSpaceRun (PCRSpaceStep.next cfg (.twinStep v p)) ss) _ tail.outMap
              rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]
              exact tail.inv }
      | .linCombStep a b i j p =>
          let hs' : (PCRSpaceStep.linCombStep a b i j p).Valid cnf cfg := hstep ▸ hval.1
          have hi : i < cfg.length := hs'.1
          have hj : j < cfg.length := hs'.2.1
          let pi := hinv.2 i hi
          let pj := hinv.2 j hj
          let line : PCRLine F n :=
            { rule := .linCombStep a b (idxMap.getD i 0) (idxMap.getD j 0), poly := p }
          have hv : line.Valid (cnfToPolySystem F cnf) dagPrev := by
            refine ⟨pi.1, pj.1, ?_⟩
            have h1 : sparsePolyToMvPoly (dagPrev[idxMap.getD i 0]'pi.1) =
                sparsePolyToMvPoly (cfg[i]'hi) := by
              rw [← bbGetD_eq_getElem dagPrev pi.1 [], ← bbGetD_eq_getElem cfg hi []]
              exact pi.2
            have h2 : sparsePolyToMvPoly (dagPrev[idxMap.getD j 0]'pj.1) =
                sparsePolyToMvPoly (cfg[j]'hj) := by
              rw [← bbGetD_eq_getElem dagPrev pj.1 [], ← bbGetD_eq_getElem cfg hj []]
              exact pj.2
            rw [h1, h2]
            exact hs'.2.2
          let hinv' := pcrInv_append_step hinv p line rfl
          let tail := pcrCompileAux cnf (PCRSpaceStep.next cfg (.linCombStep a b i j p)) ss
            (dagPrev ++ [line.poly]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hval.2)
          { extra := line :: tail.extra
            valid := ⟨hv, tail.valid⟩
            outMap := tail.outMap
            inv := by
              change pcrInv (pcrSpaceRun (PCRSpaceStep.next cfg (.linCombStep a b i j p)) ss) _ tail.outMap
              rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]
              exact tail.inv }
      | .mulVarStep v i p =>
          let hs' : (PCRSpaceStep.mulVarStep v i p).Valid cnf cfg := hstep ▸ hval.1
          have hi : i < cfg.length := hs'.1
          let pi := hinv.2 i hi
          let line : PCRLine F n := { rule := .mulVarStep v (idxMap.getD i 0), poly := p }
          have hv : line.Valid (cnfToPolySystem F cnf) dagPrev := by
            refine ⟨pi.1, ?_⟩
            have h1 : sparsePolyToMvPoly (dagPrev[idxMap.getD i 0]'pi.1) =
                sparsePolyToMvPoly (cfg[i]'hi) := by
              rw [← bbGetD_eq_getElem dagPrev pi.1 [], ← bbGetD_eq_getElem cfg hi []]
              exact pi.2
            rw [h1]
            exact hs'.2
          let hinv' := pcrInv_append_step hinv p line rfl
          let tail := pcrCompileAux cnf (PCRSpaceStep.next cfg (.mulVarStep v i p)) ss
            (dagPrev ++ [line.poly]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hval.2)
          { extra := line :: tail.extra
            valid := ⟨hv, tail.valid⟩
            outMap := tail.outMap
            inv := by
              change pcrInv (pcrSpaceRun (PCRSpaceStep.next cfg (.mulVarStep v i p)) ss) _ tail.outMap
              rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]
              exact tail.inv }
      | .erase keep =>
          let hs' : (PCRSpaceStep.erase keep).Valid cnf cfg := hstep ▸ hval.1
          let hinv' := pcrInv_erase hinv keep hs'.2
          let tail := pcrCompileAux cnf (PCRSpaceStep.next cfg (.erase keep)) ss
            dagPrev (keep.map fun i => idxMap.getD i 0) hinv'
            (by simpa [hstep] using hval.2)
          { extra := tail.extra
            valid := tail.valid
            outMap := tail.outMap
            inv := tail.inv }

/-- Compile any blackboard `PCRSpaceProof F cnf` into a `PCRProof F (cnfToPolySystem F cnf)`
over `Fin (2 * n)` (reconciling single-monomial clause downloads with `cnfToPolySystem` via
complementarity axioms `twinStep`). -/
noncomputable def pcrSpace_to_pcrProof {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) : PCRProof F (cnfToPolySystem F cnf) :=
  let res := pcrCompileAux cnf [] π.steps [] [] ⟨rfl, fun _ hk => by simp at hk⟩ π.valid
  let finCfg := pcrSpaceRun [] π.steps
  have hex : ∃ k : Nat, ∃ hk : k < finCfg.length,
      sparsePolyToMvPoly (finCfg.getD k []) = 1 := by
    obtain ⟨p, hpMem, hpOne⟩ := π.derives_one
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hpMem
    refine ⟨k, hk, ?_⟩
    rw [bbGetD_eq_getElem finCfg hk []]
    exact hpOne
  let k := Classical.choose hex
  have hkSpec : ∃ hk : k < finCfg.length, sparsePolyToMvPoly (finCfg.getD k []) = 1 :=
    Classical.choose_spec hex
  have hkLt : k < finCfg.length := hkSpec.1
  have hkOne : sparsePolyToMvPoly (finCfg.getD k []) = 1 := hkSpec.2
  let pk := res.inv.2 k hkLt
  let finalIdx := res.outMap.getD k 0
  let finalLine : PCRLine F n :=
    { rule := .linCombStep 1 0 finalIdx finalIdx
      poly := finCfg.getD k [] }
  let extraPolys := res.extra.map PCRLine.poly
  have hfinLt : finalIdx < extraPolys.length := pk.1
  have hvalFinal : finalLine.Valid (cnfToPolySystem F cnf) extraPolys := by
    refine ⟨hfinLt, hfinLt, ?_⟩
    have hget : sparsePolyToMvPoly (extraPolys[finalIdx]'hfinLt) = 1 := by
      rw [← bbGetD_eq_getElem extraPolys hfinLt []]
      exact pk.2.trans hkOne
    simp only [finalLine, hkOne, hget, map_one, map_zero, one_mul, zero_mul, add_zero]
  have hvalid : PCRValid (cnfToPolySystem F cnf) [] (res.extra ++ [finalLine]) := by
    rw [pcrValid_append]
    exact ⟨res.valid, hvalFinal, trivial⟩
  { lines := res.extra ++ [finalLine]
    valid := hvalid
    nonempty := by simp
    derives_one := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hkOne }


end PNP.BlackboardProofSpaceCore

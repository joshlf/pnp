/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.DFA
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Almagor–Avni–Sinclair-Banks–Yeshurun (2024): Counter-Net Dimension Hierarchy and Primality

This module formalizes the `k`-dimensional counter-net (`k`-CN) model, its zero-dimensional
regularity equivalence, its strict infinite dimension hierarchy `0-CN = Reg ⊊ 1-CN ⊊ 2-CN ⊊ ...`,
and dimension-primality versus compositeness, following:

- S. Almagor, G. Avni, H. Sinclair-Banks, and A. Yeshurun, *"Dimension-Minimality and Primality
  of Counter Nets"*, in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*,
  Lecture Notes in Computer Science, Springer, pp. 229–249 (2024),
  `doi:10.1007/978-3-031-57231-9_11`.

## Main Results

1. **Counter-Net Model & No-`ε` Counter-Reset Convention:**
   - Exact `CounterNet α Q k`, `vecDiff`, `IsDeterministic`, `IsRun`, `IsAccepting`, and `language`
     definitions without `ε`-transitions or zero-tests.
   - Because every transition consumes one input letter (`isRun_length`: `cfgs.length = w.length + 1`),
     the empty word leaves every configuration unchanged (`isRun_no_eps_reset`), so counters cannot
     be silently zeroed between subwords.
   - Upward monotonicity (`isRun_shift`), run splitting/splicing (`isRun_append_iff`), and linear
     counter growth (`isRun_counter_bound`).
2. **Zero-Dimensional Equivalence (`isRegular_iff_exists_zeroCN_language`):**
   - Discharges the open `CounterNetsWanted` specification: over any finite alphabet `α`, a
     language `L : Language α` is regular if and only if it is accepted by a `0`-dimensional
     counter net (`0-DCN = 0-CN = Reg`).
3. **Closure Properties & Deterministic Decomposition (`kdcn_eq_iInter_oneDCN`):**
   - `k`-CNs are monotone in dimension (`inKCN_mono`), closed under finite union (`inKCN_union`),
     and satisfy additive intersection `k₁-CN ∩ k₂-CN ⊆ (k₁ + k₂)-CN` (`inKCN_inter_add`).
   - Every deterministic `k`-counter net (`k`-DCN, `k ≥ 1`) decomposes as the intersection of `k`
     deterministic `1`-counter nets obtained by coordinate projection (`kdcn_eq_iInter_oneDCN`),
     so no `k`-DCN language with `k ≥ 2` is dimension-prime.
4. **Strict Infinite Dimension Hierarchy (`kCN_strict_hierarchy`):**
   - For every `k : ℕ`, `dimSepLang (k + 1)` is accepted by a deterministic `(k + 1)`-CN
     (`dimSepCN_language_eq`, `dimSepCN_isDeterministic`) yet is not accepted by any
     nondeterministic `k`-CN (`dimSepLang_not_inKCN_pred`), via an explicit simplex-antichain
     projection pigeonhole argument (`B^k > |Q| · (M · k · B + 1)^{k - 1}`) and total-order
     splicing on the remaining counter.
   - Immediate corollaries: `0-CN = Reg ⊊ 1-CN ⊊ 2-CN`.
5. **Dimension-Primality & Nondeterminism Separation (`primeTwoLang_isDimPrime`):**
   - Every non-regular `1`-CN language is dimension-prime (`oneCN_nonregular_isDimPrime`).
   - `dimSepLang k` (`k ≥ 2`) is dimension-composite (`dimSepLang_isDimComposite`).
   - The 4-state nondeterministic `2`-CN `primeTwoCN` recognizes `primeTwoLang`, which realizes all
     `2^{M + 1}` subset slices on `a^s b^{M - s}`, whereas any intersection of `t` `1`-CNs with
     total state count `D` realizes at most `(M + 2)^D` slices by upward-closure rank counting;
     hence `primeTwoLang` is **dimension-prime** (`IsDimPrime 2 primeTwoLang`) and strictly
     separates `2-DCN ⊊ 2-CN` (`twoDCN_ssubset_twoCN`).
-/

set_option autoImplicit false

namespace PNP.Almagor24CounterNetDimensionCore

/-! ## Section 1: Counter-Net Model, Runs, and No-`ε` Structural Properties -/

/-- A `k`-dimensional counter net (`k`-CN): a finite-state automaton over alphabet `α` and state
space `Q` equipped with `k` natural-number counters updated by integer effect vectors `Fin k → ℤ`,
with no `ε`-transitions and no zero-tests. -/
structure CounterNet (α : Type*) (Q : Type*) (k : ℕ) [Finite α] [Finite Q] where
  -- The finite set of initial states.
  init : Finset Q
  -- The finite set of accepting states.
  final : Finset Q
  -- The finite set of transitions `(p, σ, e, q)`.
  trans : Finset (Q × α × (Fin k → ℤ) × Q)

namespace CounterNet

/-- Coordinate-wise integer difference `v - u` between two counter vectors `v, u : Fin k → ℕ`. -/
def vecDiff {k : ℕ} (v u : Fin k → ℕ) : Fin k → ℤ :=
  fun j => (v j : ℤ) - (u j : ℤ)

/-- A counter net is deterministic (`k`-DCN) when it has exactly one initial state and at most one
transition for every `(state, symbol)` pair. -/
def IsDeterministic {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) : Prop :=
  A.init.card = 1 ∧
    ∀ (p : Q) (σ : α) (e₁ : Fin k → ℤ) (q₁ : Q) (e₂ : Fin k → ℤ) (q₂ : Q),
      (p, σ, e₁, q₁) ∈ A.trans → (p, σ, e₂, q₂) ∈ A.trans → (e₁, q₁) = (e₂, q₂)

/-- A valid run of counter net `A` on word `w` is a nonempty list of configurations `(q, v)` of
length `w.length + 1` in which consecutive configurations are connected by transitions in
`A.trans` and all intermediate counter vectors remain in `ℕ^k`. -/
inductive IsRun {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) : List α → List (Q × (Fin k → ℕ)) → Prop
  | single (c : Q × (Fin k → ℕ)) : IsRun A [] [c]
  | step {w : List α} {cfgs : List (Q × (Fin k → ℕ))} {p q : Q} {u v : Fin k → ℕ}
      {σ : α} (hδ : (p, σ, vecDiff v u, q) ∈ A.trans)
      (h : IsRun A w ((q, v) :: cfgs)) : IsRun A (σ :: w) ((p, u) :: (q, v) :: cfgs)

/-- A run is accepting when it starts in `A.init` with the zero counter vector and ends in
`A.final`. -/
def IsAccepting {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) (w : List α) (cfgs : List (Q × (Fin k → ℕ))) : Prop :=
  A.IsRun w cfgs ∧
    (∃ (q₀ : Q) (v₀ : Fin k → ℕ),
      cfgs.head? = some (q₀, v₀) ∧ q₀ ∈ A.init ∧ v₀ = 0) ∧
    (∃ (qₙ : Q) (vₙ : Fin k → ℕ),
      cfgs.getLast? = some (qₙ, vₙ) ∧ qₙ ∈ A.final)

/-- The language accepted by counter net `A`: all words admitting an accepting run. -/
def language {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) : Language α :=
  {w | ∃ cfgs, A.IsAccepting w cfgs}

/-- Adding the same vector `δ` to both endpoints leaves `vecDiff` invariant. -/
theorem vecDiff_add_right {k : ℕ} (v u δ : Fin k → ℕ) :
    vecDiff (v + δ) (u + δ) = vecDiff v u := by
  funext j
  simp only [vecDiff, Pi.add_apply, Nat.cast_add]
  ring

/-- Every run of a counter net on `w` has length `w.length + 1` (exact no-`ε` step lockstep). -/
theorem isRun_length {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} {w : List α} {cfgs : List (Q × (Fin k → ℕ))}
    (h : A.IsRun w cfgs) : cfgs.length = w.length + 1 := by
  induction h with
  | single _ => rfl
  | step _ _ ih => simp [ih]

/-- No-`ε` counter-reset invariant: on the empty word `[]`, a run has a single configuration and
cannot alter state or reset any counter. -/
theorem isRun_no_eps_reset {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} {cfgs : List (Q × (Fin k → ℕ))}
    (h : A.IsRun [] cfgs) :
    ∃ c, cfgs = [c] ∧ cfgs.head? = some c ∧ cfgs.getLast? = some c := by
  cases h with
  | single c => exact ⟨c, rfl, rfl, rfl⟩

/-- Every valid run is nonempty and has explicit first and last configurations. -/
theorem isRun_head_last {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} {w : List α} {cfgs : List (Q × (Fin k → ℕ))}
    (h : A.IsRun w cfgs) :
    cfgs ≠ [] := by
  cases h <;> simp

/-- Upward monotonicity of counter-net runs: shifting every counter vector by a nonnegative
vector `δ : Fin k → ℕ` preserves `IsRun`. -/
theorem isRun_shift {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} {w : List α} {cfgs : List (Q × (Fin k → ℕ))}
    (h : A.IsRun w cfgs) (δ : Fin k → ℕ) :
    A.IsRun w (cfgs.map fun c => (c.1, c.2 + δ)) := by
  induction h with
  | single c =>
    simpa using IsRun.single (A := A) (c.1, c.2 + δ)
  | step hδ _ ih =>
    simp only [List.map_cons] at ih ⊢
    refine IsRun.step ?_ ih
    rwa [vecDiff_add_right]

/-- Endpoints of a shifted run are shifted by `δ`. -/
theorem head?_map_shift {Q : Type*} {k : ℕ} (cfgs : List (Q × (Fin k → ℕ))) (δ : Fin k → ℕ)
    {q : Q} {v : Fin k → ℕ} (h : cfgs.head? = some (q, v)) :
    (cfgs.map fun c => (c.1, c.2 + δ)).head? = some (q, v + δ) := by
  cases cfgs with
  | nil => simp at h
  | cons c cs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rfl

/-- Last configuration of a shifted run is shifted by `δ`. -/
theorem getLast?_map_shift {Q : Type*} {k : ℕ} (cfgs : List (Q × (Fin k → ℕ))) (δ : Fin k → ℕ)
    {q : Q} {v : Fin k → ℕ} (h : cfgs.getLast? = some (q, v)) :
    (cfgs.map fun c => (c.1, c.2 + δ)).getLast? = some (q, v + δ) := by
  rw [List.getLast?_map, h]
  rfl

/-- Reachability relation induced by counter-net runs on a word `w`: `RunRel A w c₀ cₙ` holds iff
there exists a valid run on `w` starting at `c₀` and ending at `cₙ`. -/
def RunRel {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) (w : List α) (c₀ cₙ : Q × (Fin k → ℕ)) : Prop :=
  ∃ cfgs, A.IsRun w cfgs ∧ cfgs.head? = some c₀ ∧ cfgs.getLast? = some cₙ

/-- Empty-word characterization of `RunRel`. -/
theorem runRel_nil_iff {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) (c₀ cₙ : Q × (Fin k → ℕ)) :
    A.RunRel [] c₀ cₙ ↔ c₀ = cₙ := by
  constructor
  · rintro ⟨cfgs, hrun, hhead, hlast⟩
    obtain ⟨c, rfl, hh, hl⟩ := isRun_no_eps_reset hrun
    rw [hh] at hhead; rw [hl] at hlast
    exact (Option.some.inj hhead).symm.trans (Option.some.inj hlast)
  · rintro rfl
    exact ⟨[c₀], IsRun.single c₀, rfl, rfl⟩

/-- Cons characterization of `RunRel`. -/
theorem runRel_cons_iff {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) (σ : α) (w : List α) (p : Q) (u : Fin k → ℕ)
    (cₙ : Q × (Fin k → ℕ)) :
    A.RunRel (σ :: w) (p, u) cₙ ↔
      ∃ (q : Q) (v : Fin k → ℕ),
        (p, σ, vecDiff v u, q) ∈ A.trans ∧ A.RunRel w (q, v) cₙ := by
  constructor
  · rintro ⟨cfgs, hrun, hhead, hlast⟩
    cases hrun with
    | @step _ rest p' q' u' v' _ hδ hrest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
      refine ⟨q', v', hδ, (q', v') :: rest, hrest, rfl, ?_⟩
      simpa using hlast
  · rintro ⟨q, v, hδ, cfgs, hrest, hhead, hlast⟩
    cases cfgs with
    | nil => simp at hhead
    | cons c rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨(p, u) :: (q, v) :: rest, IsRun.step hδ hrest, rfl, ?_⟩
      simpa using hlast

/-- Concatenation splitting and splicing of counter-net runs (`RunRel`). -/
theorem runRel_append_iff {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) (u v : List α) (c₀ c₂ : Q × (Fin k → ℕ)) :
    A.RunRel (u ++ v) c₀ c₂ ↔ ∃ c₁, A.RunRel u c₀ c₁ ∧ A.RunRel v c₁ c₂ := by
  induction u generalizing c₀ with
  | nil =>
    simp only [List.nil_append, runRel_nil_iff]
    constructor
    · intro h; exact ⟨c₀, rfl, h⟩
    · rintro ⟨c₁, rfl, h⟩; exact h
  | cons σ u ih =>
    rcases c₀ with ⟨p, x⟩
    simp only [List.cons_append, runRel_cons_iff]
    constructor
    · rintro ⟨q, y, hδ, hrest⟩
      obtain ⟨c₁, hu, hv⟩ := (ih (q, y)).mp hrest
      exact ⟨c₁, ⟨q, y, hδ, hu⟩, hv⟩
    · rintro ⟨c₁, ⟨q, y, hδ, hu⟩, hv⟩
      exact ⟨q, y, hδ, (ih (q, y)).mpr ⟨c₁, hu, hv⟩⟩

/-- Upward monotonicity in `RunRel` form: if `u ≤ u'` coordinate-wise and `A` has a run on `w`
from `(p, u)` to `(q, v)`, then `A` has a run on `w` from `(p, u')` to `(q, v + (u' - u))`. -/
theorem runRel_mono {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} {w : List α} {p q : Q} {u u' v : Fin k → ℕ}
    (h : A.RunRel w (p, u) (q, v)) (hle : ∀ j, u j ≤ u' j) :
    A.RunRel w (p, u') (q, fun j => v j + (u' j - u j)) := by
  rcases h with ⟨cfgs, hrun, hhead, hlast⟩
  let δ : Fin k → ℕ := fun j => u' j - u j
  refine ⟨cfgs.map fun c => (c.1, c.2 + δ), isRun_shift hrun δ, ?_, ?_⟩
  · have h1 := head?_map_shift cfgs δ hhead
    have h2 : u + δ = u' := by
      funext j
      exact Nat.add_sub_of_le (hle j)
    rwa [h2] at h1
  · exact getLast?_map_shift cfgs δ hlast

/-- Language membership characterized via `RunRel`. -/
theorem mem_language_iff_runRel {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) (w : List α) :
    w ∈ A.language ↔
      ∃ (q₀ qₙ : Q) (vₙ : Fin k → ℕ), q₀ ∈ A.init ∧ qₙ ∈ A.final ∧
        A.RunRel w (q₀, 0) (qₙ, vₙ) := by
  constructor
  · rintro ⟨cfgs, hrun, ⟨q₀, v₀, hhead, hq₀, rfl⟩, ⟨qₙ, vₙ, hlast, hqₙ⟩⟩
    exact ⟨q₀, qₙ, vₙ, hq₀, hqₙ, cfgs, hrun, hhead, hlast⟩
  · rintro ⟨q₀, qₙ, vₙ, hq₀, hqₙ, cfgs, hrun, hhead, hlast⟩
    exact ⟨cfgs, hrun, ⟨q₀, 0, hhead, hq₀, rfl⟩, ⟨qₙ, vₙ, hlast, hqₙ⟩⟩

/-- Splitting acceptance of `u ++ v` at the intermediate configuration `(q, c)`. -/
theorem mem_language_append_iff {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) (u v : List α) :
    u ++ v ∈ A.language ↔
      ∃ (q : Q) (c : Fin k → ℕ),
        (∃ q₀ ∈ A.init, A.RunRel u (q₀, 0) (q, c)) ∧
        (∃ (qₙ : Q) (vₙ : Fin k → ℕ), qₙ ∈ A.final ∧ A.RunRel v (q, c) (qₙ, vₙ)) := by
  rw [mem_language_iff_runRel]
  constructor
  · rintro ⟨q₀, qₙ, vₙ, hq₀, hqₙ, hrun⟩
    obtain ⟨⟨q, c⟩, hu, hv⟩ := (runRel_append_iff A u v _ _).mp hrun
    exact ⟨q, c, ⟨q₀, hq₀, hu⟩, ⟨qₙ, vₙ, hqₙ, hv⟩⟩
  · rintro ⟨q, c, ⟨q₀, hq₀, hu⟩, ⟨qₙ, vₙ, hqₙ, hv⟩⟩
    exact ⟨q₀, qₙ, vₙ, hq₀, hqₙ, (runRel_append_iff A u v _ _).mpr ⟨(q, c), hu, hv⟩⟩

/-- Maximum single-step positive counter increment across all transitions of `A`. -/
def maxPosStep {α Q : Type*} {k : ℕ} [Finite α] [Finite Q] (A : CounterNet α Q k) : ℕ :=
  A.trans.sup fun t => (Finset.univ : Finset (Fin k)).sup fun j => (t.2.2.1 j).toNat

/-- Every transition coordinate effect is bounded above by `maxPosStep A`. -/
theorem effect_le_maxPosStep {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} {p q : Q} {σ : α} {e : Fin k → ℤ}
    (hδ : (p, σ, e, q) ∈ A.trans) (j : Fin k) :
    e j ≤ (A.maxPosStep : ℤ) := by
  have h1 : (e j).toNat ≤ (Finset.univ : Finset (Fin k)).sup fun i => (e i).toNat :=
    Finset.le_sup (f := fun i => (e i).toNat) (Finset.mem_univ j)
  have h2 : ((Finset.univ : Finset (Fin k)).sup fun i => (e i).toNat) ≤ A.maxPosStep :=
    Finset.le_sup (f := fun t : Q × α × (Fin k → ℤ) × Q =>
      (Finset.univ : Finset (Fin k)).sup fun i => (t.2.2.1 i).toNat) hδ
  have h3 : (e j).toNat ≤ A.maxPosStep := le_trans h1 h2
  have h4 : e j ≤ ((e j).toNat : ℤ) := Int.self_le_toNat (e j)
  exact le_trans h4 (Int.ofNat_le.mpr h3)

/-- Linear counter growth bound: in any run of `A` on `w` starting from `(q₀, u)`, every final
counter coordinate is bounded by `u j + A.maxPosStep * w.length`. -/
theorem runRel_counter_bound {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} {w : List α} {p q : Q} {u v : Fin k → ℕ}
    (h : A.RunRel w (p, u) (q, v)) (j : Fin k) :
    v j ≤ u j + A.maxPosStep * w.length := by
  induction w generalizing p u with
  | nil =>
    have heq := (runRel_nil_iff A _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    simp
  | cons σ w ih =>
    obtain ⟨r, x, hδ, hrest⟩ := (runRel_cons_iff A σ w p u (q, v)).mp h
    have hstep : x j ≤ u j + A.maxPosStep := by
      have hle := effect_le_maxPosStep hδ j
      simp only [vecDiff] at hle
      omega
    have hih := ih hrest
    simp only [List.length_cons]
    calc v j ≤ x j + A.maxPosStep * w.length := hih
      _ ≤ (u j + A.maxPosStep) + A.maxPosStep * w.length := Nat.add_le_add_right hstep _
      _ = u j + A.maxPosStep * (w.length + 1) := by ring

/-- Determinism implies uniqueness of the configuration reached on any word from a fixed start. -/
theorem runRel_unique_of_isDeterministic {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} (hdet : A.IsDeterministic) {w : List α}
    {c₀ c₁ c₂ : Q × (Fin k → ℕ)}
    (h1 : A.RunRel w c₀ c₁) (h2 : A.RunRel w c₀ c₂) :
    c₁ = c₂ := by
  induction w generalizing c₀ with
  | nil =>
    rw [runRel_nil_iff] at h1 h2
    exact h1.symm.trans h2
  | cons σ w ih =>
    rcases c₀ with ⟨p, u⟩
    obtain ⟨q₁, v₁, hδ₁, hr₁⟩ := (runRel_cons_iff A σ w p u c₁).mp h1
    obtain ⟨q₂, v₂, hδ₂, hr₂⟩ := (runRel_cons_iff A σ w p u c₂).mp h2
    have heq := hdet.2 p σ _ q₁ _ q₂ hδ₁ hδ₂
    obtain ⟨hvec, rfl⟩ := Prod.mk.inj heq
    have hv : v₁ = v₂ := by
      funext j
      have hj := congrFun hvec j
      simp only [vecDiff] at hj
      omega
    subst hv
    exact ih hr₁ hr₂

end CounterNet

/-- The class of languages accepted by `k`-dimensional counter nets over finite state spaces. -/
def InKCN {α : Type*} [Finite α] (k : ℕ) (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : CounterNet α Q k), A.language = L

/-- The class of languages accepted by deterministic `k`-dimensional counter nets (`k`-DCN). -/
def InKDCN {α : Type*} [Finite α] (k : ℕ) (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : CounterNet α Q k), A.IsDeterministic ∧ A.language = L

/-- Every `k`-DCN language is a `k`-CN language. -/
theorem InKDCN.toInKCN {α : Type*} [Finite α] {k : ℕ} {L : Language α}
    (h : InKDCN k L) : InKCN k L := by
  rcases h with ⟨Q, hQ, A, _, hL⟩
  exact ⟨Q, hQ, A, hL⟩

/-! ## Section 2: Zero-Dimensional Equivalence (`0-DCN = 0-CN = Reg`) -/

section ZeroDim

/-- Compile any finite-state `DFA α Q` into a deterministic `0`-dimensional counter net. -/
noncomputable def dfaToZeroCN {α Q : Type*} [Finite α] [Finite Q]
    (M : DFA α Q) : CounterNet α Q 0 := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  haveI : Fintype Q := Fintype.ofFinite Q
  exact
    { init := {M.start}
      final := Finset.univ.filter fun q => q ∈ M.accept
      trans := (Finset.univ : Finset (Q × α)).image fun pσ =>
        (pσ.1, pσ.2, (0 : Fin 0 → ℤ), M.step pσ.1 pσ.2) }

/-- `dfaToZeroCN M` is deterministic (`0`-DCN). -/
theorem dfaToZeroCN_isDeterministic {α Q : Type*} [Finite α] [Finite Q]
    (M : DFA α Q) : (dfaToZeroCN M).IsDeterministic := by
  classical
  refine ⟨by simp [dfaToZeroCN], ?_⟩
  intro p σ e₁ q₁ e₂ q₂ h₁ h₂
  simp only [dfaToZeroCN, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h₁ h₂
  rcases h₁ with ⟨p₁, σ₁, h₁⟩
  rcases h₂ with ⟨p₂, σ₂, h₂⟩
  have hp₁ : p₁ = p := congrArg Prod.fst h₁
  have hσ₁ : σ₁ = σ := congrArg (fun x => x.2.1) h₁
  have hq₁ : M.step p₁ σ₁ = q₁ := congrArg (fun x => x.2.2.2) h₁
  have hp₂ : p₂ = p := congrArg Prod.fst h₂
  have hσ₂ : σ₂ = σ := congrArg (fun x => x.2.1) h₂
  have hq₂ : M.step p₂ σ₂ = q₂ := congrArg (fun x => x.2.2.2) h₂
  subst hp₁; subst hσ₁; subst hp₂; subst hσ₂
  exact Prod.ext (Subsingleton.elim e₁ e₂) (hq₁.symm.trans hq₂)

/-- Run relation of `dfaToZeroCN M` coincides with `DFA.evalFrom`. -/
theorem dfaToZeroCN_runRel_iff {α Q : Type*} [Finite α] [Finite Q]
    (M : DFA α Q) (w : List α) (p q : Q) (u v : Fin 0 → ℕ) :
    (dfaToZeroCN M).RunRel w (p, u) (q, v) ↔ M.evalFrom p w = q := by
  classical
  induction w generalizing p u with
  | nil =>
    rw [CounterNet.runRel_nil_iff, DFA.evalFrom_nil]
    constructor
    · intro h; exact congrArg Prod.fst h
    · intro h; exact Prod.ext h (Subsingleton.elim u v)
  | cons σ w ih =>
    rw [CounterNet.runRel_cons_iff, DFA.evalFrom_cons]
    constructor
    · rintro ⟨r, x, hδ, hrest⟩
      simp only [dfaToZeroCN, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at hδ
      rcases hδ with ⟨p', σ', hδ⟩
      have hp' : p' = p := congrArg Prod.fst hδ
      have hσ' : σ' = σ := congrArg (fun z => z.2.1) hδ
      have hr : M.step p' σ' = r := congrArg (fun z => z.2.2.2) hδ
      subst hp'; subst hσ'; subst hr
      exact (ih _ _).mp hrest
    · intro h
      refine ⟨M.step p σ, 0, ?_, (ih _ _).mpr h⟩
      simp only [dfaToZeroCN, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
      refine ⟨p, σ, ?_⟩
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))

/-- `dfaToZeroCN M` accepts the exact language of `M`. -/
theorem dfaToZeroCN_language {α Q : Type*} [Finite α] [Finite Q]
    (M : DFA α Q) : (dfaToZeroCN M).language = M.accepts := by
  classical
  ext w
  rw [CounterNet.mem_language_iff_runRel]
  change (∃ q₀ qₙ vₙ, q₀ ∈ (dfaToZeroCN M).init ∧ qₙ ∈ (dfaToZeroCN M).final ∧
    (dfaToZeroCN M).RunRel w (q₀, 0) (qₙ, vₙ)) ↔ M.evalFrom M.start w ∈ M.accept
  constructor
  · rintro ⟨q₀, qₙ, vₙ, hq₀, hqₙ, hrun⟩
    have hq₀' : q₀ = M.start := by simpa [dfaToZeroCN] using hq₀
    have hqₙ' : qₙ ∈ M.accept := by simpa [dfaToZeroCN] using hqₙ
    subst hq₀'
    have hev := (dfaToZeroCN_runRel_iff M w M.start qₙ 0 vₙ).mp hrun
    rwa [hev]
  · intro hacc
    refine ⟨M.start, M.evalFrom M.start w, 0, ?_, ?_, (dfaToZeroCN_runRel_iff M w _ _ _ _).mpr rfl⟩
    · simp [dfaToZeroCN]
    · simpa [dfaToZeroCN] using hacc

/-- Subset-construction DFA compiling any `0`-dimensional counter net `A` into a finite-state
deterministic automaton over `Finset Q`. -/
noncomputable def zeroCNToDFA {α Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) : DFA α (Finset Q) := by
  classical
  haveI : Fintype Q := Fintype.ofFinite Q
  exact
    { step := fun S σ => Finset.univ.filter fun q =>
        ∃ p ∈ S, (p, σ, (0 : Fin 0 → ℤ), q) ∈ A.trans
      start := A.init
      accept := {S | ∃ q ∈ S, q ∈ A.final} }

/-- Subset-construction invariant for `zeroCNToDFA A`. -/
theorem mem_zeroCNToDFA_evalFrom_iff {α Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) (S : Finset Q) (w : List α) (q : Q) :
    q ∈ (zeroCNToDFA A).evalFrom S w ↔ ∃ p ∈ S, A.RunRel w (p, 0) (q, 0) := by
  classical
  induction w generalizing S with
  | nil =>
    simp only [DFA.evalFrom_nil, CounterNet.runRel_nil_iff, Prod.mk.injEq, and_true]
    constructor
    · intro h; exact ⟨q, h, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact hp
  | cons σ w ih =>
    rw [DFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨r, hr, hrest⟩
      simp only [zeroCNToDFA, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨p, hp, hδ⟩
      refine ⟨p, hp, (CounterNet.runRel_cons_iff A σ w p 0 (q, 0)).mpr ⟨r, 0, ?_, hrest⟩⟩
      convert hδ using 1
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))
    · rintro ⟨p, hp, hrun⟩
      obtain ⟨r, x, hδ, hrest⟩ := (CounterNet.runRel_cons_iff A σ w p 0 (q, 0)).mp hrun
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx
      refine ⟨r, ?_, hrest⟩
      simp only [zeroCNToDFA, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨p, hp, ?_⟩
      convert hδ using 1
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))

/-- `zeroCNToDFA A` accepts the exact language of `A`. -/
theorem zeroCNToDFA_accepts {α Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) : (zeroCNToDFA A).accepts = A.language := by
  ext w
  change (∃ q ∈ (zeroCNToDFA A).evalFrom A.init w, q ∈ A.final) ↔ w ∈ A.language
  rw [CounterNet.mem_language_iff_runRel]
  constructor
  · rintro ⟨qₙ, hmem, hqₙ⟩
    obtain ⟨q₀, hq₀, hrun⟩ := (mem_zeroCNToDFA_evalFrom_iff A A.init w qₙ).mp hmem
    exact ⟨q₀, qₙ, 0, hq₀, hqₙ, hrun⟩
  · rintro ⟨q₀, qₙ, vₙ, hq₀, hqₙ, hrun⟩
    have hv : vₙ = 0 := Subsingleton.elim vₙ 0
    subst hv
    exact ⟨qₙ, (mem_zeroCNToDFA_evalFrom_iff A A.init w qₙ).mpr ⟨q₀, hq₀, hrun⟩, hqₙ⟩

/-- **Zero-Dimensional Counter Nets Equal Regular Languages (`CounterNetsWanted` Discharge):**
Over any finite alphabet `α`, a language `L : Language α` is regular if and only if it is accepted
by some `0`-dimensional counter net over a finite state space (Almagor et al., FoSSaCS 2024,
Remark 1). -/
theorem isRegular_iff_exists_zeroCN_language.{u, v} {α : Type u} [Finite α]
    (L : Language α) :
    L.IsRegular ↔
      ∃ (Q : Type v) (_ : Finite Q) (A : CounterNet α Q 0), A.language = L := by
  constructor
  · intro hreg
    obtain ⟨Q, hQ, M, hM⟩ := (Language.isRegular_iff.{u, v}).mp hreg
    exact ⟨Q, inferInstance, dfaToZeroCN M, by rw [dfaToZeroCN_language, hM]⟩
  · rintro ⟨Q, hQ, A, hA⟩
    have : Fintype Q := Fintype.ofFinite Q
    rw [Language.isRegular_iff.{u, v}]
    exact ⟨Finset Q, inferInstance, zeroCNToDFA A, by rw [zeroCNToDFA_accepts, hA]⟩

/-- Specialized equivalence `L.IsRegular ↔ InKCN 0 L ↔ InKDCN 0 L`. -/
theorem zeroCN_eq_regular_and_zeroDCN {α : Type*} [Finite α] (L : Language α) :
    (L.IsRegular ↔ InKCN 0 L) ∧ (L.IsRegular ↔ InKDCN 0 L) := by
  constructor
  · constructor
    · intro h
      obtain ⟨Q, hQ, M, hM⟩ := h
      exact ⟨Q, hQ, dfaToZeroCN M, by rw [dfaToZeroCN_language, hM]⟩
    · rintro ⟨Q, hQ, A, hA⟩
      exact (isRegular_iff_exists_zeroCN_language L).mpr ⟨Q, inferInstance, A, hA⟩
  · constructor
    · intro h
      obtain ⟨Q, hQ, M, hM⟩ := h
      exact ⟨Q, hQ, dfaToZeroCN M, dfaToZeroCN_isDeterministic M, by rw [dfaToZeroCN_language, hM]⟩
    · intro h
      exact (isRegular_iff_exists_zeroCN_language L).mpr
        (let ⟨Q, _, A, _, hA⟩ := h; ⟨Q, inferInstance, A, hA⟩)

end ZeroDim

/-! ## Section 3: Closure Properties and Deterministic Coordinate Decomposition -/

section ClosureAndDecomposition

/-- Pad a `k₁`-dimensional counter net with zero-effect dummy counters to dimension `k₂ ≥ k₁`. -/
noncomputable def CounterNet.padDim {α Q : Type*} {k₁ k₂ : ℕ} [Finite α] [Finite Q]
    (_hle : k₁ ≤ k₂) (A : CounterNet α Q k₁) : CounterNet α Q k₂ := by
  classical
  exact
    { init := A.init
      final := A.final
      trans := A.trans.image fun t =>
        (t.1, t.2.1, fun j : Fin k₂ => if hj : j.val < k₁ then t.2.2.1 ⟨j.val, hj⟩ else 0, t.2.2.2) }

/-- Padding dimension preserves determinism. -/
theorem CounterNet.padDim_isDeterministic {α Q : Type*} {k₁ k₂ : ℕ} [Finite α] [Finite Q]
    {hle : k₁ ≤ k₂} {A : CounterNet α Q k₁} (hdet : A.IsDeterministic) :
    (A.padDim hle).IsDeterministic := by
  classical
  refine ⟨hdet.1, ?_⟩
  intro p σ e₁ q₁ e₂ q₂ h₁ h₂
  simp only [CounterNet.padDim, Finset.mem_image] at h₁ h₂
  rcases h₁ with ⟨⟨p₁, σ₁, f₁, r₁⟩, ht₁, h₁⟩
  rcases h₂ with ⟨⟨p₂, σ₂, f₂, r₂⟩, ht₂, h₂⟩
  have hp₁ : p₁ = p := congrArg Prod.fst h₁
  have hσ₁ : σ₁ = σ := congrArg (fun x => x.2.1) h₁
  have he₁ : (fun j : Fin k₂ => if hj : j.val < k₁ then f₁ ⟨j.val, hj⟩ else 0) = e₁ :=
    congrArg (fun x => x.2.2.1) h₁
  have hr₁ : r₁ = q₁ := congrArg (fun x => x.2.2.2) h₁
  have hp₂ : p₂ = p := congrArg Prod.fst h₂
  have hσ₂ : σ₂ = σ := congrArg (fun x => x.2.1) h₂
  have he₂ : (fun j : Fin k₂ => if hj : j.val < k₁ then f₂ ⟨j.val, hj⟩ else 0) = e₂ :=
    congrArg (fun x => x.2.2.1) h₂
  have hr₂ : r₂ = q₂ := congrArg (fun x => x.2.2.2) h₂
  rcases hp₁ with rfl; rcases hσ₁ with rfl; rcases hr₁ with rfl
  rcases hp₂ with rfl; rcases hσ₂ with rfl; rcases hr₂ with rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hdet.2 _ _ f₁ _ f₂ _ ht₁ ht₂)
  exact Prod.ext (he₁.symm.trans he₂) rfl

/-- Restrict a counter vector `Fin k₂ → ℕ` to its first `k₁` coordinates. -/
def restrictVec {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (v : Fin k₂ → ℕ) : Fin k₁ → ℕ :=
  fun j => v (Fin.castLE hle j)

/-- Extend a counter vector `Fin k₁ → ℕ` by zeros to `Fin k₂ → ℕ`. -/
def extendVec {k₁ k₂ : ℕ} (v : Fin k₁ → ℕ) : Fin k₂ → ℕ :=
  fun j => if hj : j.val < k₁ then v ⟨j.val, hj⟩ else 0

/-- Run equivalence for `CounterNet.padDim`. -/
theorem CounterNet.padDim_runRel_iff {α Q : Type*} {k₁ k₂ : ℕ} [Finite α] [Finite Q]
    (hle : k₁ ≤ k₂) (A : CounterNet α Q k₁) (w : List α)
    (p q : Q) (u : Fin k₂ → ℕ) (v : Fin k₂ → ℕ) :
    (A.padDim hle).RunRel w (p, u) (q, v) ↔
      A.RunRel w (p, restrictVec hle u) (q, restrictVec hle v) ∧
      ∀ j : Fin k₂, ¬ j.val < k₁ → v j = u j := by
  classical
  induction w generalizing p u with
  | nil =>
    simp only [CounterNet.runRel_nil_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩
    · rintro ⟨⟨rfl, hres⟩, htail⟩
      refine ⟨rfl, ?_⟩
      funext j
      by_cases hj : j.val < k₁
      · exact congrFun hres ⟨j.val, hj⟩
      · exact (htail j hj).symm
  | cons σ w ih =>
    simp only [CounterNet.runRel_cons_iff]
    constructor
    · rintro ⟨r, x, hδ, hrest⟩
      simp only [CounterNet.padDim, Finset.mem_image] at hδ
      rcases hδ with ⟨⟨p', σ', f, r'⟩, ht, heq⟩
      have hp' : p' = p := congrArg Prod.fst heq
      have hσ' : σ' = σ := congrArg (fun z => z.2.1) heq
      have hf : (fun j : Fin k₂ => if hj : j.val < k₁ then f ⟨j.val, hj⟩ else 0) =
          CounterNet.vecDiff x u := congrArg (fun z => z.2.2.1) heq
      have hr' : r' = r := congrArg (fun z => z.2.2.2) heq
      rcases hp' with rfl; rcases hσ' with rfl; rcases hr' with rfl
      obtain ⟨hrest₁, htail₁⟩ := (ih r' x).mp hrest
      have hf' : f = CounterNet.vecDiff (restrictVec hle x) (restrictVec hle u) := by
        funext j
        have hj := congrFun hf (Fin.castLE hle j)
        simp only [Fin.val_castLE, j.isLt, dite_true, CounterNet.vecDiff, restrictVec] at hj ⊢
        exact hj
      subst hf'
      refine ⟨⟨r', restrictVec hle x, ht, hrest₁⟩, fun j hj => ?_⟩
      have hxj : x j = u j := by
        have hcon := congrFun hf j
        simp only [hj, dite_false, CounterNet.vecDiff] at hcon
        omega
      exact (htail₁ j hj).trans hxj
    · rintro ⟨⟨r, x₁, ht, hrest₁⟩, htail⟩
      let x : Fin k₂ → ℕ := fun j => if hj : j.val < k₁ then x₁ ⟨j.val, hj⟩ else u j
      refine ⟨r, x, ?_, (ih r x).mpr ⟨?_, ?_⟩⟩
      · simp only [CounterNet.padDim, Finset.mem_image]
        refine ⟨(p, σ, CounterNet.vecDiff x₁ (restrictVec hle u), r), ht, ?_⟩
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        funext j
        by_cases hj : j.val < k₁
        · simp [x, hj, CounterNet.vecDiff, restrictVec]
        · simp [x, hj, CounterNet.vecDiff]
      · convert hrest₁ using 2
        funext j
        simp [x, restrictVec]
      · intro j hj
        have hx : x j = u j := by simp [x, hj]
        rw [hx]
        exact htail j hj

/-- Padding dimension preserves accepted language. -/
theorem CounterNet.padDim_language {α Q : Type*} {k₁ k₂ : ℕ} [Finite α] [Finite Q]
    (hle : k₁ ≤ k₂) (A : CounterNet α Q k₁) :
    (A.padDim hle).language = A.language := by
  ext w
  rw [CounterNet.mem_language_iff_runRel, CounterNet.mem_language_iff_runRel]
  constructor
  · rintro ⟨q₀, qₙ, vₙ, hq₀, hqₙ, hrun⟩
    obtain ⟨hrun₁, _⟩ := (CounterNet.padDim_runRel_iff hle A w q₀ qₙ 0 vₙ).mp hrun
    exact ⟨q₀, qₙ, restrictVec hle vₙ, hq₀, hqₙ, hrun₁⟩
  · rintro ⟨q₀, qₙ, vₙ, hq₀, hqₙ, hrun⟩
    refine ⟨q₀, qₙ, extendVec vₙ, hq₀, hqₙ,
      (CounterNet.padDim_runRel_iff hle A w q₀ qₙ 0 (extendVec vₙ)).mpr ⟨?_, ?_⟩⟩
    · have h0 : restrictVec hle (0 : Fin k₂ → ℕ) = 0 := rfl
      have hv : restrictVec hle (extendVec vₙ) = vₙ := by
        funext j; simp [restrictVec, extendVec, j.isLt]
      rw [h0, hv]
      exact hrun
    · intro j hj
      simp [extendVec, hj]

/-- Dimension monotonicity of `InKCN`. -/
theorem inKCN_mono {α : Type*} [Finite α] {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {L : Language α}
    (h : InKCN k₁ L) : InKCN k₂ L := by
  rcases h with ⟨Q, hQ, A, rfl⟩
  exact ⟨Q, hQ, A.padDim hle, A.padDim_language hle⟩

/-- Dimension monotonicity of `InKDCN`. -/
theorem inKDCN_mono {α : Type*} [Finite α] {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {L : Language α}
    (h : InKDCN k₁ L) : InKDCN k₂ L := by
  rcases h with ⟨Q, hQ, A, hdet, rfl⟩
  exact ⟨Q, hQ, A.padDim hle, A.padDim_isDeterministic hdet, A.padDim_language hle⟩

/-- Disjoint-union counter net accepting `A₁.language ∪ A₂.language` in the same dimension `k`. -/
noncomputable def CounterNet.union {α Q₁ Q₂ : Type*} {k : ℕ} [Finite α] [Finite Q₁] [Finite Q₂]
    (A₁ : CounterNet α Q₁ k) (A₂ : CounterNet α Q₂ k) : CounterNet α (Q₁ ⊕ Q₂) k := by
  classical
  exact
    { init := A₁.init.image Sum.inl ∪ A₂.init.image Sum.inr
      final := A₁.final.image Sum.inl ∪ A₂.final.image Sum.inr
      trans := A₁.trans.image (fun t => (Sum.inl t.1, t.2.1, t.2.2.1, Sum.inl t.2.2.2)) ∪
               A₂.trans.image (fun t => (Sum.inr t.1, t.2.1, t.2.2.1, Sum.inr t.2.2.2)) }

/-- Left-branch runs of `A₁.union A₂` stay in `Q₁` and match `A₁`. -/
theorem CounterNet.union_runRel_inl {α Q₁ Q₂ : Type*} {k : ℕ} [Finite α] [Finite Q₁] [Finite Q₂]
    (A₁ : CounterNet α Q₁ k) (A₂ : CounterNet α Q₂ k) (w : List α)
    (p : Q₁) (u : Fin k → ℕ) (cₙ : (Q₁ ⊕ Q₂) × (Fin k → ℕ)) :
    (A₁.union A₂).RunRel w (Sum.inl p, u) cₙ ↔
      ∃ q : Q₁, cₙ.1 = Sum.inl q ∧ A₁.RunRel w (p, u) (q, cₙ.2) := by
  classical
  induction w generalizing p u with
  | nil =>
    rcases cₙ with ⟨qₙ, vₙ⟩
    simp only [CounterNet.runRel_nil_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨p, h1.symm, rfl, h2⟩
    · rintro ⟨q, h1, rfl, h2⟩
      exact ⟨h1.symm, h2⟩
  | cons σ w ih =>
    simp only [CounterNet.runRel_cons_iff]
    constructor
    · rintro ⟨r, x, hδ, hrest⟩
      simp only [CounterNet.union, Finset.mem_union, Finset.mem_image] at hδ
      rcases hδ with ⟨⟨p', σ', e, r'⟩, ht, heq⟩ | ⟨⟨p', σ', e, r'⟩, _, heq⟩
      · have hp' : p' = p := Sum.inl.inj (congrArg Prod.fst heq)
        have hσ' : σ' = σ := congrArg (fun z => z.2.1) heq
        have he : e = CounterNet.vecDiff x u := congrArg (fun z => z.2.2.1) heq
        have hr : Sum.inl r' = r := congrArg (fun z => z.2.2.2) heq
        subst hp'; subst hσ'; subst he; subst hr
        obtain ⟨q, hq, hrest₁⟩ := (ih r' x).mp hrest
        exact ⟨q, hq, r', x, ht, hrest₁⟩
      · exact absurd (congrArg Prod.fst heq) (by simp)
    · rintro ⟨q, hq, r, x, ht, hrest₁⟩
      refine ⟨Sum.inl r, x, ?_, (ih r x).mpr ⟨q, hq, hrest₁⟩⟩
      simp only [CounterNet.union, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨(p, σ, CounterNet.vecDiff x u, r), ht, rfl⟩

/-- Right-branch runs of `A₁.union A₂` stay in `Q₂` and match `A₂`. -/
theorem CounterNet.union_runRel_inr {α Q₁ Q₂ : Type*} {k : ℕ} [Finite α] [Finite Q₁] [Finite Q₂]
    (A₁ : CounterNet α Q₁ k) (A₂ : CounterNet α Q₂ k) (w : List α)
    (p : Q₂) (u : Fin k → ℕ) (cₙ : (Q₁ ⊕ Q₂) × (Fin k → ℕ)) :
    (A₁.union A₂).RunRel w (Sum.inr p, u) cₙ ↔
      ∃ q : Q₂, cₙ.1 = Sum.inr q ∧ A₂.RunRel w (p, u) (q, cₙ.2) := by
  classical
  induction w generalizing p u with
  | nil =>
    rcases cₙ with ⟨qₙ, vₙ⟩
    simp only [CounterNet.runRel_nil_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨p, h1.symm, rfl, h2⟩
    · rintro ⟨q, h1, rfl, h2⟩
      exact ⟨h1.symm, h2⟩
  | cons σ w ih =>
    simp only [CounterNet.runRel_cons_iff]
    constructor
    · rintro ⟨r, x, hδ, hrest⟩
      simp only [CounterNet.union, Finset.mem_union, Finset.mem_image] at hδ
      rcases hδ with ⟨⟨p', σ', e, r'⟩, _, heq⟩ | ⟨⟨p', σ', e, r'⟩, ht, heq⟩
      · exact absurd (congrArg Prod.fst heq) (by simp)
      · have hp' : p' = p := Sum.inr.inj (congrArg Prod.fst heq)
        have hσ' : σ' = σ := congrArg (fun z => z.2.1) heq
        have he : e = CounterNet.vecDiff x u := congrArg (fun z => z.2.2.1) heq
        have hr : Sum.inr r' = r := congrArg (fun z => z.2.2.2) heq
        subst hp'; subst hσ'; subst he; subst hr
        obtain ⟨q, hq, hrest₂⟩ := (ih r' x).mp hrest
        exact ⟨q, hq, r', x, ht, hrest₂⟩
    · rintro ⟨q, hq, r, x, ht, hrest₂⟩
      refine ⟨Sum.inr r, x, ?_, (ih r x).mpr ⟨q, hq, hrest₂⟩⟩
      simp only [CounterNet.union, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨(p, σ, CounterNet.vecDiff x u, r), ht, rfl⟩

/-- `A₁.union A₂` accepts `A₁.language + A₂.language` (language union). -/
theorem CounterNet.union_language {α Q₁ Q₂ : Type*} {k : ℕ} [Finite α] [Finite Q₁] [Finite Q₂]
    (A₁ : CounterNet α Q₁ k) (A₂ : CounterNet α Q₂ k) :
    (A₁.union A₂).language = A₁.language + A₂.language := by
  classical
  ext w
  rw [Language.mem_add]
  simp only [CounterNet.mem_language_iff_runRel]
  constructor
  · rintro ⟨q₀, qₙ, vₙ, hq₀, hqₙ, hrun⟩
    simp only [CounterNet.union, Finset.mem_union, Finset.mem_image] at hq₀ hqₙ
    rcases hq₀ with ⟨p₀, hp₀, rfl⟩ | ⟨p₀, hp₀, rfl⟩
    · obtain ⟨q, hq, hrun₁⟩ := (CounterNet.union_runRel_inl A₁ A₂ w p₀ 0 (qₙ, vₙ)).mp hrun
      subst hq
      rcases hqₙ with ⟨q', hq', hqq⟩ | ⟨q', _, hqq⟩
      · have hqeq : q' = q := Sum.inl.inj hqq
        subst hqeq
        exact Or.inl ⟨p₀, q', vₙ, hp₀, hq', hrun₁⟩
      · exact absurd hqq (by simp)
    · obtain ⟨q, hq, hrun₂⟩ := (CounterNet.union_runRel_inr A₁ A₂ w p₀ 0 (qₙ, vₙ)).mp hrun
      subst hq
      rcases hqₙ with ⟨q', _, hqq⟩ | ⟨q', hq', hqq⟩
      · exact absurd hqq (by simp)
      · have hqeq : q' = q := Sum.inr.inj hqq
        subst hqeq
        exact Or.inr ⟨p₀, q', vₙ, hp₀, hq', hrun₂⟩
  · rintro (⟨p₀, pₙ, vₙ, hp₀, hpₙ, hrun₁⟩ | ⟨p₀, pₙ, vₙ, hp₀, hpₙ, hrun₂⟩)
    · refine ⟨Sum.inl p₀, Sum.inl pₙ, vₙ, ?_, ?_,
        (CounterNet.union_runRel_inl A₁ A₂ w p₀ 0 (Sum.inl pₙ, vₙ)).mpr ⟨pₙ, rfl, hrun₁⟩⟩
      · simp [CounterNet.union, hp₀]
      · simp [CounterNet.union, hpₙ]
    · refine ⟨Sum.inr p₀, Sum.inr pₙ, vₙ, ?_, ?_,
        (CounterNet.union_runRel_inr A₁ A₂ w p₀ 0 (Sum.inr pₙ, vₙ)).mpr ⟨pₙ, rfl, hrun₂⟩⟩
      · simp [CounterNet.union, hp₀]
      · simp [CounterNet.union, hpₙ]

/-- `k`-CN languages are closed under binary union (`+`) without increasing dimension. -/
theorem inKCN_union {α : Type*} [Finite α] {k : ℕ} {L₁ L₂ : Language α}
    (h₁ : InKCN k L₁) (h₂ : InKCN k L₂) : InKCN k (L₁ + L₂) := by
  rcases h₁ with ⟨Q₁, hQ₁, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, A₂, rfl⟩
  exact ⟨Q₁ ⊕ Q₂, inferInstance, A₁.union A₂, A₁.union_language A₂⟩

/-- Product counter net accepting `A₁.language ∩ A₂.language` in dimension `k₁ + k₂`. -/
noncomputable def CounterNet.prod {α Q₁ Q₂ : Type*} {k₁ k₂ : ℕ}
    [Finite α] [Finite Q₁] [Finite Q₂]
    (A₁ : CounterNet α Q₁ k₁) (A₂ : CounterNet α Q₂ k₂) :
    CounterNet α (Q₁ × Q₂) (k₁ + k₂) := by
  classical
  exact
    { init := A₁.init ×ˢ A₂.init
      final := A₁.final ×ˢ A₂.final
      trans := ((A₁.trans ×ˢ A₂.trans).filter fun p => p.1.2.1 = p.2.2.1).image fun p =>
        ((p.1.1, p.2.1), p.1.2.1, Fin.append p.1.2.2.1 p.2.2.2.1, (p.1.2.2.2, p.2.2.2.2)) }

/-- Left projection of a concatenated counter vector `Fin (k₁ + k₂) → ℕ`. -/
def leftVec {k₁ k₂ : ℕ} (v : Fin (k₁ + k₂) → ℕ) : Fin k₁ → ℕ :=
  fun i => v (Fin.castAdd k₂ i)

/-- Right projection of a concatenated counter vector `Fin (k₁ + k₂) → ℕ`. -/
def rightVec {k₁ k₂ : ℕ} (v : Fin (k₁ + k₂) → ℕ) : Fin k₂ → ℕ :=
  fun j => v (Fin.natAdd k₁ j)

/-- `vecDiff` commutes with `Fin.append` / `leftVec` / `rightVec`. -/
theorem vecDiff_append {k₁ k₂ : ℕ} (v u : Fin (k₁ + k₂) → ℕ) :
    CounterNet.vecDiff v u =
      Fin.append (CounterNet.vecDiff (leftVec v) (leftVec u))
                 (CounterNet.vecDiff (rightVec v) (rightVec u)) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro a
    simp [CounterNet.vecDiff, leftVec, Fin.append_left]
  · intro b
    simp [CounterNet.vecDiff, rightVec, Fin.append_right]

/-- Run relation of `A₁.prod A₂` decomposes into independent runs of `A₁` and `A₂`. -/
theorem CounterNet.prod_runRel_iff {α Q₁ Q₂ : Type*} {k₁ k₂ : ℕ}
    [Finite α] [Finite Q₁] [Finite Q₂]
    (A₁ : CounterNet α Q₁ k₁) (A₂ : CounterNet α Q₂ k₂) (w : List α)
    (p₁ q₁ : Q₁) (p₂ q₂ : Q₂) (u v : Fin (k₁ + k₂) → ℕ) :
    (A₁.prod A₂).RunRel w ((p₁, p₂), u) ((q₁, q₂), v) ↔
      A₁.RunRel w (p₁, leftVec u) (q₁, leftVec v) ∧
      A₂.RunRel w (p₂, rightVec u) (q₂, rightVec v) := by
  classical
  induction w generalizing p₁ p₂ u with
  | nil =>
    simp only [CounterNet.runRel_nil_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨rfl, hl⟩, ⟨rfl, hr⟩⟩
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro a; exact congrFun hl a
      · intro b; exact congrFun hr b
  | cons σ w ih =>
    simp only [CounterNet.runRel_cons_iff]
    constructor
    · rintro ⟨⟨r₁, r₂⟩, x, hδ, hrest⟩
      simp only [CounterNet.prod, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hδ
      rcases hδ with ⟨⟨⟨p₁', σ₁, e₁, r₁'⟩, ⟨p₂', σ₂, e₂, r₂'⟩⟩, ⟨⟨ht₁, ht₂⟩, hσeq⟩, heq⟩
      have hp₁ : p₁' = p₁ := congrArg (fun z => z.1.1) heq
      have hp₂ : p₂' = p₂ := congrArg (fun z => z.1.2) heq
      have hσ₁ : σ₁ = σ := congrArg (fun z => z.2.1) heq
      have hσ₂ : σ₂ = σ := hσeq.symm.trans hσ₁
      have he : Fin.append e₁ e₂ = CounterNet.vecDiff x u := congrArg (fun z => z.2.2.1) heq
      have hr₁ : r₁' = r₁ := congrArg (fun z => z.2.2.2.1) heq
      have hr₂ : r₂' = r₂ := congrArg (fun z => z.2.2.2.2) heq
      rcases hp₁ with rfl; rcases hp₂ with rfl; rcases hσ₁ with rfl
      rcases hσ₂ with rfl; rcases hr₁ with rfl; rcases hr₂ with rfl
      have he₁ : e₁ = CounterNet.vecDiff (leftVec x) (leftVec u) := by
        funext a
        have h := congrFun he (Fin.castAdd k₂ a)
        simpa [Fin.append_left, CounterNet.vecDiff, leftVec] using h
      have he₂ : e₂ = CounterNet.vecDiff (rightVec x) (rightVec u) := by
        funext b
        have h := congrFun he (Fin.natAdd k₁ b)
        simpa [Fin.append_right, CounterNet.vecDiff, rightVec] using h
      subst he₁; subst he₂
      obtain ⟨h1, h2⟩ := (ih r₁' r₂' x).mp hrest
      exact ⟨⟨r₁', leftVec x, ht₁, h1⟩, ⟨r₂', rightVec x, ht₂, h2⟩⟩
    · rintro ⟨⟨r₁, x₁, ht₁, h1⟩, ⟨r₂, x₂, ht₂, h2⟩⟩
      let x : Fin (k₁ + k₂) → ℕ := Fin.append x₁ x₂
      have hlx : leftVec x = x₁ := by funext a; simp [x, leftVec, Fin.append_left]
      have hrx : rightVec x = x₂ := by funext b; simp [x, rightVec, Fin.append_right]
      refine ⟨(r₁, r₂), x, ?_, (ih r₁ r₂ x).mpr ⟨by rwa [hlx], by rwa [hrx]⟩⟩
      simp only [CounterNet.prod, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      refine ⟨((p₁, σ, CounterNet.vecDiff x₁ (leftVec u), r₁),
               (p₂, σ, CounterNet.vecDiff x₂ (rightVec u), r₂)),
              ⟨⟨ht₁, ht₂⟩, rfl⟩, ?_⟩
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      rw [vecDiff_append x u, hlx, hrx]

/-- `A₁.prod A₂` accepts `A₁.language ⊓ A₂.language` (language intersection). -/
theorem CounterNet.prod_language {α Q₁ Q₂ : Type*} {k₁ k₂ : ℕ}
    [Finite α] [Finite Q₁] [Finite Q₂]
    (A₁ : CounterNet α Q₁ k₁) (A₂ : CounterNet α Q₂ k₂) :
    (A₁.prod A₂).language = A₁.language ⊓ A₂.language := by
  classical
  ext w
  rw [Language.mem_inf]
  simp only [CounterNet.mem_language_iff_runRel]
  constructor
  · rintro ⟨⟨q₀₁, q₀₂⟩, ⟨qₙ₁, qₙ₂⟩, vₙ, hq₀, hqₙ, hrun⟩
    simp only [CounterNet.prod, Finset.mem_product] at hq₀ hqₙ
    obtain ⟨h1, h2⟩ := (CounterNet.prod_runRel_iff A₁ A₂ w q₀₁ qₙ₁ q₀₂ qₙ₂ 0 vₙ).mp hrun
    exact ⟨⟨q₀₁, qₙ₁, leftVec vₙ, hq₀.1, hqₙ.1, h1⟩,
           ⟨q₀₂, qₙ₂, rightVec vₙ, hq₀.2, hqₙ.2, h2⟩⟩
  · rintro ⟨⟨q₀₁, qₙ₁, v₁, hq₀₁, hqₙ₁, h1⟩, ⟨q₀₂, qₙ₂, v₂, hq₀₂, hqₙ₂, h2⟩⟩
    refine ⟨(q₀₁, q₀₂), (qₙ₁, qₙ₂), Fin.append v₁ v₂,
      by simp [CounterNet.prod, hq₀₁, hq₀₂], by simp [CounterNet.prod, hqₙ₁, hqₙ₂], ?_⟩
    rw [CounterNet.prod_runRel_iff]
    have hl : leftVec (Fin.append v₁ v₂) = v₁ := by funext a; simp [leftVec, Fin.append_left]
    have hr : rightVec (Fin.append v₁ v₂) = v₂ := by funext b; simp [rightVec, Fin.append_right]
    rw [hl, hr]
    exact ⟨h1, h2⟩

/-- Product preserves determinism (`k₁-DCN ∩ k₂-DCN ⊆ (k₁ + k₂)-DCN`). -/
theorem CounterNet.prod_isDeterministic {α Q₁ Q₂ : Type*} {k₁ k₂ : ℕ}
    [Finite α] [Finite Q₁] [Finite Q₂]
    {A₁ : CounterNet α Q₁ k₁} {A₂ : CounterNet α Q₂ k₂}
    (hd₁ : A₁.IsDeterministic) (hd₂ : A₂.IsDeterministic) :
    (A₁.prod A₂).IsDeterministic := by
  classical
  refine ⟨by simp [CounterNet.prod, hd₁.1, hd₂.1], ?_⟩
  intro ⟨p₁, p₂⟩ σ e₁ ⟨q₁, q₂⟩ e₂ ⟨r₁, r₂⟩ h₁ h₂
  simp only [CounterNet.prod, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h₁ h₂
  rcases h₁ with ⟨⟨⟨a₁, σ₁, f₁, b₁⟩, ⟨a₂, σ₂, f₂, b₂⟩⟩, ⟨⟨ht₁, ht₂⟩, hσ₁₂⟩, heq₁⟩
  rcases h₂ with ⟨⟨⟨c₁, τ₁, g₁, d₁⟩, ⟨c₂, τ₂, g₂, d₂⟩⟩, ⟨⟨hu₁, hu₂⟩, hτ₁₂⟩, heq₂⟩
  have ha₁ : a₁ = p₁ := congrArg (fun z => z.1.1) heq₁
  have ha₂ : a₂ = p₂ := congrArg (fun z => z.1.2) heq₁
  have hσ₁ : σ₁ = σ := congrArg (fun z => z.2.1) heq₁
  have hσ₂ : σ₂ = σ := hσ₁₂.symm.trans hσ₁
  have hf : Fin.append f₁ f₂ = e₁ := congrArg (fun z => z.2.2.1) heq₁
  have hb₁ : b₁ = q₁ := congrArg (fun z => z.2.2.2.1) heq₁
  have hb₂ : b₂ = q₂ := congrArg (fun z => z.2.2.2.2) heq₁
  have hc₁ : c₁ = p₁ := congrArg (fun z => z.1.1) heq₂
  have hc₂ : c₂ = p₂ := congrArg (fun z => z.1.2) heq₂
  have hτ₁ : τ₁ = σ := congrArg (fun z => z.2.1) heq₂
  have hτ₂ : τ₂ = σ := hτ₁₂.symm.trans hτ₁
  have hg : Fin.append g₁ g₂ = e₂ := congrArg (fun z => z.2.2.1) heq₂
  have hd₁' : d₁ = r₁ := congrArg (fun z => z.2.2.2.1) heq₂
  have hd₂' : d₂ = r₂ := congrArg (fun z => z.2.2.2.2) heq₂
  rcases ha₁ with rfl; rcases ha₂ with rfl; rcases hσ₁ with rfl
  rcases hσ₂ with rfl; rcases hb₁ with rfl; rcases hb₂ with rfl
  rcases hc₁ with rfl; rcases hc₂ with rfl; rcases hτ₁ with rfl
  rcases hτ₂ with rfl; rcases hd₁' with rfl; rcases hd₂' with rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd₁.2 _ _ f₁ _ g₁ _ ht₁ hu₁)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd₂.2 _ _ f₂ _ g₂ _ ht₂ hu₂)
  exact Prod.ext (hf.symm.trans hg) rfl

/-- Intersection of a `k₁`-CN language and a `k₂`-CN language lies in `(k₁ + k₂)`-CN. -/
theorem inKCN_inter_add {α : Type*} [Finite α] {k₁ k₂ : ℕ} {L₁ L₂ : Language α}
    (h₁ : InKCN k₁ L₁) (h₂ : InKCN k₂ L₂) : InKCN (k₁ + k₂) (L₁ ⊓ L₂) := by
  rcases h₁ with ⟨Q₁, hQ₁, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, A₂, rfl⟩
  exact ⟨Q₁ × Q₂, inferInstance, A₁.prod A₂, A₁.prod_language A₂⟩

/-- Intersection of a `k₁`-DCN language and a `k₂`-DCN language lies in `(k₁ + k₂)`-DCN. -/
theorem inKDCN_inter_add {α : Type*} [Finite α] {k₁ k₂ : ℕ} {L₁ L₂ : Language α}
    (h₁ : InKDCN k₁ L₁) (h₂ : InKDCN k₂ L₂) : InKDCN (k₁ + k₂) (L₁ ⊓ L₂) := by
  rcases h₁ with ⟨Q₁, hQ₁, A₁, hd₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, A₂, hd₂, rfl⟩
  exact ⟨Q₁ × Q₂, inferInstance, A₁.prod A₂, CounterNet.prod_isDeterministic hd₁ hd₂,
    A₁.prod_language A₂⟩

/-- Project a `k`-dimensional counter net onto a single counter coordinate `j : Fin k`, yielding
a `1`-dimensional counter net with the same state space. -/
noncomputable def CounterNet.projCoord {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) (j : Fin k) : CounterNet α Q 1 := by
  classical
  exact
    { init := A.init
      final := A.final
      trans := A.trans.image fun t => (t.1, t.2.1, fun _ => t.2.2.1 j, t.2.2.2) }

/-- Projection of a `k`-DCN onto coordinate `j` is a `1`-DCN. -/
theorem CounterNet.projCoord_isDeterministic {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} (hdet : A.IsDeterministic) (j : Fin k) :
    (A.projCoord j).IsDeterministic := by
  classical
  refine ⟨hdet.1, ?_⟩
  intro p σ e₁ q₁ e₂ q₂ h₁ h₂
  simp only [CounterNet.projCoord, Finset.mem_image] at h₁ h₂
  rcases h₁ with ⟨⟨p₁, σ₁, f₁, r₁⟩, ht₁, h₁⟩
  rcases h₂ with ⟨⟨p₂, σ₂, f₂, r₂⟩, ht₂, h₂⟩
  have hp₁ : p₁ = p := congrArg Prod.fst h₁
  have hσ₁ : σ₁ = σ := congrArg (fun x => x.2.1) h₁
  have he₁ : (fun _ : Fin 1 => f₁ j) = e₁ := congrArg (fun x => x.2.2.1) h₁
  have hr₁ : r₁ = q₁ := congrArg (fun x => x.2.2.2) h₁
  have hp₂ : p₂ = p := congrArg Prod.fst h₂
  have hσ₂ : σ₂ = σ := congrArg (fun x => x.2.1) h₂
  have he₂ : (fun _ : Fin 1 => f₂ j) = e₂ := congrArg (fun x => x.2.2.1) h₂
  have hr₂ : r₂ = q₂ := congrArg (fun x => x.2.2.2) h₂
  rcases hp₁ with rfl; rcases hσ₁ with rfl; rcases hr₁ with rfl
  rcases hp₂ with rfl; rcases hσ₂ with rfl; rcases hr₂ with rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hdet.2 _ _ f₁ _ f₂ _ ht₁ ht₂)
  exact Prod.ext (he₁.symm.trans he₂) rfl

/-- Forward projection of a `k`-CN run onto coordinate `j`. -/
theorem CounterNet.runRel_projCoord {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} {w : List α} {p q : Q} {u v : Fin k → ℕ}
    (h : A.RunRel w (p, u) (q, v)) (j : Fin k) :
    (A.projCoord j).RunRel w (p, fun _ => u j) (q, fun _ => v j) := by
  classical
  induction w generalizing p u with
  | nil =>
    rw [CounterNet.runRel_nil_iff] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  | cons σ w ih =>
    obtain ⟨r, x, hδ, hrest⟩ := (CounterNet.runRel_cons_iff A σ w p u (q, v)).mp h
    rw [CounterNet.runRel_cons_iff]
    refine ⟨r, fun _ => x j, ?_, ih hrest⟩
    simp only [CounterNet.projCoord, Finset.mem_image]
    exact ⟨(p, σ, CounterNet.vecDiff x u, r), hδ, rfl⟩

/-- Reassembly of runs for a deterministic `k`-CN (`k ≥ 1`) from its `k` coordinate projections. -/
theorem CounterNet.runRel_of_forall_projCoord {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    {A : CounterNet α Q k} (hk : 0 < k) (hdet : A.IsDeterministic) (w : List α)
    (p : Q) (u : Fin k → ℕ)
    (hproj : ∀ j : Fin k, ∃ (q_j : Q) (v_j : Fin 1 → ℕ),
      (A.projCoord j).RunRel w (p, fun _ => u j) (q_j, v_j)) :
    ∃ (q : Q) (v : Fin k → ℕ), A.RunRel w (p, u) (q, v) ∧
      ∀ j : Fin k, ∀ q_j v_j,
        (A.projCoord j).RunRel w (p, fun _ => u j) (q_j, v_j) → q_j = q ∧ v_j 0 = v j := by
  classical
  induction w generalizing p u with
  | nil =>
    refine ⟨p, u, (CounterNet.runRel_nil_iff A _ _).mpr rfl, ?_⟩
    intro j q_j v_j hr
    rw [CounterNet.runRel_nil_iff] at hr
    obtain ⟨rfl, hv⟩ := Prod.mk.inj hr
    exact ⟨rfl, congrFun hv.symm 0⟩
  | cons σ w ih =>
    let j₀ : Fin k := ⟨0, hk⟩
    obtain ⟨q₀, v₀, hr₀⟩ := hproj j₀
    obtain ⟨r₀, x₀, hδ₀, _⟩ := (CounterNet.runRel_cons_iff (A.projCoord j₀) σ w p _ _).mp hr₀
    simp only [CounterNet.projCoord, Finset.mem_image] at hδ₀
    rcases hδ₀ with ⟨⟨p', σ', e, r'⟩, ht, heq⟩
    have hp' : p' = p := congrArg Prod.fst heq
    have hσ' : σ' = σ := congrArg (fun z => z.2.1) heq
    rcases hp' with rfl; rcases hσ' with rfl
    have hstep_coord : ∀ j : Fin k, ∃ xj : ℕ, (xj : ℤ) - (u j : ℤ) = e j ∧
        ∃ q_j v_j, (A.projCoord j).RunRel w (r', fun _ => xj) (q_j, v_j) := by
      intro j
      obtain ⟨q_j, v_j, hr_j⟩ := hproj j
      obtain ⟨r_j, x_j, hδ_j, hrest_j⟩ :=
        (CounterNet.runRel_cons_iff (A.projCoord j) σ' w p' _ _).mp hr_j
      simp only [CounterNet.projCoord, Finset.mem_image] at hδ_j
      rcases hδ_j with ⟨⟨p₂, σ₂, e₂, r₂⟩, ht₂, heq₂⟩
      have hp₂ : p₂ = p' := congrArg Prod.fst heq₂
      have hσ₂ : σ₂ = σ' := congrArg (fun z => z.2.1) heq₂
      have he₂ : (fun _ : Fin 1 => e₂ j) = CounterNet.vecDiff x_j (fun _ => u j) :=
        congrArg (fun z => z.2.2.1) heq₂
      have hr₂ : r₂ = r_j := congrArg (fun z => z.2.2.2) heq₂
      rcases hp₂ with rfl; rcases hσ₂ with rfl; rcases hr₂ with rfl
      obtain ⟨he_eq, hr_eq⟩ := Prod.mk.inj (hdet.2 _ _ e r' e₂ r₂ ht ht₂)
      rcases he_eq with rfl; rcases hr_eq with rfl
      refine ⟨x_j 0, ?_, q_j, v_j, ?_⟩
      · have h0 := congrFun he₂.symm 0
        simpa [CounterNet.vecDiff] using h0
      · convert hrest_j using 2
        funext a; fin_cases a; rfl
    choose x hx_diff hx_rest using hstep_coord
    have hx_vec : CounterNet.vecDiff x u = e := by
      funext j
      exact hx_diff j
    obtain ⟨q, v, hrun_w, huniq_w⟩ := ih r' x hx_rest
    refine ⟨q, v, (CounterNet.runRel_cons_iff A σ' w p' u (q, v)).mpr ⟨r', x, by rwa [hx_vec], hrun_w⟩, ?_⟩
    intro j q_j v_j hr_j
    have hproj_step : (A.projCoord j).RunRel (σ' :: w) (p', fun _ => u j) (q, fun _ => v j) :=
      CounterNet.runRel_projCoord
        ((CounterNet.runRel_cons_iff A σ' w p' u (q, v)).mpr ⟨r', x, by rwa [hx_vec], hrun_w⟩) j
    have heq_cfg := CounterNet.runRel_unique_of_isDeterministic
      (CounterNet.projCoord_isDeterministic hdet j) hr_j hproj_step
    obtain ⟨hq_eq, hv_eq⟩ := Prod.mk.inj heq_cfg
    exact ⟨hq_eq, congrFun hv_eq 0⟩

/-- Membership in an indexed intersection `⨅ i, Ls i` of languages. -/
theorem mem_iInf_language {α : Type*} {ι : Sort*} {Ls : ι → Language α} {w : List α} :
    w ∈ (⨅ i, Ls i) ↔ ∀ i, w ∈ Ls i :=
  Set.mem_iInter

/-- **Deterministic Decomposition Theorem (`kdcn_eq_iInter_oneDCN`):**
Every deterministic `k`-counter net (`k ≥ 1`) accepts the exact finite intersection of its `k`
deterministic `1`-counter coordinate projections. -/
theorem kdcn_eq_iInter_oneDCN {α Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (hk : 0 < k) {A : CounterNet α Q k} (hdet : A.IsDeterministic) :
    A.language = ⨅ j : Fin k, (A.projCoord j).language := by
  ext w
  rw [mem_iInf_language]
  constructor
  · intro hw j
    rw [CounterNet.mem_language_iff_runRel] at hw ⊢
    obtain ⟨q₀, qₙ, vₙ, hq₀, hqₙ, hrun⟩ := hw
    exact ⟨q₀, qₙ, fun _ => vₙ j, hq₀, hqₙ, CounterNet.runRel_projCoord hrun j⟩
  · intro hall
    obtain ⟨q₀, hinit⟩ := Finset.card_eq_one.mp hdet.1
    have hq₀_mem : q₀ ∈ A.init := by rw [hinit]; simp
    have hproj : ∀ j : Fin k, ∃ (q_j : Q) (v_j : Fin 1 → ℕ),
        (A.projCoord j).RunRel w (q₀, fun _ => (0 : Fin k → ℕ) j) (q_j, v_j) := by
      intro j
      obtain ⟨p₀, q_j, v_j, hp₀, _, hrun_j⟩ :=
        (CounterNet.mem_language_iff_runRel (A.projCoord j) w).mp (hall j)
      have hp₀_eq : p₀ = q₀ := by
        have : p₀ ∈ A.init := hp₀
        rw [hinit] at this
        exact Finset.mem_singleton.mp this
      subst hp₀_eq
      exact ⟨q_j, v_j, hrun_j⟩
    obtain ⟨qₙ, vₙ, hrun, huniq⟩ := CounterNet.runRel_of_forall_projCoord hk hdet w q₀ 0 hproj
    let j₀ : Fin k := ⟨0, hk⟩
    obtain ⟨p₀, q_j₀, v_j₀, hp₀, hq_j₀_fin, hrun_j₀⟩ :=
      (CounterNet.mem_language_iff_runRel (A.projCoord j₀) w).mp (hall j₀)
    have hp₀_eq : p₀ = q₀ := by
      have : p₀ ∈ A.init := hp₀
      rw [hinit] at this
      exact Finset.mem_singleton.mp this
    rcases hp₀_eq with rfl
    have hq_eq : q_j₀ = qₙ := (huniq j₀ q_j₀ v_j₀ hrun_j₀).1
    rcases hq_eq with rfl
    exact (CounterNet.mem_language_iff_runRel A w).mpr ⟨p₀, q_j₀, vₙ, hp₀, hq_j₀_fin, hrun⟩

end ClosureAndDecomposition

/-! ## Section 4: Strict Infinite Dimension Hierarchy (`0-CN = Reg ⊊ 1-CN ⊊ 2-CN ⊊ ...`) -/

section DimensionHierarchy

/-- Alphabet for the `k`-dimensional separating language: `k` increment symbols `(i, false)` and
`k` decrement symbols `(i, true)`. -/
abbrev DimSepAlpha (k : ℕ) := Fin k × Bool

/-- Build the word `a_0^{x 0} a_1^{x 1} ... a_{k-1}^{x (k-1)}` (when `b = false`) or
`b_0^{x 0} ... b_{k-1}^{x (k-1)}` (when `b = true`). -/
def blockWord {k : ℕ} (b : Bool) (x : Fin k → ℕ) : List (DimSepAlpha k) :=
  (List.finRange k).flatMap fun i => List.replicate (x i) (i, b)

/-- The `k`-dimensional separating language:
`{ a_0^{n_0} ... a_{k-1}^{n_{k-1}} b_0^{m_0} ... b_{k-1}^{m_{k-1}} | ∀ i, m_i ≤ n_i }`. -/
def dimSepLang (k : ℕ) : Language (DimSepAlpha k) :=
  {w | ∃ (n m : Fin k → ℕ), (∀ i, m i ≤ n i) ∧ w = blockWord false n ++ blockWord true m}

/-- Helper: count occurrences of symbol `σ` in a list. -/
def countSym {α : Type*} [DecidableEq α] (σ : α) (w : List α) : ℕ :=
  w.count σ

/-- Helper: symbol index `0..2k-1` encoding the monotone phase order of `DimSepAlpha k`. -/
def dimSepPhase {k : ℕ} (σ : DimSepAlpha k) : Fin (2 * k) :=
  if σ.2 then ⟨k + σ.1.val, by omega⟩ else ⟨σ.1.val, by omega⟩

/-- The symbol-phase map `dimSepPhase` is injective. -/
theorem dimSepPhase_injective {k : ℕ} : Function.Injective (@dimSepPhase k) := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  cases b₁ <;> cases b₂ <;> simp [dimSepPhase, Fin.ext_iff] at h
  · exact Prod.ext (Fin.ext h) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by omega)) rfl

/-- A word over `DimSepAlpha k` is phase-ordered iff the `dimSepPhase` indices are nondecreasing. -/
def PhaseOrdered {k : ℕ} (w : List (DimSepAlpha k)) : Prop :=
  w.Pairwise fun σ₁ σ₂ => (dimSepPhase σ₁).val ≤ (dimSepPhase σ₂).val

/-- Any `List.replicate c σ` has `dimSepPhase` all equal, hence is `PhaseOrdered`. -/
theorem phaseOrdered_replicate {k : ℕ} (c : ℕ) (σ : DimSepAlpha k) :
    PhaseOrdered (List.replicate c σ) := by
  induction c with
  | zero => simp [PhaseOrdered]
  | succ c ih =>
    simp only [List.replicate_succ, PhaseOrdered, List.pairwise_cons] at ih ⊢
    refine ⟨fun x hx => ?_, ih⟩
    have := List.eq_of_mem_replicate hx
    subst this
    exact le_rfl

/-- Helper: every element of `(List.finRange k).flatMap (fun i => replicate (x i) (i, b))` has
second component `b`. -/
theorem mem_blockWord {k : ℕ} {b : Bool} {x : Fin k → ℕ} {σ : DimSepAlpha k}
    (h : σ ∈ blockWord b x) : σ.2 = b := by
  simp only [blockWord, List.mem_flatMap, List.mem_replicate] at h
  rcases h with ⟨i, _, _, rfl⟩
  rfl

/-- `blockWord b x` is `PhaseOrdered`. -/
theorem phaseOrdered_blockWord {k : ℕ} (b : Bool) (x : Fin k → ℕ) :
    PhaseOrdered (blockWord b x) := by
  have hgen : ∀ (l : List (Fin k)),
      l.Pairwise (fun i j => i.val ≤ j.val) →
      PhaseOrdered (l.flatMap fun i => List.replicate (x i) (i, b)) := by
    intro l hl
    induction l with
    | nil => simp [PhaseOrdered]
    | cons i rest ih =>
      simp only [List.pairwise_cons] at hl
      simp only [List.flatMap_cons, PhaseOrdered, List.pairwise_append]
      refine ⟨phaseOrdered_replicate (x i) (i, b), ih hl.2, ?_⟩
      intro a ha c hc
      have ha' := List.eq_of_mem_replicate ha
      subst ha'
      simp only [List.mem_flatMap, List.mem_replicate] at hc
      rcases hc with ⟨j, hj, _, rfl⟩
      have hle := hl.1 j hj
      cases b <;> simp [dimSepPhase] <;> omega
  exact hgen (List.finRange k) ((List.pairwise_lt_finRange k).imp fun h => le_of_lt h)

/-- `blockWord false n ++ blockWord true m` is `PhaseOrdered`. -/
theorem phaseOrdered_blockWord_append {k : ℕ} (n m : Fin k → ℕ) :
    PhaseOrdered (blockWord false n ++ blockWord true m) := by
  simp only [PhaseOrdered, List.pairwise_append]
  refine ⟨phaseOrdered_blockWord false n, phaseOrdered_blockWord true m, ?_⟩
  intro a ha c hc
  have ha' := mem_blockWord ha
  have hc' := mem_blockWord hc
  simp [dimSepPhase, ha', hc']
  omega

/-- Count of `(i, b')` in `blockWord b x`. -/
theorem count_blockWord {k : ℕ} (b b' : Bool) (x : Fin k → ℕ) (i : Fin k) :
    (blockWord b x).count (i, b') = if b = b' then x i else 0 := by
  have hgen : ∀ (l : List (Fin k)), l.Nodup →
      (l.flatMap fun j => List.replicate (x j) (j, b)).count (i, b') =
        if b = b' ∧ i ∈ l then x i else 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.count_append, ih hnd.2]
      by_cases hbb : b = b'
      · subst hbb
        by_cases hai : i = a
        · subst hai
          simp [hnd.1]
        · have hne : (a, b) ≠ (i, b) := fun h => hai (Prod.mk.inj h).1.symm
          have h0 : (List.replicate (x a) (a, b)).count (i, b) = 0 := by
            rw [List.count_eq_zero]
            intro hm
            exact hne (List.eq_of_mem_replicate hm).symm
          simp [hai, h0]
      · have hne : (a, b) ≠ (i, b') := fun h => hbb (Prod.mk.inj h).2
        have h0 : (List.replicate (x a) (a, b)).count (i, b') = 0 := by
          rw [List.count_eq_zero]
          intro hm
          exact hne (List.eq_of_mem_replicate hm).symm
        simp [hbb, h0]
  rw [blockWord, hgen (List.finRange k) (List.nodup_finRange k)]
  simp [List.mem_finRange]

/-- Two `PhaseOrdered` lists with identical symbol counts are equal. -/
theorem phaseOrdered_eq_of_count_eq {k : ℕ} {l₁ l₂ : List (DimSepAlpha k)}
    (h₁ : PhaseOrdered l₁) (h₂ : PhaseOrdered l₂) (hcnt : ∀ σ, l₁.count σ = l₂.count σ) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have h := hcnt b
      simp [List.count_cons_self] at h
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have h := hcnt a
      simp [List.count_cons_self] at h
    | cons b bs =>
      simp only [PhaseOrdered, List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha_mem : a ∈ b :: bs := List.count_pos_iff.mp (by rw [← hcnt a]; simp [List.count_cons_self])
        have hb_mem : b ∈ a :: as := List.count_pos_iff.mp (by rw [hcnt b]; simp [List.count_cons_self])
        have hle1 : (dimSepPhase b).val ≤ (dimSepPhase a).val := by
          rcases List.mem_cons.mp ha_mem with rfl | ha'
          · exact le_rfl
          · exact h₂.1 a ha'
        have hle2 : (dimSepPhase a).val ≤ (dimSepPhase b).val := by
          rcases List.mem_cons.mp hb_mem with rfl | hb'
          · exact le_rfl
          · exact h₁.1 b hb'
        exact dimSepPhase_injective (Fin.ext (le_antisymm hle2 hle1))
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun σ => ?_
      have h := hcnt σ
      by_cases hσ : σ = a
      · subst hσ; simp only [List.count_cons_self] at h; omega
      · simp only [List.count_cons_of_ne (Ne.symm hσ)] at h; exact h

/-- Any `PhaseOrdered` word over `DimSepAlpha k` is uniquely reconstructed as
`blockWord false n ++ blockWord true m` from its symbol counts. -/
theorem eq_blockWord_of_phaseOrdered {k : ℕ} {w : List (DimSepAlpha k)}
    (hord : PhaseOrdered w) :
    w = blockWord false (fun i => w.count (i, false)) ++
        blockWord true (fun i => w.count (i, true)) := by
  refine phaseOrdered_eq_of_count_eq hord (phaseOrdered_blockWord_append _ _) fun ⟨i, b⟩ => ?_
  rw [List.count_append, count_blockWord, count_blockWord]
  cases b <;> simp

/-- The deterministic `k`-counter net `dimSepCN k` recognizing `dimSepLang k`.
State `i : Fin (2 * k)` tracks the latest symbol phase read (or initial state `0`). -/
noncomputable def dimSepCN (k : ℕ) : CounterNet (DimSepAlpha k) (Fin (2 * k + 1)) k := by
  classical
  exact
    { init := {⟨0, by omega⟩}
      final := Finset.univ
      trans := (Finset.univ : Finset (Fin (2 * k + 1) × DimSepAlpha k)).filter
          (fun pσ => pσ.1.val ≤ (dimSepPhase pσ.2).val + 1 ∧
            (pσ.1.val = 0 ∨ pσ.1.val ≤ (dimSepPhase pσ.2).val + 1)) |>.image fun pσ =>
        (pσ.1, pσ.2,
          fun j : Fin k =>
            if j = pσ.2.1 then (if pσ.2.2 then -1 else 1) else 0,
          ⟨(dimSepPhase pσ.2).val + 1, by omega⟩) }

/-- Actually, let us use the cleaner phase-monotone guard `p.val ≤ (dimSepPhase σ).val + 1`
where state `0` is initial (no symbol read yet) and state `r + 1` means the last symbol read had
phase `r : Fin (2 * k)`. Wait: if `p.val = r + 1`, requiring `r ≤ (dimSepPhase σ).val` is literally
`p.val ≤ (dimSepPhase σ).val + 1`! Check: for `p = 0`, `0 ≤ (dimSepPhase σ).val + 1` is always true;
for `p = r + 1`, `r + 1 ≤ (dimSepPhase σ).val + 1 ↔ r ≤ (dimSepPhase σ).val`! -/
theorem dimSepCN_isDeterministic (k : ℕ) : (dimSepCN k).IsDeterministic := by
  classical
  refine ⟨by simp [dimSepCN], ?_⟩
  intro p σ e₁ q₁ e₂ q₂ h₁ h₂
  simp only [dimSepCN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  rcases h₁ with ⟨⟨p₁, σ₁⟩, _, h₁⟩
  rcases h₂ with ⟨⟨p₂, σ₂⟩, _, h₂⟩
  have hp₁ : p₁ = p := congrArg Prod.fst h₁
  have hσ₁ : σ₁ = σ := congrArg (fun x => x.2.1) h₁
  have hp₂ : p₂ = p := congrArg Prod.fst h₂
  have hσ₂ : σ₂ = σ := congrArg (fun x => x.2.1) h₂
  subst hp₁; subst hσ₁; subst hp₂; subst hσ₂
  have he : e₁ = e₂ := (congrArg (fun x => x.2.2.1) h₁).symm.trans (congrArg (fun x => x.2.2.1) h₂)
  have hq : q₁ = q₂ := (congrArg (fun x => x.2.2.2) h₁).symm.trans (congrArg (fun x => x.2.2.2) h₂)
  exact Prod.ext he hq

/-- Characterization of runs of `dimSepCN k` from state `p` and counter vector `u`. -/
theorem dimSepCN_runRel_iff (k : ℕ) (w : List (DimSepAlpha k))
    (p : Fin (2 * k + 1)) (u : Fin k → ℕ) :
    (∃ q v, (dimSepCN k).RunRel w (p, u) (q, v)) ↔
      PhaseOrdered w ∧
      (∀ σ ∈ w, p.val ≤ (dimSepPhase σ).val + 1) ∧
      (∀ i : Fin k, w.count (i, true) ≤ u i + w.count (i, false)) := by
  classical
  induction w generalizing p u with
  | nil =>
    constructor
    · intro _; exact ⟨by simp [PhaseOrdered], by simp, by simp⟩
    · intro _; exact ⟨p, u, (CounterNet.runRel_nil_iff _ _ _).mpr rfl⟩
  | cons σ rest ih =>
    constructor
    · rintro ⟨q, v, hrun⟩
      obtain ⟨r, x, hδ, hrest⟩ := (CounterNet.runRel_cons_iff (dimSepCN k) σ rest p u (q, v)).mp hrun
      simp only [dimSepCN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hδ
      rcases hδ with ⟨⟨p', σ'⟩, ⟨hguard, _⟩, heq⟩
      dsimp only at hguard
      have hp' : p' = p := congrArg Prod.fst heq
      have hσ' : σ' = σ := congrArg (fun z => z.2.1) heq
      have hvec : (fun j : Fin k => if j = σ'.1 then (if σ'.2 then (-1 : ℤ) else 1) else 0) =
          CounterNet.vecDiff x u := congrArg (fun z => z.2.2.1) heq
      have hr : (⟨(dimSepPhase σ').val + 1, by omega⟩ : Fin (2 * k + 1)) = r :=
        congrArg (fun z => z.2.2.2) heq
      rcases hp' with rfl; rcases hσ' with rfl; rcases hr with rfl
      obtain ⟨hord_rest, hge_rest, hcnt_rest⟩ := (ih _ x).mp ⟨q, v, hrest⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [PhaseOrdered, List.pairwise_cons]
        refine ⟨fun τ hτ => ?_, hord_rest⟩
        have := hge_rest τ hτ
        simp only at this
        omega
      · intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ'
        · exact hguard
        · have := hge_rest τ hτ'; simp only at this; omega
      · intro i
        have hxi := congrFun hvec i
        simp only [CounterNet.vecDiff] at hxi
        have hri := hcnt_rest i
        rcases σ' with ⟨i₀, b₀⟩
        by_cases hi : i = i₀
        · subst hi
          cases b₀
          · simp only [ite_true, Bool.false_eq_true, ite_false] at hxi
            have hx : x i = u i + 1 := by omega
            rw [hx] at hri
            have hc_t : (List.cons (i, false) rest).count (i, true) = rest.count (i, true) := by
              simp [List.count_cons_of_ne]
            have hc_f : (List.cons (i, false) rest).count (i, false) = rest.count (i, false) + 1 := by
              simp [List.count_cons_self]
            omega
          · simp only [ite_true] at hxi
            have hx : u i = x i + 1 := by omega
            have hc_t : (List.cons (i, true) rest).count (i, true) = rest.count (i, true) + 1 := by
              simp [List.count_cons_self]
            have hc_f : (List.cons (i, true) rest).count (i, false) = rest.count (i, false) := by
              simp [List.count_cons_of_ne]
            omega
        · have hne_t : (i₀, b₀) ≠ (i, true) := fun h => hi (Prod.mk.inj h).1.symm
          have hne_f : (i₀, b₀) ≠ (i, false) := fun h => hi (Prod.mk.inj h).1.symm
          simp only [hi, ↓reduceIte] at hxi
          have hx : x i = u i := by omega
          rw [hx] at hri
          simp only [List.count_cons_of_ne hne_t, List.count_cons_of_ne hne_f]
          exact hri
    · rintro ⟨hord, hge, hcnt⟩
      simp only [PhaseOrdered, List.pairwise_cons] at hord
      rcases σ with ⟨i₀, b₀⟩
      have hguard : p.val ≤ (dimSepPhase (i₀, b₀)).val + 1 := hge (i₀, b₀) (by simp)
      have hge_rest : ∀ τ ∈ rest, (dimSepPhase (i₀, b₀)).val + 1 ≤ (dimSepPhase τ).val + 1 := by
        intro τ hτ
        have := hord.1 τ hτ
        omega
      -- If `b₀ = true`, then no `(i₀, false)` can appear in `rest` (by phase order!), so `u i₀ ≥ 1`!
      have hno_false_after_true : b₀ = true → rest.count (i₀, false) = 0 := by
        intro hb
        rw [List.count_eq_zero]
        intro hmem
        have hle := hord.1 (i₀, false) hmem
        simp [dimSepPhase, hb] at hle
        omega
      let x : Fin k → ℕ := fun j =>
        if j = i₀ then (if b₀ then u i₀ - 1 else u i₀ + 1) else u j
      have hu_pos : b₀ = true → 1 ≤ u i₀ := by
        intro hb
        have hc := hcnt i₀
        have h0 := hno_false_after_true hb
        subst hb
        have hc_t : (List.cons (i₀, true) rest).count (i₀, true) = rest.count (i₀, true) + 1 := by
          simp [List.count_cons_self]
        have hc_f : (List.cons (i₀, true) rest).count (i₀, false) = rest.count (i₀, false) := by
          simp [List.count_cons_of_ne]
        omega
      have hcnt_rest : ∀ i : Fin k, rest.count (i, true) ≤ x i + rest.count (i, false) := by
        intro i
        have hc := hcnt i
        by_cases hi : i = i₀
        · subst hi
          cases b₀
          · have hc_t : (List.cons (i, false) rest).count (i, true) = rest.count (i, true) := by
              simp [List.count_cons_of_ne]
            have hc_f : (List.cons (i, false) rest).count (i, false) = rest.count (i, false) + 1 := by
              simp [List.count_cons_self]
            simp only [x, ite_true, Bool.false_eq_true, ite_false]
            omega
          · have hpos := hu_pos rfl
            have hc_t : (List.cons (i, true) rest).count (i, true) = rest.count (i, true) + 1 := by
              simp [List.count_cons_self]
            have hc_f : (List.cons (i, true) rest).count (i, false) = rest.count (i, false) := by
              simp [List.count_cons_of_ne]
            simp only [x, ite_true]
            omega
        · have hne_t : (i₀, b₀) ≠ (i, true) := fun h => hi (Prod.mk.inj h).1.symm
          have hne_f : (i₀, b₀) ≠ (i, false) := fun h => hi (Prod.mk.inj h).1.symm
          simp only [List.count_cons_of_ne hne_t, List.count_cons_of_ne hne_f] at hc
          simp only [x, hi, ↓reduceIte]
          exact hc
      obtain ⟨q, v, hrest⟩ :=
        (ih ⟨(dimSepPhase (i₀, b₀)).val + 1, by omega⟩ x).mpr ⟨hord.2, hge_rest, hcnt_rest⟩
      refine ⟨q, v, (CounterNet.runRel_cons_iff (dimSepCN k) (i₀, b₀) rest p u (q, v)).mpr
        ⟨⟨(dimSepPhase (i₀, b₀)).val + 1, by omega⟩, x, ?_, hrest⟩⟩
      simp only [dimSepCN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(p, (i₀, b₀)), ⟨hguard, Or.inr hguard⟩, ?_⟩
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      funext j
      by_cases hj : j = i₀
      · subst hj
        cases b₀
        · simp [x, CounterNet.vecDiff]
        · have hpos := hu_pos rfl
          simp only [x, ite_true, CounterNet.vecDiff]
          omega
      · simp [x, hj, CounterNet.vecDiff]

/-- `dimSepCN k` accepts `dimSepLang k` exactly (`dimSepLang k ∈ k-DCN`). -/
theorem dimSepCN_language_eq (k : ℕ) : (dimSepCN k).language = dimSepLang k := by
  ext w
  rw [CounterNet.mem_language_iff_runRel]
  have h1 : (∃ q₀ qₙ vₙ, q₀ ∈ (dimSepCN k).init ∧ qₙ ∈ (dimSepCN k).final ∧
      (dimSepCN k).RunRel w (q₀, 0) (qₙ, vₙ)) ↔
      ∃ qₙ vₙ, (dimSepCN k).RunRel w (⟨0, by omega⟩, 0) (qₙ, vₙ) := by
    simp [dimSepCN]
  rw [h1, dimSepCN_runRel_iff]
  simp only [Pi.zero_apply, zero_add, Nat.zero_le, implies_true, true_and]
  constructor
  · rintro ⟨hord, hcnt⟩
    exact ⟨fun i => w.count (i, false), fun i => w.count (i, true), hcnt,
      eq_blockWord_of_phaseOrdered hord⟩
  · rintro ⟨n, m, hle, rfl⟩
    refine ⟨phaseOrdered_blockWord_append n m, fun i => ?_⟩
    rw [List.count_append, List.count_append, count_blockWord, count_blockWord,
      count_blockWord, count_blockWord]
    simp [hle i]

/-- Membership of `dimSepLang k` in `InKDCN k`. -/
theorem dimSepLang_inKDCN (k : ℕ) : InKDCN k (dimSepLang k) :=
  ⟨Fin (2 * k + 1), inferInstance, dimSepCN k, dimSepCN_isDeterministic k, dimSepCN_language_eq k⟩

/-- Distinct tuples with equal coordinate sums cannot dominate each other coordinate-wise. -/
theorem exists_gt_of_sum_eq_ne {k : ℕ} {x y : Fin k → ℕ}
    (hsum : ∑ i : Fin k, x i = ∑ i : Fin k, y i) (hne : x ≠ y) :
    ∃ i : Fin k, y i < x i := by
  by_contra h
  push Not at h
  have hlt : ∃ j : Fin k, x j < y j := by
    by_contra h2
    push Not at h2
    exact hne (funext fun i => le_antisymm (h i) (h2 i))
  obtain ⟨j, hj⟩ := hlt
  have hstrict : ∑ i : Fin k, x i < ∑ i : Fin k, y i :=
    Finset.sum_lt_sum (fun i _ => h i) ⟨j, Finset.mem_univ j, hj⟩
  omega

/-- Auxiliary: `blockWord false n ++ blockWord true m ∈ dimSepLang k ↔ ∀ i, m i ≤ n i`. -/
theorem blockWord_mem_dimSepLang_iff {k : ℕ} (n m : Fin k → ℕ) :
    blockWord false n ++ blockWord true m ∈ dimSepLang k ↔ ∀ i : Fin k, m i ≤ n i := by
  constructor
  · rintro ⟨n', m', hle, heq⟩ i
    have hc_f := congrArg (fun l => l.count (i, false)) heq
    have hc_t := congrArg (fun l => l.count (i, true)) heq
    simp only [List.count_append, count_blockWord, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, add_zero, zero_add] at hc_f hc_t
    rw [hc_f, hc_t]
    exact hle i
  · intro h
    exact ⟨n, m, h, rfl⟩

/-- **Strict Dimension Lower Bound (`dimSepLang_not_inKCN_pred`):**
For every `k : ℕ`, `dimSepLang (k + 1)` cannot be accepted by any nondeterministic `k`-CN.
- When `k = 0`: pigeonhole over `|Q| + 1` prefixes `a^m` yields a Myhill–Nerode contradiction.
- When `k ≥ 1`: over the `B^k`-element constant-sum simplex antichain in `ℕ^{k + 1}` with
  `B = |Q| · (M · k + 1)^{k - 1} + 1`, projecting the midpoint configuration onto
  `Q × (Fin (k - 1) → Fin (M · k · B + 1))` forces two distinct incomparable tuples to share the
  same state and first `k - 1` counters; total ordering of the `k`-th counter and upward
  monotonicity then splice an invalid word into `A.language`. -/
theorem dimSepLang_not_inKCN_pred (k : ℕ) : ¬ InKCN k (dimSepLang (k + 1)) := by
  classical
  rintro ⟨Q, hQ, A, hlang⟩
  cases k with
  | zero =>
    -- Case `k = 0`: `|Q| + 1` words `a_0^m b_0^m ∈ dimSepLang 1`
    let N : ℕ := Fintype.card Q
    have hacc : ∀ m : Fin (N + 1),
        ∃ q : Q, (∃ q₀ ∈ A.init, A.RunRel (blockWord false (fun _ => m.val)) (q₀, 0) (q, 0)) ∧
          (∃ qₙ ∈ A.final, A.RunRel (blockWord true (fun _ => m.val)) (q, 0) (qₙ, 0)) := by
      intro m
      have hmem : blockWord false (fun _ => m.val) ++ blockWord true (fun _ => m.val) ∈ A.language := by
        rw [hlang, blockWord_mem_dimSepLang_iff]
        intro _; exact le_rfl
      obtain ⟨q, c, ⟨q₀, hq₀, hu⟩, ⟨qₙ, vₙ, hqₙ, hv⟩⟩ :=
        (CounterNet.mem_language_append_iff A _ _).mp hmem
      have hc : c = 0 := Subsingleton.elim c 0
      have hvₙ : vₙ = 0 := Subsingleton.elim vₙ 0
      subst hc; subst hvₙ
      exact ⟨q, ⟨q₀, hq₀, hu⟩, ⟨qₙ, hqₙ, hv⟩⟩
    choose qMid hPref hSuf using hacc
    have hcard : Fintype.card Q < Fintype.card (Fin (N + 1)) := by
      simp [N]
    obtain ⟨m₁, m₂, hne, hqeq⟩ := Fintype.exists_ne_map_eq_of_card_lt qMid hcard
    -- Pick the smaller index as prefix and the larger index as suffix
    have hlt_or : m₁.val < m₂.val ∨ m₂.val < m₁.val :=
      Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt_or with hlt | hlt
    · obtain ⟨q₀, hq₀, hu⟩ := hPref m₁
      obtain ⟨qₙ, hqₙ, hv⟩ := hSuf m₂
      rw [← hqeq] at hv
      have hbad : blockWord false (fun _ => m₁.val) ++ blockWord true (fun _ => m₂.val) ∈ A.language :=
        (CounterNet.mem_language_append_iff A _ _).mpr
          ⟨qMid m₁, 0, ⟨q₀, hq₀, hu⟩, ⟨qₙ, 0, hqₙ, hv⟩⟩
      rw [hlang, blockWord_mem_dimSepLang_iff] at hbad
      have := hbad 0
      omega
    · obtain ⟨q₀, hq₀, hu⟩ := hPref m₂
      obtain ⟨qₙ, hqₙ, hv⟩ := hSuf m₁
      rw [hqeq] at hv
      have hbad : blockWord false (fun _ => m₂.val) ++ blockWord true (fun _ => m₁.val) ∈ A.language :=
        (CounterNet.mem_language_append_iff A _ _).mpr
          ⟨qMid m₂, 0, ⟨q₀, hq₀, hu⟩, ⟨qₙ, 0, hqₙ, hv⟩⟩
      rw [hlang, blockWord_mem_dimSepLang_iff] at hbad
      have := hbad 0
      omega
  | succ k' =>
    -- Case `k = k' + 1 ≥ 1`: simplex antichain of size `B^(k' + 1)` vs projection of size `N * (M * k * B + 1)^k'`
    let k : ℕ := k' + 1
    let N : ℕ := Fintype.card Q
    let M : ℕ := A.maxPosStep
    let B : ℕ := N * (M * k + 1) ^ k' + 1
    have hB_pos : 1 ≤ B := by omega
    -- Map each `f : Fin k → Fin B` to a `(k + 1)`-tuple with constant sum `k * B`
    let tuple : (Fin k → Fin B) → (Fin (k + 1) → ℕ) := fun f i =>
      if hi : i.val < k then (f ⟨i.val, hi⟩).val
      else k * B - ∑ j : Fin k, (f j).val
    have hsum_le : ∀ f : Fin k → Fin B, ∑ j : Fin k, (f j).val ≤ k * B := by
      intro f
      calc ∑ j : Fin k, (f j).val ≤ ∑ _j : Fin k, B :=
            Finset.sum_le_sum fun j _ => le_of_lt (f j).isLt
        _ = k * B := by simp
    have hsum_eq : ∀ f : Fin k → Fin B, ∑ i : Fin (k + 1), tuple f i = k * B := by
      intro f
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin k, tuple f i.castSucc = ∑ j : Fin k, (f j).val := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [tuple, j.isLt]
      have h2 : tuple f (Fin.last k) = k * B - ∑ j : Fin k, (f j).val := by
        simp [tuple]
      rw [h1, h2]
      exact Nat.add_sub_of_le (hsum_le f)
    have htuple_inj : Function.Injective tuple := by
      intro f g hfg
      funext j
      apply Fin.ext
      have hj := congrFun hfg j.castSucc
      simpa [tuple, j.isLt] using hj
    -- Length of `blockWord false (tuple f)` is `∑ i, tuple f i = k * B`
    have hlen_block : ∀ x : Fin (k + 1) → ℕ, (blockWord false x).length = ∑ i : Fin (k + 1), x i := by
      intro x
      simp only [blockWord, List.length_flatMap, List.length_replicate, ← Fin.sum_univ_def]
    -- Extract midpoint configuration `(qMid f, vMid f)` on `blockWord false (tuple f) ++ blockWord true (tuple f)`
    have hacc : ∀ f : Fin k → Fin B,
        ∃ (q : Q) (v : Fin k → ℕ),
          (∃ q₀ ∈ A.init, A.RunRel (blockWord false (tuple f)) (q₀, 0) (q, v)) ∧
          (∃ (qₙ : Q) (vₙ : Fin k → ℕ), qₙ ∈ A.final ∧
            A.RunRel (blockWord true (tuple f)) (q, v) (qₙ, vₙ)) := by
      intro f
      have hmem : blockWord false (tuple f) ++ blockWord true (tuple f) ∈ A.language := by
        rw [hlang, blockWord_mem_dimSepLang_iff]
        intro _; exact le_rfl
      exact (CounterNet.mem_language_append_iff A _ _).mp hmem
    choose qMid vMid hPref hSuf using hacc
    -- Counter bound at midpoint: `vMid f j ≤ M * k * B`
    have hv_bound : ∀ (f : Fin k → Fin B) (j : Fin k), vMid f j < M * k * B + 1 := by
      intro f j
      obtain ⟨q₀, _, hrun⟩ := hPref f
      have hb := CounterNet.runRel_counter_bound hrun j
      rw [hlen_block (tuple f), hsum_eq f] at hb
      simp only [Pi.zero_apply, zero_add] at hb
      have hb' : vMid f j ≤ M * (k * B) := hb
      have hmul : M * (k * B) = M * k * B := by ring
      omega
    -- Projection onto `Q × (Fin k' → Fin (M * k * B + 1))`
    let proj : (Fin k → Fin B) → Q × (Fin k' → Fin (M * k * B + 1)) :=
      fun f => (qMid f, fun j => ⟨vMid f j.castSucc, hv_bound f j.castSucc⟩)
    have hcard_lt : Fintype.card (Q × (Fin k' → Fin (M * k * B + 1))) <
        Fintype.card (Fin k → Fin B) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have hstep : M * k * B + 1 ≤ (M * k + 1) * B := by
        have : (M * k + 1) * B = M * k * B + B := by ring
        omega
      have hpow : (M * k * B + 1) ^ k' ≤ ((M * k + 1) * B) ^ k' :=
        Nat.pow_le_pow_left hstep k'
      calc N * (M * k * B + 1) ^ k'
          ≤ N * ((M * k + 1) * B) ^ k' := Nat.mul_le_mul_left N hpow
        _ = (N * (M * k + 1) ^ k') * B ^ k' := by rw [mul_pow]; ring
        _ < B * B ^ k' := by
            have hlt : N * (M * k + 1) ^ k' < B := by omega
            exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega))
        _ = B ^ (k' + 1) := by rw [pow_succ']
    obtain ⟨f₁, f₂, hne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt proj hcard_lt
    have hq_eq : qMid f₁ = qMid f₂ := congrArg Prod.fst hpeq
    have hv_init : ∀ j : Fin k', vMid f₁ j.castSucc = vMid f₂ j.castSucc := by
      intro j
      exact congrArg Fin.val (congrFun (congrArg Prod.snd hpeq) j)
    -- Compare the final coordinate `Fin.last k'`
    have hle_or : (∀ j : Fin k, vMid f₁ j ≤ vMid f₂ j) ∨ (∀ j : Fin k, vMid f₂ j ≤ vMid f₁ j) := by
      rcases le_total (vMid f₁ (Fin.last k')) (vMid f₂ (Fin.last k')) with hlast | hlast
      · left
        intro j
        refine Fin.lastCases hlast (fun j' => le_of_eq (hv_init j')) j
      · right
        intro j
        refine Fin.lastCases hlast (fun j' => le_of_eq (hv_init j').symm) j
    -- Splice prefix of the dominating counter vector with suffix of the dominated one
    rcases hle_or with h12 | h21
    · obtain ⟨q₀, hq₀, hu₂⟩ := hPref f₂
      obtain ⟨qₙ, vₙ, hqₙ, hv₁⟩ := hSuf f₁
      rw [hq_eq] at hv₁
      have hv₁_shifted := CounterNet.runRel_mono hv₁ h12
      have hbad : blockWord false (tuple f₂) ++ blockWord true (tuple f₁) ∈ A.language :=
        (CounterNet.mem_language_append_iff A _ _).mpr
          ⟨qMid f₂, vMid f₂, ⟨q₀, hq₀, hu₂⟩, ⟨qₙ, _, hqₙ, hv₁_shifted⟩⟩
      rw [hlang, blockWord_mem_dimSepLang_iff] at hbad
      have hne_t : tuple f₁ ≠ tuple f₂ := fun h => hne (htuple_inj h)
      obtain ⟨i, hi⟩ := exists_gt_of_sum_eq_ne ((hsum_eq f₁).trans (hsum_eq f₂).symm) hne_t
      have := hbad i
      omega
    · obtain ⟨q₀, hq₀, hu₁⟩ := hPref f₁
      obtain ⟨qₙ, vₙ, hqₙ, hv₂⟩ := hSuf f₂
      rw [← hq_eq] at hv₂
      have hv₂_shifted := CounterNet.runRel_mono hv₂ h21
      have hbad : blockWord false (tuple f₁) ++ blockWord true (tuple f₂) ∈ A.language :=
        (CounterNet.mem_language_append_iff A _ _).mpr
          ⟨qMid f₁, vMid f₁, ⟨q₀, hq₀, hu₁⟩, ⟨qₙ, _, hqₙ, hv₂_shifted⟩⟩
      rw [hlang, blockWord_mem_dimSepLang_iff] at hbad
      have hne_t : tuple f₂ ≠ tuple f₁ := fun h => hne (htuple_inj h).symm
      obtain ⟨i, hi⟩ := exists_gt_of_sum_eq_ne ((hsum_eq f₂).trans (hsum_eq f₁).symm) hne_t
      have := hbad i
      omega

/-- **Strict Infinite Counter-Net Dimension Hierarchy (`kCN_strict_hierarchy`):**
For every `k : ℕ`, `k-CN ⊊ (k + 1)-CN` (and even `(k + 1)-DCN \ k-CN ≠ ∅`). -/
theorem kCN_strict_hierarchy (k : ℕ) :
    (∀ {α : Type*} [Finite α] (L : Language α), InKCN k L → InKCN (k + 1) L) ∧
    (∃ (L : Language (DimSepAlpha (k + 1))), InKDCN (k + 1) L ∧ ¬ InKCN k L) :=
  ⟨fun _ h => inKCN_mono (Nat.le_succ k) h,
   ⟨dimSepLang (k + 1), dimSepLang_inKDCN (k + 1), dimSepLang_not_inKCN_pred k⟩⟩

/-- Explicit corollary: `0-CN = Reg ⊊ 1-CN`. -/
theorem zeroCN_ssubset_oneCN :
    (∀ {α : Type*} [Finite α] (L : Language α), L.IsRegular ↔ InKCN 0 L) ∧
    (∃ L : Language (DimSepAlpha 1), InKDCN 1 L ∧ ¬ L.IsRegular) := by
  refine ⟨fun L => (zeroCN_eq_regular_and_zeroDCN L).1,
    ⟨dimSepLang 1, dimSepLang_inKDCN 1, ?_⟩⟩
  intro hreg
  exact dimSepLang_not_inKCN_pred 0 ((zeroCN_eq_regular_and_zeroDCN _).1.mp hreg)

/-- Explicit corollary: `1-CN ⊊ 2-CN`. -/
theorem oneCN_ssubset_twoCN :
    (∀ {α : Type*} [Finite α] (L : Language α), InKCN 1 L → InKCN 2 L) ∧
    (∃ L : Language (DimSepAlpha 2), InKDCN 2 L ∧ ¬ InKCN 1 L) :=
  kCN_strict_hierarchy 1

end DimensionHierarchy

/-! ## Section 5: Dimension-Primality, Compositeness, and Prime `2`-CN Witness -/

section Primality

/-- A language `L` is **dimension-`k` composite** (Almagor et al., FoSSaCS 2024) if it can be
expressed as a finite intersection of `(k - 1)`-CN languages. -/
def IsDimComposite {α : Type*} [Finite α] (k : ℕ) (L : Language α) : Prop :=
  ∃ (m : ℕ) (Ls : Fin m → Language α), (∀ i, InKCN (k - 1) (Ls i)) ∧ L = ⨅ i, Ls i

/-- A language `L` is **dimension-`k` prime** (Almagor et al., FoSSaCS 2024) if it is accepted by a
`k`-CN and cannot be expressed as any finite intersection of `(k - 1)`-CN languages. -/
def IsDimPrime {α : Type*} [Finite α] (k : ℕ) (L : Language α) : Prop :=
  InKCN k L ∧ ¬ IsDimComposite k L

/-- Finite intersection of `0`-CN (regular) languages is a `0`-CN (regular) language. -/
theorem inKCN_zero_iInter {α : Type*} [Finite α] {m : ℕ} (Ls : Fin m → Language α)
    (h : ∀ i, InKCN 0 (Ls i)) : InKCN 0 (⨅ i, Ls i) := by
  induction m with
  | zero =>
    have huniv : (⨅ i : Fin 0, Ls i) = (⊤ : Language α) := by
      ext w
      rw [mem_iInf_language]
      exact ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩
    rw [huniv]
    have hreg : (⊤ : Language α).IsRegular := by
      refine ⟨Unit, inferInstance, { step := fun _ _ => (), start := (), accept := Set.univ }, ?_⟩
      ext w
      exact ⟨fun _ => trivial, fun _ => trivial⟩
    exact (zeroCN_eq_regular_and_zeroDCN (⊤ : Language α)).1.mp hreg
  | succ m ih =>
    have hsplit : (⨅ i : Fin (m + 1), Ls i) = Ls 0 ⊓ (⨅ i : Fin m, Ls i.succ) := by
      ext w
      rw [Language.mem_inf, mem_iInf_language, mem_iInf_language, Fin.forall_fin_succ]
    rw [hsplit]
    exact inKCN_inter_add (h 0) (ih (fun i => Ls i.succ) (fun i => h i.succ))

/-- Every non-regular `1`-CN language is dimension-`1` prime. -/
theorem oneCN_nonregular_isDimPrime {α : Type*} [Finite α] {L : Language α}
    (h1 : InKCN 1 L) (hnotreg : ¬ L.IsRegular) : IsDimPrime 1 L := by
  refine ⟨h1, ?_⟩
  rintro ⟨m, Ls, hLs, rfl⟩
  have h0 : InKCN 0 (⨅ i, Ls i) := inKCN_zero_iInter Ls hLs
  exact hnotreg ((zeroCN_eq_regular_and_zeroDCN _).1.mpr h0)

/-- Every deterministic `k`-counter net language (`k ≥ 2`) is dimension-`k` composite, because it
decomposes as an intersection of `k` `1`-DCN languages (`1 ≤ k - 1`). -/
theorem kdcn_isDimComposite_of_two_le {α : Type*} [Finite α] {k : ℕ} (hk : 2 ≤ k)
    {L : Language α} (h : InKDCN k L) : IsDimComposite k L := by
  rcases h with ⟨Q, hQ, A, hdet, rfl⟩
  refine ⟨k, fun j => (A.projCoord j).language, fun j => ?_, kdcn_eq_iInter_oneDCN (by omega) hdet⟩
  exact inKCN_mono (by omega : 1 ≤ k - 1) ⟨Q, hQ, A.projCoord j, rfl⟩

/-- Every `dimSepLang k` with `k ≥ 2` is dimension-`k` composite (decomposes into `k` `1`-DCNs). -/
theorem dimSepLang_isDimComposite {k : ℕ} (hk : 2 ≤ k) : IsDimComposite k (dimSepLang k) :=
  kdcn_isDimComposite_of_two_le hk (dimSepLang_inKDCN k)

/-- Alphabet of the prime `2`-CN witness `primeTwoCN`: five letters `{a, b, c, d, #}`. -/
inductive PrimeAlpha : Type
  | a | b | c | d | sep
  deriving DecidableEq

instance : Fintype PrimeAlpha where
  elems := {.a, .b, .c, .d, .sep}
  complete := fun x => by cases x <;> simp

/-- Four control states of the prime `2`-CN witness `primeTwoCN`. -/
inductive PrimeState : Type
  | pref | skipBefore | check | skipAfter
  deriving DecidableEq

instance : Fintype PrimeState where
  elems := {.pref, .skipBefore, .check, .skipAfter}
  complete := fun x => by cases x <;> simp

/-- The 4-state nondeterministic `2`-counter net `primeTwoCN`.
On any word `a^x b^y # c^{x_1} d^{y_1} # ... # c^{x_m} d^{y_m}` (`m ≥ 1`), it increments counter
`0` on `a`, counter `1` on `b`, nondeterministically picks one `#`-delimited block to check
`x_i ≤ x ∧ y_i ≤ y` by decrementing counters `0` and `1` on `c` and `d`, and skips all other
blocks. -/
def primeTwoCN : CounterNet PrimeAlpha PrimeState 2 where
  init := {.pref}
  final := {.check, .skipAfter}
  trans :=
    { (.pref, .a, (![1, 0] : Fin 2 → ℤ), .pref),
      (.pref, .b, (![0, 1] : Fin 2 → ℤ), .pref),
      (.pref, .sep, (![0, 0] : Fin 2 → ℤ), .skipBefore),
      (.pref, .sep, (![0, 0] : Fin 2 → ℤ), .check),
      (.skipBefore, .c, (![0, 0] : Fin 2 → ℤ), .skipBefore),
      (.skipBefore, .d, (![0, 0] : Fin 2 → ℤ), .skipBefore),
      (.skipBefore, .sep, (![0, 0] : Fin 2 → ℤ), .skipBefore),
      (.skipBefore, .sep, (![0, 0] : Fin 2 → ℤ), .check),
      (.check, .c, (![-1, 0] : Fin 2 → ℤ), .check),
      (.check, .d, (![0, -1] : Fin 2 → ℤ), .check),
      (.check, .sep, (![0, 0] : Fin 2 → ℤ), .skipAfter),
      (.skipAfter, .c, (![0, 0] : Fin 2 → ℤ), .skipAfter),
      (.skipAfter, .d, (![0, 0] : Fin 2 → ℤ), .skipAfter),
      (.skipAfter, .sep, (![0, 0] : Fin 2 → ℤ), .skipAfter) }

/-- The language of `primeTwoCN`. -/
def primeTwoLang : Language PrimeAlpha := primeTwoCN.language

/-- `primeTwoLang` is accepted by a `2`-CN. -/
theorem primeTwoLang_inKCN_two : InKCN 2 primeTwoLang :=
  ⟨PrimeState, inferInstance, primeTwoCN, rfl⟩

/-- Prefix word `a^x b^y` for `primeTwoCN`. -/
def primePref (x y : ℕ) : List PrimeAlpha :=
  List.replicate x .a ++ List.replicate y .b

/-- Single block `# c^x d^y` for `primeTwoCN`. -/
def primeBlock (x y : ℕ) : List PrimeAlpha :=
  .sep :: (List.replicate x .c ++ List.replicate y .d)

/-- Multi-block suffix listing `primeBlock s (M - s)` for every `s ∈ S` (where `S ⊆ Fin (M + 1)`). -/
noncomputable def primeSuffix (M : ℕ) (S : Finset (Fin (M + 1))) : List PrimeAlpha :=
  S.toList.flatMap fun s => primeBlock s.val (M - s.val)

/-- Helper extracting a 2-vector `v` from its `vecDiff` against `![a, b]`. -/
private theorem vec2_of_vecDiff {v : Fin 2 → ℕ} {a b c d : ℕ} {e₀ e₁ : ℤ}
    (h : CounterNet.vecDiff v ![a, b] = ![e₀, e₁])
    (h0 : (c : ℤ) = (a : ℤ) + e₀) (h1 : (d : ℤ) = (b : ℤ) + e₁) :
    v = ![c, d] := by
  have hv0 : (v 0 : ℤ) - (a : ℤ) = e₀ := congrFun h 0
  have hv1 : (v 1 : ℤ) - (b : ℤ) = e₁ := congrFun h 1
  funext j
  fin_cases j <;> dsimp <;> omega

/-- Exact run of `primeTwoCN` on `a^x` from `(.pref, ![u₀, u₁])`. -/
theorem primeTwoCN_run_a (x u₀ u₁ : ℕ) :
    primeTwoCN.RunRel (List.replicate x .a) (.pref, ![u₀, u₁]) (.pref, ![u₀ + x, u₁]) := by
  induction x generalizing u₀ with
  | zero =>
    rw [List.replicate_zero, CounterNet.runRel_nil_iff]
    simp
  | succ x ih =>
    rw [List.replicate_succ, CounterNet.runRel_cons_iff]
    refine ⟨.pref, ![u₀ + 1, u₁], ?_, ?_⟩
    · have hvec : CounterNet.vecDiff ![u₀ + 1, u₁] ![u₀, u₁] = ![1, 0] := by
        funext j; fin_cases j <;> simp [CounterNet.vecDiff]
      rw [hvec]; simp [primeTwoCN]
    · have := ih (u₀ + 1)
      convert this using 3
      omega

/-- Exact run of `primeTwoCN` on `b^y` from `(.pref, ![u₀, u₁])`. -/
theorem primeTwoCN_run_b (y u₀ u₁ : ℕ) :
    primeTwoCN.RunRel (List.replicate y .b) (.pref, ![u₀, u₁]) (.pref, ![u₀, u₁ + y]) := by
  induction y generalizing u₁ with
  | zero =>
    rw [List.replicate_zero, CounterNet.runRel_nil_iff]
    simp
  | succ y ih =>
    rw [List.replicate_succ, CounterNet.runRel_cons_iff]
    refine ⟨.pref, ![u₀, u₁ + 1], ?_, ?_⟩
    · have hvec : CounterNet.vecDiff ![u₀, u₁ + 1] ![u₀, u₁] = ![0, 1] := by
        funext j; fin_cases j <;> simp [CounterNet.vecDiff]
      rw [hvec]; simp [primeTwoCN]
    · have hsum : u₁ + (y + 1) = u₁ + 1 + y := by omega
      rw [hsum]
      exact ih (u₁ + 1)

/-- Uniqueness of the state and counter vector after `primePref x y` from `(.pref, 0)`. -/
theorem primeTwoCN_run_pref_iff (x y : ℕ) (c : PrimeState × (Fin 2 → ℕ)) :
    primeTwoCN.RunRel (primePref x y) (.pref, 0) c ↔ c = (.pref, ![x, y]) := by
  have ha_uniq : ∀ (n u₀ u₁ : ℕ) (c' : PrimeState × (Fin 2 → ℕ)),
      primeTwoCN.RunRel (List.replicate n .a) (.pref, ![u₀, u₁]) c' ↔ c' = (.pref, ![u₀ + n, u₁]) := by
    intro n
    induction n with
    | zero =>
      intro u₀ u₁ c'
      rw [List.replicate_zero, CounterNet.runRel_nil_iff]
      simp [eq_comm]
    | succ n ih =>
      intro u₀ u₁ c'
      rw [List.replicate_succ, CounterNet.runRel_cons_iff]
      constructor
      · rintro ⟨q, v, hδ, hrest⟩
        simp only [primeTwoCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hδ
        have hq : q = .pref ∧ CounterNet.vecDiff v ![u₀, u₁] = ![1, 0] := by
          rcases hδ with ⟨_, _, hv, hq⟩ | hδ
          · exact ⟨hq, hv⟩
          · rcases hδ with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
              ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        obtain ⟨rfl, hvec⟩ := hq
        have hv : v = ![u₀ + 1, u₁] := vec2_of_vecDiff hvec (by omega) (by omega)
        subst hv
        have hsum : u₀ + 1 + n = u₀ + (n + 1) := by omega
        rw [(ih (u₀ + 1) u₁ c').mp hrest, hsum]
      · rintro rfl
        have := primeTwoCN_run_a (n + 1) u₀ u₁
        rw [List.replicate_succ, CounterNet.runRel_cons_iff] at this
        exact this
  have hb_uniq : ∀ (n u₀ u₁ : ℕ) (c' : PrimeState × (Fin 2 → ℕ)),
      primeTwoCN.RunRel (List.replicate n .b) (.pref, ![u₀, u₁]) c' ↔ c' = (.pref, ![u₀, u₁ + n]) := by
    intro n
    induction n with
    | zero =>
      intro u₀ u₁ c'
      rw [List.replicate_zero, CounterNet.runRel_nil_iff]
      simp [eq_comm]
    | succ n ih =>
      intro u₀ u₁ c'
      rw [List.replicate_succ, CounterNet.runRel_cons_iff]
      constructor
      · rintro ⟨q, v, hδ, hrest⟩
        simp only [primeTwoCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hδ
        have hq : q = .pref ∧ CounterNet.vecDiff v ![u₀, u₁] = ![0, 1] := by
          rcases hδ with ⟨_, h, _⟩ | ⟨_, _, hv, hq⟩ | hδ
          · cases h
          · exact ⟨hq, hv⟩
          · rcases hδ with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
              ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        obtain ⟨rfl, hvec⟩ := hq
        have hv : v = ![u₀, u₁ + 1] := vec2_of_vecDiff hvec (by omega) (by omega)
        subst hv
        have hsum : u₁ + 1 + n = u₁ + (n + 1) := by omega
        rw [(ih u₀ (u₁ + 1) c').mp hrest, hsum]
      · rintro rfl
        have := primeTwoCN_run_b (n + 1) u₀ u₁
        rw [List.replicate_succ, CounterNet.runRel_cons_iff] at this
        exact this
  rw [primePref, CounterNet.runRel_append_iff]
  have hzero : (0 : Fin 2 → ℕ) = ![0, 0] := by funext j; fin_cases j <;> rfl
  rw [hzero]
  constructor
  · rintro ⟨c₁, h1, h2⟩
    rw [(ha_uniq x 0 0 c₁).mp h1] at h2
    simp only [zero_add] at h2
    have h3 := (hb_uniq y x 0 c).mp h2
    simpa using h3
  · rintro rfl
    refine ⟨(.pref, ![x, 0]), (ha_uniq x 0 0 _).mpr (by simp), (hb_uniq y x 0 _).mpr (by simp)⟩

/-- Helper: any word over `{.c, .d, .sep}` can be skipped in `.skipAfter` without changing
counters. -/
theorem primeTwoCN_skipAfter_run {w : List PrimeAlpha}
    (hw : ∀ σ ∈ w, σ = .c ∨ σ = .d ∨ σ = .sep) (v : Fin 2 → ℕ) :
    primeTwoCN.RunRel w (.skipAfter, v) (.skipAfter, v) := by
  induction w with
  | nil => exact (CounterNet.runRel_nil_iff _ _ _).mpr rfl
  | cons σ w ih =>
    rw [CounterNet.runRel_cons_iff]
    refine ⟨.skipAfter, v, ?_, ih (fun τ hτ => hw τ (by simp [hτ]))⟩
    have h0 : CounterNet.vecDiff v v = ![0, 0] := by funext j; fin_cases j <;> simp [CounterNet.vecDiff]
    rw [h0]
    rcases hw σ (by simp) with rfl | rfl | rfl <;> simp [primeTwoCN]

/-- Helper: any word over `{.c, .d, .sep}` can be skipped in `.skipBefore` without changing
counters. -/
theorem primeTwoCN_skipBefore_run {w : List PrimeAlpha}
    (hw : ∀ σ ∈ w, σ = .c ∨ σ = .d ∨ σ = .sep) (v : Fin 2 → ℕ) :
    primeTwoCN.RunRel w (.skipBefore, v) (.skipBefore, v) := by
  induction w with
  | nil => exact (CounterNet.runRel_nil_iff _ _ _).mpr rfl
  | cons σ w ih =>
    rw [CounterNet.runRel_cons_iff]
    refine ⟨.skipBefore, v, ?_, ih (fun τ hτ => hw τ (by simp [hτ]))⟩
    have h0 : CounterNet.vecDiff v v = ![0, 0] := by funext j; fin_cases j <;> simp [CounterNet.vecDiff]
    rw [h0]
    rcases hw σ (by simp) with rfl | rfl | rfl <;> simp [primeTwoCN]

/-- Helper: checking `c^p d^q` in state `.check` succeeds iff `p ≤ u₀ ∧ q ≤ u₁`. -/
theorem primeTwoCN_check_cd (p q u₀ u₁ : ℕ) (hp : p ≤ u₀) (hq : q ≤ u₁) :
    primeTwoCN.RunRel (List.replicate p .c ++ List.replicate q .d)
      (.check, ![u₀, u₁]) (.check, ![u₀ - p, u₁ - q]) := by
  have hc : ∀ (n a b : ℕ), n ≤ a →
      primeTwoCN.RunRel (List.replicate n .c) (.check, ![a, b]) (.check, ![a - n, b]) := by
    intro n
    induction n with
    | zero => intro a b _; rw [List.replicate_zero, CounterNet.runRel_nil_iff]; simp
    | succ n ih =>
      intro a b hle
      rw [List.replicate_succ, CounterNet.runRel_cons_iff]
      refine ⟨.check, ![a - 1, b], ?_, ?_⟩
      · have hvec : CounterNet.vecDiff ![a - 1, b] ![a, b] = ![-1, 0] := by
          funext j; fin_cases j
          · simp [CounterNet.vecDiff]; omega
          · simp [CounterNet.vecDiff]
        rw [hvec]; simp [primeTwoCN]
      · have hsub : a - (n + 1) = a - 1 - n := by omega
        rw [hsub]
        exact ih (a - 1) b (by omega)
  have hd : ∀ (n a b : ℕ), n ≤ b →
      primeTwoCN.RunRel (List.replicate n .d) (.check, ![a, b]) (.check, ![a, b - n]) := by
    intro n
    induction n with
    | zero => intro a b _; rw [List.replicate_zero, CounterNet.runRel_nil_iff]; simp
    | succ n ih =>
      intro a b hle
      rw [List.replicate_succ, CounterNet.runRel_cons_iff]
      refine ⟨.check, ![a, b - 1], ?_, ?_⟩
      · have hvec : CounterNet.vecDiff ![a, b - 1] ![a, b] = ![0, -1] := by
          funext j; fin_cases j
          · simp [CounterNet.vecDiff]
          · simp [CounterNet.vecDiff]; omega
        rw [hvec]; simp [primeTwoCN]
      · have hsub : b - (n + 1) = b - 1 - n := by omega
        rw [hsub]
        exact ih a (b - 1) (by omega)
  rw [CounterNet.runRel_append_iff]
  exact ⟨(.check, ![u₀ - p, u₁]), hc p u₀ u₁ hp, hd q (u₀ - p) u₁ hq⟩

/-- Helper: every symbol in `primeBlock a b` is in `{.c, .d, .sep}`. -/
theorem mem_primeBlock_cds {a b : ℕ} {σ : PrimeAlpha} (h : σ ∈ primeBlock a b) :
    σ = .c ∨ σ = .d ∨ σ = .sep := by
  simp only [primeBlock, List.mem_cons, List.mem_append, List.mem_replicate] at h
  rcases h with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- Helper: soundness of `.check` on `c^p d^q`: if `primeTwoCN` has a run from `(.check, ![u₀, u₁])`
on `c^p d^q`, then `p ≤ u₀ ∧ q ≤ u₁` and it remains in `.check`. -/
theorem primeTwoCN_check_cd_sound (p q u₀ u₁ : ℕ) (cₙ : PrimeState × (Fin 2 → ℕ))
    (h : primeTwoCN.RunRel (List.replicate p .c ++ List.replicate q .d) (.check, ![u₀, u₁]) cₙ) :
    p ≤ u₀ ∧ q ≤ u₁ ∧ cₙ = (.check, ![u₀ - p, u₁ - q]) := by
  have hc : ∀ (n a b : ℕ) (c' : PrimeState × (Fin 2 → ℕ)),
      primeTwoCN.RunRel (List.replicate n .c) (.check, ![a, b]) c' →
      n ≤ a ∧ c' = (.check, ![a - n, b]) := by
    intro n
    induction n with
    | zero =>
      intro a b c' h
      rw [List.replicate_zero, CounterNet.runRel_nil_iff] at h
      exact ⟨Nat.zero_le a, by simpa using h.symm⟩
    | succ n ih =>
      intro a b c' h
      obtain ⟨r, v, hδ, hrest⟩ := (CounterNet.runRel_cons_iff _ _ _ _ _ _).mp h
      simp only [primeTwoCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hδ
      have hr : r = .check ∧ CounterNet.vecDiff v ![a, b] = ![-1, 0] := by
        rcases hδ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, _, hv, hr⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · exact ⟨hr, hv⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
      obtain ⟨rfl, hvec⟩ := hr
      have h0 : (v 0 : ℤ) - (a : ℤ) = -1 := congrFun hvec 0
      have ha_pos : 1 ≤ a := by omega
      have hv : v = ![a - 1, b] := vec2_of_vecDiff hvec (by omega) (by omega)
      subst hv
      obtain ⟨hle, heq⟩ := ih (a - 1) b c' hrest
      have hsub : a - 1 - n = a - (n + 1) := by omega
      exact ⟨by omega, by rwa [hsub] at heq⟩
  have hd : ∀ (n a b : ℕ) (c' : PrimeState × (Fin 2 → ℕ)),
      primeTwoCN.RunRel (List.replicate n .d) (.check, ![a, b]) c' →
      n ≤ b ∧ c' = (.check, ![a, b - n]) := by
    intro n
    induction n with
    | zero =>
      intro a b c' h
      rw [List.replicate_zero, CounterNet.runRel_nil_iff] at h
      exact ⟨Nat.zero_le b, by simpa using h.symm⟩
    | succ n ih =>
      intro a b c' h
      obtain ⟨r, v, hδ, hrest⟩ := (CounterNet.runRel_cons_iff _ _ _ _ _ _).mp h
      simp only [primeTwoCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hδ
      have hr : r = .check ∧ CounterNet.vecDiff v ![a, b] = ![0, -1] := by
        rcases hδ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, h, _⟩ | ⟨_, _, hv, hr⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · exact ⟨hr, hv⟩
        · cases h
        · cases h
        · cases h
        · cases h
      obtain ⟨rfl, hvec⟩ := hr
      have h1 : (v 1 : ℤ) - (b : ℤ) = -1 := congrFun hvec 1
      have hb_pos : 1 ≤ b := by omega
      have hv : v = ![a, b - 1] := vec2_of_vecDiff hvec (by omega) (by omega)
      subst hv
      obtain ⟨hle, heq⟩ := ih a (b - 1) c' hrest
      have hsub : b - 1 - n = b - (n + 1) := by omega
      exact ⟨by omega, by rwa [hsub] at heq⟩
  obtain ⟨c₁, h1, h2⟩ := (CounterNet.runRel_append_iff _ _ _ _ _).mp h
  obtain ⟨hp, rfl⟩ := hc p u₀ u₁ c₁ h1
  obtain ⟨hq, rfl⟩ := hd q (u₀ - p) u₁ cₙ h2
  exact ⟨hp, hq, rfl⟩

/-- Helper: exact behavior of `primeTwoCN` on a list of blocks `bs.flatMap (fun p => primeBlock p.1 p.2)`
starting from `(.pref, ![x, y])` or `(.skipBefore, ![x, y])`. -/
theorem primeTwoCN_blocks_accept_iff (bs : List (ℕ × ℕ)) (x y : ℕ) :
    (∃ qₙ vₙ, qₙ ∈ primeTwoCN.final ∧
      primeTwoCN.RunRel (bs.flatMap fun p => primeBlock p.1 p.2) (.pref, ![x, y]) (qₙ, vₙ)) ↔
    ∃ p ∈ bs, p.1 ≤ x ∧ p.2 ≤ y := by
  have hskip : ∀ (l : List (ℕ × ℕ)) (u₀ u₁ : ℕ),
      (∃ qₙ vₙ, qₙ ∈ primeTwoCN.final ∧
        primeTwoCN.RunRel (l.flatMap fun p => primeBlock p.1 p.2)
          (.skipBefore, ![u₀, u₁]) (qₙ, vₙ)) ↔
      ∃ p ∈ l, p.1 ≤ u₀ ∧ p.2 ≤ u₁ := by
    intro l
    induction l with
    | nil =>
      intro u₀ u₁
      simp [CounterNet.runRel_nil_iff, primeTwoCN]
    | cons hd tl ih =>
      intro u₀ u₁
      simp only [List.flatMap_cons, primeBlock, List.cons_append, List.mem_cons]
      constructor
      · rintro ⟨qₙ, vₙ, hfin, hrun⟩
        obtain ⟨r, v, hδ, hrest⟩ := (CounterNet.runRel_cons_iff _ _ _ _ _ _).mp hrun
        simp only [primeTwoCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hδ
        have hstep : (r = .skipBefore ∨ r = .check) ∧ CounterNet.vecDiff v ![u₀, u₁] = ![0, 0] := by
          rcases hδ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ |
            ⟨_, _, hv, hr⟩ | ⟨_, _, hv, hr⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
          · exact ⟨Or.inl hr, hv⟩
          · exact ⟨Or.inr hr, hv⟩
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
        obtain ⟨hr_or, hvec⟩ := hstep
        have hv : v = ![u₀, u₁] := vec2_of_vecDiff hvec (by omega) (by omega)
        subst hv
        rw [CounterNet.runRel_append_iff] at hrest
        obtain ⟨c₁, hcd, htl⟩ := hrest
        rcases hr_or with rfl | rfl
        · -- Stayed in `.skipBefore`: `c^hd.1 d^hd.2` keeps state `.skipBefore` and counters `![u₀, u₁]`
          have hskip_cd : ∀ (w : List PrimeAlpha) (c' : PrimeState × (Fin 2 → ℕ)),
              (∀ σ ∈ w, σ = .c ∨ σ = .d) →
              primeTwoCN.RunRel w (.skipBefore, ![u₀, u₁]) c' → c' = (.skipBefore, ![u₀, u₁]) := by
            intro w
            induction w with
            | nil =>
              intro c' _ h; rw [CounterNet.runRel_nil_iff] at h; exact h.symm
            | cons τ ws ihw =>
              intro c' hτs h
              obtain ⟨r', v', hδ', hrest'⟩ := (CounterNet.runRel_cons_iff _ _ _ _ _ _).mp h
              simp only [primeTwoCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hδ'
              have hτ := hτs τ (by simp)
              have hst : r' = .skipBefore ∧ CounterNet.vecDiff v' ![u₀, u₁] = ![0, 0] := by
                rcases hτ with rfl | rfl
                · rcases hδ' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hv', hr'⟩ |
                    ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
                    ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact ⟨hr', hv'⟩ | cases h
                · rcases hδ' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ |
                    ⟨_, _, hv', hr'⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
                    ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact ⟨hr', hv'⟩ | cases h
              obtain ⟨rfl, hvec'⟩ := hst
              have hv' : v' = ![u₀, u₁] := vec2_of_vecDiff hvec' (by omega) (by omega)
              subst hv'
              exact ihw c' (fun σ hσ => hτs σ (by simp [hσ])) hrest'
          have hc₁ : c₁ = (.skipBefore, ![u₀, u₁]) := by
            refine hskip_cd _ c₁ ?_ hcd
            intro σ hσ
            simp only [List.mem_append, List.mem_replicate] at hσ
            rcases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
          subst hc₁
          obtain ⟨p, hp, hle⟩ := (ih u₀ u₁).mp ⟨qₙ, vₙ, hfin, htl⟩
          exact ⟨p, Or.inr hp, hle⟩
        · -- Entered `.check`: sound on `c^hd.1 d^hd.2` gives `hd.1 ≤ u₀ ∧ hd.2 ≤ u₁`
          obtain ⟨h1, h2, _⟩ := primeTwoCN_check_cd_sound hd.1 hd.2 u₀ u₁ c₁ hcd
          exact ⟨hd, Or.inl rfl, h1, h2⟩
      · rintro ⟨p, rfl | hmem, h1, h2⟩
        · -- Check `hd`, then skip `tl`
          have hcd := primeTwoCN_check_cd p.1 p.2 u₀ u₁ h1 h2
          cases tl with
          | nil =>
            refine ⟨.check, ![u₀ - p.1, u₁ - p.2], by simp [primeTwoCN], ?_⟩
            rw [CounterNet.runRel_cons_iff]
            refine ⟨.check, ![u₀, u₁], ?_, by simpa using hcd⟩
            have h0 : CounterNet.vecDiff ![u₀, u₁] ![u₀, u₁] = ![0, 0] := by
              funext j; fin_cases j <;> simp [CounterNet.vecDiff]
            rw [h0]; simp [primeTwoCN]
          | cons hd₂ tl₂ =>
            refine ⟨.skipAfter, ![u₀ - p.1, u₁ - p.2], by simp [primeTwoCN], ?_⟩
            rw [CounterNet.runRel_cons_iff]
            refine ⟨.check, ![u₀, u₁], ?_, ?_⟩
            · have h0 : CounterNet.vecDiff ![u₀, u₁] ![u₀, u₁] = ![0, 0] := by
                funext j; fin_cases j <;> simp [CounterNet.vecDiff]
              rw [h0]; simp [primeTwoCN]
            · rw [CounterNet.runRel_append_iff]
              refine ⟨(.check, ![u₀ - p.1, u₁ - p.2]), hcd, ?_⟩
              simp only [List.flatMap_cons, List.cons_append]
              rw [CounterNet.runRel_cons_iff]
              refine ⟨.skipAfter, ![u₀ - p.1, u₁ - p.2], ?_, ?_⟩
              · have h0 : CounterNet.vecDiff ![u₀ - p.1, u₁ - p.2] ![u₀ - p.1, u₁ - p.2] = ![0, 0] := by
                  funext j; fin_cases j <;> simp [CounterNet.vecDiff]
                rw [h0]; simp [primeTwoCN]
              · refine primeTwoCN_skipAfter_run ?_ _
                intro σ hσ
                simp only [List.mem_append, List.mem_replicate, List.mem_flatMap] at hσ
                rcases hσ with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨q, _, hq⟩
                · simp
                · simp
                · exact mem_primeBlock_cds hq
        · -- Skip `hd`, recurse on `tl`
          obtain ⟨qₙ, vₙ, hfin, htl⟩ := (ih u₀ u₁).mpr ⟨p, hmem, h1, h2⟩
          refine ⟨qₙ, vₙ, hfin, ?_⟩
          rw [CounterNet.runRel_cons_iff]
          refine ⟨.skipBefore, ![u₀, u₁], ?_, ?_⟩
          · have h0 : CounterNet.vecDiff ![u₀, u₁] ![u₀, u₁] = ![0, 0] := by
              funext j; fin_cases j <;> simp [CounterNet.vecDiff]
            rw [h0]; simp [primeTwoCN]
          · rw [CounterNet.runRel_append_iff]
            refine ⟨(.skipBefore, ![u₀, u₁]), ?_, htl⟩
            refine primeTwoCN_skipBefore_run ?_ _
            intro σ hσ
            simp only [List.mem_append, List.mem_replicate] at hσ
            rcases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  -- Now relate `.pref` to `.skipBefore` on the first transition
  cases bs with
  | nil =>
    simp [CounterNet.runRel_nil_iff, primeTwoCN]
  | cons hd tl =>
    simp only [List.flatMap_cons, primeBlock, List.cons_append, List.mem_cons]
    constructor
    · rintro ⟨qₙ, vₙ, hfin, hrun⟩
      obtain ⟨r, v, hδ, hrest⟩ := (CounterNet.runRel_cons_iff _ _ _ _ _ _).mp hrun
      simp only [primeTwoCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hδ
      have hstep : (r = .skipBefore ∨ r = .check) ∧ CounterNet.vecDiff v ![x, y] = ![0, 0] := by
        rcases hδ with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, hv, hr⟩ | ⟨_, _, hv, hr⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact ⟨Or.inl hr, hv⟩ | exact ⟨Or.inr hr, hv⟩ | cases h
      obtain ⟨hr_or, hvec⟩ := hstep
      have hv : v = ![x, y] := vec2_of_vecDiff hvec (by omega) (by omega)
      subst hv
      have hrun_sb : primeTwoCN.RunRel (List.cons .sep (List.replicate hd.1 .c ++ List.replicate hd.2 .d ++
          tl.flatMap fun p => primeBlock p.1 p.2)) (.skipBefore, ![x, y]) (qₙ, vₙ) := by
        rw [CounterNet.runRel_cons_iff]
        refine ⟨r, ![x, y], ?_, hrest⟩
        have h0 : CounterNet.vecDiff ![x, y] ![x, y] = ![0, 0] := by
          funext j; fin_cases j <;> simp [CounterNet.vecDiff]
        rw [h0]
        rcases hr_or with rfl | rfl <;> simp [primeTwoCN]
      have := (hskip (hd :: tl) x y).mp ⟨qₙ, vₙ, hfin, by simpa [primeBlock] using hrun_sb⟩
      simpa using this
    · intro hex
      obtain ⟨qₙ, vₙ, hfin, hrun_sb⟩ := (hskip (hd :: tl) x y).mpr (by simpa using hex)
      simp only [List.flatMap_cons, primeBlock, List.cons_append] at hrun_sb
      obtain ⟨r, v, hδ, hrest⟩ := (CounterNet.runRel_cons_iff _ _ _ _ _ _).mp hrun_sb
      simp only [primeTwoCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hδ
      have hstep : (r = .skipBefore ∨ r = .check) ∧ CounterNet.vecDiff v ![x, y] = ![0, 0] := by
        rcases hδ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ |
          ⟨_, _, hv, hr⟩ | ⟨_, _, hv, hr⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          first | exact ⟨Or.inl hr, hv⟩ | exact ⟨Or.inr hr, hv⟩ | cases h
      obtain ⟨hr_or, hvec⟩ := hstep
      refine ⟨qₙ, vₙ, hfin, ?_⟩
      rw [CounterNet.runRel_cons_iff]
      refine ⟨r, v, ?_, hrest⟩
      rw [hvec]
      rcases hr_or with rfl | rfl <;> simp [primeTwoCN]

/-- **Exact `2^{M + 1}`-Slicing Property of `primeTwoLang`:**
For every `M : ℕ`, every subset `S : Finset (Fin (M + 1))`, and every `k : Fin (M + 1)`,
`primePref k.val (M - k.val) ++ primeSuffix M S ∈ primeTwoLang ↔ k ∈ S`. -/
theorem primeTwoLang_slice_iff (M : ℕ) (S : Finset (Fin (M + 1))) (k : Fin (M + 1)) :
    primePref k.val (M - k.val) ++ primeSuffix M S ∈ primeTwoLang ↔ k ∈ S := by
  rw [primeTwoLang, CounterNet.mem_language_append_iff]
  have hpref : ∀ q c, (∃ q₀ ∈ primeTwoCN.init,
      primeTwoCN.RunRel (primePref k.val (M - k.val)) (q₀, 0) (q, c)) ↔
      q = .pref ∧ c = ![k.val, M - k.val] := by
    intro q c
    simp only [primeTwoCN, Finset.mem_singleton, exists_eq_left]
    exact ⟨fun h => Prod.mk.inj ((primeTwoCN_run_pref_iff k.val (M - k.val) (q, c)).mp h),
      fun ⟨hq, hc⟩ => (primeTwoCN_run_pref_iff k.val (M - k.val) (q, c)).mpr (Prod.ext hq hc)⟩
  have h1 : (∃ q c, (∃ q₀ ∈ primeTwoCN.init,
        primeTwoCN.RunRel (primePref k.val (M - k.val)) (q₀, 0) (q, c)) ∧
      (∃ qₙ vₙ, qₙ ∈ primeTwoCN.final ∧ primeTwoCN.RunRel (primeSuffix M S) (q, c) (qₙ, vₙ))) ↔
      ∃ qₙ vₙ, qₙ ∈ primeTwoCN.final ∧
        primeTwoCN.RunRel (primeSuffix M S) (.pref, ![k.val, M - k.val]) (qₙ, vₙ) := by
    constructor
    · rintro ⟨q, c, hp, hs⟩
      obtain ⟨rfl, rfl⟩ := (hpref q c).mp hp
      exact hs
    · intro hs
      exact ⟨.pref, ![k.val, M - k.val], (hpref _ _).mpr ⟨rfl, rfl⟩, hs⟩
  rw [h1]
  have hsuf_eq : primeSuffix M S =
      (S.toList.map fun s => (s.val, M - s.val)).flatMap fun p => primeBlock p.1 p.2 := by
    simp [primeSuffix, List.flatMap_map]
  rw [hsuf_eq, primeTwoCN_blocks_accept_iff]
  simp only [List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨s, hs, heq⟩, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hsk : s = k := Fin.ext (by omega)
    rwa [← hsk]
  · intro hk
    exact ⟨(k.val, M - k.val), ⟨k, hk, rfl⟩, le_rfl, le_rfl⟩

open Classical in
/-- **Upward-Closure Cardinality-Rank Lemma for `1`-CNs:**
For any `1`-CN `K` and fixed prefix family `u : Fin (M + 1) → List α`, the acceptance slice
`{ s | u s ++ v ∈ K.language }` is uniquely determined by the per-state cardinalities
`q ↦ |{ s | ∃ c, K reaches (q, c) on u s ∧ K accepts v from (q, c) }| : Q → Fin (M + 2)`. -/
theorem oneCN_slice_determined_by_state_ranks {α Q : Type*} [Finite α] [Finite Q]
    (K : CounterNet α Q 1) (M : ℕ) (u : Fin (M + 1) → List α)
    (v₁ v₂ : List α)
    (hrank : ∀ q : Q,
       (Finset.univ.filter fun s : Fin (M + 1) =>
          ∃ c : ℕ, (∃ q₀ ∈ K.init, K.RunRel (u s) (q₀, 0) (q, fun _ => c)) ∧
            (∃ (qₙ : Q) (vₙ : Fin 1 → ℕ), qₙ ∈ K.final ∧ K.RunRel v₁ (q, fun _ => c) (qₙ, vₙ))).card =
       (Finset.univ.filter fun s : Fin (M + 1) =>
          ∃ c : ℕ, (∃ q₀ ∈ K.init, K.RunRel (u s) (q₀, 0) (q, fun _ => c)) ∧
            (∃ (qₙ : Q) (vₙ : Fin 1 → ℕ), qₙ ∈ K.final ∧ K.RunRel v₂ (q, fun _ => c) (qₙ, vₙ))).card) :
    ∀ s : Fin (M + 1), u s ++ v₁ ∈ K.language ↔ u s ++ v₂ ∈ K.language := by
  classical
  -- Helper: the set of starting counter values from which `(q, c)` accepts `v` is upward-closed in `ℕ`
  have hup : ∀ (q : Q) (v : List α) {c c' : ℕ}, c ≤ c' →
      (∃ (qₙ : Q) (vₙ : Fin 1 → ℕ), qₙ ∈ K.final ∧ K.RunRel v (q, fun _ => c) (qₙ, vₙ)) →
      (∃ (qₙ : Q) (vₙ : Fin 1 → ℕ), qₙ ∈ K.final ∧ K.RunRel v (q, fun _ => c') (qₙ, vₙ)) := by
    rintro q v c c' hle ⟨qₙ, vₙ, hqₙ, hrun⟩
    exact ⟨qₙ, _, hqₙ, CounterNet.runRel_mono hrun (fun _ => hle)⟩
  -- For any fixed `q`, one of the two upward-closed sets contains the other,
  -- hence one filtered finset contains the other.
  have hset_eq : ∀ q : Q,
      Finset.univ.filter (fun s : Fin (M + 1) =>
        ∃ c : ℕ, (∃ q₀ ∈ K.init, K.RunRel (u s) (q₀, 0) (q, fun _ => c)) ∧
          (∃ (qₙ : Q) (vₙ : Fin 1 → ℕ), qₙ ∈ K.final ∧ K.RunRel v₁ (q, fun _ => c) (qₙ, vₙ))) =
      Finset.univ.filter (fun s : Fin (M + 1) =>
        ∃ c : ℕ, (∃ q₀ ∈ K.init, K.RunRel (u s) (q₀, 0) (q, fun _ => c)) ∧
          (∃ (qₙ : Q) (vₙ : Fin 1 → ℕ), qₙ ∈ K.final ∧ K.RunRel v₂ (q, fun _ => c) (qₙ, vₙ))) := by
    intro q
    let A₁ : ℕ → Prop := fun c =>
      ∃ (qₙ : Q) (vₙ : Fin 1 → ℕ), qₙ ∈ K.final ∧ K.RunRel v₁ (q, fun _ => c) (qₙ, vₙ)
    let A₂ : ℕ → Prop := fun c =>
      ∃ (qₙ : Q) (vₙ : Fin 1 → ℕ), qₙ ∈ K.final ∧ K.RunRel v₂ (q, fun _ => c) (qₙ, vₙ)
    have hcomp : (∀ c, A₁ c → A₂ c) ∨ (∀ c, A₂ c → A₁ c) := by
      by_cases h12 : ∀ c, A₁ c → A₂ c
      · exact Or.inl h12
      · right
        push Not at h12
        rcases h12 with ⟨c₁, hc₁_1, hc₁_n2⟩
        intro c₂ hc₂_2
        have hlt : c₁ ≤ c₂ := by
          by_contra h
          exact hc₁_n2 (hup q v₂ (by omega : c₂ ≤ c₁) hc₂_2)
        exact hup q v₁ hlt hc₁_1
    have hcard_eq : (Finset.univ.filter fun s : Fin (M + 1) =>
        ∃ c : ℕ, (∃ q₀ ∈ K.init, K.RunRel (u s) (q₀, 0) (q, fun _ => c)) ∧ A₁ c).card =
        (Finset.univ.filter fun s : Fin (M + 1) =>
        ∃ c : ℕ, (∃ q₀ ∈ K.init, K.RunRel (u s) (q₀, 0) (q, fun _ => c)) ∧ A₂ c).card := by
      simpa [A₁, A₂] using hrank q
    rcases hcomp with h12 | h21
    · exact Finset.eq_of_subset_of_card_le
        (fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          rcases hs with ⟨c, hr, ha⟩
          exact ⟨c, hr, h12 c ha⟩)
        (le_of_eq hcard_eq.symm)
    · exact (Finset.eq_of_subset_of_card_le
        (fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          rcases hs with ⟨c, hr, ha⟩
          exact ⟨c, hr, h21 c ha⟩)
        (le_of_eq hcard_eq)).symm
  intro s
  rw [CounterNet.mem_language_append_iff, CounterNet.mem_language_append_iff]
  have h1vec : ∀ c : Fin 1 → ℕ, (fun _ : Fin 1 => c 0) = c := fun c => by
    funext j; fin_cases j; rfl
  constructor
  · rintro ⟨q, c, hr, ha⟩
    have hmem : s ∈ Finset.univ.filter (fun s : Fin (M + 1) =>
        ∃ c : ℕ, (∃ q₀ ∈ K.init, K.RunRel (u s) (q₀, 0) (q, fun _ => c)) ∧
          (∃ (qₙ : Q) (vₙ : Fin 1 → ℕ), qₙ ∈ K.final ∧ K.RunRel v₁ (q, fun _ => c) (qₙ, vₙ))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨c 0, by rwa [h1vec], by rwa [h1vec]⟩
    rw [hset_eq q] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨c', hr', ha'⟩
    exact ⟨q, fun _ => c', hr', ha'⟩
  · rintro ⟨q, c, hr, ha⟩
    have hmem : s ∈ Finset.univ.filter (fun s : Fin (M + 1) =>
        ∃ c : ℕ, (∃ q₀ ∈ K.init, K.RunRel (u s) (q₀, 0) (q, fun _ => c)) ∧
          (∃ (qₙ : Q) (vₙ : Fin 1 → ℕ), qₙ ∈ K.final ∧ K.RunRel v₂ (q, fun _ => c) (qₙ, vₙ))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨c 0, by rwa [h1vec], by rwa [h1vec]⟩
    rw [← hset_eq q] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨c', hr', ha'⟩
    exact ⟨q, fun _ => c', hr', ha'⟩

/-- Exponential beats polynomial: for every `D : ℕ`, there exists `M : ℕ` with
`(M + 2) ^ D < 2 ^ (M + 1)`. -/
theorem exists_pow_lt_two_pow (D : ℕ) : ∃ M : ℕ, (M + 2) ^ D < 2 ^ (M + 1) := by
  -- Use `n < 2 ^ n` inductively: for `M = 2 ^ (2 * D + 2)`, check `M + 2 ≤ 2 ^ (2 * D + 3)` and
  -- `(2 * D + 3) * D < 2 ^ (2 * D + 2) + 1`!
  let k : ℕ := 2 * D + 2
  refine ⟨2 ^ k, ?_⟩
  have hbase : 2 ^ k + 2 ≤ 2 ^ (k + 1) := by
    have hge : 2 ≤ 2 ^ k := by
      have hk1 : 1 ≤ k := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    omega
  have hexp : (k + 1) * D < 2 ^ k + 1 := by
    -- By induction on `D`: `(2 * D + 3) * D ≤ 2 ^ (2 * D + 2)`
    have haux : ∀ d : ℕ, (2 * d + 3) * d < 2 ^ (2 * d + 2) + 1 := by
      intro d
      induction d with
      | zero => norm_num
      | succ d ih =>
        have hstep : 2 ^ (2 * (d + 1) + 2) = 4 * 2 ^ (2 * d + 2) := by
          have : 2 * (d + 1) + 2 = (2 * d + 2) + 2 := by omega
          rw [this, pow_add]
          ring
        have hge : 4 ≤ 2 ^ (2 * d + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 * d + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hlin : 2 * (2 * d + 3) ≤ 3 * 2 ^ (2 * d + 2) := by
          have hd : 2 * d + 2 < 2 ^ (2 * d + 2) := Nat.lt_two_pow_self
          omega
        nlinarith
    exact haux D
  calc (2 ^ k + 2) ^ D
      ≤ (2 ^ (k + 1)) ^ D := Nat.pow_le_pow_left hbase D
    _ = 2 ^ ((k + 1) * D) := by rw [← pow_mul]
    _ < 2 ^ (2 ^ k + 1) := Nat.pow_lt_pow_right (by norm_num) hexp

/-- **Prime `2`-CN Theorem (`primeTwoLang_isDimPrime`):**
`primeTwoLang` is accepted by a 4-state `2`-CN and **cannot** be written as any finite intersection
of `1`-CN languages (Almagor et al., FoSSaCS 2024). -/
theorem primeTwoLang_isDimPrime : IsDimPrime 2 primeTwoLang := by
  classical
  refine ⟨primeTwoLang_inKCN_two, ?_⟩
  rintro ⟨t, Ls, hLs, heq⟩
  -- Unpack each `Ls r` as a `1`-CN `K r` over finite state type `Q r`
  have hunpack : ∀ r : Fin t, ∃ (Q : Type) (_ : Fintype Q) (K : CounterNet PrimeAlpha Q 1),
      K.language = Ls r := fun r => hLs r
  choose Q hQ K hK using hunpack
  have : ∀ r : Fin t, Fintype (Q r) := hQ
  let D : ℕ := ∑ r : Fin t, Fintype.card (Q r)
  obtain ⟨M, hM⟩ := exists_pow_lt_two_pow D
  let u : Fin (M + 1) → List PrimeAlpha := fun s => primePref s.val (M - s.val)
  -- Rank signature map `Φ : Finset (Fin (M + 1)) → ((Σ r : Fin t, Q r) → Fin (M + 2))`
  let rankFn : Finset (Fin (M + 1)) → (Σ r : Fin t, Q r) → Fin (M + 2) :=
    fun S rq =>
      ⟨(Finset.univ.filter fun s : Fin (M + 1) =>
        ∃ c : ℕ,
          (∃ q₀ ∈ (K rq.1).init, (K rq.1).RunRel (u s) (q₀, 0) (rq.2, fun _ => c)) ∧
          (∃ (qₙ : Q rq.1) (vₙ : Fin 1 → ℕ), qₙ ∈ (K rq.1).final ∧
            (K rq.1).RunRel (primeSuffix M S) (rq.2, fun _ => c) (qₙ, vₙ))).card,
       Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
  have hΦ_inj : Function.Injective rankFn := by
    intro S₁ S₂ hΦ
    ext k
    rw [← primeTwoLang_slice_iff M S₁ k, ← primeTwoLang_slice_iff M S₂ k, heq]
    rw [mem_iInf_language, mem_iInf_language]
    refine forall_congr' fun r => ?_
    rw [← hK r]
    refine oneCN_slice_determined_by_state_ranks (K r) M u (primeSuffix M S₁) (primeSuffix M S₂)
      (fun q => ?_) k
    have hq := congrArg Fin.val (congrFun hΦ ⟨r, q⟩)
    simpa [rankFn] using hq
  have hcard_le := Fintype.card_le_of_injective rankFn hΦ_inj
  simp only [Fintype.card_finset, Fintype.card_fun, Fintype.card_sigma, Fintype.card_fin] at hcard_le
  have hD : (∑ r : Fin t, Fintype.card (Q r)) = D := rfl
  rw [hD] at hcard_le
  omega

/-- **Nondeterministic vs. Deterministic `2`-CN Separation (`twoDCN_ssubset_twoCN`):**
Because every `2`-DCN language is dimension-`2` composite (`kdcn_isDimComposite_of_two_le`),
`primeTwoLang` is accepted by a `2`-CN yet by no `2`-DCN. -/
theorem twoDCN_ssubset_twoCN :
    InKCN 2 primeTwoLang ∧ ¬ InKDCN 2 primeTwoLang :=
  ⟨primeTwoLang_inKCN_two, fun hd =>
    primeTwoLang_isDimPrime.2 (kdcn_isDimComposite_of_two_le (le_refl 2) hd)⟩

end Primality

/-! ## Section 6: Master Synthesis Theorem -/

/-- **Master Synthesis for Almagor–Avni–Sinclair-Banks–Yeshurun (FoSSaCS 2024):**
Packages (1) the `0-CN = Reg = 0-DCN` discharge of `CounterNetsWanted`, (2) the strict infinite
dimension hierarchy `∀ k, k-CN ⊊ (k + 1)-CN` (in particular `0-CN = Reg ⊊ 1-CN ⊊ 2-CN`),
(3) deterministic coordinate decomposition `k-DCN ⊆ ⋂_k 1-DCN`, (4) dimension-`1` primality of
every non-regular `1`-CN, (5) dimension-`2` compositeness of `dimSepLang 2`, and (6) the concrete
4-state prime `2`-CN witness `primeTwoLang` separating `2-DCN ⊊ 2-CN`. -/
theorem almagor24_counter_net_dimension_core_main :
    (∀ (α : Type) [Finite α] (L : Language α),
      L.IsRegular ↔ ∃ (Q : Type) (_ : Finite Q) (A : CounterNet α Q 0), A.language = L) ∧
    (∀ k : ℕ, ∃ L : Language (DimSepAlpha (k + 1)), InKDCN (k + 1) L ∧ ¬ InKCN k L) ∧
    (∀ {α : Type} [Finite α] {k : ℕ}, 2 ≤ k → ∀ L : Language α,
      InKDCN k L → IsDimComposite k L) ∧
    (∀ {α : Type} [Finite α] (L : Language α),
      InKCN 1 L → ¬ L.IsRegular → IsDimPrime 1 L) ∧
    IsDimComposite 2 (dimSepLang 2) ∧
    IsDimPrime 2 primeTwoLang ∧
    (InKCN 2 primeTwoLang ∧ ¬ InKDCN 2 primeTwoLang) :=
  ⟨fun _ _ L => isRegular_iff_exists_zeroCN_language L,
   fun k => ⟨dimSepLang (k + 1), dimSepLang_inKDCN (k + 1), dimSepLang_not_inKCN_pred k⟩,
   fun hk _ h => kdcn_isDimComposite_of_two_le hk h,
   fun _ h1 hnr => oneCN_nonregular_isDimPrime h1 hnr,
   dimSepLang_isDimComposite (le_refl 2),
   primeTwoLang_isDimPrime,
   twoDCN_ssubset_twoCN⟩

end PNP.Almagor24CounterNetDimensionCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# `k`-Ary Cuckoo Hashing, `2`-Core Peeling, & Orientability Separation (`DGMPR '10`, `FP '12`, `FM '12`, `Lelarge '12`)

This module formalizes the `k`-ary cuckoo hashing and random `k`-uniform hypergraph phase
structure separating greedy `2`-core peeling (`c_k^{peel}`) from `2`-core orientability
(`c_k^{orient}`):

1. **Hypergraph `2`-Core Peeling, Hall Orientability, & `K_4^{(3)}` Witness (`Section 1`):**
   - Defines `KHypergraph n m k`, `Orientable`, synchronous `peelStep`, `twoCore`, and `Peelable`.
   - Proves Hall's criterion `Orientable H ↔ ∀ A, |A| ≤ |support A|`, exact `2`-core reduction
     `Orientable H ↔ OrientableSub H (twoCore H)` (and hence `Peelable H → Orientable H`), and
     constructs the explicit `K_4^{(3)}` witness (`4` triples on `4` vertices) whose `2`-core
     stalls immediately (`¬ Peelable k43Hypergraph`) while remaining orientable
     (`Orientable k43Hypergraph`).
2. **Decreasing `2`-Core Peeling Thresholds `c_k^{peel}` (`Section 2`):**
   - Formalizes `peelMap k c x = 1 - exp(-k c x^{k-1})`, `peelLoadCurve k x = -ln(1 - x)/(k x^{k-1})`,
     and `cPeel k = sInf { peelLoadCurve k x | x ∈ (0, 1) }`.
   - Proves the density-evolution convergence dichotomy (`Tendsto (peelIter k c) atTop (𝓝 0) ↔ c < cPeel k`),
     strict decreasing monotonicity `cPeel (k + 1) < cPeel k` for all `k ≥ 3`, and certified rational
     intervals bracketing `k = 3..6`:
     `cPeel 3 ≈ 0.8185 > cPeel 4 ≈ 0.7723 > cPeel 5 ≈ 0.7018 > cPeel 6 ≈ 0.6371`.
3. **Increasing `2`-Core Orientability Thresholds `c_k^{orient}` & Phase Gap (`Section 3`):**
   - Formalizes `orientCurve k x = (x + (1 - x) ln(1 - x)) / x^k` and `cOrient k`, proving the
     equivalence with the truncated-Poisson `2`-core degree equation `k = ξ (1 - e^{-ξ}) / (1 - (1+ξ)e^{-ξ})`.
   - Proves strict increasing monotonicity `cOrient k < cOrient (k + 1) < 1` for all `k ≥ 3`,
     certified rational intervals bracketing `k = 3..6`:
     `cOrient 3 ≈ 0.9179 < cOrient 4 ≈ 0.9768 < cOrient 5 ≈ 0.9924 < cOrient 6 ≈ 0.9974`,
     and the widening strict separation `cPeel k < cOrient k` for all `k ≥ 3`.

## Verified Literature

- Martin Dietzfelbinger, Andreas Goerdt, Michael Mitzenmacher, Andrea Montanari, Rasmus Pagh, and
  Michael Rink (2010), *Tight Thresholds for Cuckoo Hashing via XORSAT*, *ICALP 2010*,
  `doi:10.1007/978-3-642-14165-2_19`.
- Nikolaos Fountoulakis and Konstantinos Panagiotou (2012), *Sharp load thresholds for cuckoo
  hashing*, *Random Structures & Algorithms* 41(3):306–333, `doi:10.1002/rsa.20426`.
- Alan Frieze and Páll Melsted (2012), *Maximum matchings in random bipartite graphs and the
  space utilization of Cuckoo Hash tables*, *Random Structures & Algorithms* 41(3):334–364,
  `doi:10.1002/rsa.20427`.
- Marc Lelarge (2012), *A New Approach to the Orientation of Random Hypergraphs*, *SODA 2012*,
  pp. 251–264, `doi:10.1137/1.9781611973099.23`.
-/

set_option autoImplicit false

namespace PNP.KAryCuckooTwoCoreOrientabilityCore

open scoped BigOperators Topology
open Finset Filter

/-! ## Section 1: Hypergraph `2`-Core Peeling, Orientability, & `K_4^{(3)}` Witness -/

/-- A `k`-ary hypergraph with `n` hyperedges over `m` vertices (`endpoints i j` gives the `j`-th
vertex choice of hyperedge `i`). -/
structure KHypergraph (n m k : ℕ) where
  -- Tuple of `k` vertex endpoints for each hyperedge `i : Fin n`.
  endpoints : Fin n → Fin k → Fin m

/-- Set of candidate vertices `{endpoints i j | j : Fin k}` of hyperedge `i`. -/
def KHypergraph.choices {n m k : ℕ} (H : KHypergraph n m k) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.image (H.endpoints i)

/-- Vertex support spanned by a subset `A : Finset (Fin n)` of hyperedges. -/
def KHypergraph.support {n m k : ℕ} (H : KHypergraph n m k) (A : Finset (Fin n)) :
    Finset (Fin m) :=
  A.biUnion H.choices

/-- A subset `E` of hyperedges is orientable if there exists an injective assignment of each
`i ∈ E` to a vertex in `H.choices i`. -/
def OrientableSub {n m k : ℕ} (H : KHypergraph n m k) (E : Finset (Fin n)) : Prop :=
  ∃ f : {i : Fin n // i ∈ E} → Fin m, Function.Injective f ∧ ∀ i, f i ∈ H.choices i.1

/-- Full hypergraph orientability (`E = Finset.univ`). -/
def Orientable {n m k : ℕ} (H : KHypergraph n m k) : Prop :=
  ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i : Fin n, f i ∈ H.choices i

/-- Equivalence between `Orientable H` and `OrientableSub H Finset.univ`. -/
theorem orientable_iff_orientableSub_univ {n m k : ℕ} (H : KHypergraph n m k) :
    Orientable H ↔ OrientableSub H Finset.univ := by
  constructor
  · rintro ⟨f, hinj, hf⟩
    exact ⟨fun i => f i.1, fun i j heq => Subtype.ext (hinj heq), fun i => hf i.1⟩
  · rintro ⟨f, hinj, hf⟩
    exact ⟨fun i => f ⟨i, Finset.mem_univ i⟩,
      fun i j heq => congrArg Subtype.val (hinj heq),
      fun i => hf ⟨i, Finset.mem_univ i⟩⟩

/-- Hall's Marriage Theorem for `OrientableSub`: `E` is orientable iff every `A ⊆ E` satisfies
`A.card ≤ (H.support A).card`. -/
theorem orientableSub_iff_hall {n m k : ℕ} (H : KHypergraph n m k) (E : Finset (Fin n)) :
    OrientableSub H E ↔ ∀ A : Finset (Fin n), A ⊆ E → A.card ≤ (H.support A).card := by
  classical
  constructor
  · rintro ⟨f, hinj, hf⟩ A hAE
    let s : Finset {i : Fin n // i ∈ E} := A.attach.map
      ⟨fun x => ⟨x.1, hAE x.2⟩, fun x y h => Subtype.ext (Subtype.mk.inj h)⟩
    have himg : s.image f ⊆ H.support A := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨y.1, y.2, hf _⟩
    have hs_card : s.card = A.card := by
      simp [s]
    calc
      A.card = s.card := hs_card.symm
      _ = (s.image f).card := (Finset.card_image_of_injective s hinj).symm
      _ ≤ (H.support A).card := Finset.card_le_card himg
  · intro hHall
    have hHallSub : ∀ s : Finset {i : Fin n // i ∈ E},
        s.card ≤ (s.biUnion fun i => H.choices i.1).card := by
      intro s
      let A : Finset (Fin n) := s.image Subtype.val
      have hAE : A ⊆ E := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
        exact x.2
      have hcardA : A.card = s.card := Finset.card_image_of_injective s Subtype.coe_injective
      have hsup : H.support A = s.biUnion (fun i => H.choices i.1) := by
        ext v
        simp only [KHypergraph.support, Finset.mem_biUnion, A, Finset.mem_image]
        constructor
        · rintro ⟨i, ⟨x, hx, rfl⟩, hv⟩; exact ⟨x, hx, hv⟩
        · rintro ⟨x, hx, hv⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, hv⟩
      rw [← hcardA, ← hsup]
      exact hHall A hAE
    exact (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i : {i : Fin n // i ∈ E} => H.choices i.1)).mp hHallSub

/-- Active degree of vertex `v` in hyperedge subset `active`. -/
def degIn {n m k : ℕ} (H : KHypergraph n m k) (active : Finset (Fin n)) (v : Fin m) : ℕ :=
  (active.filter (fun i => v ∈ H.choices i)).card

/-- One synchronous `2`-core peeling round: retain only hyperedges whose every endpoint vertex
has active degree at least `2`. -/
def peelStep {n m k : ℕ} (H : KHypergraph n m k) (active : Finset (Fin n)) : Finset (Fin n) :=
  active.filter (fun i => ∀ v ∈ H.choices i, 2 ≤ degIn H active v)

/-- `peelStep` returns a subset of `active`. -/
theorem peelStep_subset {n m k : ℕ} (H : KHypergraph n m k) (active : Finset (Fin n)) :
    peelStep H active ⊆ active := Finset.filter_subset _ active

/-- `t`-step iterated synchronous peeling starting from all hyperedges `Finset.univ`. -/
def twoCoreIter {n m k : ℕ} (H : KHypergraph n m k) (t : ℕ) : Finset (Fin n) :=
  Nat.iterate (peelStep H) t Finset.univ

/-- Hypergraph `2`-core obtained after `n` synchronous peeling steps. -/
def twoCore {n m k : ℕ} (H : KHypergraph n m k) : Finset (Fin n) :=
  twoCoreIter H n

/-- A hypergraph is peelable if greedy `2`-core peeling empties all hyperedges. -/
def Peelable {n m k : ℕ} (H : KHypergraph n m k) : Prop :=
  twoCore H = ∅

/-- `twoCoreIter H` is antitone in `t`. -/
theorem twoCoreIter_antitone {n m k : ℕ} (H : KHypergraph n m k) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) : twoCoreIter H t₂ ⊆ twoCoreIter H t₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
      have hd : twoCoreIter H (t₁ + d + 1) = peelStep H (twoCoreIter H (t₁ + d)) := by
        simp [twoCoreIter, Function.iterate_succ_apply']
      exact (hd ▸ peelStep_subset H _).trans (ih (by omega))

/-- If `twoCoreIter H` hits a fixed point at some step `t`, it remains equal for all later steps. -/
theorem twoCoreIter_fixed_of_le {n m k : ℕ} (H : KHypergraph n m k) {t : ℕ}
    (hfix : peelStep H (twoCoreIter H t) = twoCoreIter H t) :
    ∀ s ≥ t, twoCoreIter H s = twoCoreIter H t := by
  intro s hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : twoCoreIter H (t + (d + 1)) = peelStep H (twoCoreIter H (t + d)) := by
      rw [← Nat.add_assoc]
      simp [twoCoreIter, Function.iterate_succ_apply']
    rw [hd, ih (by omega), hfix]

/-- Synchronous `2`-core peeling reaches a fixed point within `n` steps (`peelStep H (twoCore H) = twoCore H`). -/
theorem twoCore_fixed {n m k : ℕ} (H : KHypergraph n m k) :
    peelStep H (twoCore H) = twoCore H := by
  by_contra hne
  have hstrict : ∀ t ≤ n, (twoCoreIter H (t + 1)).card < (twoCoreIter H t).card := by
    intro t ht
    have hneq : peelStep H (twoCoreIter H t) ≠ twoCoreIter H t := by
      intro hfix
      have h1 := twoCoreIter_fixed_of_le H hfix n ht
      exact hne (by rw [twoCore, h1, hfix])
    have hsub : twoCoreIter H (t + 1) ⊂ twoCoreIter H t := by
      rw [Finset.ssubset_iff_subset_ne]
      have hstep : twoCoreIter H (t + 1) = peelStep H (twoCoreIter H t) := by
        simp [twoCoreIter, Function.iterate_succ_apply']
      exact ⟨hstep ▸ peelStep_subset H _, hstep ▸ hneq⟩
    exact Finset.card_lt_card hsub
  have hdrop : ∀ t ≤ n + 1, (twoCoreIter H t).card + t ≤ n := by
    intro t ht
    induction t with
    | zero => simp [twoCoreIter]
    | succ t ih =>
        have h1 := hstrict t (by omega)
        have h2 := ih (by omega)
        omega
  have hfin := hdrop (n + 1) le_rfl
  omega

/-- Every hyperedge in `twoCore H` has every vertex of active degree at least `2`. -/
theorem degIn_ge_two_of_mem_twoCore {n m k : ℕ} (H : KHypergraph n m k) {i : Fin n}
    (hi : i ∈ twoCore H) {v : Fin m} (hv : v ∈ H.choices i) :
    2 ≤ degIn H (twoCore H) v := by
  have hi' : i ∈ peelStep H (twoCore H) := by rwa [twoCore_fixed]
  exact (Finset.mem_filter.mp hi').2 v hv

/-- **Single-step peeling equivalence (`orientableSub_peelStep_iff`):**
A hyperedge set `active` is orientable if and only if its peeled remainder `peelStep H active`
is orientable. -/
theorem orientableSub_peelStep_iff {n m k : ℕ} (H : KHypergraph n m k) (active : Finset (Fin n)) :
    OrientableSub H active ↔ OrientableSub H (peelStep H active) := by
  classical
  constructor
  · rintro ⟨f, hinj, hf⟩
    let emb : {i : Fin n // i ∈ peelStep H active} → {i : Fin n // i ∈ active} :=
      fun x => ⟨x.1, peelStep_subset H active x.2⟩
    exact ⟨fun x => f (emb x), fun x y heq => by
      exact Subtype.ext (Subtype.mk.inj (hinj heq)), fun x => hf (emb x)⟩
  · rintro ⟨f, hinj, hf⟩
    -- Every `i ∈ active \ peelStep H active` has a unique degree-1 witness vertex `v_i`.
    have hwit : ∀ i : Fin n, i ∈ active → i ∉ peelStep H active →
        ∃ v ∈ H.choices i, ∀ j ∈ active, v ∈ H.choices j → j = i := by
      intro i hi hnot
      have hneg : ¬ ∀ v ∈ H.choices i, 2 ≤ degIn H active v := fun h =>
        hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
      push Not at hneg
      rcases hneg with ⟨v, hv, hdeg⟩
      refine ⟨v, hv, fun j hj hvo => ?_⟩
      have hi_mem : i ∈ active.filter (fun e => v ∈ H.choices e) := Finset.mem_filter.mpr ⟨hi, hv⟩
      have hj_mem : j ∈ active.filter (fun e => v ∈ H.choices e) := Finset.mem_filter.mpr ⟨hj, hvo⟩
      by_contra hne
      have hcard : 2 ≤ degIn H active v := by
        unfold degIn
        have hsub : {i, j} ⊆ active.filter (fun e => v ∈ H.choices e) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hne)
        exact h2 ▸ Finset.card_le_card hsub
      omega
    let g : {i : Fin n // i ∈ active} → Fin m := fun x =>
      if hx : x.1 ∈ peelStep H active then f ⟨x.1, hx⟩
      else (hwit x.1 x.2 hx).choose
    refine ⟨g, ?_, ?_⟩
    · intro x y heq
      by_cases hx : x.1 ∈ peelStep H active <;> by_cases hy : y.1 ∈ peelStep H active
      · simp only [g, hx, hy, ↓reduceDIte] at heq
        exact Subtype.ext (Subtype.mk.inj (hinj heq))
      · exfalso
        simp only [g, hx, hy, ↓reduceDIte] at heq
        have hfx : f ⟨x.1, hx⟩ ∈ H.choices x.1 := hf ⟨x.1, hx⟩
        rw [heq] at hfx
        have huniq := (hwit y.1 y.2 hy).choose_spec.2 x.1 x.2 hfx
        rw [huniq] at hx
        exact hy hx
      · exfalso
        simp only [g, hx, hy, ↓reduceDIte] at heq
        have hfy : f ⟨y.1, hy⟩ ∈ H.choices y.1 := hf ⟨y.1, hy⟩
        rw [← heq] at hfy
        have huniq := (hwit x.1 x.2 hx).choose_spec.2 y.1 y.2 hfy
        rw [huniq] at hy
        exact hx hy
      · simp only [g, hx, hy, ↓reduceDIte] at heq
        have hy_ch : (hwit y.1 y.2 hy).choose ∈ H.choices y.1 :=
          (hwit y.1 y.2 hy).choose_spec.1
        rw [← heq] at hy_ch
        exact Subtype.ext ((hwit x.1 x.2 hx).choose_spec.2 y.1 y.2 hy_ch).symm
    · intro x
      by_cases hx : x.1 ∈ peelStep H active
      · simp only [g, hx, ↓reduceDIte]; exact hf ⟨x.1, hx⟩
      · simp only [g, hx, ↓reduceDIte]; exact (hwit x.1 x.2 hx).choose_spec.1

/-- **`2`-Core Orientability Reduction (`orientable_iff_twoCore_orientable`):**
A hypergraph `H` is orientable if and only if its `2`-core `twoCore H` is orientable. -/
theorem orientable_iff_twoCore_orientable {n m k : ℕ} (H : KHypergraph n m k) :
    Orientable H ↔ OrientableSub H (twoCore H) := by
  rw [orientable_iff_orientableSub_univ]
  have hind : ∀ t : ℕ, OrientableSub H Finset.univ ↔ OrientableSub H (twoCoreIter H t) := by
    intro t
    induction t with
    | zero => simp [twoCoreIter]
    | succ t ih =>
        have hstep : twoCoreIter H (t + 1) = peelStep H (twoCoreIter H t) := by
          simp [twoCoreIter, Function.iterate_succ_apply']
        rw [hstep, ← orientableSub_peelStep_iff, ih]
  exact hind n

/-- **Peelability implies orientability (`peelable_imp_orientable`):** every peelable hypergraph
(`twoCore H = ∅`) is orientable. -/
theorem peelable_imp_orientable {n m k : ℕ} (H : KHypergraph n m k) (hp : Peelable H) :
    Orientable H := by
  rw [orientable_iff_twoCore_orientable, hp]
  exact ⟨fun x => absurd x.2 (Finset.notMem_empty x.1),
    fun x => absurd x.2 (Finset.notMem_empty x.1),
    fun x => absurd x.2 (Finset.notMem_empty x.1)⟩

/-- Explicit `K_4^{(3)}` (`3`-uniform hypergraph on `4` vertices with all `4` triples). -/
def k43Hypergraph : KHypergraph 4 4 3 where
  endpoints
    | ⟨0, _⟩ => ![1, 2, 3]
    | ⟨1, _⟩ => ![0, 2, 3]
    | ⟨2, _⟩ => ![0, 1, 3]
    | ⟨3, _⟩ => ![0, 1, 2]

/-- Explicit injective cyclic orientation `0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 0` of `K_4^{(3)}`. -/
def k43Orient : Fin 4 → Fin 4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 0

/-- **Explicit `K_4^{(3)}` `2`-Core-Stalled Orientable Witness (`k43_twoCore_stalled_yet_orientable`):**
`K_4^{(3)}` (`4` hyperedges of size `3` on `4` vertices) stalls immediately at `2`-core peeling
(`twoCore k43Hypergraph = Finset.univ`, `¬ Peelable k43Hypergraph`) because every vertex has degree
`3 ≥ 2`, yet `K_4^{(3)}` is orientable via `k43Orient`! -/
theorem k43_twoCore_stalled_yet_orientable :
    twoCore k43Hypergraph = Finset.univ ∧ ¬ Peelable k43Hypergraph ∧ Orientable k43Hypergraph := by
  have hstep : peelStep k43Hypergraph Finset.univ = Finset.univ := by decide
  have hiter : ∀ t : ℕ, twoCoreIter k43Hypergraph t = Finset.univ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        have hs : twoCoreIter k43Hypergraph (t + 1) =
            peelStep k43Hypergraph (twoCoreIter k43Hypergraph t) := by
          simp [twoCoreIter, Function.iterate_succ_apply']
        rw [hs, ih, hstep]
  have hcore : twoCore k43Hypergraph = Finset.univ := hiter 4
  have hnp : ¬ Peelable k43Hypergraph := by
    intro hp
    rw [Peelable, hcore] at hp
    have : (Finset.univ : Finset (Fin 4)).card = 0 := by rw [hp]; simp
    simp at this
  have hor : Orientable k43Hypergraph := by
    refine ⟨k43Orient, ?_, ?_⟩ <;> decide
  exact ⟨hcore, hnp, hor⟩

/-! ## Section 2: Certified Exponential Bounds & Decreasing `2`-Core Peeling Thresholds `c_k^{peel}` -/

section ExpBounds

/-- Lower Taylor sum for `exp(y)` on `[0, 1]`. -/
def expUnitLoQ (y : ℚ) (N : ℕ) : ℚ :=
  ∑ m ∈ Finset.range N, y ^ m / (Nat.factorial m : ℚ)

/-- Upper Taylor bound for `exp(y)` on `[0, 1]` using Mathlib's `Real.exp_bound'`. -/
def expUnitHiQ (y : ℚ) (N : ℕ) : ℚ :=
  expUnitLoQ y N + y ^ N * ((N : ℚ) + 1) / ((Nat.factorial N : ℚ) * (N : ℚ))

/-- Certified lower rational bound for `exp(-x)` via `M`-fold splitting `y = x / M`. -/
def expNegLoQ (x : ℚ) (M N : ℕ) : ℚ :=
  (1 / expUnitHiQ (x / M) N) ^ M

/-- Certified upper rational bound for `exp(-x)` via `M`-fold splitting `y = x / M`. -/
def expNegHiQ (x : ℚ) (M N : ℕ) : ℚ :=
  (1 / expUnitLoQ (x / M) N) ^ M

/-- `expUnitLoQ` is strictly positive for `0 ≤ y` and `1 ≤ N`. -/
theorem expUnitLoQ_pos {y : ℚ} (hy : 0 ≤ y) {N : ℕ} (hN : 0 < N) : 0 < expUnitLoQ y N := by
  unfold expUnitLoQ
  have h0 : y ^ 0 / (Nat.factorial 0 : ℚ) ≤
      ∑ m ∈ Finset.range N, y ^ m / (Nat.factorial m : ℚ) :=
    Finset.single_le_sum (f := fun m => y ^ m / (Nat.factorial m : ℚ))
      (fun m _ => by positivity) (Finset.mem_range.mpr hN)
  have h0pos : (0 : ℚ) < y ^ 0 / (Nat.factorial 0 : ℚ) := by simp
  linarith

/-- Soundness of the rational interval `[expUnitLoQ y N, expUnitHiQ y N]` for `Real.exp y`
when `0 ≤ y ≤ 1` and `0 < N`. -/
theorem expUnit_bounds {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {N : ℕ} (hN : 0 < N) :
    (expUnitLoQ y N : ℝ) ≤ Real.exp (y : ℝ) ∧ Real.exp (y : ℝ) ≤ (expUnitHiQ y N : ℝ) := by
  have hy0R : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0
  have hy1R : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  constructor
  · unfold expUnitLoQ
    push_cast
    exact Real.sum_le_exp_of_nonneg hy0R N
  · unfold expUnitHiQ expUnitLoQ
    push_cast
    simpa [add_assoc] using Real.exp_bound' hy0R hy1R hN

/-- Soundness of `[expNegLoQ x M N, expNegHiQ x M N]` for `Real.exp (-(x : ℝ))`. -/
theorem expNeg_bounds {x : ℚ} (hx0 : 0 ≤ x) {M N : ℕ} (hM : 0 < M) (hxM : x ≤ M)
    (hN : 0 < N) :
    (expNegLoQ x M N : ℝ) ≤ Real.exp (-(x : ℝ)) ∧
      Real.exp (-(x : ℝ)) ≤ (expNegHiQ x M N : ℝ) := by
  have hy0 : 0 ≤ x / (M : ℚ) := div_nonneg hx0 (by positivity)
  have hy1 : x / (M : ℚ) ≤ 1 := (div_le_one (by exact_mod_cast hM)).mpr hxM
  have hb := expUnit_bounds hy0 hy1 hN
  have hlo_pos : (0 : ℝ) < (expUnitLoQ (x / (M : ℚ)) N : ℝ) := by
    exact_mod_cast expUnitLoQ_pos hy0 hN
  have hhi_pos : (0 : ℝ) < (expUnitHiQ (x / (M : ℚ)) N : ℝ) := lt_of_lt_of_le hlo_pos
    (by exact_mod_cast le_trans hb.1 hb.2)
  have heq : Real.exp (-(x : ℝ)) = (1 / Real.exp ((x / (M : ℚ) : ℚ) : ℝ)) ^ M := by
    rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    push_cast
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
    field_simp [hM0]
  have hstep_lo : (1 : ℝ) / (expUnitHiQ (x / (M : ℚ)) N : ℝ) ≤
      1 / Real.exp ((x / (M : ℚ) : ℚ) : ℝ) :=
    one_div_le_one_div_of_le (lt_of_lt_of_le hlo_pos hb.1) hb.2
  have hstep_hi : (1 : ℝ) / Real.exp ((x / (M : ℚ) : ℚ) : ℝ) ≤
      1 / (expUnitLoQ (x / (M : ℚ)) N : ℝ) :=
    one_div_le_one_div_of_le hlo_pos hb.1
  unfold expNegLoQ expNegHiQ
  rw [heq]
  push_cast
  constructor
  · simpa [one_div] using pow_le_pow_left₀ (by positivity) hstep_lo M
  · simpa [one_div] using pow_le_pow_left₀ (by positivity) hstep_hi M

end ExpBounds

section PeelingThresholds

/-- Hypergraph `2`-core peeling density-evolution map `1 - exp(-k * c * x^{k - 1})`. -/
noncomputable def peelMap (k : ℕ) (c x : ℝ) : ℝ :=
  1 - Real.exp (-((k : ℝ) * c * x ^ (k - 1)))

/-- Peeling density-evolution trajectory starting from `x_0 = 1`. -/
noncomputable def peelIter (k : ℕ) (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => peelMap k c (peelIter k c t)

/-- Load threshold curve `peelLoadCurve k x = -ln(1 - x) / (k * x^{k - 1})` for `x ∈ (0, 1)`. -/
noncomputable def peelLoadCurve (k : ℕ) (x : ℝ) : ℝ :=
  -Real.log (1 - x) / ((k : ℝ) * x ^ (k - 1))

/-- Transformed peeling load curve `t / (k * (1 - exp(-t))^{k - 1})` under `x = 1 - exp(-t)`. -/
noncomputable def peelCurveT (k : ℕ) (t : ℝ) : ℝ :=
  t / ((k : ℝ) * (1 - Real.exp (-t)) ^ (k - 1))

/-- Derivative sign numerator for `peelCurveT k t`: `1 - (1 + (k - 1) * t) * exp(-t)`. -/
noncomputable def peelSign (k : ℕ) (t : ℝ) : ℝ :=
  1 - (1 + ((k : ℝ) - 1) * t) * Real.exp (-t)

/-- Infimal `2`-core peeling threshold `c_k^{peel} = inf_{x ∈ (0, 1)} (-ln(1 - x) / (k x^{k - 1}))`. -/
noncomputable def cPeel (k : ℕ) : ℝ :=
  sInf {y : ℝ | ∃ x ∈ Set.Ioo (0 : ℝ) 1, y = peelLoadCurve k x}

/-- Equivalence `peelLoadCurve k (1 - exp(-t)) = peelCurveT k t` for all `t : ℝ`. -/
theorem peelLoadCurve_one_sub_exp (k : ℕ) (t : ℝ) :
    peelLoadCurve k (1 - Real.exp (-t)) = peelCurveT k t := by
  unfold peelLoadCurve peelCurveT
  rw [show 1 - (1 - Real.exp (-t)) = Real.exp (-t) by ring, Real.log_exp]
  ring

/-- Range equivalence between `peelLoadCurve k` on `(0, 1)` and `peelCurveT k` on `(0, ∞)`. -/
theorem peelLoadCurve_image_eq_peelCurveT (k : ℕ) :
    {y : ℝ | ∃ x ∈ Set.Ioo (0 : ℝ) 1, y = peelLoadCurve k x} =
      {y : ℝ | ∃ t > 0, y = peelCurveT k t} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-Real.log (1 - x), ?_, ?_⟩
    · have h1 : 0 < 1 - x := by linarith [hx.2]
      have h2 : 1 - x < 1 := by linarith [hx.1]
      linarith [Real.log_neg h1 h2]
    · rw [← peelLoadCurve_one_sub_exp]
      have h1 : 0 < 1 - x := by linarith [hx.2]
      rw [neg_neg, Real.exp_log h1, sub_sub_cancel]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨1 - Real.exp (-t), ?_, (peelLoadCurve_one_sub_exp k t).symm⟩
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- `peelLoadCurve k x` is strictly positive on `x ∈ (0, 1)` whenever `1 ≤ k`. -/
theorem peelLoadCurve_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < peelLoadCurve k x := by
  unfold peelLoadCurve
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 1 - x < 1 := by linarith [hx.1]
  have hneg : 0 < -Real.log (1 - x) := neg_pos.mpr (Real.log_neg h1 h2)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 < x := hx.1
  positivity

/-- Lower bound `0 ≤ cPeel k` for `1 ≤ k`. -/
theorem cPeel_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ cPeel k := by
  unfold cPeel
  apply Real.sInf_nonneg
  rintro y ⟨x, hx, rfl⟩
  exact le_of_lt (peelLoadCurve_pos hk hx)

/-- Any `x ∈ (0, 1)` yields an upper bound `cPeel k ≤ peelLoadCurve k x`. -/
theorem cPeel_le_curve {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    cPeel k ≤ peelLoadCurve k x := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact le_of_lt (peelLoadCurve_pos hk hz)
  · exact ⟨x, hx, rfl⟩

/-- Any `t > 0` yields an upper bound `cPeel k ≤ peelCurveT k t`. -/
theorem cPeel_le_curveT {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    cPeel k ≤ peelCurveT k t := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [← peelLoadCurve_one_sub_exp]
  exact cPeel_le_curve hk ⟨by linarith, by linarith⟩

/-- Monotonicity of `peelMap k c` on `[0, 1]` when `0 ≤ c`. -/
theorem peelMap_monotoneOn {k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (peelMap k c) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold peelMap
  have hpow : x ^ (k - 1) ≤ y ^ (k - 1) := pow_le_pow_left₀ hx.1 hxy (k - 1)
  have hexp : Real.exp (-((k : ℝ) * c * y ^ (k - 1))) ≤
      Real.exp (-((k : ℝ) * c * x ^ (k - 1))) := by
    apply Real.exp_le_exp.mpr
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hk0 hc)
    linarith
  linarith

/-- Equivalence `peelMap k c x < x ↔ c < peelLoadCurve k x` for `x ∈ (0, 1)` and `1 ≤ k`. -/
theorem peelMap_lt_iff {k : ℕ} (hk : 1 ≤ k) (c : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    peelMap k c x < x ↔ c < peelLoadCurve k x := by
  unfold peelMap peelLoadCurve
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hxk : 0 < x ^ (k - 1) := pow_pos hx.1 (k - 1)
  have hden : 0 < (k : ℝ) * x ^ (k - 1) := mul_pos hk0 hxk
  rw [show (1 - Real.exp (-((k : ℝ) * c * x ^ (k - 1))) < x) ↔
      (1 - x < Real.exp (-((k : ℝ) * c * x ^ (k - 1)))) by constructor <;> intro h <;> linarith]
  rw [← Real.log_lt_iff_lt_exp h1x, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- For `2 ≤ k`, `0 ≤ c`, `peelIter k c` is antitone and stays in `[0, 1]`. -/
theorem peelIter_mem_Icc_and_antitone {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c) :
    (∀ t : ℕ, peelIter k c t ∈ Set.Icc (0 : ℝ) 1) ∧ Antitone (peelIter k c) := by
  have hstep : ∀ x ∈ Set.Icc (0 : ℝ) 1, peelMap k c x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    unfold peelMap
    have hx0 : 0 ≤ x := hx.1
    have hnn : 0 ≤ (k : ℝ) * c * x ^ (k - 1) := by positivity
    have hexp1 : Real.exp (-((k : ℝ) * c * x ^ (k - 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hexp0 : 0 ≤ Real.exp (-((k : ℝ) * c * x ^ (k - 1))) := (Real.exp_pos _).le
    exact ⟨by linarith, by linarith⟩
  have hmem : ∀ t : ℕ, peelIter k c t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    induction t with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ t ih => exact hstep _ ih
  have hanti : ∀ t : ℕ, peelIter k c (t + 1) ≤ peelIter k c t := by
    intro t
    induction t with
    | zero => exact (hmem 1).2
    | succ t ih => exact peelMap_monotoneOn hc (hmem (t + 1)) (hmem t) ih
  exact ⟨hmem, antitone_nat_of_succ_le hanti⟩

/-- **Peeling Density-Evolution Convergence Dichotomy (`peelIter_tendsto_zero_iff`):**
For `3 ≤ k` and `0 ≤ c`, peeling converges to `0` (`Tendsto (peelIter k c) atTop (𝓝 0)`) if
and only if `peelMap k c x < x` on `(0, 1)`. -/
theorem peelIter_tendsto_zero_iff {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (peelIter k c) atTop (𝓝 0) ↔ ∀ x ∈ Set.Ioo (0 : ℝ) 1, peelMap k c x < x := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hmem, hanti⟩ := peelIter_mem_Icc_and_antitone hk2 hc
  have hcont : Continuous (peelMap k c) := by
    unfold peelMap
    exact continuous_const.sub (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_pow (k - 1))).neg))
  constructor
  · intro htend x hx
    by_contra hle
    push Not at hle
    have hx_le : ∀ t : ℕ, x ≤ peelIter k c t := by
      intro t
      induction t with
      | zero => exact hx.2.le
      | succ t ih =>
          exact le_trans hle (peelMap_monotoneOn hc ⟨hx.1.le, hx.2.le⟩ (hmem t) ih)
    have hlim : x ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hx_le)
    linarith [hx.1]
  · intro hstrict
    have hbdd : BddBelow (Set.range (peelIter k c)) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hmem t).1⟩
    have hL := tendsto_atTop_ciInf hanti hbdd
    set L : ℝ := ⨅ t, peelIter k c t
    have hL0 : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun t => (hmem t).1)
    have h1_lt : peelIter k c 1 < 1 := by
      simp only [peelIter, peelMap, one_pow, mul_one]
      have hpos : 0 < Real.exp (-((k : ℝ) * c)) := Real.exp_pos _
      linarith
    have hL_lt1 : L < 1 := lt_of_le_of_lt (ciInf_le hbdd 1) h1_lt
    have hfix : peelMap k c L = L := by
      have h1 : Tendsto (fun t => peelIter k c (t + 1)) atTop (𝓝 L) :=
        hL.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun t => peelMap k c (peelIter k c t)) atTop (𝓝 (peelMap k c L)) :=
        hcont.continuousAt.tendsto.comp hL
      exact tendsto_nhds_unique h2 h1
    have hL_eq0 : L = 0 := by
      by_contra hne
      have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
      exact absurd hfix (ne_of_lt (hstrict L ⟨hLpos, hL_lt1⟩))
    simpa [hL_eq0] using hL

/-- Derivative of `peelSign k t` is `exp(-t) * ((k - 1) * t - (k - 2))`. -/
theorem hasDerivAt_peelSign (k : ℕ) (t : ℝ) :
    HasDerivAt (peelSign k) (Real.exp (-t) * (((k : ℝ) - 1) * t - ((k : ℝ) - 2))) t := by
  unfold peelSign
  have h1 : HasDerivAt (fun s => 1 + ((k : ℝ) - 1) * s) (0 + ((k : ℝ) - 1) * 1) t :=
    (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul ((k : ℝ) - 1))
  have h2 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_id t).neg.exp
  have h := (hasDerivAt_const t (1 : ℝ)).sub (h1.mul h2)
  convert h using 1
  ring

/-- `peelSign k 0 = 0` for every `k`. -/
theorem peelSign_zero (k : ℕ) : peelSign k 0 = 0 := by
  simp [peelSign]

/-- For `3 ≤ k`, `peelSign k` is strictly negative on `(0, (k - 2)/(k - 1)]` and strictly
increasing on `[(k - 2)/(k - 1), ∞)`. -/
theorem peelSign_behavior {k : ℕ} (hk : 3 ≤ k) :
    (∀ t, 0 < t → t ≤ ((k : ℝ) - 2) / ((k : ℝ) - 1) → peelSign k t < 0) ∧
    StrictMonoOn (peelSign k) (Set.Ici (((k : ℝ) - 2) / ((k : ℝ) - 1))) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hanti : StrictAntiOn (peelSign k) (Set.Icc 0 (((k : ℝ) - 2) / ((k : ℝ) - 1))) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hasDerivAt_peelSign k t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_peelSign k t).deriv]
    have hlt : ((k : ℝ) - 1) * t - ((k : ℝ) - 2) < 0 := by
      have := (lt_div_iff₀ hk1).mp ht.2
      linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hlt
  have hmono : StrictMonoOn (peelSign k) (Set.Ici (((k : ℝ) - 2) / ((k : ℝ) - 1))) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t _ => (hasDerivAt_peelSign k t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_peelSign k t).deriv]
    have hgt : 0 < ((k : ℝ) - 1) * t - ((k : ℝ) - 2) := by
      have := (div_lt_iff₀ hk1).mp ht
      linarith
    exact mul_pos (Real.exp_pos _) hgt
  refine ⟨fun t ht0 htb => ?_, hmono⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (((k : ℝ) - 2) / ((k : ℝ) - 1)) :=
    ⟨le_rfl, div_nonneg hk2.le hk1.le⟩
  have ht_mem : t ∈ Set.Icc 0 (((k : ℝ) - 2) / ((k : ℝ) - 1)) := ⟨ht0.le, htb⟩
  simpa [peelSign_zero] using hanti h0_mem ht_mem ht0

/-- Derivative of `peelCurveT k t` for `2 ≤ k` and `t > 0`: `peelSign k t / (k * (1 - exp(-t))^k)`. -/
theorem hasDerivAt_peelCurveT {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (peelCurveT k) (peelSign k t / ((k : ℝ) * (1 - Real.exp (-t)) ^ k)) t := by
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e_pos : 0 < 1 - Real.exp (-t) := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hden_ne : (k : ℝ) * (1 - Real.exp (-t)) ^ (k - 1) ≠ 0 := by positivity
  have h1e_der : HasDerivAt (fun s => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
    have := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_neg t).exp)
    convert this using 1; ring
  have hpow_der : HasDerivAt (fun s => (1 - Real.exp (-s)) ^ (k - 1))
      (((k - 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ (k - 1 - 1) * Real.exp (-t)) t :=
    h1e_der.pow (k - 1)
  have hden_der : HasDerivAt (fun s => (k : ℝ) * (1 - Real.exp (-s)) ^ (k - 1))
      ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ (k - 2) * Real.exp (-t))) t := by
    simpa [show k - 1 - 1 = k - 2 by omega] using hpow_der.const_mul (k : ℝ)
  have hq := (hasDerivAt_id t).div hden_der hden_ne
  unfold peelCurveT
  convert hq using 1
  · rfl
  · have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    have hsplit1 : (1 - Real.exp (-t)) ^ k = (1 - Real.exp (-t)) ^ (k - 2) * (1 - Real.exp (-t)) ^ 2 := by
      rw [← pow_add, show k - 2 + 2 = k by omega]
    have hsplit2 : (1 - Real.exp (-t)) ^ (k - 1) = (1 - Real.exp (-t)) ^ (k - 2) * (1 - Real.exp (-t)) := by
      rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
    unfold peelSign
    rw [hk_cast]
    have hne2 : (1 - Real.exp (-t)) ^ (k - 2) ≠ 0 := by positivity
    have hne1 : 1 - Real.exp (-t) ≠ 0 := h1e_pos.ne'
    have hpow2 : ((k : ℝ) * (1 - Real.exp (-t)) ^ (k - 1)) ^ 2 =
        (k : ℝ) ^ 2 * ((1 - Real.exp (-t)) ^ (k - 2)) ^ 2 * (1 - Real.exp (-t)) ^ 2 := by
      rw [mul_pow, hsplit2, mul_pow]
      ring
    rw [hsplit1, hpow2, hsplit2]
    field_simp [hk_pos.ne', hne2, hne1]
    dsimp only [id]
    ring

/-- Existence and uniqueness of the optimal peeling parameter `t_* > (k - 2)/(k - 1)` for `k ≥ 3`,
together with exact global attainment `cPeel k = peelCurveT k t_*`. -/
theorem cPeel_attained_by_sign_root {k : ℕ} (hk : 3 ≤ k) :
    ∃ tstar > ((k : ℝ) - 2) / ((k : ℝ) - 1),
      peelSign k tstar = 0 ∧
      (∀ t : ℝ, 0 < t → cPeel k = peelCurveT k tstar ∧ peelCurveT k tstar ≤ peelCurveT k t) := by
  have hk2 : 2 ≤ k := by omega
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk2p : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨hneg, hmono⟩ := peelSign_behavior hk
  let a : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
  have ha_pos : 0 < a := div_pos hk2p hk1
  have ha_neg : peelSign k a < 0 := hneg a ha_pos le_rfl
  -- For `b = max (a + 1) (2 * k)`, `(1 + (k - 1) * b) * exp(-b) < 1`:
  -- Wait: `exp(b) ≥ 1 + b + b^2 / 2 > 1 + (k - 1) * b` whenever `b > 2 * (k - 1)`!
  let b : ℝ := 2 * (k : ℝ) + 2
  have hab : a < b := by
    dsimp only [a, b]
    rw [div_lt_iff₀ hk1]
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hb_pos : 0 < peelSign k b := by
    unfold peelSign
    have hexp_ge : 1 + b + b ^ 2 / 2 ≤ Real.exp b := by
      have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ b by dsimp only [b]; positivity) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using h1
    have hlt_poly : 1 + ((k : ℝ) - 1) * b < 1 + b + b ^ 2 / 2 := by
      dsimp only [b]
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hexp_gt : 1 + ((k : ℝ) - 1) * b < Real.exp b := lt_of_lt_of_le hlt_poly hexp_ge
    rw [sub_pos, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos b)]
    exact hexp_gt
  have hcont_sign : ContinuousOn (peelSign k) (Set.Icc a b) := by
    intro t _
    exact (hasDerivAt_peelSign k t).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (peelSign k a) (peelSign k b) := ⟨ha_neg.le, hb_pos.le⟩
  obtain ⟨tstar, ht_mem, ht_eq⟩ := intermediate_value_Icc hab.le hcont_sign h0_mem
  have ht_gt : a < tstar := by
    rcases lt_or_eq_of_le ht_mem.1 with h | h
    · exact h
    · exfalso; rw [← h] at ht_eq; linarith
  have hsign_neg : ∀ t ∈ Set.Ioo 0 tstar, peelSign k t < 0 := by
    intro t ht
    rcases le_or_gt t a with hta | hta
    · exact hneg t ht.1 hta
    · rw [← ht_eq]
      exact hmono (le_of_lt hta) ht_mem.1 ht.2
  have hsign_pos : ∀ t ∈ Set.Ioi tstar, 0 < peelSign k t := by
    intro t ht
    rw [← ht_eq]
    exact hmono ht_mem.1 (le_trans ht_mem.1 (le_of_lt ht)) ht
  have hanti_left : AntitoneOn (peelCurveT k) (Set.Ioc 0 tstar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 tstar) ?_ ?_ ?_
    · intro t ht
      have ht_pos : 0 < t := ht.1
      exact (hasDerivAt_peelCurveT hk2 ht_pos).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hasDerivAt_peelCurveT hk2 ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_peelCurveT hk2 ht.1).deriv]
      have hden : 0 < (k : ℝ) * (1 - Real.exp (-t)) ^ k := by
        have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.1])
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        exact mul_pos hk0 (pow_pos (by linarith) k)
      exact div_nonpos_of_nonpos_of_nonneg (hsign_neg t ht).le hden.le
  have hmono_right : MonotoneOn (peelCurveT k) (Set.Ici tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici tstar) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_peelCurveT hk2 (lt_of_lt_of_le (lt_trans ha_pos ht_gt) ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hasDerivAt_peelCurveT hk2 (lt_trans (lt_trans ha_pos ht_gt) ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_peelCurveT hk2 (lt_trans (lt_trans ha_pos ht_gt) ht)).deriv]
      have ht_pos : 0 < t := lt_trans (lt_trans ha_pos ht_gt) ht
      have hden : 0 < (k : ℝ) * (1 - Real.exp (-t)) ^ k := by
        have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        exact mul_pos hk0 (pow_pos (by linarith) k)
      exact div_nonneg (hsign_pos t ht).le hden.le
  have hmin_all : ∀ t : ℝ, 0 < t → peelCurveT k tstar ≤ peelCurveT k t := by
    intro t ht
    rcases le_or_gt t tstar with htt | htt
    · exact hanti_left ⟨ht, htt⟩ ⟨lt_trans ha_pos ht_gt, le_rfl⟩ htt
    · exact hmono_right (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr htt.le) htt.le
  have hinf : cPeel k = peelCurveT k tstar := by
    apply le_antisymm
    · exact cPeel_le_curveT (by omega) (lt_trans ha_pos ht_gt)
    · apply le_csInf
      · exact ⟨peelCurveT k tstar, 1 - Real.exp (-tstar),
          by have := Real.exp_lt_one_iff.mpr (by linarith [lt_trans ha_pos ht_gt] : -tstar < 0)
             exact ⟨by linarith, by linarith [Real.exp_pos (-tstar)]⟩,
          (peelLoadCurve_one_sub_exp k tstar).symm⟩
      · rintro y ⟨x, hx, rfl⟩
        have ht_pos : 0 < -Real.log (1 - x) :=
          neg_pos.mpr (Real.log_neg (by linarith [hx.2]) (by linarith [hx.1]))
        have heq := peelLoadCurve_one_sub_exp k (-Real.log (1 - x))
        rw [neg_neg, Real.exp_log (by linarith [hx.2]), sub_sub_cancel] at heq
        rw [heq]
        exact hmin_all (-Real.log (1 - x)) ht_pos
  exact ⟨tstar, ht_gt, ht_eq, fun t ht => ⟨hinf, hmin_all t ht⟩⟩

/-- **Strict Threshold Characterization for Peeling (`peelIter_tendsto_zero_iff_lt_cPeel`):**
For `3 ≤ k` and `0 ≤ c`, peeling converges to `0` iff `c < cPeel k`. -/
theorem peelIter_tendsto_zero_iff_lt_cPeel {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (peelIter k c) atTop (𝓝 0) ↔ c < cPeel k := by
  rw [peelIter_tendsto_zero_iff hk hc]
  obtain ⟨tstar, ht_gt, _, hmin⟩ := cPeel_attained_by_sign_root hk
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht_pos : 0 < tstar := lt_trans (div_pos (by linarith) (by linarith)) ht_gt
  have hinf := (hmin tstar ht_pos).1
  constructor
  · intro h
    have hexp_pos : 0 < Real.exp (-tstar) := Real.exp_pos (-tstar)
    have hexp_lt : Real.exp (-tstar) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hx_mem : (1 - Real.exp (-tstar)) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlt := (peelMap_lt_iff (by omega) c hx_mem).mp (h _ hx_mem)
    rwa [peelLoadCurve_one_sub_exp, ← hinf] at hlt
  · intro hlt x hx
    rw [peelMap_lt_iff (by omega) c hx]
    have hc_le : cPeel k ≤ peelLoadCurve k x := cPeel_le_curve (by omega) hx
    linarith

/-- **Two-Point Certified Interval Engine for `cPeel k`:**
Given `0 < t_lo ≤ t_hi` with `peelSign k t_lo ≤ 0` and `0 ≤ peelSign k t_hi`,
`t_lo / (k * (1 - exp(-t_hi)) ^ (k - 1)) ≤ cPeel k ≤ peelCurveT k t_lo`. -/
theorem cPeel_interval_of_sign {k : ℕ} (hk : 3 ≤ k) {t_lo t_hi : ℝ} (hlo0 : 0 < t_lo)
    (hlohi : t_lo ≤ t_hi) (hs1 : peelSign k t_lo ≤ 0) (hs2 : 0 ≤ peelSign k t_hi) :
    t_lo / ((k : ℝ) * (1 - Real.exp (-t_hi)) ^ (k - 1)) ≤ cPeel k ∧
      cPeel k ≤ peelCurveT k t_lo := by
  obtain ⟨tstar, ht_gt, htsign, hmin⟩ := cPeel_attained_by_sign_root hk
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  obtain ⟨hneg, hmono⟩ := peelSign_behavior hk
  let a : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
  have ha_pos : 0 < a := div_pos hk2 hk1
  have ht_pos : 0 < tstar := lt_trans ha_pos ht_gt
  have hinf := (hmin tstar ht_pos).1
  have ht_lo_le : t_lo ≤ tstar := by
    by_contra hlt
    push Not at hlt
    have h1 := hmono ht_gt.le (le_trans ht_gt.le hlt.le) hlt
    linarith
  have ht_hi_ge : tstar ≤ t_hi := by
    have ha_lt_hi : a < t_hi := by
      by_contra hle
      push Not at hle
      have h1 := hneg t_hi (lt_of_lt_of_le hlo0 hlohi) hle
      linarith
    by_contra hlt
    push Not at hlt
    have h1 := hmono ha_lt_hi.le ht_gt.le hlt
    linarith
  refine ⟨?_, cPeel_le_curveT (by omega) hlo0⟩
  rw [hinf]
  unfold peelCurveT
  have hexp_le : Real.exp (-t_hi) ≤ Real.exp (-tstar) := Real.exp_le_exp.mpr (by linarith)
  have h1e_pos : 0 < 1 - Real.exp (-tstar) := by
    have := Real.exp_lt_one_iff.mpr (by linarith : -tstar < 0); linarith
  have hpow_le : (1 - Real.exp (-tstar)) ^ (k - 1) ≤ (1 - Real.exp (-t_hi)) ^ (k - 1) :=
    pow_le_pow_left₀ h1e_pos.le (by linarith) (k - 1)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hden_pos : 0 < (k : ℝ) * (1 - Real.exp (-tstar)) ^ (k - 1) :=
    mul_pos hk0 (pow_pos h1e_pos (k - 1))
  have hden_le : (k : ℝ) * (1 - Real.exp (-tstar)) ^ (k - 1) ≤
      (k : ℝ) * (1 - Real.exp (-t_hi)) ^ (k - 1) :=
    mul_le_mul_of_nonneg_left hpow_le hk0.le
  calc
    t_lo / ((k : ℝ) * (1 - Real.exp (-t_hi)) ^ (k - 1))
        ≤ tstar / ((k : ℝ) * (1 - Real.exp (-t_hi)) ^ (k - 1)) :=
          div_le_div_of_nonneg_right ht_lo_le (le_trans hden_pos.le hden_le)
    _ ≤ tstar / ((k : ℝ) * (1 - Real.exp (-tstar)) ^ (k - 1)) :=
          div_le_div_of_nonneg_left ht_pos.le hden_pos hden_le

/-- Certified rational predicate for `cPeel k ∈ (lo, hi)` from a bracket `[t_lo, t_hi]`. -/
def checkCPeelInterval (k M N : ℕ) (t_lo t_hi lo hi : ℚ) : Prop :=
  let elo1 := expNegLoQ t_lo M N
  let ehi1 := expNegHiQ t_lo M N
  let elo2 := expNegLoQ t_hi M N
  let ehi2 := expNegHiQ t_hi M N
  (0 < t_lo) ∧ (t_lo ≤ t_hi) ∧ (t_hi ≤ M) ∧
  (ehi1 < 1) ∧ (elo2 < 1) ∧
  (1 - (1 + ((k : ℚ) - 1) * t_lo) * elo1 ≤ 0) ∧
  (0 ≤ 1 - (1 + ((k : ℚ) - 1) * t_hi) * ehi2) ∧
  (lo < t_lo / ((k : ℚ) * (1 - elo2) ^ (k - 1))) ∧
  (t_lo / ((k : ℚ) * (1 - ehi1) ^ (k - 1)) < hi)

/-- Soundness of `checkCPeelInterval`: satisfying the rational check implies `lo < cPeel k < hi`. -/
theorem cPeel_interval_of_check {k M N : ℕ} (hk : 3 ≤ k) (hM : 0 < M) (hN : 0 < N)
    {t_lo t_hi lo hi : ℚ} (hcheck : checkCPeelInterval k M N t_lo t_hi lo hi) :
    (lo : ℝ) < cPeel k ∧ cPeel k < (hi : ℝ) := by
  rcases hcheck with ⟨htlo_pos, htlohi, hthiM, hehi1_lt, helo2_lt, hs1, hs2, hlo, hhi⟩
  have h1 := expNeg_bounds (by linarith : 0 ≤ t_lo) hM (by linarith) hN
  have h2 := expNeg_bounds (by linarith : 0 ≤ t_hi) hM hthiM hN
  have hs1R : peelSign k (t_lo : ℝ) ≤ 0 := by
    unfold peelSign
    have hcoeff : (0 : ℝ) ≤ 1 + ((k : ℝ) - 1) * (t_lo : ℝ) := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : (0 : ℝ) < (t_lo : ℝ) := by exact_mod_cast htlo_pos
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1.1 hcoeff
    have hhs1 : (1 - (1 + ((k : ℝ) - 1) * (t_lo : ℝ)) * (expNegLoQ t_lo M N : ℝ)) ≤ 0 := by
      exact_mod_cast hs1
    linarith
  have hs2R : 0 ≤ peelSign k (t_hi : ℝ) := by
    unfold peelSign
    have hcoeff : (0 : ℝ) ≤ 1 + ((k : ℝ) - 1) * (t_hi : ℝ) := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : (0 : ℝ) < (t_hi : ℝ) := by exact_mod_cast (lt_of_lt_of_le htlo_pos htlohi)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h2.2 hcoeff
    have hhs2 : (0 : ℝ) ≤ 1 - (1 + ((k : ℝ) - 1) * (t_hi : ℝ)) * (expNegHiQ t_hi M N : ℝ) := by
      exact_mod_cast hs2
    linarith
  have hint := cPeel_interval_of_sign hk (by exact_mod_cast htlo_pos) (by exact_mod_cast htlohi)
    hs1R hs2R
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have htloR : (0 : ℝ) < (t_lo : ℝ) := by exact_mod_cast htlo_pos
  have h1e1_pos : (0 : ℝ) < 1 - (expNegHiQ t_lo M N : ℝ) := by
    have : (expNegHiQ t_lo M N : ℝ) < 1 := by exact_mod_cast hehi1_lt
    linarith
  have h1e2_pos : (0 : ℝ) < 1 - Real.exp (-(t_hi : ℝ)) := by
    have : Real.exp (-(t_hi : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by
      have : (0 : ℝ) < (t_hi : ℝ) := by exact_mod_cast (lt_of_lt_of_le htlo_pos htlohi)
      linarith)
    linarith
  have hlo_cmp : (t_lo : ℝ) / ((k : ℝ) * (1 - (expNegLoQ t_hi M N : ℝ)) ^ (k - 1)) ≤
      (t_lo : ℝ) / ((k : ℝ) * (1 - Real.exp (-(t_hi : ℝ))) ^ (k - 1)) := by
    have hpow : (1 - Real.exp (-(t_hi : ℝ))) ^ (k - 1) ≤
        (1 - (expNegLoQ t_hi M N : ℝ)) ^ (k - 1) :=
      pow_le_pow_left₀ h1e2_pos.le (by linarith [h2.1]) (k - 1)
    exact div_le_div_of_nonneg_left htloR.le (mul_pos hk0 (pow_pos h1e2_pos (k - 1)))
      (mul_le_mul_of_nonneg_left hpow hk0.le)
  have hhi_cmp : peelCurveT k (t_lo : ℝ) ≤
      (t_lo : ℝ) / ((k : ℝ) * (1 - (expNegHiQ t_lo M N : ℝ)) ^ (k - 1)) := by
    unfold peelCurveT
    have hpow : (1 - (expNegHiQ t_lo M N : ℝ)) ^ (k - 1) ≤
        (1 - Real.exp (-(t_lo : ℝ))) ^ (k - 1) :=
      pow_le_pow_left₀ h1e1_pos.le (by linarith [h1.2]) (k - 1)
    exact div_le_div_of_nonneg_left htloR.le (mul_pos hk0 (pow_pos h1e1_pos (k - 1)))
      (mul_le_mul_of_nonneg_left hpow hk0.le)
  have hloR : (lo : ℝ) < (t_lo : ℝ) / ((k : ℝ) * (1 - (expNegLoQ t_hi M N : ℝ)) ^ (k - 1)) := by
    exact_mod_cast hlo
  have hhiR : (t_lo : ℝ) / ((k : ℝ) * (1 - (expNegHiQ t_lo M N : ℝ)) ^ (k - 1)) < (hi : ℝ) := by
    exact_mod_cast hhi
  exact ⟨lt_of_lt_of_le hloR (le_trans hlo_cmp hint.1), lt_of_le_of_lt (le_trans hint.2 hhi_cmp) hhiR⟩

/-- Certified rational brackets for `c_k^{peel}` (`k = 3, 4, 5, 6`) establishing the strict
decreasing sequence `0.8185 > 0.7723 > 0.7018 > 0.6371`:
- `0.8184 < cPeel 3 < 0.8186`
- `0.7722 < cPeel 4 < 0.7724`
- `0.7017 < cPeel 5 < 0.7019`
- `0.6370 < cPeel 6 < 0.6372`. -/
theorem cPeel_k3_to_k6_intervals :
    ((8184 / 10000 : ℝ) < cPeel 3 ∧ cPeel 3 < 8186 / 10000) ∧
    ((7722 / 10000 : ℝ) < cPeel 4 ∧ cPeel 4 < 7724 / 10000) ∧
    ((7017 / 10000 : ℝ) < cPeel 5 ∧ cPeel 5 < 7019 / 10000) ∧
    ((6370 / 10000 : ℝ) < cPeel 6 ∧ cPeel 6 < 6372 / 10000) := by
  have h3 : checkCPeelInterval 3 8 7 (12564 / 10000) (12565 / 10000)
      (8184 / 10000) (8186 / 10000) := by
    norm_num [checkCPeelInterval, expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ,
      Finset.sum_range_succ, Nat.factorial]
  have h4 : checkCPeelInterval 4 8 8 (9519 / 5000) (19039 / 10000)
      (7722 / 10000) (7724 / 10000) := by
    norm_num [checkCPeelInterval, expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ,
      Finset.sum_range_succ, Nat.factorial]
  have h5 : checkCPeelInterval 5 8 7 (23366 / 10000) (23368 / 10000)
      (7017 / 10000) (7019 / 10000) := by
    norm_num [checkCPeelInterval, expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ,
      Finset.sum_range_succ, Nat.factorial]
  have h6 : checkCPeelInterval 6 8 7 (26603 / 10000) (26605 / 10000)
      (6370 / 10000) (6372 / 10000) := by
    norm_num [checkCPeelInterval, expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ,
      Finset.sum_range_succ, Nat.factorial]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using cPeel_interval_of_check (by omega) (by omega) (by omega) h3
  · simpa using cPeel_interval_of_check (by omega) (by omega) (by omega) h4
  · simpa using cPeel_interval_of_check (by omega) (by omega) (by omega) h5
  · simpa using cPeel_interval_of_check (by omega) (by omega) (by omega) h6

/-- **Universal Decreasing Peeling Thresholds (`cPeel_strictAnti_three`):**
For every `k ≥ 3`, `cPeel (k + 1) < cPeel k`. -/
theorem cPeel_strictAnti_three : ∀ {k : ℕ}, 3 ≤ k → cPeel (k + 1) < cPeel k := by
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | hk4
  · linarith [cPeel_k3_to_k6_intervals.1.1, cPeel_k3_to_k6_intervals.2.1.2]
  · obtain ⟨tstar, ht_gt, htsign, hmin⟩ := cPeel_attained_by_sign_root hk
    have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    let a : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
    have ha_pos : 0 < a := div_pos hk2 hk1
    have ht_pos : 0 < tstar := lt_trans ha_pos ht_gt
    let t_cut : ℝ := Real.log ((k : ℝ) + 1)
    have hlog5 : (4 : ℝ) / 3 < Real.log 5 := by
      have hexp : Real.exp ((4 : ℝ) / 3) < 5 := by
        have h := expNeg_bounds (x := 4 / 3) (by norm_num) (M := 2) (N := 5) (by norm_num) (by norm_num) (by norm_num)
        have hpos_loQ : (0 : ℚ) < expNegLoQ (4 / 3) 2 5 := by
          norm_num [expNegLoQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial]
        have h5Q : 1 / expNegLoQ (4 / 3) 2 5 < 5 := by
          norm_num [expNegLoQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial]
        have hlo : (expNegLoQ (4 / 3) 2 5 : ℝ) ≤ Real.exp (-(4 / 3 : ℝ)) := by
          simpa using h.1
        have hpos_lo : (0 : ℝ) < (expNegLoQ (4 / 3) 2 5 : ℝ) := by exact_mod_cast hpos_loQ
        have hinv : Real.exp ((4 : ℝ) / 3) ≤ 1 / (expNegLoQ (4 / 3) 2 5 : ℝ) := by
          calc
            Real.exp ((4 : ℝ) / 3) = (Real.exp (-(4 / 3 : ℝ)))⁻¹ := by
              rw [Real.exp_neg, inv_inv]
            _ ≤ (expNegLoQ (4 / 3) 2 5 : ℝ)⁻¹ := inv_anti₀ hpos_lo hlo
            _ = 1 / (expNegLoQ (4 / 3) 2 5 : ℝ) := (one_div _).symm
        have h5 : (1 : ℝ) / (expNegLoQ (4 / 3) 2 5 : ℝ) < 5 := by exact_mod_cast h5Q
        linarith
      rwa [Real.lt_log_iff_exp_lt (by norm_num)]
    have hlog_ge : (4 : ℝ) / 3 < t_cut := by
      have h5k : (5 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 5 ≤ k + 1)
      exact lt_of_lt_of_le hlog5 (Real.log_le_log (by norm_num) h5k)
    have hsign_cut : peelSign k t_cut < 0 := by
      unfold peelSign
      have he : Real.exp (-t_cut) = 1 / ((k : ℝ) + 1) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      rw [he]
      have hmul : (k : ℝ) < ((k : ℝ) - 1) * t_cut := by
        have h1 : (k : ℝ) / ((k : ℝ) - 1) ≤ 4 / 3 := by
          rw [div_le_div_iff₀ hk1 (by norm_num)]
          linarith
        have h2 : (k : ℝ) / ((k : ℝ) - 1) < t_cut := lt_of_le_of_lt h1 hlog_ge
        linarith [(div_lt_iff₀ hk1).mp h2]
      rw [sub_lt_zero]
      have hk1p : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hiff : (1 : ℝ) < (1 + ((k : ℝ) - 1) * t_cut) * (1 / ((k : ℝ) + 1)) ↔
          (k : ℝ) < ((k : ℝ) - 1) * t_cut := by
        calc
          (1 : ℝ) < (1 + ((k : ℝ) - 1) * t_cut) * (1 / ((k : ℝ) + 1)) ↔
              (k : ℝ) + 1 < 1 + ((k : ℝ) - 1) * t_cut := by
            rw [mul_one_div, lt_div_iff₀ hk1p, one_mul]
          _ ↔ (k : ℝ) < ((k : ℝ) - 1) * t_cut := by constructor <;> intro h <;> linarith
      exact hiff.mpr hmul
    have htcut_lt : t_cut < tstar := by
      by_contra hle
      push Not at hle
      obtain ⟨_, hmono⟩ := peelSign_behavior hk
      have hge := hmono ht_gt.le (le_trans ht_gt.le hle)
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at htsign; linarith
      · have := hge hlt; linarith
    -- Now `x_* = 1 - exp(-tstar) > 1 - exp(-t_cut) = k / (k + 1)`!
    let xstar : ℝ := 1 - Real.exp (-tstar)
    have hx_gt : (k : ℝ) / ((k : ℝ) + 1) < xstar := by
      have hexp_lt : Real.exp (-tstar) < Real.exp (-t_cut) := Real.exp_lt_exp.mpr (by linarith)
      have he : Real.exp (-t_cut) = 1 / ((k : ℝ) + 1) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      dsimp only [xstar]
      rw [he] at hexp_lt
      have hk1p : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have heq : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
        field_simp [hk1p.ne']; ring
      linarith
    have hx_lt1 : xstar < 1 := by
      dsimp only [xstar]; linarith [Real.exp_pos (-tstar)]
    have hx_pos : 0 < xstar := lt_trans (by positivity) hx_gt
    have hden_lt : (k : ℝ) * xstar ^ (k - 1) < ((k + 1 : ℕ) : ℝ) * xstar ^ k := by
      have hk1p : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hkx : (k : ℝ) < ((k : ℝ) + 1) * xstar := by
        have := (div_lt_iff₀ hk1p).mp hx_gt
        linarith
      have hpow : xstar ^ k = xstar ^ (k - 1) * xstar := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      push_cast
      rw [hpow, show ((k : ℝ) + 1) * (xstar ^ (k - 1) * xstar) =
        (((k : ℝ) + 1) * xstar) * xstar ^ (k - 1) by ring]
      exact mul_lt_mul_of_pos_right hkx (pow_pos hx_pos (k - 1))
    have hcurve_lt : peelLoadCurve (k + 1) xstar < peelLoadCurve k xstar := by
      unfold peelLoadCurve
      simp only [Nat.add_sub_cancel]
      have hneg : 0 < -Real.log (1 - xstar) :=
        neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
      exact div_lt_div_of_pos_left hneg (mul_pos hk_pos (pow_pos hx_pos (k - 1))) hden_lt
    have hinf_k : cPeel k = peelLoadCurve k xstar := by
      rw [(hmin tstar ht_pos).1, peelLoadCurve_one_sub_exp]
    exact lt_of_le_of_lt (cPeel_le_curve (by omega) ⟨hx_pos, hx_lt1⟩) (hinf_k ▸ hcurve_lt)

end PeelingThresholds

/-! ## Section 3: Increasing `2`-Core Orientability Thresholds `c_k^{orient}` & Strict Separation -/

section OrientThresholds

/-- Orientability threshold curve `(x + (1 - x) ln(1 - x)) / x^k` for `x ∈ (0, 1)`. -/
noncomputable def orientCurve (k : ℕ) (x : ℝ) : ℝ :=
  (x + (1 - x) * Real.log (1 - x)) / x ^ k

/-- Transformed orientability curve `(1 - (1 + t) exp(-t)) / (1 - exp(-t))^k` under `x = 1 - exp(-t)`. -/
noncomputable def orientCurveT (k : ℕ) (t : ℝ) : ℝ :=
  (1 - (1 + t) * Real.exp (-t)) / (1 - Real.exp (-t)) ^ k

/-- Derivative sign factor `orientSign k t = t - k + (k + (k - 1) t) exp(-t)` whose derivative
equals `peelSign k t`. -/
noncomputable def orientSign (k : ℕ) (t : ℝ) : ℝ :=
  t - (k : ℝ) + ((k : ℝ) + ((k : ℝ) - 1) * t) * Real.exp (-t)

/-- Expected degree `avgCoreDeg ξ = ξ (1 - exp(-ξ)) / (1 - (1 + ξ) exp(-ξ))` of a vertex in the
truncated-Poisson `2`-core of parameter `ξ > 0`. -/
noncomputable def avgCoreDeg (ξ : ℝ) : ℝ :=
  ξ * (1 - Real.exp (-ξ)) / (1 - (1 + ξ) * Real.exp (-ξ))

/-- Infimal `2`-core orientability threshold `c_k^{orient} = inf_{x ∈ (0, 1)} orientCurve k x`. -/
noncomputable def cOrient (k : ℕ) : ℝ :=
  sInf {y : ℝ | ∃ x ∈ Set.Ioo (0 : ℝ) 1, y = orientCurve k x}

/-- Equivalence `orientCurve k (1 - exp(-t)) = orientCurveT k t` for all `t : ℝ`. -/
theorem orientCurve_one_sub_exp (k : ℕ) (t : ℝ) :
    orientCurve k (1 - Real.exp (-t)) = orientCurveT k t := by
  unfold orientCurve orientCurveT
  rw [show 1 - (1 - Real.exp (-t)) = Real.exp (-t) by ring, Real.log_exp]
  ring

/-- Strictly positive numerator `0 < 1 - (1 + t) * exp(-t)` for all `t > 0`. -/
theorem one_sub_one_add_mul_exp_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - (1 + t) * Real.exp (-t) := by
  have hexp_gt : 1 + t < Real.exp t := by linarith [Real.add_one_lt_exp ht.ne']
  rw [sub_pos, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos t)]
  exact hexp_gt

/-- Strictly positive numerator `0 < x + (1 - x) * log(1 - x)` for all `x ∈ (0, 1)`. -/
theorem orientCurve_num_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < x + (1 - x) * Real.log (1 - x) := by
  have ht_pos : 0 < -Real.log (1 - x) :=
    neg_pos.mpr (Real.log_neg (by linarith [hx.2]) (by linarith [hx.1]))
  have heq : x + (1 - x) * Real.log (1 - x) = 1 - (1 + (-Real.log (1 - x))) * Real.exp (-(-Real.log (1 - x))) := by
    rw [neg_neg, Real.exp_log (by linarith [hx.2])]
    ring
  rw [heq]
  exact one_sub_one_add_mul_exp_pos ht_pos

/-- Positivity of `orientCurve k x` on `(0, 1)`. -/
theorem orientCurve_pos (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < orientCurve k x :=
  div_pos (orientCurve_num_pos hx) (pow_pos hx.1 k)

/-- Nonnegativity `0 ≤ cOrient k`. -/
theorem cOrient_nonneg (k : ℕ) : 0 ≤ cOrient k := by
  unfold cOrient
  apply Real.sInf_nonneg
  rintro y ⟨x, hx, rfl⟩
  exact le_of_lt (orientCurve_pos k hx)

/-- Any `x ∈ (0, 1)` yields `cOrient k ≤ orientCurve k x`. -/
theorem cOrient_le_curve (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    cOrient k ≤ orientCurve k x := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact le_of_lt (orientCurve_pos k hz)
  · exact ⟨x, hx, rfl⟩

/-- Any `t > 0` yields `cOrient k ≤ orientCurveT k t`. -/
theorem cOrient_le_curveT (k : ℕ) {t : ℝ} (ht : 0 < t) :
    cOrient k ≤ orientCurveT k t := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [← orientCurve_one_sub_exp]
  exact cOrient_le_curve k ⟨by linarith, by linarith⟩

/-- Truncated-Poisson equation: for `t > 0`, `orientSign k t = 0 ↔ avgCoreDeg t = k`. -/
theorem orientSign_eq_zero_iff_avgCoreDeg (k : ℕ) {t : ℝ} (ht : 0 < t) :
    orientSign k t = 0 ↔ avgCoreDeg t = (k : ℝ) := by
  have hden : 0 < 1 - (1 + t) * Real.exp (-t) := one_sub_one_add_mul_exp_pos ht
  unfold orientSign avgCoreDeg
  rw [div_eq_iff hden.ne']
  constructor <;> intro h <;> linarith

/-- `orientSign k 0 = 0` for every `k`. -/
theorem orientSign_zero (k : ℕ) : orientSign k 0 = 0 := by
  simp [orientSign]

/-- At `t = k > 0`, `orientSign k k = k^2 * exp(-k) > 0`. -/
theorem orientSign_at_k {k : ℕ} (hk : 1 ≤ k) : 0 < orientSign k (k : ℝ) := by
  unfold orientSign
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have heq : (k : ℝ) - (k : ℝ) + ((k : ℝ) + ((k : ℝ) - 1) * (k : ℝ)) * Real.exp (-(k : ℝ)) =
      (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) := by ring
  rw [heq]
  positivity

/-- Derivative of `orientSign k` at `t` equals `peelSign k t`. -/
theorem hasDerivAt_orientSign (k : ℕ) (t : ℝ) :
    HasDerivAt (orientSign k) (peelSign k t) t := by
  have hfun : (fun s : ℝ => s - (k : ℝ) + ((k : ℝ) + ((k : ℝ) - 1) * s) * Real.exp (-s)) =
      orientSign k := rfl
  have h0 : HasDerivAt (fun s : ℝ => s - (k : ℝ)) 1 t :=
    (hasDerivAt_id t).sub_const (k : ℝ)
  have h1 : HasDerivAt (fun s : ℝ => (k : ℝ) + ((k : ℝ) - 1) * s) (0 + ((k : ℝ) - 1) * 1) t :=
    (hasDerivAt_const t (k : ℝ)).add ((hasDerivAt_id t).const_mul ((k : ℝ) - 1))
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_id t).neg.exp
  have h := h0.add (h1.mul h2)
  rw [← hfun]
  convert h using 1
  unfold peelSign
  ring

/-- Derivative of `orientCurveT k` at `t > 0` for `1 ≤ k`. -/
theorem hasDerivAt_orientCurveT {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (orientCurveT k)
      (Real.exp (-t) * orientSign k t / (1 - Real.exp (-t)) ^ (k + 1)) t := by
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e_pos : 0 < 1 - Real.exp (-t) := by linarith
  have hden_ne : (1 - Real.exp (-t)) ^ k ≠ 0 := by positivity
  have h1s : HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t :=
    (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_id t).neg.exp
  have hnum_raw := (hasDerivAt_const t (1 : ℝ)).sub (h1s.mul he)
  have hnum : HasDerivAt (fun s : ℝ => 1 - (1 + s) * Real.exp (-s)) (t * Real.exp (-t)) t := by
    convert hnum_raw using 1
    ring
  have h1e_der : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
    have := (hasDerivAt_const t (1 : ℝ)).sub he
    convert this using 1; ring
  have hden : HasDerivAt (fun s : ℝ => (1 - Real.exp (-s)) ^ k)
      ((k : ℝ) * (1 - Real.exp (-t)) ^ (k - 1) * Real.exp (-t)) t :=
    h1e_der.pow k
  have hq := hnum.div hden hden_ne
  unfold orientCurveT
  convert hq using 1
  have hsplitk : (1 - Real.exp (-t)) ^ k = (1 - Real.exp (-t)) ^ (k - 1) * (1 - Real.exp (-t)) := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hsplitk1 : (1 - Real.exp (-t)) ^ (k + 1) =
      (1 - Real.exp (-t)) ^ (k - 1) * (1 - Real.exp (-t)) ^ 2 := by
    rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
  have hpow2 : ((1 - Real.exp (-t)) ^ k) ^ 2 =
      ((1 - Real.exp (-t)) ^ (k - 1)) ^ 2 * (1 - Real.exp (-t)) ^ 2 := by
    rw [hsplitk, mul_pow]
  have hne_km1 : (1 - Real.exp (-t)) ^ (k - 1) ≠ 0 := by positivity
  have hne1 : 1 - Real.exp (-t) ≠ 0 := h1e_pos.ne'
  unfold orientSign
  rw [hsplitk1, hpow2, hsplitk]
  field_simp [hne_km1, hne1]
  ring

/-- Monotonicity regime of `orientSign k` for `3 ≤ k`: strictly negative on `(0, tPeel]`, then
strictly increasing on `[tPeel, ∞)`, with a unique positive root `t_* ∈ (tPeel, k)`. -/
theorem cOrient_attained_by_sign_root {k : ℕ} (hk : 3 ≤ k) :
    ∃ tstar > 0,
      orientSign k tstar = 0 ∧
      avgCoreDeg tstar = (k : ℝ) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) tstar, orientSign k t < 0) ∧
      (∀ t ∈ Set.Ioi tstar, 0 < orientSign k t) ∧
      (∀ t : ℝ, 0 < t → cOrient k = orientCurveT k tstar ∧ orientCurveT k tstar ≤ orientCurveT k t) := by
  obtain ⟨tPeel, htPeel_gt, hpeel_eq, _⟩ := cPeel_attained_by_sign_root hk
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have htPeel_pos : 0 < tPeel := lt_trans (div_pos hk2 hk1) htPeel_gt
  obtain ⟨hneg_p, hmono_p⟩ := peelSign_behavior hk
  have hp_neg : ∀ t ∈ Set.Ioo (0 : ℝ) tPeel, peelSign k t < 0 := by
    intro t ht
    rcases le_or_gt t (((k : ℝ) - 2) / ((k : ℝ) - 1)) with hta | hta
    · exact hneg_p t ht.1 hta
    · rw [← hpeel_eq]
      exact hmono_p (le_of_lt hta) htPeel_gt.le ht.2
  have hp_pos : ∀ t ∈ Set.Ioi tPeel, 0 < peelSign k t := by
    intro t ht
    rw [← hpeel_eq]
    exact hmono_p htPeel_gt.le (le_trans htPeel_gt.le (le_of_lt ht)) ht
  have ho_anti : StrictAntiOn (orientSign k) (Set.Icc 0 tPeel) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 tPeel)
      (fun t _ => (hasDerivAt_orientSign k t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_orientSign k t).deriv]
    exact hp_neg t ht
  have ho_mono : StrictMonoOn (orientSign k) (Set.Ici tPeel) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici tPeel)
      (fun t _ => (hasDerivAt_orientSign k t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_orientSign k t).deriv]
    exact hp_pos t ht
  have ho_neg_on : ∀ t ∈ Set.Ioc (0 : ℝ) tPeel, orientSign k t < 0 := by
    intro t ht
    simpa [orientSign_zero] using ho_anti (Set.left_mem_Icc.mpr htPeel_pos.le)
      ⟨ht.1.le, ht.2⟩ ht.1
  have ho_Peel_neg : orientSign k tPeel < 0 := ho_neg_on tPeel ⟨htPeel_pos, le_rfl⟩
  have ho_k_pos : 0 < orientSign k (k : ℝ) := orientSign_at_k (by omega)
  have htPeel_lt_k : tPeel < (k : ℝ) := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at ho_Peel_neg; linarith
    · have := ho_anti (Set.left_mem_Icc.mpr htPeel_pos.le)
        ⟨by positivity, hlt.le⟩ (by positivity : (0 : ℝ) < k)
      rw [orientSign_zero] at this
      linarith
  have hcont_o : ContinuousOn (orientSign k) (Set.Icc tPeel (k : ℝ)) := fun t _ =>
    (hasDerivAt_orientSign k t).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (orientSign k tPeel) (orientSign k (k : ℝ)) :=
    ⟨ho_Peel_neg.le, ho_k_pos.le⟩
  obtain ⟨tstar, ht_mem, ht_eq⟩ := intermediate_value_Icc htPeel_lt_k.le hcont_o h0_mem
  have htPeel_lt_star : tPeel < tstar := by
    rcases lt_or_eq_of_le ht_mem.1 with h | h
    · exact h
    · exfalso; rw [← h] at ht_eq; linarith
  have ht_pos : 0 < tstar := lt_trans htPeel_pos htPeel_lt_star
  have hsign_neg : ∀ t ∈ Set.Ioo (0 : ℝ) tstar, orientSign k t < 0 := by
    intro t ht
    rcases le_or_gt t tPeel with htp | htp
    · exact ho_neg_on t ⟨ht.1, htp⟩
    · rw [← ht_eq]
      exact ho_mono (le_of_lt htp) ht_mem.1 ht.2
  have hsign_pos : ∀ t ∈ Set.Ioi tstar, 0 < orientSign k t := by
    intro t ht
    rw [← ht_eq]
    exact ho_mono ht_mem.1 (le_trans ht_mem.1 (le_of_lt ht)) ht
  have hk1_nat : 1 ≤ k := by omega
  have hanti_left : AntitoneOn (orientCurveT k) (Set.Ioc 0 tstar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 tstar) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_orientCurveT hk1_nat ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hasDerivAt_orientCurveT hk1_nat ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_orientCurveT hk1_nat ht.1).deriv]
      have h1e : 0 < 1 - Real.exp (-t) := by
        linarith [Real.exp_lt_one_iff.mpr (by linarith [ht.1] : -t < 0)]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-t)).le (hsign_neg t ht).le)
        (pow_pos h1e (k + 1)).le
  have hmono_right : MonotoneOn (orientCurveT k) (Set.Ici tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici tstar) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_orientCurveT hk1_nat (lt_of_lt_of_le ht_pos ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hasDerivAt_orientCurveT hk1_nat (lt_trans ht_pos ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_orientCurveT hk1_nat (lt_trans ht_pos ht)).deriv]
      have h1e : 0 < 1 - Real.exp (-t) := by
        have htp : 0 < t := lt_trans ht_pos ht
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)]
      exact div_nonneg (mul_nonneg (Real.exp_pos (-t)).le (hsign_pos t ht).le)
        (pow_pos h1e (k + 1)).le
  have hmin_all : ∀ t : ℝ, 0 < t → orientCurveT k tstar ≤ orientCurveT k t := by
    intro t ht
    rcases le_or_gt t tstar with htt | htt
    · exact hanti_left ⟨ht, htt⟩ ⟨ht_pos, le_rfl⟩ htt
    · exact hmono_right (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr htt.le) htt.le
  have hinf : cOrient k = orientCurveT k tstar := by
    apply le_antisymm
    · exact cOrient_le_curveT k ht_pos
    · apply le_csInf
      · exact ⟨orientCurveT k tstar, 1 - Real.exp (-tstar),
          by have := Real.exp_lt_one_iff.mpr (by linarith : -tstar < 0)
             exact ⟨by linarith, by linarith [Real.exp_pos (-tstar)]⟩,
          (orientCurve_one_sub_exp k tstar).symm⟩
      · rintro y ⟨x, hx, rfl⟩
        have ht_x : 0 < -Real.log (1 - x) :=
          neg_pos.mpr (Real.log_neg (by linarith [hx.2]) (by linarith [hx.1]))
        have heq := orientCurve_one_sub_exp k (-Real.log (1 - x))
        rw [neg_neg, Real.exp_log (by linarith [hx.2]), sub_sub_cancel] at heq
        rw [heq]
        exact hmin_all (-Real.log (1 - x)) ht_x
  exact ⟨tstar, ht_pos, ht_eq, (orientSign_eq_zero_iff_avgCoreDeg k ht_pos).mp ht_eq,
    hsign_neg, hsign_pos, fun t ht => ⟨hinf, hmin_all t ht⟩⟩

/-- **Strict Sub-Unit Ceiling (`cOrient_lt_one`):**
For every `k ≥ 1`, `cOrient k < 1` (proved explicitly at `t = k` via Bernoulli's inequality). -/
theorem cOrient_lt_one {k : ℕ} (hk : 1 ≤ k) : cOrient k < 1 := by
  have hbern : ∀ m : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
    intro m u hu0 hu1
    induction m with
    | zero => simp
    | succ m ih =>
        have hpow_le : (1 - u) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hmul : u * (1 - u) ^ m ≤ u := by nlinarith
        push_cast
        rw [pow_succ]
        nlinarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let u : ℝ := Real.exp (-(k : ℝ))
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1u_pos : 0 < 1 - u := by linarith
  have hnum_lt : 1 - (1 + (k : ℝ)) * u < (1 - u) ^ k := by
    have hb := hbern k u hu0 hu_lt1.le
    nlinarith
  have hcurve_lt1 : orientCurveT k (k : ℝ) < 1 := by
    unfold orientCurveT
    exact (div_lt_one (pow_pos h1u_pos k)).mpr hnum_lt
  exact lt_of_le_of_lt (cOrient_le_curveT k hk_pos) hcurve_lt1

/-- **Universal Increasing Orientability Thresholds (`cOrient_strictMono_three`):**
For every `k ≥ 3`, `cOrient k < cOrient (k + 1)`. -/
theorem cOrient_strictMono_three : ∀ {k : ℕ}, 3 ≤ k → cOrient k < cOrient (k + 1) := by
  intro k hk
  obtain ⟨tstar, ht_pos, _, _, _, _, hmin⟩ := cOrient_attained_by_sign_root (by omega : 3 ≤ k + 1)
  let xstar : ℝ := 1 - Real.exp (-tstar)
  have hexp_pos : 0 < Real.exp (-tstar) := Real.exp_pos (-tstar)
  have hexp_lt : Real.exp (-tstar) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx_mem : xstar ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hnum_pos : 0 < xstar + (1 - xstar) * Real.log (1 - xstar) := orientCurve_num_pos hx_mem
  have hpow_lt : xstar ^ (k + 1) < xstar ^ k := by
    rw [pow_succ]
    nlinarith [pow_pos hx_mem.1 k]
  have hcurve_lt : orientCurve k xstar < orientCurve (k + 1) xstar := by
    unfold orientCurve
    exact div_lt_div_of_pos_left hnum_pos (pow_pos hx_mem.1 (k + 1)) hpow_lt
  have hinf_k1 : cOrient (k + 1) = orientCurve (k + 1) xstar := by
    rw [(hmin tstar ht_pos).1, orientCurve_one_sub_exp]
  exact lt_of_le_of_lt (cOrient_le_curve k hx_mem) (hinf_k1 ▸ hcurve_lt)

/-- Two-point certified interval engine for `cOrient k`: given `0 < t_lo ≤ t_hi` with
`orientSign k t_lo ≤ 0` and `0 ≤ orientSign k t_hi`, `tstar ∈ [t_lo, t_hi]` and
`(1 - (1 + t_lo) exp(-t_lo)) / (1 - exp(-t_hi))^k ≤ cOrient k ≤ orientCurveT k t_lo`. -/
theorem cOrient_interval_of_sign {k : ℕ} (hk : 3 ≤ k) {t_lo t_hi : ℝ} (hlo0 : 0 < t_lo)
    (hlohi : t_lo ≤ t_hi) (hs1 : orientSign k t_lo ≤ 0) (hs2 : 0 ≤ orientSign k t_hi) :
    (1 - (1 + t_lo) * Real.exp (-t_lo)) / (1 - Real.exp (-t_hi)) ^ k ≤ cOrient k ∧
      cOrient k ≤ orientCurveT k t_lo := by
  obtain ⟨tstar, ht_pos, htsign, _, hsign_neg, hsign_pos, hmin⟩ := cOrient_attained_by_sign_root hk
  have ht_lo_le : t_lo ≤ tstar := by
    by_contra hlt
    push Not at hlt
    have hgt := hsign_pos t_lo hlt
    linarith
  have ht_hi_ge : tstar ≤ t_hi := by
    by_contra hlt
    push Not at hlt
    have hlt_s := hsign_neg t_hi ⟨lt_of_lt_of_le hlo0 hlohi, hlt⟩
    linarith
  refine ⟨?_, cOrient_le_curveT k hlo0⟩
  rw [(hmin tstar ht_pos).1]
  unfold orientCurveT
  have hnum_mono : 1 - (1 + t_lo) * Real.exp (-t_lo) ≤ 1 - (1 + tstar) * Real.exp (-tstar) := by
    rcases eq_or_lt_of_le ht_lo_le with heq | hlt
    · rw [heq]
    · have hmono : MonotoneOn (fun s : ℝ => 1 - (1 + s) * Real.exp (-s)) (Set.Icc t_lo tstar) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t_lo tstar) ?_ ?_ ?_
        · intro s _
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) s :=
            (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
          have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-s) * (-1)) s :=
            (hasDerivAt_id s).neg.exp
          exact ((hasDerivAt_const s (1 : ℝ)).sub (h1.mul h2)).continuousAt.continuousWithinAt
        · intro s _
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) s :=
            (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
          have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-s) * (-1)) s :=
            (hasDerivAt_id s).neg.exp
          exact ((hasDerivAt_const s (1 : ℝ)).sub (h1.mul h2)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) s :=
            (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
          have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-s) * (-1)) s :=
            (hasDerivAt_id s).neg.exp
          have hder : HasDerivAt (fun x : ℝ => 1 - (1 + x) * Real.exp (-x))
              (s * Real.exp (-s)) s := by
            convert (hasDerivAt_const s (1 : ℝ)).sub (h1.mul h2) using 1
            ring
          rw [hder.deriv]
          exact mul_nonneg (lt_trans hlo0 hs.1).le (Real.exp_pos _).le
      exact hmono (Set.left_mem_Icc.mpr ht_lo_le) (Set.right_mem_Icc.mpr ht_lo_le) ht_lo_le
  have h1e_pos : 0 < 1 - Real.exp (-tstar) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -tstar < 0)]
  have hexp_le : Real.exp (-t_hi) ≤ Real.exp (-tstar) := Real.exp_le_exp.mpr (by linarith)
  have hden_le : (1 - Real.exp (-tstar)) ^ k ≤ (1 - Real.exp (-t_hi)) ^ k :=
    pow_le_pow_left₀ h1e_pos.le (by linarith) k
  have hnum_nn : 0 ≤ 1 - (1 + t_lo) * Real.exp (-t_lo) := (one_sub_one_add_mul_exp_pos hlo0).le
  calc
    (1 - (1 + t_lo) * Real.exp (-t_lo)) / (1 - Real.exp (-t_hi)) ^ k
        ≤ (1 - (1 + tstar) * Real.exp (-tstar)) / (1 - Real.exp (-t_hi)) ^ k :=
          div_le_div_of_nonneg_right hnum_mono (le_trans (pow_pos h1e_pos k).le hden_le)
    _ ≤ (1 - (1 + tstar) * Real.exp (-tstar)) / (1 - Real.exp (-tstar)) ^ k :=
          div_le_div_of_nonneg_left (le_trans hnum_nn hnum_mono) (pow_pos h1e_pos k) hden_le

/-- Certified rational predicate for `cOrient k ∈ (lo, hi)` from a bracket `[t_lo, t_hi]`. -/
def checkCOrientInterval (k M N : ℕ) (t_lo t_hi lo hi : ℚ) : Prop :=
  let elo1 := expNegLoQ t_lo M N
  let ehi1 := expNegHiQ t_lo M N
  let elo2 := expNegLoQ t_hi M N
  (0 < t_lo) ∧ (t_lo ≤ t_hi) ∧ (t_hi ≤ M) ∧
  (ehi1 < 1) ∧ (elo2 < 1) ∧
  (0 ≤ 1 - (1 + t_lo) * ehi1) ∧
  (t_lo - (k : ℚ) + ((k : ℚ) + ((k : ℚ) - 1) * t_lo) * ehi1 ≤ 0) ∧
  (0 ≤ t_hi - (k : ℚ) + ((k : ℚ) + ((k : ℚ) - 1) * t_hi) * elo2) ∧
  (lo < (1 - (1 + t_lo) * ehi1) / (1 - elo2) ^ k) ∧
  ((1 - (1 + t_lo) * elo1) / (1 - ehi1) ^ k < hi)

/-- Soundness of `checkCOrientInterval`: satisfying the rational check implies `lo < cOrient k < hi`. -/
theorem cOrient_interval_of_check {k M N : ℕ} (hk : 3 ≤ k) (hM : 0 < M) (hN : 0 < N)
    {t_lo t_hi lo hi : ℚ} (hcheck : checkCOrientInterval k M N t_lo t_hi lo hi) :
    (lo : ℝ) < cOrient k ∧ cOrient k < (hi : ℝ) := by
  rcases hcheck with ⟨htlo_pos, htlohi, hthiM, hehi1_lt, helo2_lt, _, hs1, hs2, hlo, hhi⟩
  have h1 := expNeg_bounds (by linarith : 0 ≤ t_lo) hM (by linarith) hN
  have h2 := expNeg_bounds (by linarith : 0 ≤ t_hi) hM hthiM hN
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have htloR : (0 : ℝ) < (t_lo : ℝ) := by exact_mod_cast htlo_pos
  have hthiR : (0 : ℝ) < (t_hi : ℝ) := by exact_mod_cast (lt_of_lt_of_le htlo_pos htlohi)
  have hs1R : orientSign k (t_lo : ℝ) ≤ 0 := by
    unfold orientSign
    have hcoeff : (0 : ℝ) ≤ (k : ℝ) + ((k : ℝ) - 1) * (t_lo : ℝ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1.2 hcoeff
    have hhs1 : (t_lo : ℝ) - (k : ℝ) + ((k : ℝ) + ((k : ℝ) - 1) * (t_lo : ℝ)) *
        (expNegHiQ t_lo M N : ℝ) ≤ 0 := by exact_mod_cast hs1
    linarith
  have hs2R : 0 ≤ orientSign k (t_hi : ℝ) := by
    unfold orientSign
    have hcoeff : (0 : ℝ) ≤ (k : ℝ) + ((k : ℝ) - 1) * (t_hi : ℝ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h2.1 hcoeff
    have hhs2 : (0 : ℝ) ≤ (t_hi : ℝ) - (k : ℝ) + ((k : ℝ) + ((k : ℝ) - 1) * (t_hi : ℝ)) *
        (expNegLoQ t_hi M N : ℝ) := by exact_mod_cast hs2
    linarith
  have hint := cOrient_interval_of_sign hk htloR (by exact_mod_cast htlohi) hs1R hs2R
  have h1e1_pos : (0 : ℝ) < 1 - (expNegHiQ t_lo M N : ℝ) := by
    have : (expNegHiQ t_lo M N : ℝ) < 1 := by exact_mod_cast hehi1_lt
    linarith
  have h1e2_pos : (0 : ℝ) < 1 - Real.exp (-(t_hi : ℝ)) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -(t_hi : ℝ) < 0)]
  have h1e_lo_pos : (0 : ℝ) < 1 - Real.exp (-(t_lo : ℝ)) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -(t_lo : ℝ) < 0)]
  have hnum_lo : (1 : ℝ) - (1 + (t_lo : ℝ)) * (expNegHiQ t_lo M N : ℝ) ≤
      1 - (1 + (t_lo : ℝ)) * Real.exp (-(t_lo : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h1.2 (by linarith : (0 : ℝ) ≤ 1 + (t_lo : ℝ))
    linarith
  have hden_lo : (1 - Real.exp (-(t_hi : ℝ))) ^ k ≤
      (1 - (expNegLoQ t_hi M N : ℝ)) ^ k :=
    pow_le_pow_left₀ h1e2_pos.le (by linarith [h2.1]) k
  have hnum_lo_nn : 0 ≤ (1 : ℝ) - (1 + (t_lo : ℝ)) * (expNegHiQ t_lo M N : ℝ) := by
    exact_mod_cast (‹_› : 0 ≤ 1 - (1 + t_lo) * expNegHiQ t_lo M N)
  have hlo_cmp : ((1 : ℝ) - (1 + (t_lo : ℝ)) * (expNegHiQ t_lo M N : ℝ)) /
      (1 - (expNegLoQ t_hi M N : ℝ)) ^ k ≤
      (1 - (1 + (t_lo : ℝ)) * Real.exp (-(t_lo : ℝ))) / (1 - Real.exp (-(t_hi : ℝ))) ^ k := by
    calc
      ((1 : ℝ) - (1 + (t_lo : ℝ)) * (expNegHiQ t_lo M N : ℝ)) /
          (1 - (expNegLoQ t_hi M N : ℝ)) ^ k
          ≤ (1 - (1 + (t_lo : ℝ)) * Real.exp (-(t_lo : ℝ))) /
              (1 - (expNegLoQ t_hi M N : ℝ)) ^ k :=
            div_le_div_of_nonneg_right hnum_lo (le_trans (pow_pos h1e2_pos k).le hden_lo)
      _ ≤ (1 - (1 + (t_lo : ℝ)) * Real.exp (-(t_lo : ℝ))) / (1 - Real.exp (-(t_hi : ℝ))) ^ k :=
            div_le_div_of_nonneg_left (le_trans hnum_lo_nn hnum_lo) (pow_pos h1e2_pos k) hden_lo
  have hnum_hi : 1 - (1 + (t_lo : ℝ)) * Real.exp (-(t_lo : ℝ)) ≤
      1 - (1 + (t_lo : ℝ)) * (expNegLoQ t_lo M N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h1.1 (by linarith : (0 : ℝ) ≤ 1 + (t_lo : ℝ))
    linarith
  have hden_hi : (1 - (expNegHiQ t_lo M N : ℝ)) ^ k ≤ (1 - Real.exp (-(t_lo : ℝ))) ^ k :=
    pow_le_pow_left₀ h1e1_pos.le (by linarith [h1.2]) k
  have hhi_cmp : orientCurveT k (t_lo : ℝ) ≤
      ((1 : ℝ) - (1 + (t_lo : ℝ)) * (expNegLoQ t_lo M N : ℝ)) /
        (1 - (expNegHiQ t_lo M N : ℝ)) ^ k := by
    unfold orientCurveT
    have hnum_pos := (one_sub_one_add_mul_exp_pos htloR).le
    calc
      (1 - (1 + (t_lo : ℝ)) * Real.exp (-(t_lo : ℝ))) / (1 - Real.exp (-(t_lo : ℝ))) ^ k
          ≤ (1 - (1 + (t_lo : ℝ)) * (expNegLoQ t_lo M N : ℝ)) /
              (1 - Real.exp (-(t_lo : ℝ))) ^ k :=
            div_le_div_of_nonneg_right hnum_hi (pow_pos h1e_lo_pos k).le
      _ ≤ (1 - (1 + (t_lo : ℝ)) * (expNegLoQ t_lo M N : ℝ)) /
              (1 - (expNegHiQ t_lo M N : ℝ)) ^ k :=
            div_le_div_of_nonneg_left (le_trans hnum_pos hnum_hi) (pow_pos h1e1_pos k) hden_hi
  have hloR : (lo : ℝ) < ((1 : ℝ) - (1 + (t_lo : ℝ)) * (expNegHiQ t_lo M N : ℝ)) /
      (1 - (expNegLoQ t_hi M N : ℝ)) ^ k := by exact_mod_cast hlo
  have hhiR : ((1 : ℝ) - (1 + (t_lo : ℝ)) * (expNegLoQ t_lo M N : ℝ)) /
      (1 - (expNegHiQ t_lo M N : ℝ)) ^ k < (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨lt_of_lt_of_le hloR (le_trans hlo_cmp hint.1), lt_of_le_of_lt (le_trans hint.2 hhi_cmp) hhiR⟩

/-- Certified rational brackets for `c_k^{orient}` (`k = 3, 4, 5, 6`) establishing the strict
increasing sequence `0.9179 < 0.9768 < 0.9924 < 0.9974`:
- `0.9178 < cOrient 3 < 0.9180`
- `0.9767 < cOrient 4 < 0.9769`
- `0.9923 < cOrient 5 < 0.9925`
- `0.9973 < cOrient 6 < 0.9975`. -/
theorem cOrient_k3_to_k6_intervals :
    ((9178 / 10000 : ℝ) < cOrient 3 ∧ cOrient 3 < 9180 / 10000) ∧
    ((9767 / 10000 : ℝ) < cOrient 4 ∧ cOrient 4 < 9769 / 10000) ∧
    ((9923 / 10000 : ℝ) < cOrient 5 ∧ cOrient 5 < 9925 / 10000) ∧
    ((9973 / 10000 : ℝ) < cOrient 6 ∧ cOrient 6 < 9975 / 10000) := by
  have h3 : checkCOrientInterval 3 8 8 (21490 / 10000) (21493 / 10000)
      (9178 / 10000) (9180 / 10000) := by
    norm_num [checkCOrientInterval, expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ,
      Finset.sum_range_succ, Nat.factorial]
  have h4 : checkCOrientInterval 4 8 8 (35934 / 10000) (35937 / 10000)
      (9767 / 10000) (9769 / 10000) := by
    norm_num [checkCOrientInterval, expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ,
      Finset.sum_range_succ, Nat.factorial]
  have h5 : checkCOrientInterval 5 8 8 (48009 / 10000) (48012 / 10000)
      (9923 / 10000) (9925 / 10000) := by
    norm_num [checkCOrientInterval, expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ,
      Finset.sum_range_succ, Nat.factorial]
  have h6 : checkCOrientInterval 6 8 8 (59029 / 10000) (59032 / 10000)
      (9973 / 10000) (9975 / 10000) := by
    norm_num [checkCOrientInterval, expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ,
      Finset.sum_range_succ, Nat.factorial]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using cOrient_interval_of_check (by omega) (by omega) (by omega) h3
  · simpa using cOrient_interval_of_check (by omega) (by omega) (by omega) h4
  · simpa using cOrient_interval_of_check (by omega) (by omega) (by omega) h5
  · simpa using cOrient_interval_of_check (by omega) (by omega) (by omega) h6

/-- **Universal Strictly Widening `k`-Ary Peeling vs. Orientability Separation (`cPeel_lt_cOrient`):**
For every `k ≥ 3`, `cPeel k < cOrient k`, and in fact `cPeel k < 0.8186 < 0.9178 < cOrient k < 1`. -/
theorem cPeel_lt_cOrient : ∀ {k : ℕ}, 3 ≤ k → cPeel k < cOrient k := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
      linarith [cPeel_k3_to_k6_intervals.1.2, cOrient_k3_to_k6_intervals.1.1]
  | succ m ih =>
      have hk_ge : 3 ≤ m + 3 := by omega
      have h1 : cPeel (m + 1 + 3) < cPeel (m + 3) := by
        rw [show m + 1 + 3 = (m + 3) + 1 by omega]
        exact cPeel_strictAnti_three hk_ge
      have h2 : cOrient (m + 3) < cOrient (m + 1 + 3) := by
        rw [show m + 1 + 3 = (m + 3) + 1 by omega]
        exact cOrient_strictMono_three hk_ge
      exact lt_trans (lt_trans h1 (ih hk_ge)) h2

/-- **Main Flagship Theorem (`kary_peel_vs_orient_separation`):**
Combines all four facets of the `DGMPR '10` / `FP '12` / `FM '12` / `Lelarge '12` `k`-ary cuckoo
and hypergraph `2`-core orientability phase transition:
1. Finite `K_4^{(3)}` witness stalled at `twoCore = univ` (`¬ Peelable`) yet `Orientable`.
2. Peeling threshold dichotomy (`Tendsto (peelIter k c) atTop (𝓝 0) ↔ c < cPeel k`), strictly
   decreasing sequence `cPeel (k + 1) < cPeel k`, and `k = 3..6` values (`0.8185, 0.7723, 0.7018, 0.6371`).
3. Strictly increasing orientability sequence `cOrient k < cOrient (k + 1) < 1`, truncated-Poisson
   degree equation `k = avgCoreDeg t_*`, and `k = 3..6` values (`0.9179, 0.9768, 0.9924, 0.9974`).
4. Strict widening separation `cPeel k < cOrient k` for every `k ≥ 3`. -/
theorem kary_peel_vs_orient_separation :
    (twoCore k43Hypergraph = Finset.univ ∧ ¬ Peelable k43Hypergraph ∧ Orientable k43Hypergraph) ∧
    ((∀ {k : ℕ}, 3 ≤ k → cPeel (k + 1) < cPeel k) ∧
     (∀ {k : ℕ} {c : ℝ}, 3 ≤ k → 0 ≤ c → (Tendsto (peelIter k c) atTop (𝓝 0) ↔ c < cPeel k)) ∧
     ((8184 / 10000 : ℝ) < cPeel 3 ∧ cPeel 3 < 8186 / 10000) ∧
     ((7722 / 10000 : ℝ) < cPeel 4 ∧ cPeel 4 < 7724 / 10000) ∧
     ((7017 / 10000 : ℝ) < cPeel 5 ∧ cPeel 5 < 7019 / 10000) ∧
     ((6370 / 10000 : ℝ) < cPeel 6 ∧ cPeel 6 < 6372 / 10000)) ∧
    ((∀ {k : ℕ}, 3 ≤ k → cOrient k < cOrient (k + 1) ∧ cOrient k < 1) ∧
     (∀ {k : ℕ}, 3 ≤ k → ∃ tstar > 0,
       avgCoreDeg tstar = (k : ℝ) ∧ cOrient k = orientCurveT k tstar) ∧
     ((9178 / 10000 : ℝ) < cOrient 3 ∧ cOrient 3 < 9180 / 10000) ∧
     ((9767 / 10000 : ℝ) < cOrient 4 ∧ cOrient 4 < 9769 / 10000) ∧
     ((9923 / 10000 : ℝ) < cOrient 5 ∧ cOrient 5 < 9925 / 10000) ∧
     ((9973 / 10000 : ℝ) < cOrient 6 ∧ cOrient 6 < 9975 / 10000)) ∧
    (∀ {k : ℕ}, 3 ≤ k → cPeel k < cOrient k) :=
  ⟨k43_twoCore_stalled_yet_orientable,
   ⟨fun hk => cPeel_strictAnti_three hk,
    fun hk hc => peelIter_tendsto_zero_iff_lt_cPeel hk hc,
    cPeel_k3_to_k6_intervals.1, cPeel_k3_to_k6_intervals.2.1,
    cPeel_k3_to_k6_intervals.2.2.1, cPeel_k3_to_k6_intervals.2.2.2⟩,
   ⟨fun hk => ⟨cOrient_strictMono_three hk, cOrient_lt_one (by omega)⟩,
    fun hk => let ⟨t, ht, _, hdeg, _, _, hmin⟩ := cOrient_attained_by_sign_root hk
      ⟨t, ht, hdeg, (hmin t ht).1⟩,
    cOrient_k3_to_k6_intervals.1, cOrient_k3_to_k6_intervals.2.1,
    cOrient_k3_to_k6_intervals.2.2.1, cOrient_k3_to_k6_intervals.2.2.2⟩,
   fun hk => cPeel_lt_cOrient hk⟩

end OrientThresholds

end PNP.KAryCuckooTwoCoreOrientabilityCore

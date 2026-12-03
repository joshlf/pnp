/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.List
import Mathlib.Logic.Equiv.Fin.Basic
import PNP.MonotoneKWAndRazborovBarrier
import PNP.STConnMonotoneDepthLowerBound

/-!
# Perfect Matching as a Monotone Function and its Karchmer–Wigderson Game

This module sets up the combinatorial objects of Ran Raz and Avi Wigderson, *Monotone circuits
for matching require linear depth* (*J. ACM* 39(3):736–744, 1992, `doi:10.1145/146637.146684`;
preliminary version *STOC 1990*, `doi:10.1145/100216.100253`):

1. **Bipartite perfect matching (`bipPMFn n`).** The edge variables of `K_{n,n}` are indexed by
   `Fin (n * n)` through `finProdFinEquiv`. `bipPMFn n z` asserts that some permutation
   `σ : Equiv.Perm (Fin n)` has every edge `(u, σ u)` present. It is monotone
   (`bipPMFn_monotone`). Its canonical `1`-inputs are single perfect matchings (`permAssign`), and
   its canonical `0`-inputs are Hall violators: a left set `L` that may only use the right set
   `N` with `|N| < |L|` (`hallAssign`, `bipPMFn_hallAssign`). Via Hall's marriage theorem,
   `bipPMFn n z = false` holds exactly when some left set has a strictly smaller neighbourhood
   (`bipPMFn_eq_false_iff_hall_violator`).
2. **General perfect matching (`pmFn N`).** On `N` vertices with symmetric (`OR`-ed) edge
   variables, `pmFn N w` asserts a fixed-point-free involution all of whose pairs are edges. It is
   monotone (`pmFn_monotone`), and every odd cut (the disjoint union of two cliques, one of odd
   size) is a `0`-input (`pmFn_oddCutAssign`, the simplest Tutte odd-component witness).
   Bipartite matching on `K_{n,n}` is a monotone projection of `pmFn (n + n)`
   (`pmFn_bipEmbed`).
3. **`k`-matching (`kBipMatchFn n k`).** "There are `k` vertex-disjoint edges"; restricting to the
   first `k` vertices on each side projects it onto `bipPMFn k` (`kBipMatchFn_kRestrict`).
4. **The monotone Karchmer–Wigderson game.** Specialising the published Karchmer–Wigderson
   equivalence (`kw_monotone_depth_iff`) gives `kw_bipPM_depth_iff` and `kw_pm_depth_iff`.
   A generic depth-preserving pull-back of protocols along monotone projections (`kwPullback`,
   `kwPullback_solves`) transfers protocols from `pmFn (n + n)` and from `kBipMatchFn n k` to
   bipartite matching. On a perfect matching `σ` versus a Hall violator `(L, N)` every correct
   protocol outputs an edge `(u, σ u)` with `u ∈ L` and `σ u ∉ N` (`kwMatchOut_spec`).
5. **Formulas, circuits, and leaf size.** Every monotone formula or circuit yields a protocol of
   at most its depth (`kw_of_bipPM_formula`, `kw_of_bipPM_circuit`, and the general and
   `k`-matching variants), and every formula of leaf size `L` yields one of depth at most
   `4 * Nat.log2 L + 5` via monotone Spira balancing (`kw_of_bipPM_formula_leafSize`).
-/

set_option linter.unusedSectionVars false

namespace PNP.RW92MatchingKWGameCore

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier
  (MonoFormula KWProtocol monoFormulaToKW monoFormulaToKW_depth monoFormulaToKW_solves
    kw_monotone_depth_iff)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.MonotoneNCHierarchyCore
  (ComputesMonoFn circuitDepth circuitToMonoFormula circuitToMonoFormula_eval
    circuitToMonoFormula_depth_le)
open PNP.SemiMonotoneKRWComposition (monoLeafSize mono_spira_balance)
open PNP.KRWMonotoneVsNonMonotoneBarrier (IsMonotone)

/-! ## Section 1: Bipartite perfect matching on `K_{n,n}` -/

/-- Edge variable index of the bipartite edge from left vertex `u` to right vertex `v`. -/
def bipIdx (n : Nat) (u v : Fin n) : Fin (n * n) :=
  finProdFinEquiv (u, v)

/-- Left endpoint of the bipartite edge with variable index `e`. -/
def bipLeft {n : Nat} (e : Fin (n * n)) : Fin n :=
  (finProdFinEquiv.symm e).1

/-- Right endpoint of the bipartite edge with variable index `e`. -/
def bipRight {n : Nat} (e : Fin (n * n)) : Fin n :=
  (finProdFinEquiv.symm e).2

/-- The left endpoint of `bipIdx n u v` is `u`. -/
@[simp] theorem bipLeft_bipIdx {n : Nat} (u v : Fin n) : bipLeft (bipIdx n u v) = u := by
  simp [bipLeft, bipIdx]

/-- The right endpoint of `bipIdx n u v` is `v`. -/
@[simp] theorem bipRight_bipIdx {n : Nat} (u v : Fin n) : bipRight (bipIdx n u v) = v := by
  simp [bipRight, bipIdx]

/-- Every edge variable is the index of its own endpoints. -/
theorem bipIdx_left_right {n : Nat} (e : Fin (n * n)) : bipIdx n (bipLeft e) (bipRight e) = e :=
  finProdFinEquiv.apply_symm_apply e

/-- Bipartite perfect matching on `K_{n,n}`: some permutation `σ` has every edge `(u, σ u)`. -/
def bipPMFn (n : Nat) (z : Assignment (n * n)) : Bool :=
  decide (∃ σ : Equiv.Perm (Fin n), ∀ u, z (bipIdx n u (σ u)) = true)

/-- Unfolding `bipPMFn`. -/
theorem bipPMFn_eq_true_iff {n : Nat} (z : Assignment (n * n)) :
    bipPMFn n z = true ↔ ∃ σ : Equiv.Perm (Fin n), ∀ u, z (bipIdx n u (σ u)) = true := by
  simp [bipPMFn]

/-- Bipartite perfect matching is a monotone Boolean function. -/
theorem bipPMFn_monotone (n : Nat) : IsMonotone (bipPMFn n) := by
  intro x y hxy hx
  obtain ⟨σ, hσ⟩ := (bipPMFn_eq_true_iff x).mp hx
  exact (bipPMFn_eq_true_iff y).mpr ⟨σ, fun u => hxy _ (hσ u)⟩

/-- The graph consisting of the single perfect matching `σ`. -/
def permAssign (n : Nat) (σ : Equiv.Perm (Fin n)) : Assignment (n * n) :=
  fun e => decide (σ (bipLeft e) = bipRight e)

/-- Value of `permAssign` on an edge `(u, v)`. -/
@[simp] theorem permAssign_bipIdx {n : Nat} (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    permAssign n σ (bipIdx n u v) = decide (σ u = v) := by
  simp [permAssign]

/-- A single perfect matching is a `1`-input of `bipPMFn`. -/
theorem bipPMFn_permAssign {n : Nat} (σ : Equiv.Perm (Fin n)) :
    bipPMFn n (permAssign n σ) = true :=
  (bipPMFn_eq_true_iff _).mpr ⟨σ, fun u => by simp⟩

/-- The maximal graph in which the left set `L` may only be joined to the right set `N`:
the edge `(u, v)` is present unless `u ∈ L` and `v ∉ N`. -/
def hallAssign (n : Nat) (L N : Finset (Fin n)) : Assignment (n * n) :=
  fun e => decide (bipLeft e ∈ L → bipRight e ∈ N)

/-- Value of `hallAssign` on an edge `(u, v)`. -/
@[simp] theorem hallAssign_bipIdx {n : Nat} (L N : Finset (Fin n)) (u v : Fin n) :
    hallAssign n L N (bipIdx n u v) = decide (u ∈ L → v ∈ N) := by
  simp [hallAssign]

/-- **Hall violators are `0`-inputs.** If `|N| < |L|`, the graph `hallAssign n L N` has no
perfect matching. -/
theorem bipPMFn_hallAssign {n : Nat} {L N : Finset (Fin n)} (h : N.card < L.card) :
    bipPMFn n (hallAssign n L N) = false := by
  by_contra hne
  have ht : bipPMFn n (hallAssign n L N) = true := by simpa using hne
  obtain ⟨σ, hσ⟩ := (bipPMFn_eq_true_iff _).mp ht
  have hmaps : ∀ u ∈ L, σ u ∈ N := fun u hu => by
    have := hσ u
    simp only [hallAssign_bipIdx, decide_eq_true_eq] at this
    exact this hu
  have hle : L.card ≤ N.card :=
    Finset.card_le_card_of_injOn σ hmaps (fun a _ b _ hab => σ.injective hab)
  omega

/-- Right neighbourhood of a left vertex set `S` in the bipartite graph `z`. -/
def bipNbr {n : Nat} (z : Assignment (n * n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.biUnion fun u => Finset.univ.filter fun v => z (bipIdx n u v) = true

/-- **Hall's theorem for `bipPMFn`.** The bipartite graph `z` has no perfect matching exactly when
some left set `S` has a strictly smaller neighbourhood. -/
theorem bipPMFn_eq_false_iff_hall_violator {n : Nat} (z : Assignment (n * n)) :
    bipPMFn n z = false ↔ ∃ S : Finset (Fin n), (bipNbr z S).card < S.card := by
  constructor
  · intro hf
    by_contra hall
    simp only [not_exists, not_lt] at hall
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun u => Finset.univ.filter fun v => z (bipIdx n u v) = true)).mp hall
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have ht : bipPMFn n z = true := (bipPMFn_eq_true_iff z).mpr ⟨σ, fun u => by
      have := hf_mem u
      simpa [σ] using this⟩
    rw [ht] at hf; cases hf
  · rintro ⟨S, hS⟩
    by_contra hne
    have ht : bipPMFn n z = true := by simpa using hne
    obtain ⟨σ, hσ⟩ := (bipPMFn_eq_true_iff z).mp ht
    have hmaps : ∀ u ∈ S, σ u ∈ bipNbr z S := fun u hu => by
      simp only [bipNbr, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, hu, hσ u⟩
    have hle : S.card ≤ (bipNbr z S).card :=
      Finset.card_le_card_of_injOn σ hmaps (fun a _ b _ hab => σ.injective hab)
    omega

/-! ## Section 2: General perfect matching, odd cuts, and the bipartite projection -/

/-- Edge variable index of the ordered pair `(a, b)` in the general graph on `N` vertices. -/
def pmIdx (N : Nat) (a b : Fin N) : Fin (N * N) :=
  finProdFinEquiv (a, b)

/-- The undirected edge `{a, b}` is present in `w` when either ordered variable is set. -/
def pmEdge {N : Nat} (w : Assignment (N * N)) (a b : Fin N) : Bool :=
  w (pmIdx N a b) || w (pmIdx N b a)

/-- General perfect matching on `N` vertices: some fixed-point-free involution `τ` of the vertex
set has every pair `{a, τ a}` present. -/
def pmFn (N : Nat) (w : Assignment (N * N)) : Bool :=
  decide (∃ τ : Equiv.Perm (Fin N), ∀ a, τ a ≠ a ∧ τ (τ a) = a ∧ pmEdge w a (τ a) = true)

/-- Unfolding `pmFn`. -/
theorem pmFn_eq_true_iff {N : Nat} (w : Assignment (N * N)) :
    pmFn N w = true ↔
      ∃ τ : Equiv.Perm (Fin N), ∀ a, τ a ≠ a ∧ τ (τ a) = a ∧ pmEdge w a (τ a) = true := by
  simp [pmFn]

/-- General perfect matching is a monotone Boolean function. -/
theorem pmFn_monotone (N : Nat) : IsMonotone (pmFn N) := by
  intro x y hxy hx
  obtain ⟨τ, hτ⟩ := (pmFn_eq_true_iff x).mp hx
  refine (pmFn_eq_true_iff y).mpr ⟨τ, fun a => ⟨(hτ a).1, (hτ a).2.1, ?_⟩⟩
  have h := (hτ a).2.2
  simp only [pmEdge, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (hxy _ h)
  · exact Or.inr (hxy _ h)

/-- The odd-cut graph of `S`: the disjoint union of the cliques on `S` and on its complement. -/
def oddCutAssign (N : Nat) (S : Finset (Fin N)) : Assignment (N * N) :=
  fun e => decide ((finProdFinEquiv.symm e).1 ∈ S ↔ (finProdFinEquiv.symm e).2 ∈ S)

/-- In the odd-cut graph, an edge only joins vertices on the same side of `S`. -/
theorem oddCutAssign_edge {N : Nat} {S : Finset (Fin N)} {a b : Fin N}
    (h : pmEdge (oddCutAssign N S) a b = true) : (a ∈ S ↔ b ∈ S) := by
  simp only [pmEdge, oddCutAssign, pmIdx, Equiv.symm_apply_apply, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | h
  · exact h
  · exact h.symm

/-- **Odd cuts are `0`-inputs (Tutte witness).** If `|S|` is odd, the disjoint union of the
cliques on `S` and on its complement has no perfect matching. -/
theorem pmFn_oddCutAssign {N : Nat} {S : Finset (Fin N)} (hodd : S.card % 2 = 1) :
    pmFn N (oddCutAssign N S) = false := by
  by_contra hne
  have ht : pmFn N (oddCutAssign N S) = true := by simpa using hne
  obtain ⟨τ, hτ⟩ := (pmFn_eq_true_iff _).mp ht
  have hS : ∀ x, x ∈ S ↔ τ x ∈ S := fun x => oddCutAssign_edge (hτ x).2.2
  let ρ : Equiv.Perm {x // x ∈ S} := τ.subtypePerm (fun x => (hS x).symm)
  have hsq : ρ ^ 2 = 1 := by
    rw [sq]
    refine Equiv.ext fun x => Subtype.ext ?_
    simp only [ρ, Equiv.Perm.mul_apply, Equiv.Perm.subtypePerm_apply, Equiv.Perm.one_apply]
    exact (hτ x.val).2.1
  have hsupp : ρ.support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    intro hx
    apply (hτ x.val).1
    have := congrArg Subtype.val hx
    simpa [ρ] using this
  have hdvd := Equiv.Perm.two_dvd_card_support hsq
  rw [hsupp, Finset.card_univ, Fintype.card_coe] at hdvd
  omega

/-- Embedding of a bipartite graph on `K_{n,n}` into the general graph on `n + n` vertices: the
left vertex `u` is `finSumFinEquiv (inl u)`, the right vertex `v` is `finSumFinEquiv (inr v)`, and
only left-to-right variables are copied (all others are `false`). -/
def bipEmbed (n : Nat) (z : Assignment (n * n)) : Assignment ((n + n) * (n + n)) :=
  fun e =>
    match finSumFinEquiv.symm (finProdFinEquiv.symm e).1,
        finSumFinEquiv.symm (finProdFinEquiv.symm e).2 with
    | Sum.inl u, Sum.inr v => z (bipIdx n u v)
    | _, _ => false

/-- The general-graph edge between left vertex `u` and right vertex `v` of the embedding. -/
theorem pmEdge_bipEmbed_inl_inr {n : Nat} (z : Assignment (n * n)) (u v : Fin n) :
    pmEdge (bipEmbed n z) (finSumFinEquiv (Sum.inl u)) (finSumFinEquiv (Sum.inr v)) =
      z (bipIdx n u v) := by
  simp only [pmEdge, bipEmbed, pmIdx, Equiv.symm_apply_apply, Bool.or_false]

/-- No general-graph edge of the embedding joins a left vertex `u` to another left vertex. -/
theorem pmEdge_bipEmbed_inl_inl {n : Nat} (z : Assignment (n * n)) (u u' : Fin n) :
    pmEdge (bipEmbed n z) (finSumFinEquiv (Sum.inl u)) (finSumFinEquiv (Sum.inl u')) = false := by
  simp only [pmEdge, bipEmbed, pmIdx, Equiv.symm_apply_apply, Bool.or_false]

/-- The fixed-point-free involution of `Fin n ⊕ Fin n` induced by a bipartite matching `σ`. -/
def sumInvol {n : Nat} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n ⊕ Fin n) :=
  (Equiv.sumCongr σ σ.symm).trans (Equiv.sumComm _ _)

/-- The fixed-point-free involution of `Fin (n + n)` induced by a bipartite matching `σ`. -/
def finInvol {n : Nat} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + n)) :=
  finSumFinEquiv.permCongr (sumInvol σ)

/-- `finInvol σ` sends the left vertex `u` to the right vertex `σ u`. -/
theorem finInvol_inl {n : Nat} (σ : Equiv.Perm (Fin n)) (u : Fin n) :
    finInvol σ (finSumFinEquiv (Sum.inl u)) = finSumFinEquiv (Sum.inr (σ u)) := by
  rw [finInvol, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

/-- `finInvol σ` sends the right vertex `v` to the left vertex `σ⁻¹ v`. -/
theorem finInvol_inr {n : Nat} (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    finInvol σ (finSumFinEquiv (Sum.inr v)) = finSumFinEquiv (Sum.inl (σ.symm v)) := by
  rw [finInvol, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

/-- **Bipartite matching is a monotone projection of general matching.**
`pmFn (n + n) (bipEmbed n z) = bipPMFn n z`. -/
theorem pmFn_bipEmbed {n : Nat} (z : Assignment (n * n)) :
    pmFn (n + n) (bipEmbed n z) = bipPMFn n z := by
  apply Bool.eq_iff_iff.mpr
  rw [pmFn_eq_true_iff, bipPMFn_eq_true_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    -- Every left vertex is matched to a right vertex.
    have hright : ∀ u : Fin n, ∃ v : Fin n,
        τ (finSumFinEquiv (Sum.inl u)) = finSumFinEquiv (Sum.inr v) ∧ z (bipIdx n u v) = true := by
      intro u
      have hedge := (hτ (finSumFinEquiv (Sum.inl u))).2.2
      rcases hc : finSumFinEquiv.symm (τ (finSumFinEquiv (Sum.inl u))) with u' | v
      · have heq : τ (finSumFinEquiv (Sum.inl u)) = finSumFinEquiv (Sum.inl u') := by
          rw [← hc, Equiv.apply_symm_apply]
        rw [heq, pmEdge_bipEmbed_inl_inl] at hedge
        cases hedge
      · have heq : τ (finSumFinEquiv (Sum.inl u)) = finSumFinEquiv (Sum.inr v) := by
          rw [← hc, Equiv.apply_symm_apply]
        rw [heq, pmEdge_bipEmbed_inl_inr] at hedge
        exact ⟨v, heq, hedge⟩
    choose f hf using hright
    have hinj : Function.Injective f := by
      intro u₁ u₂ h
      have h1 := (hf u₁).1
      have h2 := (hf u₂).1
      rw [h] at h1
      have := τ.injective (h1.trans h2.symm)
      simpa using this
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    exact ⟨σ, fun u => (hf u).2⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨finInvol σ, fun a => ?_⟩
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
    rcases s with u | v
    · refine ⟨?_, ?_, ?_⟩
      · rw [finInvol_inl]
        exact fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
      · rw [finInvol_inl, finInvol_inr, Equiv.symm_apply_apply]
      · rw [finInvol_inl, pmEdge_bipEmbed_inl_inr]
        exact hσ u
    · refine ⟨?_, ?_, ?_⟩
      · rw [finInvol_inr]
        exact fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
      · rw [finInvol_inr, finInvol_inl, Equiv.apply_symm_apply]
      · rw [finInvol_inr]
        have hsym : pmEdge (bipEmbed n z) (finSumFinEquiv (Sum.inr v))
            (finSumFinEquiv (Sum.inl (σ.symm v))) =
            pmEdge (bipEmbed n z) (finSumFinEquiv (Sum.inl (σ.symm v)))
              (finSumFinEquiv (Sum.inr v)) := by
          simp only [pmEdge, Bool.or_comm]
        rw [hsym, pmEdge_bipEmbed_inl_inr]
        have := hσ (σ.symm v)
        rwa [Equiv.apply_symm_apply] at this

/-! ## Section 3: `k`-matching and its restriction to bipartite perfect matching -/

/-- Bipartite `k`-matching in `K_{n,n}`: there are `k` edges `(f i, g i)` with pairwise distinct
left endpoints and pairwise distinct right endpoints. -/
def kBipMatchFn (n k : Nat) (z : Assignment (n * n)) : Bool :=
  decide (∃ f g : Fin k → Fin n, Function.Injective f ∧ Function.Injective g ∧
    ∀ i, z (bipIdx n (f i) (g i)) = true)

/-- Unfolding `kBipMatchFn`. -/
theorem kBipMatchFn_eq_true_iff {n k : Nat} (z : Assignment (n * n)) :
    kBipMatchFn n k z = true ↔ ∃ f g : Fin k → Fin n, Function.Injective f ∧
      Function.Injective g ∧ ∀ i, z (bipIdx n (f i) (g i)) = true := by
  simp [kBipMatchFn]

/-- Bipartite `k`-matching is a monotone Boolean function. -/
theorem kBipMatchFn_monotone (n k : Nat) : IsMonotone (kBipMatchFn n k) := by
  intro x y hxy hx
  obtain ⟨f, g, hf, hg, h⟩ := (kBipMatchFn_eq_true_iff x).mp hx
  exact (kBipMatchFn_eq_true_iff y).mpr ⟨f, g, hf, hg, fun i => hxy _ (h i)⟩

/-- Restriction of a bipartite graph on `K_{k,k}` into `K_{n,n}` (`k ≤ n`): the first `k`
vertices on each side carry `z`, and every other edge is absent. -/
def kRestrict (n k : Nat) (z : Assignment (k * k)) : Assignment (n * n) :=
  fun e =>
    if h : (bipLeft e).val < k ∧ (bipRight e).val < k then
      z (bipIdx k ⟨(bipLeft e).val, h.1⟩ ⟨(bipRight e).val, h.2⟩)
    else false

/-- Value of `kRestrict` on an edge `(u, v)` of `K_{n,n}`. -/
theorem kRestrict_bipIdx {n k : Nat} (z : Assignment (k * k)) (u v : Fin n) :
    kRestrict n k z (bipIdx n u v) =
      if h : u.val < k ∧ v.val < k then z (bipIdx k ⟨u.val, h.1⟩ ⟨v.val, h.2⟩) else false := by
  simp [kRestrict]

/-- **`k`-matching restricts to perfect matching.** For `k ≤ n`,
`kBipMatchFn n k (kRestrict n k z) = bipPMFn k z`. -/
theorem kBipMatchFn_kRestrict {n k : Nat} (hk : k ≤ n) (z : Assignment (k * k)) :
    kBipMatchFn n k (kRestrict n k z) = bipPMFn k z := by
  apply Bool.eq_iff_iff.mpr
  rw [kBipMatchFn_eq_true_iff, bipPMFn_eq_true_iff]
  constructor
  · rintro ⟨f, g, hf, hg, h⟩
    have hlt : ∀ i, (f i).val < k ∧ (g i).val < k := by
      intro i
      have := h i
      rw [kRestrict_bipIdx] at this
      split_ifs at this with hh
      exact hh
    let f' : Fin k → Fin k := fun i => ⟨(f i).val, (hlt i).1⟩
    let g' : Fin k → Fin k := fun i => ⟨(g i).val, (hlt i).2⟩
    have hf' : Function.Injective f' := fun i j hij =>
      hf (Fin.ext (by simpa [f'] using congrArg Fin.val hij))
    have hg' : Function.Injective g' := fun i j hij =>
      hg (Fin.ext (by simpa [g'] using congrArg Fin.val hij))
    let ef := Equiv.ofBijective f' (Finite.injective_iff_bijective.mp hf')
    let eg := Equiv.ofBijective g' (Finite.injective_iff_bijective.mp hg')
    refine ⟨ef.symm.trans eg, fun u => ?_⟩
    have hfu : f' (ef.symm u) = u := ef.apply_symm_apply u
    have key : z (bipIdx k (f' (ef.symm u)) (g' (ef.symm u))) = true := by
      have := h (ef.symm u)
      rw [kRestrict_bipIdx] at this
      split_ifs at this with hh
      exact this
    rw [hfu] at key
    exact key
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => Fin.castLE hk i, fun i => Fin.castLE hk (σ i),
      Fin.castLE_injective hk, (Fin.castLE_injective hk).comp σ.injective, fun i => ?_⟩
    rw [kRestrict_bipIdx]
    simp only [Fin.val_castLE, Fin.is_lt, and_self, dite_true]
    exact hσ i

/-! ## Section 4: The monotone Karchmer–Wigderson game for matching -/

/-- **Karchmer–Wigderson equivalence for bipartite perfect matching.** A protocol of depth `≤ d`
for the monotone game of `bipPMFn n` exists exactly when a monotone formula of depth `≤ d`
computes `bipPMFn n`. -/
theorem kw_bipPM_depth_iff {n : Nat} (hn : 0 < n) (d : Nat) :
    (∃ π : KWProtocol (n * n), π.depth ≤ d ∧ π.SolvesMonoKW (bipPMFn n)) ↔
      ∃ φ : MonoFormula (n * n), φ.depth ≤ d ∧ ∀ x, φ.eval x = bipPMFn n x :=
  kw_monotone_depth_iff (Nat.mul_pos hn hn) _ d

/-- **Karchmer–Wigderson equivalence for general perfect matching** on `N ≥ 1` vertices. -/
theorem kw_pm_depth_iff {N : Nat} (hN : 0 < N) (d : Nat) :
    (∃ π : KWProtocol (N * N), π.depth ≤ d ∧ π.SolvesMonoKW (pmFn N)) ↔
      ∃ φ : MonoFormula (N * N), φ.depth ≤ d ∧ ∀ x, φ.eval x = pmFn N x :=
  kw_monotone_depth_iff (Nat.mul_pos hN hN) _ d

/-- Every monotone formula computing `f` yields a protocol for the monotone game of `f` of depth at
most the formula depth. -/
theorem kw_of_monoFormula {n : Nat} (hn : 0 < n) {f : Assignment n → Bool}
    (φ : MonoFormula n) (hφ : ∀ x, φ.eval x = f x) :
    ∃ π : KWProtocol n, π.depth ≤ φ.depth ∧ π.SolvesMonoKW f :=
  (kw_monotone_depth_iff hn f φ.depth).mpr ⟨φ, Nat.le_refl _, hφ⟩

/-- Every well-formed monotone circuit computing `f` yields a protocol for the monotone game of `f`
of depth at most the circuit depth. -/
theorem kw_of_monotoneCircuit {n : Nat} (hn : 0 < n) {f : Assignment n → Bool}
    (C : MonotoneCircuit n) (hC : ComputesMonoFn C f) :
    ∃ π : KWProtocol n, π.depth ≤ circuitDepth C ∧ π.SolvesMonoKW f := by
  obtain ⟨π, hdep, hsol⟩ := kw_of_monoFormula hn (circuitToMonoFormula C hC.1)
    (fun z => (circuitToMonoFormula_eval C hC.1 z).trans (hC.2 z))
  exact ⟨π, Nat.le_trans hdep (circuitToMonoFormula_depth_le C hC.1), hsol⟩

/-- Every monotone formula of leaf size `L` computing `f` yields a protocol for the monotone game of
`f` of depth at most `4 * Nat.log2 L + 5` (monotone Spira balancing). -/
theorem kw_of_monoFormula_leafSize {n : Nat} (hn : 0 < n) {f : Assignment n → Bool}
    (φ : MonoFormula n) (hφ : ∀ x, φ.eval x = f x) :
    ∃ π : KWProtocol n, π.depth ≤ 4 * Nat.log2 (monoLeafSize φ) + 5 ∧ π.SolvesMonoKW f := by
  obtain ⟨ψ, hψ, hdep⟩ := mono_spira_balance φ
  obtain ⟨π, hπ, hsol⟩ := kw_of_monoFormula hn ψ (fun x => (hψ x).trans (hφ x))
  exact ⟨π, Nat.le_trans hπ hdep, hsol⟩

/-- Pull back a protocol on `N` variables to one on `n` variables along an input map `E` and an
output decoder `dec`. Each message bit is evaluated on the mapped input. -/
def kwPullback {n N : Nat} (E : Assignment n → Assignment N) (dec : Fin N → Fin n) :
    KWProtocol N → KWProtocol n
  | .leaf i => .leaf (dec i)
  | .alice bit onF onT =>
      .alice (fun x => bit (E x)) (kwPullback E dec onF) (kwPullback E dec onT)
  | .bob bit onF onT =>
      .bob (fun y => bit (E y)) (kwPullback E dec onF) (kwPullback E dec onT)

/-- `kwPullback` preserves depth exactly. -/
@[simp] theorem kwPullback_depth {n N : Nat} (E : Assignment n → Assignment N)
    (dec : Fin N → Fin n) (π : KWProtocol N) : (kwPullback E dec π).depth = π.depth := by
  induction π with
  | leaf _ => rfl
  | alice _ onF onT ihF ihT => simp only [kwPullback, KWProtocol.depth, ihF, ihT]
  | bob _ onF onT ihF ihT => simp only [kwPullback, KWProtocol.depth, ihF, ihT]

/-- `kwPullback` runs the original protocol on the mapped inputs and decodes its output. -/
@[simp] theorem kwPullback_run {n N : Nat} (E : Assignment n → Assignment N)
    (dec : Fin N → Fin n) (π : KWProtocol N) (x y : Assignment n) :
    (kwPullback E dec π).run x y = dec (π.run (E x) (E y)) := by
  induction π with
  | leaf _ => rfl
  | alice _ onF onT ihF ihT =>
      simp only [kwPullback, KWProtocol.run]
      split_ifs <;> assumption
  | bob _ onF onT ihF ihT =>
      simp only [kwPullback, KWProtocol.run]
      split_ifs <;> assumption

/-- A variable projection: every output variable of `E` is either constantly `false` or a copy
of the input variable `dec i`. -/
def IsVarProjection {n N : Nat} (E : Assignment n → Assignment N) (dec : Fin N → Fin n) : Prop :=
  ∀ i : Fin N, (∀ z, E z i = false) ∨ (∀ z, E z i = z (dec i))

/-- **Protocol transfer along monotone projections.** If `g ∘ E = f` and `E` is a variable
projection decoded by `dec`, then every protocol for the monotone game of `g` pulls back to a
protocol of the same depth for the monotone game of `f`. -/
theorem kwPullback_solves {n N : Nat} {E : Assignment n → Assignment N} {dec : Fin N → Fin n}
    (hE : IsVarProjection E dec) {f : Assignment n → Bool} {g : Assignment N → Bool}
    (hfg : ∀ z, g (E z) = f z) {π : KWProtocol N} (hπ : π.SolvesMonoKW g) :
    (kwPullback E dec π).SolvesMonoKW f := by
  intro x y hx hy
  have hx' : g (E x) = true := by rw [hfg]; exact hx
  have hy' : (!g (E y)) = true := by rw [hfg]; exact hy
  obtain ⟨h1, h2⟩ := hπ (E x) (E y) hx' hy'
  rw [kwPullback_run]
  rcases hE (π.run (E x) (E y)) with h | h
  · rw [h] at h1; cases h1
  · rw [h] at h1 h2; exact ⟨h1, h2⟩

/-- Decoder from general-graph variables on `n + n` vertices back to bipartite variables. -/
def bipDec {n : Nat} (hn : 0 < n) (e : Fin ((n + n) * (n + n))) : Fin (n * n) :=
  match finSumFinEquiv.symm (finProdFinEquiv.symm e).1,
      finSumFinEquiv.symm (finProdFinEquiv.symm e).2 with
  | Sum.inl u, Sum.inr v => bipIdx n u v
  | _, _ => ⟨0, Nat.mul_pos hn hn⟩

/-- `bipEmbed` is a variable projection decoded by `bipDec`. -/
theorem bipEmbed_isVarProjection {n : Nat} (hn : 0 < n) :
    IsVarProjection (bipEmbed n) (bipDec hn) := by
  intro e
  unfold bipEmbed bipDec
  rcases finSumFinEquiv.symm (finProdFinEquiv.symm e).1 with u | u <;>
    rcases finSumFinEquiv.symm (finProdFinEquiv.symm e).2 with v | v <;> simp

/-- **General matching embeds bipartite matching (protocol level).** Every protocol for the
monotone game of `pmFn (n + n)` yields one of the same depth for `bipPMFn n`. -/
theorem kw_pm_to_bipPM {n : Nat} (hn : 0 < n) {π : KWProtocol ((n + n) * (n + n))}
    (hπ : π.SolvesMonoKW (pmFn (n + n))) :
    ∃ π' : KWProtocol (n * n), π'.depth = π.depth ∧ π'.SolvesMonoKW (bipPMFn n) :=
  ⟨kwPullback (bipEmbed n) (bipDec hn) π, kwPullback_depth _ _ _,
    kwPullback_solves (bipEmbed_isVarProjection hn) pmFn_bipEmbed hπ⟩

/-- Decoder from `K_{n,n}` variables back to `K_{k,k}` variables. -/
def kDec {n k : Nat} (hk : 0 < k) (e : Fin (n * n)) : Fin (k * k) :=
  if h : (bipLeft e).val < k ∧ (bipRight e).val < k then
    bipIdx k ⟨(bipLeft e).val, h.1⟩ ⟨(bipRight e).val, h.2⟩
  else ⟨0, Nat.mul_pos hk hk⟩

/-- `kRestrict` is a variable projection decoded by `kDec`. -/
theorem kRestrict_isVarProjection {n k : Nat} (hk : 0 < k) :
    IsVarProjection (kRestrict n k) (kDec (n := n) hk) := by
  intro e
  by_cases h : (bipLeft e).val < k ∧ (bipRight e).val < k
  · right; intro z; simp [kRestrict, kDec, h]
  · left; intro z; simp [kRestrict, h]

/-- **`k`-matching embeds perfect matching (protocol level).** For `1 ≤ k ≤ n`, every protocol for
the monotone game of `kBipMatchFn n k` yields one of the same depth for `bipPMFn k`. -/
theorem kw_kMatch_to_bipPM {n k : Nat} (hk0 : 0 < k) (hk : k ≤ n) {π : KWProtocol (n * n)}
    (hπ : π.SolvesMonoKW (kBipMatchFn n k)) :
    ∃ π' : KWProtocol (k * k), π'.depth = π.depth ∧ π'.SolvesMonoKW (bipPMFn k) :=
  ⟨kwPullback (kRestrict n k) (kDec hk0) π, kwPullback_depth _ _ _,
    kwPullback_solves (kRestrict_isVarProjection hk0) (kBipMatchFn_kRestrict hk) hπ⟩

/-- The left endpoint of the edge output by `π` on a perfect matching `σ` versus the Hall-violator
graph `hallAssign n L N`. -/
def kwMatchOut {n : Nat} (π : KWProtocol (n * n)) (σ : Equiv.Perm (Fin n))
    (L N : Finset (Fin n)) : Fin n :=
  bipLeft (π.run (permAssign n σ) (hallAssign n L N))

/-- **The matching game on canonical inputs.** If `π` solves the monotone game of `bipPMFn n` and
`|N| < |L|`, then on a perfect matching `σ` versus `hallAssign n L N` the protocol outputs the
edge `(u, σ u)` for a vertex `u = kwMatchOut π σ L N` with `u ∈ L` and `σ u ∉ N`. -/
theorem kwMatchOut_spec {n : Nat} {π : KWProtocol (n * n)}
    (hπ : π.SolvesMonoKW (bipPMFn n)) (σ : Equiv.Perm (Fin n)) {L N : Finset (Fin n)}
    (h : N.card < L.card) :
    kwMatchOut π σ L N ∈ L ∧ σ (kwMatchOut π σ L N) ∉ N ∧
      π.run (permAssign n σ) (hallAssign n L N) =
        bipIdx n (kwMatchOut π σ L N) (σ (kwMatchOut π σ L N)) := by
  have hy : (!bipPMFn n (hallAssign n L N)) = true := by rw [bipPMFn_hallAssign h]; rfl
  obtain ⟨h1, h2⟩ := hπ _ _ (bipPMFn_permAssign σ) hy
  set e := π.run (permAssign n σ) (hallAssign n L N) with he
  rw [← bipIdx_left_right e] at h1 h2
  simp only [permAssign_bipIdx, decide_eq_true_eq] at h1
  simp only [hallAssign_bipIdx, decide_eq_false_iff_not, not_imp] at h2
  refine ⟨h2.1, ?_, ?_⟩
  · show σ (bipLeft e) ∉ N
    rw [h1]; exact h2.2
  · show e = bipIdx n (bipLeft e) (σ (bipLeft e))
    rw [h1, bipIdx_left_right]

end PNP.RW92MatchingKWGameCore

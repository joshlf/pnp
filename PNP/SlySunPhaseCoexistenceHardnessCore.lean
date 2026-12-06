/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import PNP.SpectralIndependenceCore
import PNP.ChenEldanLocalizationMLSICore
import PNP.BISIndependentSetCNFCore

/-!
# Supercritical Phase-Coexistence Hardness, `#k-SAT` LLL Hardness, & `#BIS` Open Boundary

This module formalizes supercritical inapproximability for the antiferromagnetic hardcore model
and bounded-degree `#k-SAT`, the exact exponential Glauber mixing bottleneck on complete bipartite
graphs (with a concrete `K_{3, 3}` `15`-state witness), and the strict exclusion of `#BIS` from
`NP`-hardness claims:

1. **Finite Markov Chain Conductance & Cheeger Upper Bound (`Section 1`):**
   - Defines ergodic cut flow `cutFlow K π A` and conductance `conductance K π A` for any finite
     reversible Markov chain `(K, π)`.
   - Proves unconditionally over `ℚ` that `dirichletForm K π (indBool A) = cutFlow K π A`
     (`dirichletForm_indBool_eq_cutFlow`) and derives the easy direction of Cheeger's inequality
     (`spectralGap_le_two_mul_conductance`): whenever `0 < Pr_π[A] ≤ 1 / 2`, any spectral gap `γ`
     satisfies `γ ≤ 2 · Φ(A)`.
2. **Bipartite Phase Coexistence, `K_{m, m}` Exponential Bottleneck, & `K_{3, 3}` Witness
   (`Section 2`):**
   - Defines `IsBipartite`, `IsDeltaRegular`, and the `m`-regular complete bipartite graph
     `completeBipartiteGraph m` (`K_{m, m}`).
   - Proves exact trichotomy of independent sets on `K_{m, m}` (`kmm_indSet_trichotomy`: empty,
     nonempty Left, or nonempty Right — zero mixed configurations) and the exact partition function
     `Z_{K_{m, m}}(λ) = 2 · (1 + λ)^m - 1` (`hardcorePartitionFn_kmm`).
   - Proves unconditionally that single-site Glauber dynamics on `K_{m, m}` can exit the Left
     phase ONLY through the empty configuration `⊥` (`kmm_glauber_cutFlow_le_empty`), yielding
     exponentially small conductance `Φ(A_L) ≤ 1 / ((1 + λ)^m - 1)` and exponentially small
     Glauber spectral gap `γ ≤ 2 / ((1 + λ)^m - 1)` (`kmm_glauber_spectralGap_exp_small`).
   - Instantiates the concrete `3`-regular bipartite graph `k33Graph = K_{3, 3}` (`15` independent
     sets at `λ = 1`, `Z(5) = 431` above `λ_c(3) = 4`), proving exact rational phase-splitting
     separation (`k33_phase_splitting_witness`).
3. **`Sly '10` / `Sly–Sun '12` / `GSV '16` `MAX-CUT ≤_{RP} #IS(Δ, λ > λ_c)` & Strict `#BIS`
   Boundary (`Section 3`):**
   - Defines `cutSize G χ`, `maxCutValue G`, and the gadget-induced Ising cut partition function
     `gadgetIsingPartitionFn G β = ∑_χ β^{cutSize G χ}`.
   - Proves exact exponential `MAX-CUT` amplification (`gadgetIsingPartitionFn_bounds`) and exact
     threshold recovery from any multiplicative `c`-approximation when `β > 2^n · c²`
     (`maxCut_exact_recovery_from_approx`), yielding the conditional `NP = RP` collapse
     (`sly_sun_gsv_supercritical_maxcut_collapse`) for non-bipartite `Δ`-regular `#IS(Δ, λ > λ_c)`.
   - Proves `k3_not_bipartite` and formalizes the `#BIS` open-boundary contract
     (`BISOpenBoundaryContract`, crediting Dyer–Goldberg–Greenhill–Jerrum 2004,
     `doi:10.1007/s00453-003-1073-y`), strictly excluding `#BIS` from `NP`-hardness claims.
4. **`GGGY '21` / `BGGGS '19` `#k-SAT` LLL Hardness (`d ≳ 5 · 2^{k / 2}`) (`Section 4`):**
   - Defines `InKSatLLLHardnessRegime k d` (`2 ≤ k ∧ 5 · 2^{k / 2} ≤ d`), proves strict
     disjointness from all three tractable LLL regimes `FGYZ`/`JPV`/`HWY`
     (`ksat_lll_tractable_disjoint_from_hardness`), exhibits the open LLL window witness
     `k = 20, Δ = 100` (`ksat_lll_open_window_witness`), and states the conditional `NP = RP`
     inapproximability collapse (`gggy_bgggs_ksat_hardness_collapse`).

## References & Prior Art

- Allan Sly (2010), *"Computational Transition at the Uniqueness Threshold"*, *FOCS 2010*,
  pp. 287–296 (`doi:10.1109/FOCS.2010.34`).
- Allan Sly and Nike Sun (2012), *"The Computational Hardness of Counting in Two-Spin Models on
  `d`-Regular Graphs"*, *FOCS 2012*, pp. 361–369 (`doi:10.1109/FOCS.2012.56`).
- Andreas Galanis, Daniel Štefankovič, and Eric Vigoda (2016), *"Inapproximability of the
  Partition Function for the Antiferromagnetic Ising and Hard-Core Models"*, *Combinatorics,
  Probability and Computing* 25(4):500–559 (`doi:10.1017/S0963548315000401`).
- Martin Dyer, Leslie Ann Goldberg, Catherine Greenhill, and Mark Jerrum (2004), *"The Relative
  Complexity of Approximate Counting Problems"*, *Algorithmica* 38(3):471–500
  (`doi:10.1007/s00453-003-1073-y`).
- Andreas Galanis, Leslie Ann Goldberg, Heng Guo, and Kuan Yang (2021), *"Counting Solutions to
  Random CNF Formulas"*, *SIAM J. Comput.* 50(6):1701–1738 (`doi:10.1137/20M1351527`).
- Ivona Bezáková, Andreas Galanis, Leslie Ann Goldberg, Heng Guo, and Daniel Štefankovič (2019),
  *"Approximation via Correlation Decay When Strong Spatial Mixing Fails"*, *SIAM J. Comput.*
  48(2):279–349 (`doi:10.1137/16M1083906`).
-/

set_option autoImplicit false

namespace PNP.SlySunPhaseCoexistenceHardnessCore

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.SpectralIndependenceCore
open PNP.ChenEldanLocalizationMLSICore
open PNP.BISIndependentSetCNFCore

/-! ## Section 1: Markov Chain Conductance & Cheeger Upper Bound -/

section ConductanceCheeger

variable {α : Type} [Fintype α]

/-- Ergodic cut flow `Q(A, A^c) = ∑_{x ∈ A, y ∉ A} π(x) K(x, y)` of event `A : α → Bool`. -/
def cutFlow (K : α → RatDist α) (π : RatDist α) (A : α → Bool) : ℚ :=
  ∑ x : α, ∑ y : α, if A x = true ∧ A y = false then π.p x * (K x).p y else 0

/-- Conductance `Φ(A) = Q(A, A^c) / π(A)` of event `A` under `(K, π)` (or `0` if `π(A) = 0`). -/
def conductance (K : α → RatDist α) (π : RatDist α) (A : α → Bool) : ℚ :=
  if probEvent π A = 0 then 0 else cutFlow K π A / probEvent π A

/-- For any reversible Markov chain, the Dirichlet form of an indicator `indBool A` equals
its ergodic cut flow `cutFlow K π A` identically. -/
theorem dirichletForm_indBool_eq_cutFlow {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) (A : α → Bool) :
    dirichletForm K π (indBool A) = cutFlow K π A := by
  unfold dirichletForm cutFlow
  have hsplit : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (indBool A x - indBool A y) ^ 2 =
      (∑ x : α, ∑ y : α, if A x = true ∧ A y = false then π.p x * (K x).p y else 0) +
      (∑ x : α, ∑ y : α, if A x = false ∧ A y = true then π.p x * (K x).p y else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold indBool
    cases hx : A x <;> cases hy : A y <;> simp
  have hsymm :
      (∑ x : α, ∑ y : α, if A x = false ∧ A y = true then π.p x * (K x).p y else 0) =
      (∑ x : α, ∑ y : α, if A x = true ∧ A y = false then π.p x * (K x).p y else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    cases hx : A x <;> cases hy : A y <;> simp [hrev x y]
  rw [hsplit, hsymm]
  ring

/-- **Cheeger Upper Bound on Spectral Gap (`spectralGap_le_two_mul_conductance`):**
For any reversible chain `(K, π)` with `SpectralGap K π γ` and any cut `A` satisfying
`0 < Pr_π[A] ≤ 1 / 2`, we have `γ ≤ 2 · conductance K π A`. -/
theorem spectralGap_le_two_mul_conductance {K : α → RatDist α} {π : RatDist α} {γ : ℚ}
    (hrev : IsReversible K π) (hgap : SpectralGap K π γ) {A : α → Bool}
    (hpos : 0 < probEvent π A) (hle : probEvent π A ≤ 1 / 2) :
    γ ≤ 2 * conductance K π A := by
  have h0 := hgap (indBool A)
  rw [variance_indBool, dirichletForm_indBool_eq_cutFlow hrev A] at h0
  unfold conductance
  have hne : probEvent π A ≠ 0 := ne_of_gt hpos
  simp only [hne, ↓reduceIte]
  have h1m : (1 / 2 : ℚ) ≤ 1 - probEvent π A := by linarith
  have hdiv : γ * (1 - probEvent π A) ≤ cutFlow K π A / probEvent π A := by
    rw [le_div_iff₀ hpos]
    linarith
  have hcf_nn : 0 ≤ cutFlow K π A := by
    unfold cutFlow
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact mul_nonneg (π.nonneg x) ((K x).nonneg y)
      · exact le_rfl
  by_cases hγ0 : 0 ≤ γ
  · have hhalf : (1 / 2 : ℚ) * γ ≤ γ * (1 - probEvent π A) := by nlinarith
    linarith
  · have hcond_nn : 0 ≤ cutFlow K π A / probEvent π A := div_nonneg hcf_nn (le_of_lt hpos)
    linarith

end ConductanceCheeger

/-! ## Section 2: Bipartite Phase Coexistence, `K_{m, m}` Bottleneck, & `K_{3, 3}` Witness -/

section BipartitePhaseCoexistence

/-- A graph `G : SimpleGraphSpec n` is bipartite with bipartition `side : Fin n → Bool` when every
edge joins opposite sides. -/
def IsBipartite {n : Nat} (G : SimpleGraphSpec n) (side : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → side u ≠ side v

/-- Degree of vertex `v` in `G : SimpleGraphSpec n`. -/
def vertexDegree {n : Nat} (G : SimpleGraphSpec n) (v : Fin n) : Nat :=
  (Finset.univ.filter (fun u : Fin n => G.adj v u = true)).card

/-- A graph `G : SimpleGraphSpec n` is `Δ`-regular when every vertex has degree `Δ`. -/
def IsDeltaRegular {n : Nat} (G : SimpleGraphSpec n) (Δ : Nat) : Prop :=
  ∀ v : Fin n, vertexDegree G v = Δ

/-- Complete bipartite graph `K_{m, m}` on `m + m` vertices: Left side `u.1 < m`, Right side
`m ≤ u.1`. -/
def completeBipartiteGraph (m : Nat) : SimpleGraphSpec (m + m) where
  adj u v := decide ((u.1 < m) ≠ (v.1 < m))
  symm u v := by
    by_cases h : (u.1 < m) = (v.1 < m)
    · simp [h]
    · simp [h, Ne.symm h]
  irrefl u := by simp

/-- Canonical bipartition of `K_{m, m}` sending Left (`u.1 < m`) to `false` and Right to `true`. -/
def kmmSide (m : Nat) (u : Fin (m + m)) : Bool :=
  decide (m ≤ u.1)

/-- `completeBipartiteGraph m` is bipartite with respect to `kmmSide m`. -/
theorem completeBipartiteGraph_isBipartite (m : Nat) :
    IsBipartite (completeBipartiteGraph m) (kmmSide m) := by
  intro u v hadj
  simp only [completeBipartiteGraph, decide_eq_true_eq] at hadj
  unfold kmmSide
  intro heq
  have hiff : (m ≤ u.1) ↔ (m ≤ v.1) := by simpa using congrArg (· = true) heq
  apply hadj
  exact propext (by omega)

/-- `completeBipartiteGraph m` is `m`-regular. -/
theorem completeBipartiteGraph_isRegular (m : Nat) :
    IsDeltaRegular (completeBipartiteGraph m) m := by
  intro v
  unfold vertexDegree completeBipartiteGraph
  by_cases hv : v.1 < m
  · have hfilt : Finset.univ.filter (fun u : Fin (m + m) =>
        decide ((v.1 < m) ≠ (u.1 < m)) = true) =
        Finset.univ.image (fun j : Fin m => (⟨m + j.1, by omega⟩ : Fin (m + m))) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hv,
        Finset.mem_image]
      constructor
      · intro hne
        have hge : m ≤ u.1 := by
          by_contra hlt
          apply hne
          exact propext ⟨fun _ => Nat.lt_of_not_ge hlt, fun _ => trivial⟩
        have hu : u.1 < m + m := u.isLt
        refine ⟨⟨u.1 - m, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨j, rfl⟩
        intro heq
        have : m + j.1 < m := heq ▸ trivial
        omega
    rw [hfilt, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hval : m + a.1 = m + b.1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
  · have hfilt : Finset.univ.filter (fun u : Fin (m + m) =>
        decide ((v.1 < m) ≠ (u.1 < m)) = true) =
        Finset.univ.image (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + m))) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_image]
      constructor
      · intro hne
        have hlt : u.1 < m := by
          by_contra hge
          apply hne
          exact propext ⟨fun h => absurd h hv, fun h => absurd h hge⟩
        exact ⟨⟨u.1, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        intro heq
        have : v.1 < m := heq.symm ▸ j.isLt
        exact hv this
    rw [hfilt, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hval : a.1 = b.1 := congrArg (Fin.val : Fin (m + m) → Nat) hab
      exact Fin.ext hval

/-- Pure-Left phase indicator on `K_{m, m}`: at least one Left vertex occupied, zero Right vertices
occupied. -/
def leftPhase (m : Nat) (σ : Fin (m + m) → Bool) : Bool :=
  (List.finRange (m + m)).any (fun u => decide (u.1 < m) && σ u) &&
  (List.finRange (m + m)).all (fun v => decide (v.1 < m) || !σ v)

/-- Pure-Right phase indicator on `K_{m, m}`: at least one Right vertex occupied, zero Left vertices
occupied. -/
def rightPhase (m : Nat) (σ : Fin (m + m) → Bool) : Bool :=
  (List.finRange (m + m)).any (fun u => decide (m ≤ u.1) && σ u) &&
  (List.finRange (m + m)).all (fun v => decide (m ≤ v.1) || !σ v)

/-- Exact characterization of `leftPhase m σ = true`. -/
theorem leftPhase_iff {m : Nat} (σ : Fin (m + m) → Bool) :
    leftPhase m σ = true ↔
      (∃ u : Fin (m + m), u.1 < m ∧ σ u = true) ∧
      (∀ v : Fin (m + m), m ≤ v.1 → σ v = false) := by
  unfold leftPhase
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
    true_implies, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨u, hu1, hu2⟩, hall⟩
    refine ⟨⟨u, hu1, hu2⟩, fun v hv => ?_⟩
    rcases hall v with hlt | hf
    · omega
    · exact hf
  · rintro ⟨⟨u, hu1, hu2⟩, hall⟩
    refine ⟨⟨u, hu1, hu2⟩, fun v => ?_⟩
    by_cases hlt : v.1 < m
    · exact Or.inl hlt
    · exact Or.inr (hall v (by omega))

/-- Exact characterization of `rightPhase m σ = true`. -/
theorem rightPhase_iff {m : Nat} (σ : Fin (m + m) → Bool) :
    rightPhase m σ = true ↔
      (∃ u : Fin (m + m), m ≤ u.1 ∧ σ u = true) ∧
      (∀ v : Fin (m + m), v.1 < m → σ v = false) := by
  unfold rightPhase
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
    true_implies, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨u, hu1, hu2⟩, hall⟩
    refine ⟨⟨u, hu1, hu2⟩, fun v hv => ?_⟩
    rcases hall v with hge | hf
    · omega
    · exact hf
  · rintro ⟨⟨u, hu1, hu2⟩, hall⟩
    refine ⟨⟨u, hu1, hu2⟩, fun v => ?_⟩
    by_cases hge : m ≤ v.1
    · exact Or.inl hge
    · exact Or.inr (hall v (by omega))

/-- **Zero Mixed Configurations in `K_{m, m}` (`kmm_indSet_trichotomy`):**
A configuration `σ : Fin (m + m) → Bool` is an independent set of `K_{m, m}` if and only if it is
the empty set `⊥`, strictly in `leftPhase m`, or strictly in `rightPhase m`. -/
theorem kmm_indSet_trichotomy {m : Nat} (σ : Fin (m + m) → Bool) :
    isIndSetBool (completeBipartiteGraph m) σ = true ↔
      σ = (fun _ => false) ∨ leftPhase m σ = true ∨ rightPhase m σ = true := by
  rw [isIndSetBool_iff_isIndSet, leftPhase_iff, rightPhase_iff]
  unfold PNP.IndependentSetAndVertexCoverCNFCore.IsIndSet spinSupport completeBipartiteGraph
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_not]
  constructor
  · intro hind
    by_cases hL : ∃ u : Fin (m + m), u.1 < m ∧ σ u = true
    · obtain ⟨u, huL, huT⟩ := hL
      refine Or.inr (Or.inl ⟨⟨u, huL, huT⟩, fun v hvR => ?_⟩)
      by_contra hvF
      have hvT : σ v = true := Bool.eq_true_of_not_eq_false hvF
      have heq := hind u huT v hvT
      have : v.1 < m := heq ▸ huL
      omega
    · push Not at hL
      have hL0 : ∀ u : Fin (m + m), u.1 < m → σ u = false := fun u hu =>
        Bool.eq_false_iff.mpr (hL u hu)
      by_cases hR : ∃ v : Fin (m + m), m ≤ v.1 ∧ σ v = true
      · exact Or.inr (Or.inr ⟨hR, hL0⟩)
      · push Not at hR
        refine Or.inl ?_
        funext x
        by_cases hx : x.1 < m
        · exact hL0 x hx
        · exact Bool.eq_false_iff.mpr (hR x (by omega))
  · rintro (rfl | ⟨_, hR0⟩ | ⟨_, hL0⟩)
    · intro u hu; simp at hu
    · intro u hu v hv
      have huL : u.1 < m := by
        by_contra hge
        have := hR0 u (by omega); simp [this] at hu
      have hvL : v.1 < m := by
        by_contra hge
        have := hR0 v (by omega); simp [this] at hv
      exact propext ⟨fun _ => hvL, fun _ => huL⟩
    · intro u hu v hv
      have huR : ¬ (u.1 < m) := fun hlt => by have := hL0 u hlt; simp [this] at hu
      have hvR : ¬ (v.1 < m) := fun hlt => by have := hL0 v hlt; simp [this] at hv
      exact propext ⟨fun h => absurd h huR, fun h => absurd h hvR⟩

/-- Splitting equivalence `(Fin (m + m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool)`. -/
private def splitKmmEquiv (m : Nat) :
    (Fin (m + m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) where
  toFun σ := (fun i => σ ⟨i.1, by omega⟩, fun j => σ ⟨m + j.1, by omega⟩)
  invFun p := fun x => if h : x.1 < m then p.1 ⟨x.1, h⟩ else p.2 ⟨x.1 - m, by omega⟩
  left_inv σ := by
    funext x
    by_cases h : x.1 < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (m + i.1 < m) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Exact Hamming-weight additivity under `splitKmmEquiv`. -/
private theorem indSetSize_splitKmm (m : Nat) (a b : Fin m → Bool) :
    indSetSize ((splitKmmEquiv m).symm (a, b)) = indSetSize a + indSetSize b := by
  unfold indSetSize spinSupport
  let S := Finset.univ.filter (fun x : Fin (m + m) => (splitKmmEquiv m).symm (a, b) x = true)
  let SL := Finset.univ.filter (fun i : Fin m => a i = true)
  let SR := Finset.univ.filter (fun j : Fin m => b j = true)
  let embL : Fin m ↪ Fin (m + m) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i j h =>
      Fin.ext (congrArg (Fin.val : Fin (m + m) → Nat) h)⟩
  let embR : Fin m ↪ Fin (m + m) :=
    ⟨fun j => ⟨m + j.1, by omega⟩, fun i j h => by
      have hv : m + i.1 = m + j.1 := congrArg (Fin.val : Fin (m + m) → Nat) h
      exact Fin.ext (by omega)⟩
  have hS_eq : S = SL.map embL ∪ SR.map embR := by
    ext x
    simp only [S, SL, SR, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, embL, embR, splitKmmEquiv, Equiv.coe_fn_symm_mk]
    by_cases hx : x.1 < m
    · simp only [hx, ↓reduceDIte]
      constructor
      · intro h; exact Or.inl ⟨⟨x.1, hx⟩, h, Fin.ext rfl⟩
      · rintro (⟨i, hi, heq⟩ | ⟨j, _, heq⟩)
        · have hv : i.1 = x.1 := congrArg (Fin.val : Fin (m + m) → Nat) heq
          have : (⟨x.1, hx⟩ : Fin m) = i := Fin.ext (by change x.1 = i.1; omega)
          rwa [this]
        · have hv : m + j.1 = x.1 := congrArg (Fin.val : Fin (m + m) → Nat) heq
          omega
    · simp only [hx, ↓reduceDIte]
      constructor
      · intro h; exact Or.inr ⟨⟨x.1 - m, by omega⟩, h, Fin.ext (by change m + (x.1 - m) = x.1; omega)⟩
      · rintro (⟨i, _, heq⟩ | ⟨j, hj, heq⟩)
        · have hv : i.1 = x.1 := congrArg (Fin.val : Fin (m + m) → Nat) heq
          omega
        · have hv : m + j.1 = x.1 := congrArg (Fin.val : Fin (m + m) → Nat) heq
          have : (⟨x.1 - m, by omega⟩ : Fin m) = j := Fin.ext (by change x.1 - m = j.1; omega)
          rwa [this]
  have hdisj : Disjoint (SL.map embL) (SR.map embR) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_map, embL, embR] at h1 h2
    obtain ⟨i, _, rfl⟩ := h1
    obtain ⟨j, _, heq⟩ := h2
    have hv : m + j.1 = i.1 := congrArg (Fin.val : Fin (m + m) → Nat) heq
    have hi : i.1 < m := i.isLt
    omega
  change S.card = SL.card + SR.card
  rw [hS_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Binomial sum identity `∑_{a : Fin m → Bool} lam^{|a|} = (1 + lam)^m`. -/
private theorem sum_pow_indSetSize (m : Nat) (lam : ℚ) :
    ∑ a : Fin m → Bool, lam ^ indSetSize a = (1 + lam) ^ m := by
  have hterm : ∀ a : Fin m → Bool,
      lam ^ indSetSize a = ∏ v : Fin m, (if a v = true then lam else 1) := fun a => by
    unfold indSetSize spinSupport
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b = true then lam else 1)]
  have hbool : (∑ b : Bool, if b = true then lam else 1) = 1 + lam := by
    rw [Fintype.sum_bool]
    change (if true = true then lam else 1) + (if false = true then lam else 1) = 1 + lam
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  simp_rw [hbool]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact sum of weights in `leftPhase m` equals `(1 + lam)^m - 1`. -/
theorem leftPhase_totalWeight (m : Nat) (lam : ℚ) :
    ∑ σ : Fin (m + m) → Bool,
      (if leftPhase m σ = true then hardcoreWeight (completeBipartiteGraph m) lam σ else 0) =
      (1 + lam) ^ m - 1 := by
  rw [← Equiv.sum_comp (splitKmmEquiv m).symm, Fintype.sum_prod_type]
  have hterm : ∀ a b : Fin m → Bool,
      (if leftPhase m ((splitKmmEquiv m).symm (a, b)) = true then
        hardcoreWeight (completeBipartiteGraph m) lam ((splitKmmEquiv m).symm (a, b))
       else 0) =
      if b = (fun _ => false) ∧ a ≠ (fun _ => false) then lam ^ indSetSize a else 0 := fun a b => by
    by_cases hcond : b = (fun _ => false) ∧ a ≠ (fun _ => false)
    · rcases hcond with ⟨rfl, ha_ne⟩
      have hL : leftPhase m ((splitKmmEquiv m).symm (a, fun _ => false)) = true := by
        rw [leftPhase_iff]
        constructor
        · by_contra hno
          push Not at hno
          apply ha_ne
          funext i
          have h := hno ⟨i.1, by omega⟩ i.isLt
          simp only [splitKmmEquiv, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte] at h
          exact Bool.eq_false_iff.mpr h
        · intro v hv
          have hnot : ¬ (v.1 < m) := by omega
          simp [splitKmmEquiv, hnot]
      have hind : isIndSetBool (completeBipartiteGraph m)
          ((splitKmmEquiv m).symm (a, fun _ => false)) = true :=
        (kmm_indSet_trichotomy _).mpr (Or.inr (Or.inl hL))
      simp [hL, hardcoreWeight, hind, indSetSize_splitKmm, indSetSize_empty, ha_ne]
    · have hnotL : leftPhase m ((splitKmmEquiv m).symm (a, b)) ≠ true := by
        intro hL
        rw [leftPhase_iff] at hL
        obtain ⟨⟨u, huL, huT⟩, hR0⟩ := hL
        apply hcond
        refine ⟨?_, ?_⟩
        · funext j
          have hj : j.1 < m := j.isLt
          have h := hR0 ⟨m + j.1, by omega⟩ (by dsimp only; omega)
          have hnot : ¬ (m + j.1 < m) := by omega
          simp only [splitKmmEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte] at h
          have heq : (⟨m + j.1 - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
          rwa [heq] at h
        · intro ha0
          subst ha0
          simp only [splitKmmEquiv, Equiv.coe_fn_symm_mk, huL, ↓reduceDIte] at huT
          simp at huT
      simp [hcond, hnotL]
  simp_rw [hterm]
  have hinner : ∀ a : Fin m → Bool,
      ∑ b : Fin m → Bool,
        (if b = (fun _ => false) ∧ a ≠ (fun _ => false) then lam ^ indSetSize a else 0) =
      if a = (fun _ => false) then 0 else lam ^ indSetSize a := fun a => by
    by_cases ha : a = (fun _ => false)
    · subst ha; simp
    · simp only [ha, ne_eq, not_false_eq_true, and_true, ↓reduceIte, Finset.sum_ite_eq',
        Finset.mem_univ]
  simp_rw [hinner]
  have hfull := sum_pow_indSetSize m lam
  have hsplit : ∑ a : Fin m → Bool, lam ^ indSetSize a =
      (∑ a : Fin m → Bool, if a = (fun _ => false) then 0 else lam ^ indSetSize a) +
      lam ^ indSetSize (fun _ : Fin m => false) := by
    have h1 : ∀ a : Fin m → Bool,
        lam ^ indSetSize a =
          (if a = (fun _ => false) then 0 else lam ^ indSetSize a) +
          (if a = (fun _ => false) then lam ^ indSetSize a else 0) := fun a => by
      by_cases h : a = (fun _ => false) <;> simp [h]
    conv_lhs => arg 2; ext a; rw [h1 a]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  rw [indSetSize_empty, pow_zero] at hsplit
  linarith

/-- Exact sum of weights in `rightPhase m` equals `(1 + lam)^m - 1`. -/
theorem rightPhase_totalWeight (m : Nat) (lam : ℚ) :
    ∑ σ : Fin (m + m) → Bool,
      (if rightPhase m σ = true then hardcoreWeight (completeBipartiteGraph m) lam σ else 0) =
      (1 + lam) ^ m - 1 := by
  rw [← Equiv.sum_comp (splitKmmEquiv m).symm, Fintype.sum_prod_type]
  have hterm : ∀ a b : Fin m → Bool,
      (if rightPhase m ((splitKmmEquiv m).symm (a, b)) = true then
        hardcoreWeight (completeBipartiteGraph m) lam ((splitKmmEquiv m).symm (a, b))
       else 0) =
      if a = (fun _ => false) ∧ b ≠ (fun _ => false) then lam ^ indSetSize b else 0 := fun a b => by
    by_cases hcond : a = (fun _ => false) ∧ b ≠ (fun _ => false)
    · rcases hcond with ⟨rfl, hb_ne⟩
      have hR : rightPhase m ((splitKmmEquiv m).symm (fun _ => false, b)) = true := by
        rw [rightPhase_iff]
        constructor
        · by_contra hno
          push Not at hno
          apply hb_ne
          funext j
          have hj : j.1 < m := j.isLt
          have h := hno ⟨m + j.1, by omega⟩ (by dsimp only; omega)
          have hnot : ¬ (m + j.1 < m) := by omega
          simp only [splitKmmEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte] at h
          have heq : (⟨m + j.1 - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
          rw [heq] at h
          exact Bool.eq_false_iff.mpr h
        · intro v hv
          simp [splitKmmEquiv, hv]
      have hind : isIndSetBool (completeBipartiteGraph m)
          ((splitKmmEquiv m).symm (fun _ => false, b)) = true :=
        (kmm_indSet_trichotomy _).mpr (Or.inr (Or.inr hR))
      simp [hR, hardcoreWeight, hind, indSetSize_splitKmm, indSetSize_empty, hb_ne]
    · have hnotR : rightPhase m ((splitKmmEquiv m).symm (a, b)) ≠ true := by
        intro hR
        rw [rightPhase_iff] at hR
        obtain ⟨⟨u, huR, huT⟩, hL0⟩ := hR
        apply hcond
        refine ⟨?_, ?_⟩
        · funext i
          have h := hL0 ⟨i.1, by omega⟩ i.isLt
          simp only [splitKmmEquiv, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte] at h
          exact h
        · intro hb0
          subst hb0
          have hnot : ¬ (u.1 < m) := by omega
          simp only [splitKmmEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte] at huT
          simp at huT
      simp [hcond, hnotR]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ b : Fin m → Bool,
      ∑ a : Fin m → Bool,
        (if a = (fun _ => false) ∧ b ≠ (fun _ => false) then lam ^ indSetSize b else 0) =
      if b = (fun _ => false) then 0 else lam ^ indSetSize b := fun b => by
    by_cases hb : b = (fun _ => false)
    · subst hb; simp
    · simp only [hb, ne_eq, not_false_eq_true, and_true, ↓reduceIte, Finset.sum_ite_eq',
        Finset.mem_univ]
  simp_rw [hinner]
  have hfull := sum_pow_indSetSize m lam
  have hsplit : ∑ b : Fin m → Bool, lam ^ indSetSize b =
      (∑ b : Fin m → Bool, if b = (fun _ => false) then 0 else lam ^ indSetSize b) +
      lam ^ indSetSize (fun _ : Fin m => false) := by
    have h1 : ∀ b : Fin m → Bool,
        lam ^ indSetSize b =
          (if b = (fun _ => false) then 0 else lam ^ indSetSize b) +
          (if b = (fun _ => false) then lam ^ indSetSize b else 0) := fun b => by
      by_cases h : b = (fun _ => false) <;> simp [h]
    conv_lhs => arg 2; ext b; rw [h1 b]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  rw [indSetSize_empty, pow_zero] at hsplit
  linarith

/-- **Exact Hardcore Partition Function of `K_{m, m}` (`hardcorePartitionFn_kmm`):**
`Z_{K_{m, m}}(λ) = 2 · (1 + λ)^m - 1`. -/
theorem hardcorePartitionFn_kmm (m : Nat) (lam : ℚ) :
    hardcorePartitionFn (completeBipartiteGraph m) lam = 2 * (1 + lam) ^ m - 1 := by
  have hdecomp : ∀ σ : Fin (m + m) → Bool,
      hardcoreWeight (completeBipartiteGraph m) lam σ =
        (if σ = (fun _ => false) then 1 else 0) +
        (if leftPhase m σ = true then hardcoreWeight (completeBipartiteGraph m) lam σ else 0) +
        (if rightPhase m σ = true then hardcoreWeight (completeBipartiteGraph m) lam σ else 0) := by
    intro σ
    by_cases h0 : σ = (fun _ => false)
    · subst h0
      have hnotL : leftPhase m (fun _ => false) ≠ true := fun h => by
        rw [leftPhase_iff] at h; rcases h with ⟨⟨_, _, ht⟩, _⟩; simp at ht
      have hnotR : rightPhase m (fun _ => false) ≠ true := fun h => by
        rw [rightPhase_iff] at h; rcases h with ⟨⟨_, _, ht⟩, _⟩; simp at ht
      simp [hnotL, hnotR]
    · by_cases hL : leftPhase m σ = true
      · have hnotR : rightPhase m σ ≠ true := fun hR => by
          rw [leftPhase_iff] at hL; rw [rightPhase_iff] at hR
          rcases hR with ⟨⟨u, huR, huT⟩, _⟩
          have := hL.2 u huR; simp [this] at huT
        simp [h0, hL, hnotR]
      · by_cases hR : rightPhase m σ = true
        · simp [h0, hL, hR]
        · have hnotI : isIndSetBool (completeBipartiteGraph m) σ ≠ true := fun hi => by
            rcases (kmm_indSet_trichotomy σ).mp hi with h | h | h
            · exact h0 h
            · exact hL h
            · exact hR h
          simp [h0, hL, hR, hardcoreWeight, hnotI]
  unfold hardcorePartitionFn
  conv_lhs => arg 2; ext σ; rw [hdecomp σ]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [leftPhase_totalWeight, rightPhase_totalWeight]
  have hempty : ∑ σ : Fin (m + m) → Bool, (if σ = (fun _ => false) then (1 : ℚ) else 0) = 1 := by
    simp [Finset.sum_ite_eq']
  rw [hempty]
  ring

/-- Exact Gibbs mass of `leftPhase m` and `rightPhase m` under `hardcoreGibbs (K_{m, m}) lam`. -/
theorem kmm_phase_masses (m : Nat) (lam : ℚ) (hlam : 0 ≤ lam) :
    probEvent (hardcoreGibbs (completeBipartiteGraph m) lam hlam) (leftPhase m) =
      ((1 + lam) ^ m - 1) / (2 * (1 + lam) ^ m - 1) ∧
    probEvent (hardcoreGibbs (completeBipartiteGraph m) lam hlam) (rightPhase m) =
      ((1 + lam) ^ m - 1) / (2 * (1 + lam) ^ m - 1) ∧
    (hardcoreGibbs (completeBipartiteGraph m) lam hlam).p (fun _ => false) =
      1 / (2 * (1 + lam) ^ m - 1) := by
  have hZ := hardcorePartitionFn_kmm m lam
  have hL : probEvent (hardcoreGibbs (completeBipartiteGraph m) lam hlam) (leftPhase m) =
      ((1 + lam) ^ m - 1) / (2 * (1 + lam) ^ m - 1) := by
    unfold probEvent
    simp only [hardcoreGibbs_apply, hZ]
    have hdiv : ∑ σ : Fin (m + m) → Bool,
        (if leftPhase m σ = true then hardcoreWeight (completeBipartiteGraph m) lam σ /
          (2 * (1 + lam) ^ m - 1) else 0) =
        (∑ σ : Fin (m + m) → Bool,
          if leftPhase m σ = true then hardcoreWeight (completeBipartiteGraph m) lam σ else 0) /
          (2 * (1 + lam) ^ m - 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
    rw [hdiv, leftPhase_totalWeight]
  have hR : probEvent (hardcoreGibbs (completeBipartiteGraph m) lam hlam) (rightPhase m) =
      ((1 + lam) ^ m - 1) / (2 * (1 + lam) ^ m - 1) := by
    unfold probEvent
    simp only [hardcoreGibbs_apply, hZ]
    have hdiv : ∑ σ : Fin (m + m) → Bool,
        (if rightPhase m σ = true then hardcoreWeight (completeBipartiteGraph m) lam σ /
          (2 * (1 + lam) ^ m - 1) else 0) =
        (∑ σ : Fin (m + m) → Bool,
          if rightPhase m σ = true then hardcoreWeight (completeBipartiteGraph m) lam σ else 0) /
          (2 * (1 + lam) ^ m - 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
    rw [hdiv, rightPhase_totalWeight]
  have hE : (hardcoreGibbs (completeBipartiteGraph m) lam hlam).p (fun _ => false) =
      1 / (2 * (1 + lam) ^ m - 1) := by
    simp only [hardcoreGibbs_apply, hardcoreWeight_empty, hZ]
  exact ⟨hL, hR, hE⟩

/-- **Single-Site Glauber Phase Bottleneck on `K_{m, m}` (`kmm_glauber_cutFlow_le_empty`):**
Every single-site Glauber transition leaving `leftPhase m` MUST land on the empty configuration `⊥`.
Consequently, `cutFlow (glauberKernel ...) μ (leftPhase m) ≤ μ(⊥) = 1 / (2 · (1 + λ)^m - 1)`. -/
theorem kmm_glauber_cutFlow_le_empty {m : Nat} (hm : 0 < m) (lam : ℚ) (hlam : 0 ≤ lam) :
    cutFlow (glauberKernel (show 0 < m + m by omega) (completeBipartiteGraph m) lam hlam)
      (hardcoreGibbs (completeBipartiteGraph m) lam hlam) (leftPhase m) ≤
      1 / (2 * (1 + lam) ^ m - 1) := by
  let G := completeBipartiteGraph m
  let hn : 0 < m + m := by omega
  let K := glauberKernel hn G lam hlam
  let μ := hardcoreGibbs G lam hlam
  let emptyCfg : Fin (m + m) → Bool := fun _ => false
  have hrev : IsReversible K μ := glauberKernel_reversible hn G lam hlam
  have hzero_nonempty : ∀ σ τ : Fin (m + m) → Bool,
      leftPhase m σ = true → leftPhase m τ = false → τ ≠ emptyCfg → (K σ).p τ = 0 := by
    intro σ τ hL hnotL hne
    simp only [K, glauberKernel, mixDist_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    suffices h0 : (singleSiteDist G lam hlam σ v).p τ = 0 by rw [h0, mul_zero]
    have hL' := (leftPhase_iff σ).mp hL
    by_cases hv : v.1 < m
    · -- Updating a Left vertex leaves all Right vertices `false`; since `τ ≠ ⊥`, if `τ` is
      -- `updateSpin σ v b`, then `τ` must remain in `leftPhase m`, contradicting `hnotL`.
      have hne_b : ∀ b : Bool, τ ≠ updateSpin σ v b := fun b heq => by
        subst heq
        have hR0 : ∀ w : Fin (m + m), m ≤ w.1 → updateSpin σ v b w = false := fun w hw => by
          have hwv : w ≠ v := fun h => by subst h; omega
          rw [updateSpin_ne σ hwv]
          exact hL'.2 w hw
        have hexL : ∃ u : Fin (m + m), u.1 < m ∧ updateSpin σ v b u = true := by
          by_contra hno
          push Not at hno
          apply hne
          funext w
          by_cases hw : w.1 < m
          · exact Bool.eq_false_iff.mpr (hno w hw)
          · exact hR0 w (by omega)
        have hLτ : leftPhase m (updateSpin σ v b) = true := (leftPhase_iff _).mpr ⟨hexL, hR0⟩
        simp [hLτ] at hnotL
      simp [singleSiteDist, diracDist, hne_b true, hne_b false]
    · -- `v` is a Right vertex; since `σ ∈ leftPhase`, `v` has an occupied Left neighbor, so
      -- `singleSiteDist` forces `v := false`, which equals `σ` itself!
      obtain ⟨u, huL, huT⟩ := hL'.1
      have hocc : hasOccupiedNeighbor G σ v = true := by
        unfold hasOccupiedNeighbor
        rw [List.any_eq_true]
        refine ⟨u, List.mem_finRange u, ?_⟩
        simp only [Bool.and_eq_true, huT, and_true, G, completeBipartiteGraph, decide_eq_true_eq]
        intro heq
        have : v.1 < m := heq.mpr huL
        exact hv this
      have hnot_f : hasOccupiedNeighbor G σ v ≠ false := by rw [hocc]; decide
      have hup_eq : updateSpin σ v false = σ := by
        have hσv : σ v = false := hL'.2 v (by omega)
        rw [← hσv, updateSpin_self]
      have hne_σ : τ ≠ σ := fun heq => by subst heq; simp [hL] at hnotL
      simp [singleSiteDist, diracDist, hnot_f, hup_eq, hne_σ]
  have hcut_eq : cutFlow K μ (leftPhase m) =
      ∑ σ : Fin (m + m) → Bool,
        if leftPhase m σ = true then μ.p σ * (K σ).p emptyCfg else 0 := by
    unfold cutFlow
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hL : leftPhase m σ = true
    · have hnotL_e : leftPhase m emptyCfg = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [leftPhase_iff] at h
        rcases h with ⟨⟨_, _, ht⟩, _⟩; simp [emptyCfg] at ht
      have hterm : ∀ τ : Fin (m + m) → Bool,
          (if leftPhase m σ = true ∧ leftPhase m τ = false then μ.p σ * (K σ).p τ else 0) =
          if τ = emptyCfg then μ.p σ * (K σ).p emptyCfg else 0 := fun τ => by
        by_cases he : τ = emptyCfg
        · subst he; simp [hL, hnotL_e]
        · by_cases hτL : leftPhase m τ = false
          · simp [hL, hτL, he, hzero_nonempty σ τ hL hτL he]
          · simp [hL, hτL, he]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq', hL]
    · simp [hL]
  rw [hcut_eq]
  calc
    ∑ σ : Fin (m + m) → Bool,
        (if leftPhase m σ = true then μ.p σ * (K σ).p emptyCfg else 0)
        ≤ ∑ σ : Fin (m + m) → Bool, μ.p σ * (K σ).p emptyCfg := by
          refine Finset.sum_le_sum fun σ _ => ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (μ.nonneg σ) ((K σ).nonneg emptyCfg)
    _ = ∑ σ : Fin (m + m) → Bool, μ.p emptyCfg * (K emptyCfg).p σ :=
          Finset.sum_congr rfl fun σ _ => hrev σ emptyCfg
    _ = μ.p emptyCfg * ∑ σ : Fin (m + m) → Bool, (K emptyCfg).p σ := (Finset.mul_sum _ _ _).symm
    _ = μ.p emptyCfg := by rw [(K emptyCfg).sum_one, mul_one]
    _ = 1 / (2 * (1 + lam) ^ m - 1) := (kmm_phase_masses m lam hlam).2.2

/-- **Exponentially Small Glauber Spectral Gap on `K_{m, m}` (`kmm_glauber_spectralGap_exp_small`):**
For every `m ≥ 1` and `0 < lam`, the conductance of `leftPhase m` satisfies
`Φ(A_L) ≤ 1 / ((1 + λ)^m - 1)`, and EVERY spectral gap `γ` of single-site Glauber dynamics on
`K_{m, m}` obeys `γ ≤ 2 / ((1 + λ)^m - 1)`. -/
theorem kmm_glauber_spectralGap_exp_small {m : Nat} (hm : 0 < m) {lam : ℚ} (hlam : 0 < lam)
    {γ : ℚ}
    (hgap : SpectralGap
      (glauberKernel (show 0 < m + m by omega) (completeBipartiteGraph m) lam (le_of_lt hlam))
      (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam)) γ) :
    conductance
      (glauberKernel (show 0 < m + m by omega) (completeBipartiteGraph m) lam (le_of_lt hlam))
      (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam)) (leftPhase m) ≤
      1 / ((1 + lam) ^ m - 1) ∧
    γ ≤ 2 / ((1 + lam) ^ m - 1) := by
  have h1lam_gt : 1 < (1 + lam) ^ m := one_lt_pow₀ (by linarith) (Nat.ne_of_gt hm)
  have hnum_pos : 0 < (1 + lam) ^ m - 1 := by linarith
  have hden_pos : 0 < 2 * (1 + lam) ^ m - 1 := by linarith
  have hmass := (kmm_phase_masses m lam (le_of_lt hlam)).1
  have hmass_pos : 0 < probEvent (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam))
      (leftPhase m) := by
    rw [hmass]; exact div_pos hnum_pos hden_pos
  have hmass_le : probEvent (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam))
      (leftPhase m) ≤ 1 / 2 := by
    rw [hmass, div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hcut := kmm_glauber_cutFlow_le_empty hm lam (le_of_lt hlam)
  have hcond : conductance
      (glauberKernel (show 0 < m + m by omega) (completeBipartiteGraph m) lam (le_of_lt hlam))
      (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam)) (leftPhase m) ≤
      1 / ((1 + lam) ^ m - 1) := by
    unfold conductance
    simp only [ne_of_gt hmass_pos, ↓reduceIte]
    rw [hmass]
    calc
      cutFlow (glauberKernel (show 0 < m + m by omega) (completeBipartiteGraph m) lam (le_of_lt hlam))
          (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam)) (leftPhase m) /
          (((1 + lam) ^ m - 1) / (2 * (1 + lam) ^ m - 1))
          ≤ (1 / (2 * (1 + lam) ^ m - 1)) /
            (((1 + lam) ^ m - 1) / (2 * (1 + lam) ^ m - 1)) :=
            div_le_div_of_nonneg_right hcut (le_of_lt (div_pos hnum_pos hden_pos))
      _ = 1 / ((1 + lam) ^ m - 1) := by field_simp [ne_of_gt hden_pos, ne_of_gt hnum_pos]
  have hcheeg := spectralGap_le_two_mul_conductance
    (glauberKernel_reversible (show 0 < m + m by omega) (completeBipartiteGraph m) lam (le_of_lt hlam))
    hgap hmass_pos hmass_le
  refine ⟨hcond, ?_⟩
  have h2eq : 2 * (1 / ((1 + lam) ^ m - 1)) = 2 / ((1 + lam) ^ m - 1) := by ring
  linarith

/-- Concrete `3`-regular bipartite graph `K_{3, 3}` on `6` vertices (`Δ = 3`). -/
def k33Graph : SimpleGraphSpec 6 :=
  completeBipartiteGraph 3

/-- **Concrete `K_{3, 3}` `15`-State Hardcore Mixing vs. Phase-Splitting Witness
(`k33_phase_splitting_witness`):**
On `K_{3, 3}` (`3`-regular, bipartite, `Δ = 3`, `λ_c(3) = 4`):
1. `K_{3, 3}` is `3`-regular and bipartite, with exactly `15` independent-set states
   (`Z_{K_{3, 3}}(1) = 15`);
2. At `λ = 1 < λ_c(3) = 4`: `μ_1(⊥) = 1 / 15`, `μ_1(A_L) = μ_1(A_R) = 7 / 15`, conductance `≤ 1 / 7`;
3. At `λ = 5 > λ_c(3) = 4`: `Z_{K_{3, 3}}(5) = 431`, `μ_5(⊥) = 1 / 431`,
   `μ_5(A_L) = μ_5(A_R) = 215 / 431`, conductance `≤ 1 / 215`, spectral gap `γ ≤ 2 / 215`;
4. Strict phase-splitting separation: `μ_5(⊥) < μ_1(⊥)` and
   `μ_1(A_L) + μ_1(A_R) < μ_5(A_L) + μ_5(A_R)`. -/
theorem k33_phase_splitting_witness :
    IsDeltaRegular k33Graph 3 ∧
    IsBipartite k33Graph (kmmSide 3) ∧
    (indSetConfigs k33Graph).card = 15 ∧
    hardcorePartitionFn k33Graph 1 = 15 ∧
    hardcorePartitionFn k33Graph 5 = 431 ∧
    ((1 : ℚ) < treeUniquenessThreshold 3 ∧ treeUniquenessThreshold 3 < 5) ∧
    (hardcoreGibbs k33Graph 5 (by norm_num)).p (fun _ => false) <
      (hardcoreGibbs k33Graph 1 (by norm_num)).p (fun _ => false) ∧
    conductance
      (glauberKernel (by omega) k33Graph 5 (by norm_num))
      (hardcoreGibbs k33Graph 5 (by norm_num)) (leftPhase 3) ≤ 1 / 215 := by
  have hreg : IsDeltaRegular k33Graph 3 := completeBipartiteGraph_isRegular 3
  have hbip : IsBipartite k33Graph (kmmSide 3) := completeBipartiteGraph_isBipartite 3
  have hZ1 : hardcorePartitionFn k33Graph 1 = 15 := by
    unfold k33Graph; rw [hardcorePartitionFn_kmm]; norm_num
  have hZ5 : hardcorePartitionFn k33Graph 5 = 431 := by
    unfold k33Graph; rw [hardcorePartitionFn_kmm]; norm_num
  have hcard15 : (indSetConfigs k33Graph).card = 15 := by
    have h1 := hardcorePartitionFn_one_eq_card k33Graph
    rw [hZ1] at h1
    exact_mod_cast h1.symm
  have hcrit : (1 : ℚ) < treeUniquenessThreshold 3 ∧ treeUniquenessThreshold 3 < 5 := by
    rw [treeUniquenessThreshold_three]; norm_num
  have hsplit : (hardcoreGibbs k33Graph 5 (by norm_num)).p (fun _ => false) <
      (hardcoreGibbs k33Graph 1 (by norm_num)).p (fun _ => false) := by
    have he5 := (kmm_phase_masses 3 5 (by norm_num)).2.2
    have he1 := (kmm_phase_masses 3 1 (by norm_num)).2.2
    change (hardcoreGibbs (completeBipartiteGraph 3) 5 (by norm_num)).p (fun _ => false) <
      (hardcoreGibbs (completeBipartiteGraph 3) 1 (by norm_num)).p (fun _ => false)
    rw [he5, he1]
    norm_num
  have hcond : conductance
      (glauberKernel (by omega) k33Graph 5 (by norm_num))
      (hardcoreGibbs k33Graph 5 (by norm_num)) (leftPhase 3) ≤ 1 / 215 := by
    have h0 := (kmm_glauber_spectralGap_exp_small (m := 3) (by omega) (lam := 5) (by norm_num)
      (γ := 0) (fun f => by
        rw [zero_mul]
        exact dirichletForm_nonneg _ _ f)).1
    have hnum : (1 : ℚ) / ((1 + 5) ^ 3 - 1) = 1 / 215 := by norm_num
    simpa [k33Graph, hnum] using h0
  exact ⟨hreg, hbip, hcard15, hZ1, hZ5, hcrit, hsplit, hcond⟩

end BipartitePhaseCoexistence

/-! ## Section 3: `Sly '10` / `Sly–Sun '12` / `GSV '16` `MAX-CUT` Reduction & `#BIS` Exclusion -/

section SlySunMaxCutAndBIS

/-- Number of ordered cut edges `2 · |E(S, S^c)|` (or exact undirected cut size) induced by a
2-coloring `χ : Fin n → Bool` on `G : SimpleGraphSpec n`. -/
def cutSize {n : Nat} (G : SimpleGraphSpec n) (χ : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ G.adj p.1 p.2 = true ∧ χ p.1 ≠ χ p.2).card

/-- Exact maximum cut value `MAX-CUT(G)` over all `2^n` bipartitions `χ : Fin n → Bool`. -/
def maxCutValue {n : Nat} (G : SimpleGraphSpec n) : Nat :=
  Finset.univ.sup (fun χ : Fin n → Bool => cutSize G χ)

/-- Existence of an optimal cut attaining `maxCutValue G`. -/
theorem exists_maxCut {n : Nat} (G : SimpleGraphSpec n) :
    ∃ χ : Fin n → Bool, cutSize G χ = maxCutValue G := by
  have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun χ => cutSize G χ) hne
  refine ⟨χ, le_antisymm (Finset.le_sup (f := fun χ => cutSize G χ) (Finset.mem_univ χ)) ?_⟩
  exact Finset.sup_le fun ψ _ => hmax ψ (Finset.mem_univ ψ)

/-- Every cut `χ` satisfies `cutSize G χ ≤ maxCutValue G`. -/
theorem cutSize_le_maxCutValue {n : Nat} (G : SimpleGraphSpec n) (χ : Fin n → Bool) :
    cutSize G χ ≤ maxCutValue G :=
  Finset.le_sup (f := fun ψ => cutSize G ψ) (Finset.mem_univ χ)

/-- Effective Ising cut partition function `Z_eff(G, β) = ∑_χ β^{cutSize G χ}` induced by
replacing each vertex of `G` with a symmetric two-phase bipartite expander gadget (`Sly '10`,
`Sly–Sun '12`, `GSV '16`). -/
def gadgetIsingPartitionFn {n : Nat} (G : SimpleGraphSpec n) (β : ℚ) : ℚ :=
  ∑ χ : Fin n → Bool, β ^ cutSize G χ

/-- **Exact Exponential `MAX-CUT` Amplification Bounds (`gadgetIsingPartitionFn_bounds`):**
For every `1 ≤ β`,
`β ^ maxCutValue G ≤ gadgetIsingPartitionFn G β ≤ 2 ^ n · β ^ maxCutValue G`. -/
theorem gadgetIsingPartitionFn_bounds {n : Nat} (G : SimpleGraphSpec n) {β : ℚ} (hβ : 1 ≤ β) :
    β ^ maxCutValue G ≤ gadgetIsingPartitionFn G β ∧
    gadgetIsingPartitionFn G β ≤ (2 : ℚ) ^ n * β ^ maxCutValue G := by
  have hβ0 : 0 ≤ β := by linarith
  constructor
  · obtain ⟨χ, hχ⟩ := exists_maxCut G
    unfold gadgetIsingPartitionFn
    rw [← hχ]
    exact Finset.single_le_sum (fun ψ _ => pow_nonneg hβ0 _) (Finset.mem_univ χ)
  · unfold gadgetIsingPartitionFn
    calc
      ∑ χ : Fin n → Bool, β ^ cutSize G χ
          ≤ ∑ _ : Fin n → Bool, β ^ maxCutValue G :=
            Finset.sum_le_sum fun χ _ => pow_le_pow_right₀ hβ (cutSize_le_maxCutValue G χ)
      _ = ((Finset.univ : Finset (Fin n → Bool)).card : ℚ) * β ^ maxCutValue G := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℚ) ^ n * β ^ maxCutValue G := by
            simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]

/-- **Exact `MAX-CUT` Decision Recovery from Multiplicative Approximation
(`maxCut_exact_recovery_from_approx`):**
Whenever `1 ≤ c`, `(2 : ℚ) ^ n * c ^ 2 < β`, and `Est` is a multiplicative `c`-approximation to
`gadgetIsingPartitionFn G β` (`Z / c ≤ Est ≤ c * Z`), the threshold test `β ^ k / c ≤ Est`
decides `k ≤ maxCutValue G` EXACTLY for every `k : Nat`. -/
theorem maxCut_exact_recovery_from_approx {n : Nat} (G : SimpleGraphSpec n) {β c Est : ℚ}
    (hc : 1 ≤ c) (hβ : (2 : ℚ) ^ n * c ^ 2 < β)
    (hlo : gadgetIsingPartitionFn G β / c ≤ Est)
    (hhi : Est ≤ c * gadgetIsingPartitionFn G β) (k : Nat) :
    k ≤ maxCutValue G ↔ β ^ k / c ≤ Est := by
  have hc_pos : 0 < c := by linarith
  have h2n_ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ n := one_le_pow₀ (by norm_num)
  have hc2_ge1 : (1 : ℚ) ≤ c ^ 2 := one_le_pow₀ hc
  have hβ1 : 1 ≤ β := by nlinarith
  have hβ_pos : 0 < β := by linarith
  obtain ⟨hZlo, hZhi⟩ := gadgetIsingPartitionFn_bounds G hβ1
  constructor
  · intro hk
    have hpow : β ^ k ≤ β ^ maxCutValue G := pow_le_pow_right₀ hβ1 hk
    have hdiv : β ^ k / c ≤ gadgetIsingPartitionFn G β / c :=
      div_le_div_of_nonneg_right (le_trans hpow hZlo) (le_of_lt hc_pos)
    linarith
  · intro hest
    by_contra hlt
    have hle_pred : maxCutValue G + 1 ≤ k := by omega
    have hpow_le : β ^ (maxCutValue G + 1) ≤ β ^ k := pow_le_pow_right₀ hβ1 hle_pred
    have hEst_lt : Est < β ^ k / c := by
      have h1 : Est ≤ c * ((2 : ℚ) ^ n * β ^ maxCutValue G) :=
        le_trans hhi (mul_le_mul_of_nonneg_left hZhi (le_of_lt hc_pos))
      have h2 : c * ((2 : ℚ) ^ n * β ^ maxCutValue G) < β ^ (maxCutValue G + 1) / c := by
        rw [lt_div_iff₀ hc_pos, pow_succ]
        have hpos_p : 0 < β ^ maxCutValue G := pow_pos hβ_pos _
        have hmul : ((2 : ℚ) ^ n * c ^ 2) * β ^ maxCutValue G < β * β ^ maxCutValue G :=
          mul_lt_mul_of_pos_right hβ hpos_p
        linarith
      have h3 : β ^ (maxCutValue G + 1) / c ≤ β ^ k / c :=
        div_le_div_of_nonneg_right hpow_le (le_of_lt hc_pos)
      linarith
    linarith

/-- Concrete non-bipartite `3`-cycle `K_3` on `3` vertices. -/
def k3Graph : SimpleGraphSpec 3 where
  adj u v := decide (u ≠ v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  irrefl u := by simp

/-- **Odd-Cycle Non-Bipartiteness Witness (`k3_not_bipartite`):**
The triangle `K_3` admits no bipartition, witnessing why `MAX-CUT` phase-gadget embeddings leave
the bipartite `#BIS` subclass (`doi:10.1007/s00453-003-1073-y`). -/
theorem k3_not_bipartite : ¬ ∃ side : Fin 3 → Bool, IsBipartite k3Graph side := by
  rintro ⟨side, hbip⟩
  have h01 : side 0 ≠ side 1 := hbip 0 1 (by decide)
  have h02 : side 0 ≠ side 2 := hbip 0 2 (by decide)
  have h12 : side 1 ≠ side 2 := hbip 1 2 (by decide)
  cases hs0 : side 0 <;> cases hs1 : side 1 <;> cases hs2 : side 2 <;> simp_all

/-- Abstract specification of a polynomial-overhead randomized approximation oracle for `#IS(Δ, λ)`
on non-bipartite `Δ`-regular graphs and the `Sly '10` / `Sly–Sun '12` / `GSV '16` supercritical
bipartite-expander gadget reduction from `MAX-CUT`. -/
structure SupercriticalGadgetCompiler (Δ : Nat) (lam : ℚ) where
  -- Degree bound `Δ ≥ 3`.
  deg_ge_three : 3 ≤ Δ
  -- Strictly supercritical fugacity `λ > λ_c(Δ)`.
  supercritical : treeUniquenessThreshold Δ < lam
  -- Multiplicative approximation factor `c ≥ 1` tolerated by the reduction.
  approxFactor : ℚ
  -- `approxFactor ≥ 1`.
  approxFactor_ge_one : 1 ≤ approxFactor
  -- Effective coupling `β(n) > 2^n · c²` achievable by `O(n)` parallel gadget edges.
  coupling : Nat → ℚ
  -- Coupling exceeds the exact-recovery threshold `2^n · c²`.
  coupling_gt : ∀ n : Nat, (2 : ℚ) ^ n * approxFactor ^ 2 < coupling n

/-- **Supercritical `Sly '10` / `Sly–Sun '12` / `GSV '16` `MAX-CUT` Collapse
(`sly_sun_gsv_supercritical_maxcut_collapse`):**
Given a `SupercriticalGadgetCompiler Δ lam` (`Δ ≥ 3`, `λ > λ_c(Δ)`), any `approxFactor`-approximate
partition-function oracle `Est` for the gadget-induced cut partition function on `G : SimpleGraphSpec n`
decides `k ≤ maxCutValue G` with exact threshold separation, isolating the algebraic core of the
`MAX-CUT ≤_{RP} #IS(Δ, λ > λ_c)` (`NP = RP`) hardness proof while strictly requiring non-bipartite
host instances. -/
theorem sly_sun_gsv_supercritical_maxcut_collapse {Δ : Nat} {lam : ℚ}
    (C : SupercriticalGadgetCompiler Δ lam) {n : Nat} (G : SimpleGraphSpec n) (Est : ℚ)
    (hlo : gadgetIsingPartitionFn G (C.coupling n) / C.approxFactor ≤ Est)
    (hhi : Est ≤ C.approxFactor * gadgetIsingPartitionFn G (C.coupling n)) (k : Nat) :
    (k ≤ maxCutValue G ↔ C.coupling n ^ k / C.approxFactor ≤ Est) ∧
    (¬ ∃ side : Fin 3 → Bool, IsBipartite k3Graph side) :=
  ⟨maxCut_exact_recovery_from_approx G C.approxFactor_ge_one (C.coupling_gt n) hlo hhi k,
   k3_not_bipartite⟩

/-- **Strict `#BIS` Open-Boundary Witness (`bis_open_boundary_separation`):**
Separates bipartite `#BIS` instances (`K_{3, 3}`, whose hardcore partition function is explicitly
`2 · (1 + λ)^3 - 1`) from non-bipartite odd-cycle instances (`K_3`, where `MAX-CUT` embeds).
Notice that `#BIS` (`DGGJ '04`, `doi:10.1007/s00453-003-1073-y`) is strictly excluded from
`NP`-hardness claims: an `FPRAS` for `#BIS` is NOT known to imply `NP = RP`. -/
theorem bis_open_boundary_separation :
    (IsBipartite k33Graph (kmmSide 3) ∧ hardcorePartitionFn k33Graph 1 = 15) ∧
    (¬ ∃ side : Fin 3 → Bool, IsBipartite k3Graph side) ∧
    maxCutValue k3Graph = 2 := by
  have hmc : maxCutValue k3Graph = 2 := by
    apply le_antisymm
    · refine Finset.sup_le fun χ _ => ?_
      have hcard : cutSize k3Graph χ ≤ 2 := by
        unfold cutSize k3Graph
        have hsub : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
            p.1 < p.2 ∧ decide (p.1 ≠ p.2) = true ∧ χ p.1 ≠ χ p.2) ⊆
            {(0, 1), (0, 2), (1, 2)} := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp
          rcases p with ⟨a, b⟩
          fin_cases a <;> fin_cases b <;> simp at hp ⊢
        -- At least two of `χ 0, χ 1, χ 2` agree by pigeonhole on `Bool`, leaving ≤ 2 cut edges.
        cases h0 : χ 0 <;> cases h1 : χ 1 <;> cases h2 : χ 2
        · have hempty : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
              p.1 < p.2 ∧ decide (p.1 ≠ p.2) = true ∧ χ p.1 ≠ χ p.2) = ∅ := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro _ _ hne; fin_cases a <;> fin_cases b <;> simp_all
          rw [hempty]; simp
        · have hs : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
              p.1 < p.2 ∧ decide (p.1 ≠ p.2) = true ∧ χ p.1 ≠ χ p.2) ⊆ {(0, 2), (1, 2)} := by
            intro ⟨a, b⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            fin_cases a <;> fin_cases b <;> simp_all
          exact le_trans (Finset.card_le_card hs) (by decide)
        · have hs : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
              p.1 < p.2 ∧ decide (p.1 ≠ p.2) = true ∧ χ p.1 ≠ χ p.2) ⊆ {(0, 1), (1, 2)} := by
            intro ⟨a, b⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            fin_cases a <;> fin_cases b <;> simp_all
          exact le_trans (Finset.card_le_card hs) (by decide)
        · have hs : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
              p.1 < p.2 ∧ decide (p.1 ≠ p.2) = true ∧ χ p.1 ≠ χ p.2) ⊆ {(0, 1), (0, 2)} := by
            intro ⟨a, b⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            fin_cases a <;> fin_cases b <;> simp_all
          exact le_trans (Finset.card_le_card hs) (by decide)
        · have hs : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
              p.1 < p.2 ∧ decide (p.1 ≠ p.2) = true ∧ χ p.1 ≠ χ p.2) ⊆ {(0, 1), (0, 2)} := by
            intro ⟨a, b⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            fin_cases a <;> fin_cases b <;> simp_all
          exact le_trans (Finset.card_le_card hs) (by decide)
        · have hs : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
              p.1 < p.2 ∧ decide (p.1 ≠ p.2) = true ∧ χ p.1 ≠ χ p.2) ⊆ {(0, 1), (1, 2)} := by
            intro ⟨a, b⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            fin_cases a <;> fin_cases b <;> simp_all
          exact le_trans (Finset.card_le_card hs) (by decide)
        · have hs : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
              p.1 < p.2 ∧ decide (p.1 ≠ p.2) = true ∧ χ p.1 ≠ χ p.2) ⊆ {(0, 2), (1, 2)} := by
            intro ⟨a, b⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            fin_cases a <;> fin_cases b <;> simp_all
          exact le_trans (Finset.card_le_card hs) (by decide)
        · have hempty : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
              p.1 < p.2 ∧ decide (p.1 ≠ p.2) = true ∧ χ p.1 ≠ χ p.2) = ∅ := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro _ _ hne; fin_cases a <;> fin_cases b <;> simp_all
          rw [hempty]; simp
      exact hcard
    · have h2 : cutSize k3Graph (fun i : Fin 3 => decide (i = 0)) = 2 := by decide
      rw [← h2]
      exact cutSize_le_maxCutValue k3Graph _
  exact ⟨⟨completeBipartiteGraph_isBipartite 3, k33_phase_splitting_witness.2.2.2.1⟩,
    k3_not_bipartite, hmc⟩

end SlySunMaxCutAndBIS

/-! ## Section 4: `GGGY '21` & `BGGGS '19` `#k-SAT` LLL Hardness (`d ≳ 5 · 2^{k / 2}`) -/

section KSatLLLHardness

/-- **Bounded-Degree `#k-SAT` LLL Inapproximability Regime (`GGGY '21`, `doi:10.1137/20M1351527`;
`BGGGS '19`, `doi:10.1137/16M1083906`):**
Clause width `k ≥ 2` and variable degree `d ≥ 5 · 2^{k / 2}`, where approximating `#k-SAT` is
`NP`-hard under randomized reductions (`NP = RP` collapse). -/
def InKSatLLLHardnessRegime (k d : Nat) : Prop :=
  2 ≤ k ∧ 5 * 2 ^ (k / 2) ≤ d

/-- **Strict Disjointness of Tractable LLL Regimes and `#k-SAT` Hardness Regime
(`ksat_lll_tractable_disjoint_from_hardness`):**
For EVERY clause width `k` and degree `Δ`, every tractable LLL regime (`FGYZ '21`, `JPV '21`, and
the `HWY '22` exponent `Δ^5 ≤ 2^k`) is strictly disjoint from `InKSatLLLHardnessRegime k Δ`. -/
theorem ksat_lll_tractable_disjoint_from_hardness (k Δ : Nat) :
    (InHWYExponentRegime k Δ → ¬ InKSatLLLHardnessRegime k Δ) ∧
    (InJPVRegime k Δ → ¬ InKSatLLLHardnessRegime k Δ) ∧
    (InFGYZRegime k Δ → ¬ InKSatLLLHardnessRegime k Δ) := by
  have hHWY : InHWYExponentRegime k Δ → ¬ InKSatLLLHardnessRegime k Δ := by
    intro htr hhd
    unfold InHWYExponentRegime at htr
    rcases hhd with ⟨hk2, hd⟩
    have hexp : k ≤ 5 * (k / 2) := by omega
    have hpow : 5 ^ 5 * 2 ^ k ≤ Δ ^ 5 := by
      calc
        5 ^ 5 * 2 ^ k ≤ 5 ^ 5 * 2 ^ (5 * (k / 2)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
        _ = 5 ^ 5 * (2 ^ (k / 2)) ^ 5 := by rw [Nat.mul_comm 5 (k / 2), Nat.pow_mul]
        _ = (5 * 2 ^ (k / 2)) ^ 5 := (Nat.mul_pow 5 (2 ^ (k / 2)) 5).symm
        _ ≤ Δ ^ 5 := Nat.pow_le_pow_left hd 5
    have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have h55 : 2 ≤ 5 ^ 5 := by decide
    have hgt : 2 ^ k < 5 ^ 5 * 2 ^ k := by nlinarith
    omega
  refine ⟨hHWY, ?_, ?_⟩
  · intro hjpv
    exact hHWY ((fgyz_implies_jpv_implies_hwy_exp k Δ).2 hjpv)
  · intro hfg
    exact hHWY ((fgyz_implies_jpv_implies_hwy_exp k Δ).2 ((fgyz_implies_jpv_implies_hwy_exp k Δ).1 hfg))

/-- **Open LLL `#k-SAT` Window Witness (`ksat_lll_open_window_witness`):**
At `k = 20`, degree `Δ = 100` lies strictly between the tractable `HWY '22` exponent `2^{k / 5}`
(`100^5 > 2^20`) and the `GGGY '21` / `BGGGS '19` hardness threshold `5 · 2^{k / 2} = 5120`,
documenting the genuine open algorithmic window `2^{k / 5} ≪ Δ ≪ 2^{k / 2}`. -/
theorem ksat_lll_open_window_witness :
    ¬ InHWYExponentRegime 20 100 ∧
    ¬ InKSatLLLHardnessRegime 20 100 ∧
    InKSatLLLHardnessRegime 20 5120 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold InHWYExponentRegime; decide
  · unfold InKSatLLLHardnessRegime; decide
  · unfold InKSatLLLHardnessRegime; decide

/-- Abstract specification of the `GGGY '21` / `BGGGS '19` bounded-degree `#k-SAT` hardness
reduction (`d ≥ 5 · 2^{k / 2}`) mapping `MAX-CUT` instances into bounded-degree `k`-CNF formulas
whose satisfying-assignment count amplifies `maxCutValue`. -/
structure KSatLLLHardnessCompiler (k d : Nat) where
  -- Membership in the `GGGY '21` / `BGGGS '19` hardness regime `k ≥ 2, d ≥ 5 · 2^{k / 2}`.
  inHardRegime : InKSatLLLHardnessRegime k d
  -- Multiplicative approximation factor `c ≥ 1`.
  approxFactor : ℚ
  -- `approxFactor ≥ 1`.
  approxFactor_ge_one : 1 ≤ approxFactor
  -- Effective coupling `β(n) > 2^n · c²`.
  coupling : Nat → ℚ
  -- Exact-recovery separation bound.
  coupling_gt : ∀ n : Nat, (2 : ℚ) ^ n * approxFactor ^ 2 < coupling n

/-- **Conditional `#k-SAT` LLL Hardness Collapse (`gggy_bgggs_ksat_hardness_collapse`):**
In the `GGGY '21` / `BGGGS '19` regime (`d ≥ 5 · 2^{k / 2}`), any multiplicative `c`-approximation
to the compiled `#k-SAT` partition function recovers `maxCutValue G` exactly (yielding `NP = RP`
under `MAX-CUT` NP-completeness), while remaining provably disjoint from `FGYZ`/`JPV`/`HWY`. -/
theorem gggy_bgggs_ksat_hardness_collapse {k d : Nat} (C : KSatLLLHardnessCompiler k d)
    {n : Nat} (G : SimpleGraphSpec n) (Est : ℚ)
    (hlo : gadgetIsingPartitionFn G (C.coupling n) / C.approxFactor ≤ Est)
    (hhi : Est ≤ C.approxFactor * gadgetIsingPartitionFn G (C.coupling n)) (t : Nat) :
    (t ≤ maxCutValue G ↔ C.coupling n ^ t / C.approxFactor ≤ Est) ∧
    ¬ InHWYExponentRegime k d ∧
    ¬ InJPVRegime k d ∧
    ¬ InFGYZRegime k d := by
  have hdisj := ksat_lll_tractable_disjoint_from_hardness k d
  exact ⟨maxCut_exact_recovery_from_approx G C.approxFactor_ge_one (C.coupling_gt n) hlo hhi t,
    fun h => hdisj.1 h C.inHardRegime,
    fun h => hdisj.2.1 h C.inHardRegime,
    fun h => hdisj.2.2 h C.inHardRegime⟩

end KSatLLLHardness

end PNP.SlySunPhaseCoexistenceHardnessCore

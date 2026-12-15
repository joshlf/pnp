/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FioriniP13FlowPathEFCore
import PNP.FioriniP13MatchingEFBoundsCore
import PNP.FioriniP13TSPHKReductionTheorem

/-!
# Uncapacitated Flow-Based Extended Formulations Atlas (`FioriniP13`, `0`-Direct-`Mathlib`)

Self-contained umbrella atlas bundling all verified theorems and repaired errata witnesses for
Samuel Fiorini and Kanstantsin Pashkovich, *"Uncapacitated flow-based extended formulations"*,
*Mathematical Programming* **153**(2):331–346 (2015, `doi:10.1007/s10107-015-0862-9`,
`arXiv:1306.3119`) across four strictly additive modules built cleanly on `ℚ` and `ℕ`:

1. **`PNP.FioriniP13FlowPathEFCore` (`§§1–3`, Proposition 1, Lemmas 2–5, `[FP13-E1]`):**
   Directed network model `DiNet`, `flowPoly`, `IsUncapFlowEF`, `IsSTPathEF`, constructive
   finite `ℚ`-flow decomposition (`flowPoly_eq_conv_stPaths`), linear rescaling
   (`rescale_uncapFlowEF`), DFA `0/1`-polytope extended formulation (`prop1_dfa_stPath_ef`),
   repaired `[FP13-E1]` normalization (`lemma2_nonneg_proj`, `lemma3_acyclic_extension`, plus
   concrete nonneg/empty refutations `fp13_e1_nonneg_refutation`, `fp13_e1_empty_refutation`),
   and path-potential / face-monotonicity theorems (`lemma4_path_potential`, `lemma5_face_stPath_ef`).
2. **`PNP.FioriniP13MatchingEFBoundsCore` (`§§4.1–4.2`, Theorems 6–7, `[FP13-E2..E3]`):**
   Exact lower and upper bounds for bipartite perfect matching (`thm6_bipartite_pm_lower_bound`,
   `thm6_bipartite_pm_pow_lower_bound`, `thm6_bipartite_pm_upper_bound`) and complete-graph
   perfect matching (`thm7_complete_pm_lower_bound`, `thm7_complete_pm_pow_lower_bound`,
   `thm7_complete_pm_upper_bound`), plus pure-`ℕ`/`ℚ` witnesses `[FP13-E2]` and `[FP13-E3]`
   (`fp13_e2_bipartite_erratum_witness`, `fp13_e3_odd_and_bounds_witness`).
3. **`PNP.FioriniP13TSPHKReductionTheorem` (`§§4.3, 5`, Theorem 8, Held–Karp, `[FP13-E4]`):**
   TSP polytope `tspPoly n`, exponential lower bounds on `K_{4k+r}` (`thm8_tsp_lower_bound`,
   `thm8_tsp_pow_lower_bound`), explicit Held–Karp `s-t` path EF (`held_karp_st_path_ef`), and
   `[FP13-E4]` witnesses (`fp13_e4_witness`).
4. **`PNP.FioriniP13UncapFlowEFAtlas` (`this module`):**
   `0`-direct-`Mathlib` umbrella package `FioriniP13UncapFlowEFPackage`, executable `decide`/`rfl`
   sanity checks, and cross-module matching/TSP synthesis theorem.

Constructive finite formalization entirely over `ℚ` and `ℕ` with standard Lean axioms only and
kernel-checked `decide`/`rfl` ground witnesses.
-/

set_option autoImplicit false

namespace PNP.FioriniP13UncapFlowEFAtlas

open PNP.FioriniP13FlowPathEFCore
open PNP.FioriniP13MatchingEFBoundsCore
open PNP.FioriniP13TSPHKReductionTheorem
open PNP.BB23PolyhedralCircuitsCore
open PNP.RS59FiniteAutomataCore

/-- Complete bundled package of all verified `FioriniP13` uncapacitated flow and `s-t` path
extended-formulation theorems and `[FP13-E1..E4]` errata witnesses. -/
structure FioriniP13UncapFlowEFPackage : Prop where
  -- Constructive `s-t` path convex-hull decomposition for acyclic networks (zero TUM black box)
  flowPathDecomp : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {N : DiNet V A}, IsAcyclic N →
    flowPoly N 1 = convexHull ℚ (chiWalk '' {σ : List A | IsDirWalk N N.source N.sink σ})
  -- Positive-demand rescaling from `flowPoly N k` to `flowPoly N 1`
  flowRescale : ∀ {V A : Type} [Fintype A] [DecidableEq V] {d : ℕ} {P : Set (Fin d → ℚ)}
    {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)},
    IsUncapFlowEF P N k π → IsUncapFlowEF P N 1 (k • π)
  -- Linear-system bridge `flowPoly N k ↔ (flowLinSys N k).poly`
  flowLinSysEquiv : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (N : DiNet V A) (k : ℚ) (φ : A → ℚ),
    φ ∈ flowPoly N k ↔ (fun j => φ ((Fintype.equivFin A).symm j)) ∈ (flowLinSys N k).poly
  -- Proposition 1: `2 * |Q| * n` acyclic `s-t` path EF for any DFA `0/1`-polytope
  prop1DFA : ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (M : RS59DFA Q Bool) (n : ℕ) (hn : 1 ≤ n),
    IsSTPathEF (dfaPolytope M n) (dfaNet M n hn) (dfaProj M n) ∧
    Fintype.card (DFAArc M n) ≤ 2 * Fintype.card Q * n
  -- `[FP13-E1]` Counterexample 1: bidirectional `s ↔ t` prevents nonnegative reprojection
  fp13E1Nonneg :
    let N : DiNet Bool Bool :=
      { tail := fun a => a, head := fun a => !a, source := false, sink := true,
        source_ne_sink := by decide }
    let π : (Bool → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
      { toFun := fun φ _ => φ false - φ true
        map_add' := fun φ₁ φ₂ => by ext; simp; ring
        map_smul' := fun c φ => by ext; simp; ring }
    let Q := flowPoly N 1
    let P : Set (Fin 1 → ℚ) := {fun _ => 1}
    let ψ : Bool → ℚ := fun b => if b then 1 else 0
    (∀ x ∈ P, ∀ i, 0 ≤ x i) ∧
    IsBounded P ∧
    P ≠ {0} ∧
    π '' Q = P ∧
    (∃ w₁ w₂ : List Bool, w₁ ≠ [] ∧ w₂ ≠ [] ∧
      IsDirWalk N N.source N.sink w₁ ∧ IsDirWalk N N.sink N.source w₂) ∧
    ((∀ a, 0 ≤ ψ a) ∧ (∀ v, v ≠ N.source → v ≠ N.sink → netOut N ψ v = 0) ∧
      π ψ 0 < 0 ∧ netOut N ψ N.source < 0) ∧
    (∀ π' : (Bool → ℚ) →ₗ[ℚ] (Fin 1 → ℚ), IsNonnegProj π' → π' '' Q ≠ P)
  -- `[FP13-E1]` Counterexample 2: empty polytope admits `F ψ = 0, ψ ≥ 0, M ψ < 0`
  fp13E1Empty :
    let N : DiNet Bool Unit :=
      { tail := fun _ => true, head := fun _ => false, source := false, sink := true,
        source_ne_sink := by decide }
    let π : (Unit → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
      { toFun := fun φ _ => -φ (), map_add' := fun _ _ => by ext; simp; ring,
        map_smul' := fun _ _ => by ext; simp }
    let Q := flowPoly N 1
    let ψ : Unit → ℚ := fun _ => 1
    Q = ∅ ∧ (∀ a, 0 ≤ ψ a) ∧ (∀ v, v ≠ N.source → v ≠ N.sink → netOut N ψ v = 0) ∧
      π ψ 0 < 0 ∧ netOut N ψ N.source < 0
  -- Repaired Lemma 2: nonnegative projection on stripped network for nonempty bounded `P ⊆ ℚ^d_+`
  lemma2NonnegProj : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {d : ℕ} {P : Set (Fin d → ℚ)},
    (∀ x ∈ P, ∀ i : Fin d, 0 ≤ x i) → P.Nonempty → IsBounded P →
    ∀ {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)},
      IsUncapFlowEF P N k π →
      ∃ π' : ({a : A // ValidIntArc N a} → ℚ) →ₗ[ℚ] (Fin d → ℚ),
        IsNonnegProj π' ∧ IsUncapFlowEF P (stripBoundaryArcs N) k π'
  -- Repaired Lemma 3: SCC contraction to acyclic `s-t` path EF with `IsNonnegProj` and `|A'| ≤ |A|`
  lemma3AcyclicEF : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {d : ℕ} {P : Set (Fin d → ℚ)},
    (∀ x ∈ P, ∀ i : Fin d, 0 ≤ x i) → P.Nonempty → IsBounded P →
    ∀ {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)},
      IsUncapFlowEF P N k π →
      ∃ (V' A' : Type) (_ : Fintype V') (_ : Fintype A')
        (_ : DecidableEq V') (_ : DecidableEq A')
        (N' : DiNet V' A') (π' : (A' → ℚ) →ₗ[ℚ] (Fin d → ℚ)),
        IsSTPathEF P N' π' ∧ IsNonnegProj π' ∧ NoInSource N' ∧ NoOutSink N' ∧
        Fintype.card A' ≤ Fintype.card A
  -- Lemma 4: path-independent potential `ε_v` for valid hyperplane equations `c ⬝ᵥ x = δ`
  lemma4PathPotential : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {d : ℕ} {P : Set (Fin d → ℚ)} {N : DiNet V A} {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)},
    IsSTPathEF P N π → ∀ {c : Fin d → ℚ} {δ : ℚ}, (∀ x ∈ P, c ⬝ᵥ x = δ) →
    ∀ {v : V}, (∃ σ₃ : List A, IsDirWalk N v N.sink σ₃) →
    ∃ ε : ℚ, ∀ σ : List A, IsDirWalk N N.source v σ → c ⬝ᵥ π (chiWalk σ) = ε
  -- Lemma 5: constructive face monotonicity via arc restriction (`|A'| ≤ |A|`)
  lemma5FaceEF : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {d : ℕ} {P F : Set (Fin d → ℚ)} {N : DiNet V A} {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)},
    IsSTPathEF P N π → IsFace P F → F.Nonempty →
    ∃ Keep : A → Prop,
      (∀ (_dec : DecidablePred Keep),
        IsSTPathEF F (restrictNet N Keep) (restrictProj Keep π)) ∧
      (IsNonnegProj π → ∀ (_dec : DecidablePred Keep), IsNonnegProj (restrictProj Keep π)) ∧
      (NoInSource N → NoInSource (restrictNet N Keep)) ∧
      (NoOutSink N → NoOutSink (restrictNet N Keep)) ∧
      (∀ (_dec : DecidablePred Keep), Fintype.card {a : A // Keep a} ≤ Fintype.card A)
  -- Theorem 6 lower bound on `P_{PM}(K_{n,n})`: `C(n, ⌊n/2⌋) ≤ |A|`
  thm6BipPMLower : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (n : ℕ) (_hn : 1 ≤ n) {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin (n * n) → ℚ)},
    IsUncapFlowEF (bipPMPoly n) N k π → n.choose (n / 2) ≤ Fintype.card A
  -- Theorem 6 exponential lower bound: `2^n ≤ (n + 1) * |A|`
  thm6BipPMPowLower : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (n : ℕ) (_hn : 1 ≤ n) {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin (n * n) → ℚ)},
    IsUncapFlowEF (bipPMPoly n) N k π → 2 ^ n ≤ (n + 1) * Fintype.card A
  -- Theorem 6 explicit `n * 2^(n - 1)` `s-t` path upper bound for `bipPMPoly n`
  thm6BipPMUpper : ∀ (n : ℕ) (hn : 1 ≤ n),
    IsSTPathEF (bipPMPoly n) (bipUBNet n hn) (bipUBProj n) ∧
    Fintype.card (BipUBArc n) = n * 2 ^ (n - 1)
  -- `[FP13-E2]` witness: crossing-arc `(2n - n₁)` vs `(2n - n₂)` repair and odd-`n` parity
  fp13E2Witness :
    let n := 4
    let n₁ := 2
    let n₂ := 4
    (n₁ / 2).factorial * ((2 * n - n₁) / 2).factorial = 6 ∧
    (n / 2).factorial * (n - n / 2).factorial = 4 ∧
    (n₁ / 2).factorial * ((2 * n - n₂) / 2).factorial ≤
      (n / 2).factorial * (n - n / 2).factorial ∧
    (∀ k : ℕ, 2 * k ≠ 3) ∧
    (∀ k₁ k₂ : ℕ, 2 * k₁ < 3 → 3 < 2 * k₂ → k₂ ≤ 3 →
      k₁.factorial * (3 - k₂).factorial ≤ (3 / 2).factorial * (3 - 3 / 2).factorial)
  -- Theorem 7 lower bound on `P_{PM}(K_{2m})`: `C(m, ⌊m/2⌋) ≤ |A|`
  thm7CompPMLower : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (m : ℕ) (_hm : 1 ≤ m) {N : DiNet V A} {k : ℚ}
    {π : (A → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge (2 * m))) → ℚ)},
    IsUncapFlowEF (pmPoly (2 * m)) N k π → m.choose (m / 2) ≤ Fintype.card A
  -- Theorem 7 exponential lower bound: `2^m ≤ (m + 1) * |A|`
  thm7CompPMPowLower : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (m : ℕ) (_hm : 1 ≤ m) {N : DiNet V A} {k : ℚ}
    {π : (A → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge (2 * m))) → ℚ)},
    IsUncapFlowEF (pmPoly (2 * m)) N k π → 2 ^ m ≤ (m + 1) * Fintype.card A
  -- Theorem 7 explicit `(2m)^2 * fib (2m + 1)` upper bound and `200`-power pure-`ℕ` bound
  thm7CompPMUpper : ∀ (m : ℕ) (hm : 1 ≤ m),
    IsSTPathEF (pmPoly (2 * m)) (compUBNet m hm) (compUBProj m) ∧
    Fintype.card (CompUBArc m) ≤ (2 * m) ^ 2 * fib (2 * m + 1) ∧
    (Fintype.card (CompUBArc m)) ^ 200 ≤ ((2 * m) ^ 2) ^ 200 * 2 ^ (139 * (2 * m))
  -- `[FP13-E3]` witness: odd emptiness `pmPoly (2m + 1) = ∅` and Fibonacci/exponential bounds
  fp13E3Witness : ∀ m : ℕ,
    pmPoly (2 * m + 1) = ∅ ∧
    89 ^ 200 < 55 ^ 200 * 2 ^ 139 ∧
    2 ^ m ≤ (m + 1) * m.choose (m / 2) ∧
    (fib (2 * m + 1)) ^ 200 ≤ 2 ^ (139 * (2 * m))
  -- Theorem 8 lower bound on `P_{TSP}(K_{4k+r})` (`1 ≤ k`, `r ≤ 3`): `C(k, ⌊k/2⌋) ≤ |A|`
  thm8TSPLower : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (k r : ℕ) (_hk : 1 ≤ k) (_hr : r ≤ 3) {N : DiNet V A} {q : ℚ}
    {π : (A → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge (4 * k + r))) → ℚ)},
    IsUncapFlowEF (tspPoly (4 * k + r)) N q π → k.choose (k / 2) ≤ Fintype.card A
  -- Theorem 8 exponential lower bound: `2^k ≤ (k + 1) * |A|`
  thm8TSPPowLower : ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (k r : ℕ) (_hk : 1 ≤ k) (_hr : r ≤ 3) {N : DiNet V A} {q : ℚ}
    {π : (A → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge (4 * k + r))) → ℚ)},
    IsUncapFlowEF (tspPoly (4 * k + r)) N q π → 2 ^ k ≤ (k + 1) * Fintype.card A
  -- Section 5 Held–Karp `s-t` path EF of size at most `n^2 * 2^n` for `tspPoly n` (`n ≥ 3`)
  heldKarpSTPathEF : ∀ (n : ℕ) (hn : 3 ≤ n),
    IsSTPathEF (tspPoly n) (hkNet n hn) (hkProj n hn) ∧
    Fintype.card (HKArc n) ≤ n ^ 2 * 2 ^ n
  -- `[FP13-E4]` witness: `K_4` matching-to-cycle `M' = M` check, Held–Karp swap, and `tspPoly 1 = ∅`
  fp13E4Witness :
    (∃ C : Finset (KEdge 4), IsHamCycle C) ∧
    ({0, (1 : Fin 4)} ≠ ({0} : Finset (Fin 4)) ∧ (1 : Fin 4) ≠ 0) ∧
    tspPoly 1 = ∅
  -- Boundedness, nonnegativity, and nonemptiness invariants for the benchmark polytopes
  polyInvariants :
    (∀ n, IsBounded (bipPMPoly n) ∧ IsBounded (pmPoly n) ∧ IsBounded (tspPoly n)) ∧
    (∀ n, (bipPMPoly n).Nonempty) ∧
    (∀ m, (pmPoly (2 * m)).Nonempty) ∧
    (∀ n, 3 ≤ n → (tspPoly n).Nonempty)

/-- Canonical `0`-direct-`Mathlib` realization of `FioriniP13UncapFlowEFPackage` aggregating all
four `FioriniP13` modules (`FlowPathEFCore`, `MatchingEFBoundsCore`, `TSPHKReductionTheorem`, and
`UncapFlowEFAtlas`). -/
theorem fioriniP13_uncap_flow_ef_atlas : FioriniP13UncapFlowEFPackage where
  flowPathDecomp := @flowPoly_eq_conv_stPaths
  flowRescale := @rescale_uncapFlowEF
  flowLinSysEquiv := @mem_flowPoly_iff_mem_flowLinSys
  prop1DFA := @prop1_dfa_stPath_ef
  fp13E1Nonneg := fp13_e1_nonneg_refutation
  fp13E1Empty := fp13_e1_empty_refutation
  lemma2NonnegProj := @lemma2_nonneg_proj
  lemma3AcyclicEF := @lemma3_acyclic_extension
  lemma4PathPotential := @lemma4_path_potential
  lemma5FaceEF := @lemma5_face_stPath_ef
  thm6BipPMLower := @thm6_bipartite_pm_lower_bound
  thm6BipPMPowLower := @thm6_bipartite_pm_pow_lower_bound
  thm6BipPMUpper := thm6_bipartite_pm_upper_bound
  fp13E2Witness := fp13_e2_bipartite_erratum_witness
  thm7CompPMLower := @thm7_complete_pm_lower_bound
  thm7CompPMPowLower := @thm7_complete_pm_pow_lower_bound
  thm7CompPMUpper := thm7_complete_pm_upper_bound
  fp13E3Witness := fp13_e3_odd_and_bounds_witness
  thm8TSPLower := @thm8_tsp_lower_bound
  thm8TSPPowLower := @thm8_tsp_pow_lower_bound
  heldKarpSTPathEF := held_karp_st_path_ef
  fp13E4Witness := fp13_e4_witness
  polyInvariants :=
    ⟨fun n => ⟨bipPMPoly_bounded n, pmPoly_bounded n, tspPoly_bounded n⟩,
     bipPMPoly_nonempty, pmPoly_nonempty_even, fun _ hn => tspPoly_nonempty hn⟩

/-- Ground executable sanity checks (`decide` / `rfl`) validating
Fibonacci evaluations, `[FP13-E1..E4]` arithmetic witnesses, and central binomial bounds. -/
theorem fioriniP13_ground_sanity_checks :
    (fib 0 = 0 ∧ fib 5 = 5 ∧ fib 8 = 21) ∧
    (Nat.choose 4 2 = 6 ∧ Nat.choose 8 4 = 70 ∧ 2 ^ 4 ≤ 5 * Nat.choose 4 2) ∧
    (2 / 2).factorial * ((2 * 4 - 2) / 2).factorial = 6 ∧
    (2 / 2).factorial * ((2 * 4 - 4) / 2).factorial = 2 ∧
    89 ^ 200 < 55 ^ 200 * 2 ^ 139 ∧
    ({0, (1 : Fin 4)} ≠ ({0} : Finset (Fin 4)) ∧ (1 : Fin 4) ≠ 0) ∧
    tspPoly 1 = ∅ := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨by decide, by decide, by decide⟩, by decide, by decide,
    by decide, fp13_e4_witness.2⟩

/-- End-to-end matching and TSP hierarchy synthesis: for any `k ≥ 1` and `r ≤ 3`, both upper and
lower bounds hold simultaneously across `bipPMPoly`, `pmPoly`, and `tspPoly (4 * k + r)`. -/
theorem fioriniP13_matching_tsp_hierarchy (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ 3) :
    (IsSTPathEF (bipPMPoly k) (bipUBNet k hk) (bipUBProj k) ∧
      Fintype.card (BipUBArc k) = k * 2 ^ (k - 1)) ∧
    (IsSTPathEF (pmPoly (2 * k)) (compUBNet k hk) (compUBProj k) ∧
      (Fintype.card (CompUBArc k)) ^ 200 ≤ ((2 * k) ^ 2) ^ 200 * 2 ^ (139 * (2 * k))) ∧
    (IsSTPathEF (tspPoly (4 * k + r)) (hkNet (4 * k + r) (by omega))
        (hkProj (4 * k + r) (by omega)) ∧
      Fintype.card (HKArc (4 * k + r)) ≤ (4 * k + r) ^ 2 * 2 ^ (4 * k + r)) ∧
    (∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      {N : DiNet V A} {q : ℚ}
      {π : (A → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge (4 * k + r))) → ℚ)},
      IsUncapFlowEF (tspPoly (4 * k + r)) N q π →
      k.choose (k / 2) ≤ Fintype.card A ∧ 2 ^ k ≤ (k + 1) * Fintype.card A) := by
  refine ⟨thm6_bipartite_pm_upper_bound k hk,
    ⟨(thm7_complete_pm_upper_bound k hk).1, (thm7_complete_pm_upper_bound k hk).2.2⟩,
    held_karp_st_path_ef (4 * k + r) (by omega), ?_⟩
  intro V A _ _ _ _ N q π hEF
  exact ⟨thm8_tsp_lower_bound k r hk hr hEF, thm8_tsp_pow_lower_bound k r hk hr hEF⟩

end PNP.FioriniP13UncapFlowEFAtlas

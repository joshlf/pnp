/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.GJW16HomogeneityAndTseitinInfoLBCore
import PNP.Urquhart87TseitinExpResLBTheorem

/-!
# Independent Set Polytope Extension Complexity `2 ^ Ω(N / log N)` & Optimal `Ω(n)` Tseitin Query LB

This module completes the zero-black-box Lean 4 mechanization of the main theorems of Mika Göös,
Rahul Jain, and Thomas Watson, *"Extension Complexity of Independent Set Polytopes"* (*FOCS 2016*,
`https://doi.org/10.1109/FOCS.2016.67`; *SIAM J. Comput.* 47(1):241–269, 2018,
`https://doi.org/10.1137/16M109884X`; `https://doi.org/10.48550/arXiv.1604.07062`):

1. **Fano Plane `PG(2, 2)` Averaging (`Claim 5`), `Theorem 3`, & `Corollary 4` (`Section 1`):**
   - Constructs the explicit cyclic Fano plane `PG(2, 2)` (`fanoLine`) on `Fin 7` (`7` lines of
     size `3`, every pair of distinct lines intersecting in `1` point, kernel-verified by
     `decide`), and proves `exists_perm_on_fin` extending any injection `Fin m → Fin n` to
     `Equiv.Perm (Fin n)`.
   - Exploits Eulerian invariance of `smoothNonnegFactor F` (`rectWeight_flipMultiWin_eulerian`) to
     show canonical overlap and overflow depend only on odd violation subsets, then combines
     `one_vs_three_expectation_lb`, `three_vs_seven_expectation_lb`, and `fano_pointwise_budget`
     (`7 · 2 - 6 = 8`) to prove **`gjw16_theorem3_tseitin_nonneg_rank_lb`**: for every connected
     `k`-routable odd-charge graph (`k ≥ 3`) and every rank-`r` nonnegative factorization of
     `tseitinGadgetSlack G σ`, `2 ≤ r` and `((k - 1 : ℕ) : ℝ) / 40320 ^ 2 ≤ log2 r`.
   - Instantiates `Theorem 3` on `benesButterflyGraph d hd` (`d ≥ 3`, `4`-regular, connected,
     `(2 ^ (d - 1) - 1)`-routable) to prove **`gjw16_corollary4_benes_nonneg_rank_lb`** with zero
     probabilistic routing black boxes.
2. **Monotone CSP-SAT, Conflict Graph `K`, `Fact 2` Relaxation Transfer, & `Theorem 1`
   (`Section 2`):**
   - Formalizes monotone CSP-SAT (`CSPBit G`, `cspSat`, `cspSat_monotone`), the parsimonious
     reduction `aliceCSP` / `bobCSP` from `Tse_G ∘ g^n` to `Sat`, and the bounded-degree conflict
     graph `cspConflictAdj G` (`N = 4096 · |V(G)|` vertices, max degree `≤ 20479` when `G` is
     `4`-regular).
   - Proves that maximal independent sets of `K` correspond bijectively to minterms of `Sat`,
     verifies validity of inequalities `(2)` (`|I ∩ y| ≤ |V(G)| - 1`) for every independent set
     `I` and `y ∈ Sat⁻¹(0)`, and proves exact slack equality `(|V(G)| - 1) - |I_x ∩ y| = |viol| - 1`.
   - Bridges directly to `RothvossMatchingPolytopeEFLBCore.{PolyhedralEF, polytopeSlackMat,
     polyhedralEF_yields_nonnegMatFactor}` and proves the repaired `Fact 2` relaxation bound
     (`polyhedralEF_relaxation_yields_nonnegFactor`: `xc(P_K) + 1 ≥ rk_+(M(P_K; Q))`), yielding
     **`gjw16_theorem1_indSet_polytope_ef_lb`**: for every `d ≥ 3`, an explicit `N`-vertex graph
     `K_d` of max degree `≤ 20479` whose independent-set polytope requires
     `N / (32768 · 40320 ^ 2 · log2 N) ≤ log2 r` (`2 ≤ r`) for every direct `PolyhedralEF` of
     `M(P_{K_d}; Q)` and `≤ log2 (r + 1)` (`2 ≤ r + 1`) for every `PolyhedralEF` of `P_{K_d}`
     dominating `Q`.
3. **Optimal `Ω(n)` Tseitin Conical-Junta & Randomized Query Lower Bound (`Section 3`,
   `Theorem 13`):**
   - Formalizes `Claim 14` (unique giant component `Giant` of `G \ S` with `|V \ Giant| ≤ |S| / h`
     whenever `2 * |S| < h * n`), `Claim 15` (every satisfiable refined subcube witnesses `≥ 2`
     violated vertices in `Small`), and `Lemma 16` / `Claim 17` (`(10 / 3) * (1 - 2|S|/(h(n-4)))`
     double-counting ratio between `μ_3` and `μ_5`).
   - Proves **`gjw16_theorem13_tseitin_conical_junta_lb`**: on every connected `h`-edge-expander
     `G` (`n ≥ 5`, `0 < h`), every `(1 ± ε)`-approximate `ConicalJunta G.numE ℝ` (`0 ≤ ε < 1 / 4`)
     computing `|viol(z)| - 1` has width `≥ ((1 - 4 * ε) / (5 * (1 - ε))) * h * (n - 4)`.
   - Instantiates unconditionally on `Urquhart87TseitinExpResLBTheorem.urquhart87_exists_linear_expander_family`
     (`h = 1 / 80`, `8`-regular, `n = 2m`, `m ≥ 80`) and proves the explicit randomized `ε`-error
     decision tree → `(1 ± ε)` conical junta compilation (`randDT_to_approx_conicalJunta`,
     `gjw16_tseitin_rand_query_lb`), resolving the Lovász–Naor–Newman–Wigderson `Ω(n)` randomized
     query conjecture.
4. **Sharp Boundary Refutations (`Section 4`):**
   - Formally proves sharpness of every repaired boundary condition: `Sec. 4.4` `r = 1` failure of
     `r - 1 ≥ r / 2`, `Sec. 6.7` odd `k - 1` parity at `k = 4`, `Sec. 6.4` Fano impossibility at
     `k = 2` (`2k + 1 = 5 < 7`), `Sec. 7.2` exact breakdown of `(10/3)(1-ε)/(1+ε) > 2` at `ε = 1/4`,
     `n = 3` inability to host `5`-violation configurations, and the `2 * |S| = h * n` equal-halves
     cut counterexample where no giant component exists.
-/

set_option autoImplicit false

namespace PNP.GJW16IndSetPolytopeAndQueryLBTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth)
open PNP.ConicalJuntaAndNonnegRankCore (Cube ConicalTerm ConicalJunta listSum listSum_nil
  listSum_cons listSum_add listSum_append listSum_congr listSum_eq_zero listSum_map
  listSum_mul_left listSum_nonneg listSum_eq_fin_sum)
open PNP.LRT22EntropyAndInfoTheoryCore (FinDist log2 log2_le_log2 log2_one log2_pow log2_two
  log2_mul)
open PNP.RothvossMatchingPolytopeEFLBCore (NonnegMatFactor PolyhedralEF polytopeSlackMat
  polyhedralEF_yields_nonnegMatFactor)
open PNP.Urquhart87ExpanderTseitinCore (UrqGraph EdgeAssign VertexCharge IsOddCharge totalCharge
  vertexParity vertexParity_add vertexParity_zero sum_vertexParity_univ
  sum_vertexParity_eq_edgeBoundary EdgeWalk tseitin_flip_path_satisfies_except_endpoints
  HasEdgeExpansion zmod2_add_self zmod2_eq_zero_or_one zmod2_ne_iff_eq_add_one)
open PNP.Urquhart87TseitinExpResLBTheorem (urquhart87_exists_linear_expander_family)
open PNP.GJW16GadgetAndBenesRoutabilityCore
open PNP.GJW16HomogeneityAndTseitinInfoLBCore

/-! ## Section 1: Explicit Fano Plane `PG(2, 2)`, `Claim 5`, `Theorem 3`, & `Corollary 4` -/

/-- Cyclic difference-set Fano plane `PG(2, 2)` line `ℓ : Fin 7`: `{ℓ, ℓ + 1, ℓ + 3} (mod 7)`. -/
def fanoLine (ℓ : Fin 7) : Finset (Fin 7) :=
  {ℓ, ⟨(ℓ.val + 1) % 7, Nat.mod_lt _ (by decide)⟩, ⟨(ℓ.val + 3) % 7, Nat.mod_lt _ (by decide)⟩}

/-- Explicit 7-point listing of `Fin 7` putting `fanoLine ℓ` in positions `0, 1, 2` and its
4-element complement in positions `3, 4, 5, 6`. -/
def fanoOrder (ℓ : Fin 7) (i : Fin 7) : Fin 7 :=
  let off : ℕ := match i.val with
    | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 6
  ⟨(ℓ.val + off) % 7, Nat.mod_lt _ (by decide)⟩

/-- Kernel-verified Fano plane `PG(2, 2)` combinatorial properties: every line has size `3`,
every pair of distinct lines intersects in exact size `1`, and every `fanoOrder ℓ` is a bijection
whose first `3` entries form `fanoLine ℓ`. -/
theorem fano_verified :
    (∀ ℓ : Fin 7, (fanoLine ℓ).card = 3) ∧
    (∀ ℓ₁ ℓ₂ : Fin 7, ℓ₁ ≠ ℓ₂ → (fanoLine ℓ₁ ∩ fanoLine ℓ₂).card = 1) ∧
    (∀ ℓ : Fin 7, Function.Injective (fanoOrder ℓ)) ∧
    (∀ ℓ : Fin 7, ({fanoOrder ℓ 0, fanoOrder ℓ 1, fanoOrder ℓ 2} : Finset (Fin 7)) =
      fanoLine ℓ) := by
  decide

/-- Extending any injection `f : Fin m → Fin n` (`m ≤ n`) to a permutation `τ : Equiv.Perm (Fin n)`
matching `f` on the prefix `{0, ..., m - 1}`. -/
theorem exists_perm_on_fin {n m : ℕ} (hm : m ≤ n) (f : Fin m → Fin n)
    (hf : Function.Injective f) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i : Fin m, τ ⟨i.val, by omega⟩ = f i := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.val < m
  let T : Finset (Fin n) := Finset.univ.image f
  have hS_card : S.card = m := by
    have hbij : S.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by omega⟩, by simp [S], Fin.ext rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hT_card : T.card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hcomp_card : Fintype.card {x : Fin n // x ∈ Sᶜ} = Fintype.card {x : Fin n // x ∈ Tᶜ} := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl,
      Fintype.card_fin, hS_card, hT_card]
  let eC : {x : Fin n // x ∈ Sᶜ} ≃ {x : Fin n // x ∈ Tᶜ} := Fintype.equivOfCardEq hcomp_card
  have hmemSc : ∀ (x : Fin n), ¬ x.val < m → x ∈ Sᶜ := fun x hx => by
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
  let toF (x : Fin n) : Fin n :=
    if h : x.val < m then f ⟨x.val, h⟩
    else (eC ⟨x, hmemSc x h⟩).1
  have hto_inj : Function.Injective toF := by
    intro x₁ x₂ heq
    by_cases h1 : x₁.val < m <;> by_cases h2 : x₂.val < m
    · simp only [toF, h1, h2, ↓reduceDIte] at heq
      exact Fin.ext (by simpa using congrArg Fin.val (hf heq))
    · simp only [toF, h1, h2, ↓reduceDIte] at heq
      exfalso
      have hmemT : f ⟨x₁.val, h1⟩ ∈ T := Finset.mem_image.mpr ⟨⟨x₁.val, h1⟩, Finset.mem_univ _, rfl⟩
      have hnotT : (eC ⟨x₂, hmemSc x₂ h2⟩).1 ∉ T := Finset.mem_compl.mp (eC ⟨x₂, hmemSc x₂ h2⟩).2
      exact hnotT (heq ▸ hmemT)
    · simp only [toF, h1, h2, ↓reduceDIte] at heq
      exfalso
      have hmemT : f ⟨x₂.val, h2⟩ ∈ T := Finset.mem_image.mpr ⟨⟨x₂.val, h2⟩, Finset.mem_univ _, rfl⟩
      have hnotT : (eC ⟨x₁, hmemSc x₁ h1⟩).1 ∉ T := Finset.mem_compl.mp (eC ⟨x₁, hmemSc x₁ h1⟩).2
      exact hnotT (heq.symm ▸ hmemT)
    · simp only [toF, h1, h2, ↓reduceDIte] at heq
      have hsub := eC.injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
  refine ⟨Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hto_inj, rfl⟩),
    fun i => ?_⟩
  simp only [Equiv.ofBijective_apply, toF, i.isLt, ↓reduceDIte]

/-- For every odd-cardinality subset `S ⊆ V` of a connected odd-charge graph, there exists an edge
subset `E ⊆ E(G)` whose indicator `boolToAssign (flipBoolSet E (fun _ => false))` has violation set
`S`. -/
theorem exists_flipSet_with_violSet (G : UrqGraph) (hconn : G.IsConnected)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    (S : Finset (Fin G.numV)) (hS : Odd S.card) :
    ∃ E : Finset (Fin G.numE),
      violSet G σ (boolToAssign (flipBoolSet E (fun _ => false))) = S := by
  obtain ⟨z, hz⟩ := exists_edgeAssign_with_violSet G hconn σ hodd S hS
  refine ⟨Finset.univ.filter fun e : Fin G.numE => z e = 1, ?_⟩
  have heq : boolToAssign (flipBoolSet (Finset.univ.filter fun e : Fin G.numE => z e = 1)
      (fun _ => false)) = z := by
    funext e
    simp only [boolToAssign, flipBoolSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (z e) with h0 | h1
    · simp [h0, boolToZMod2]
    · simp [h1, boolToZMod2]
  rw [heq, hz]

/-- Canonical edge subset realizing violation set `S` from the all-false base vector. -/
noncomputable def canonEdgeSet (G : UrqGraph) (hconn : G.IsConnected)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    (S : Finset (Fin G.numV)) (hS : Odd S.card) : Finset (Fin G.numE) :=
  Classical.choose (exists_flipSet_with_violSet G hconn σ hodd S hS)

/-- Violation set of `canonEdgeSet` equals `S`. -/
theorem violSet_canonEdgeSet (G : UrqGraph) (hconn : G.IsConnected)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    (S : Finset (Fin G.numV)) (hS : Odd S.card) :
    violSet G σ (boolToAssign (flipBoolSet (canonEdgeSet G hconn σ hodd S hS) (fun _ => false))) =
      S :=
  Classical.choose_spec (exists_flipSet_with_violSet G hconn σ hodd S hS)

/-- **Eulerian Invariance of Flipped Multi-Window Weights (`rectWeight_smooth_eq_of_violSet_eq`):**
for `F̄ = smoothNonnegFactor F`, any base `z`, and any two edge subsets `E₁, E₂` inducing identical
violation sets on `z`, `rectWeight F̄ (flipMultiWin E₁ w) t = rectWeight F̄ (flipMultiWin E₂ w) t`
identically for every `w` and `t`. -/
theorem rectWeight_smooth_eq_of_violSet_eq {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (w : MultiWindow G.numE z)
    (E₁ E₂ : Finset (Fin G.numE))
    (hviol : violSet G σ (boolToAssign (flipBoolSet E₁ z)) =
      violSet G σ (boolToAssign (flipBoolSet E₂ z))) (t : Fin r) :
    rectWeight (smoothNonnegFactor F) (flipMultiWin E₁ w) t =
      rectWeight (smoothNonnegFactor F) (flipMultiWin E₂ w) t := by
  have heul : IsEulerian G (edgeIndicator (symmDiff E₁ E₂)) := by
    have h1 := (violSet_eq_iff_isEulerian G σ _ _).mp hviol
    rw [boolToAssign_flipBoolSet, boolToAssign_flipBoolSet] at h1
    have hsum : boolToAssign z + edgeIndicator E₁ + (boolToAssign z + edgeIndicator E₂) =
        edgeIndicator (symmDiff E₁ E₂) := by
      rw [edgeIndicator_symmDiff]
      funext e; simp only [Pi.add_apply]
      have hself : boolToAssign z e + boolToAssign z e = 0 := zmod2_add_self _
      calc boolToAssign z e + edgeIndicator E₁ e + (boolToAssign z e + edgeIndicator E₂ e)
          = (boolToAssign z e + boolToAssign z e) + (edgeIndicator E₁ e + edgeIndicator E₂ e) := by
              ring
        _ = edgeIndicator E₁ e + edgeIndicator E₂ e := by rw [hself, zero_add]
    rwa [hsum] at h1
  have hflip : flipBoolSet (symmDiff E₁ E₂) (flipBoolSet E₂ z) = flipBoolSet E₁ z := by
    rw [flipBoolSet_symmDiff]
    congr 1; ext e; simp only [Finset.mem_symmDiff]
    by_cases h1 : e ∈ E₁ <;> by_cases h2 : e ∈ E₂ <;> simp [h1, h2]
  have hcast : ∀ e : Fin G.numE,
      ((flipMultiWin E₁ w) e).1 = ((flipMultiWin (symmDiff E₁ E₂) (flipMultiWin E₂ w)) e).1 := by
    intro e
    simp only [flipMultiWin, Finset.mem_symmDiff]
    by_cases h1 : e ∈ E₁ <;> by_cases h2 : e ∈ E₂ <;>
      simp [h1, h2, GadgetWindow.aliceFlipW_invol]
  rw [rectWeight_cast (smoothNonnegFactor F) (flipMultiWin E₁ w)
      (flipMultiWin (symmDiff E₁ E₂) (flipMultiWin E₂ w)) hcast t]
  exact rectWeight_flipMultiWin_eulerian F (flipMultiWin E₂ w) (symmDiff E₁ E₂) heul t

/-- Canonical Eulerian-invariant overlap between two odd violation subsets `S₁, S₂`. -/
noncomputable def canonOverlap {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ) {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    (S₁ S₂ : Finset (Fin G.numV)) (hS₁ : Odd S₁.card) (hS₂ : Odd S₂.card) : ℝ :=
  ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE (fun _ => false),
    overlap (smoothNonnegFactor F)
      (flipMultiWin (canonEdgeSet G hconn σ hodd S₁ hS₁) w)
      (flipMultiWin (canonEdgeSet G hconn σ hodd S₂ hS₂) w)

/-- Canonical Eulerian-invariant overflow from odd violation subset `S₁` to `S₂`. -/
noncomputable def canonOverflow {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ) {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    (S₁ S₂ : Finset (Fin G.numV)) (hS₁ : Odd S₁.card) (hS₂ : Odd S₂.card) : ℝ :=
  ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE (fun _ => false),
    overflow (smoothNonnegFactor F)
      (flipMultiWin (canonEdgeSet G hconn σ hodd S₁ hS₁) w)
      (flipMultiWin (canonEdgeSet G hconn σ hodd S₂ hS₂) w)

/-- Reindexing invariance of `canonOverlap`: for any base `z`, edge subsets `B₁, B₂` giving
violation sets `S₁, S₂`, averaging `overlap (smoothNonnegFactor F) (flipMultiWin B₁ w)
(flipMultiWin B₂ w)` over `w : MultiWindow G.numE z` equals `canonOverlap`. -/
theorem avg_overlap_eq_canonOverlap {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ) {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (B₁ B₂ : Finset (Fin G.numE))
    (S₁ S₂ : Finset (Fin G.numV)) (hS₁ : Odd S₁.card) (hS₂ : Odd S₂.card)
    (hv1 : violSet G σ (boolToAssign (flipBoolSet B₁ z)) = S₁)
    (hv2 : violSet G σ (boolToAssign (flipBoolSet B₂ z)) = S₂) :
    ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
        overlap (smoothNonnegFactor F) (flipMultiWin B₁ w) (flipMultiWin B₂ w) =
      canonOverlap hconn hodd F S₁ S₂ hS₁ hS₂ := by
  let E0 : Finset (Fin G.numE) := Finset.univ.filter fun e => z e = true
  have hz_eq : flipBoolSet E0 (fun _ => false) = z := by
    funext e; simp only [flipBoolSet, E0, Finset.mem_filter, Finset.mem_univ, true_and]
    cases z e <;> simp
  let castZ : MultiWindow G.numE (flipBoolSet E0 (fun _ => false)) → MultiWindow G.numE z :=
    fun w e => ⟨(w e).1, congrFun hz_eq e ▸ (w e).2⟩
  have hcast_bij : Function.Bijective castZ :=
    ⟨fun _ _ h => funext fun e => Subtype.ext (by
        have he := congrArg Subtype.val (congrFun h e); exact he),
      fun w => ⟨fun e => ⟨(w e).1, (congrFun hz_eq e).symm ▸ (w e).2⟩, rfl⟩⟩
  unfold canonOverlap
  congr 1
  symm
  refine Fintype.sum_bijective (castZ ∘ flipMultiWin E0)
    (hcast_bij.comp (multiWin_flips_bijective E0).1) _ _ fun w => ?_
  unfold overlap
  refine Finset.sum_congr rfl fun t _ => ?_
  have hfl1 : ∀ (B : Finset (Fin G.numE)) (S : Finset (Fin G.numV)) (hS : Odd S.card),
      violSet G σ (boolToAssign (flipBoolSet B z)) = S →
      rectWeight (smoothNonnegFactor F) (flipMultiWin (canonEdgeSet G hconn σ hodd S hS) w) t =
      rectWeight (smoothNonnegFactor F) (flipMultiWin B (castZ (flipMultiWin E0 w))) t := by
    intro B S hS hvB
    have hcomp : ∀ e : Fin G.numE,
        ((flipMultiWin B (castZ (flipMultiWin E0 w))) e).1 =
        ((flipMultiWin (symmDiff B E0) w) e).1 := by
      intro e; simp only [flipMultiWin, castZ, Finset.mem_symmDiff]
      by_cases h1 : e ∈ B <;> by_cases h2 : e ∈ E0 <;>
        simp [h1, h2, GadgetWindow.aliceFlipW_invol]
    rw [rectWeight_cast (smoothNonnegFactor F) (flipMultiWin B (castZ (flipMultiWin E0 w)))
        (flipMultiWin (symmDiff B E0) w) hcomp t]
    refine rectWeight_smooth_eq_of_violSet_eq F w _ _ ?_ t
    rw [violSet_canonEdgeSet, ← flipBoolSet_symmDiff, hz_eq, hvB]
  rw [hfl1 B₁ S₁ hS₁ hv1, hfl1 B₂ S₂ hS₂ hv2]; rfl

/-- Reindexing invariance of `canonOverflow`: for any base `z` with violation set `S₁` and edge
subset `B` yielding violation set `S₂`, averaging `overflow (smoothNonnegFactor F) w
(flipMultiWin B w)` over `w : MultiWindow G.numE z` equals `canonOverflow`. -/
theorem avg_overflow_eq_canonOverflow {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ) {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (B : Finset (Fin G.numE))
    (S₁ S₂ : Finset (Fin G.numV)) (hS₁ : Odd S₁.card) (hS₂ : Odd S₂.card)
    (hv1 : violSet G σ (boolToAssign z) = S₁)
    (hv2 : violSet G σ (boolToAssign (flipBoolSet B z)) = S₂) :
    ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
        overflow (smoothNonnegFactor F) w (flipMultiWin B w) =
      canonOverflow hconn hodd F S₁ S₂ hS₁ hS₂ := by
  let E0 : Finset (Fin G.numE) := Finset.univ.filter fun e => z e = true
  have hz_eq : flipBoolSet E0 (fun _ => false) = z := by
    funext e; simp only [flipBoolSet, E0, Finset.mem_filter, Finset.mem_univ, true_and]
    cases z e <;> simp
  let castZ : MultiWindow G.numE (flipBoolSet E0 (fun _ => false)) → MultiWindow G.numE z :=
    fun w e => ⟨(w e).1, congrFun hz_eq e ▸ (w e).2⟩
  have hcast_bij : Function.Bijective castZ :=
    ⟨fun _ _ h => funext fun e => Subtype.ext (by
        have he := congrArg Subtype.val (congrFun h e); exact he),
      fun w => ⟨fun e => ⟨(w e).1, (congrFun hz_eq e).symm ▸ (w e).2⟩, rfl⟩⟩
  unfold canonOverflow
  congr 1
  symm
  refine Fintype.sum_bijective (castZ ∘ flipMultiWin E0)
    (hcast_bij.comp (multiWin_flips_bijective E0).1) _ _ fun w => ?_
  unfold overflow
  refine Finset.sum_congr rfl fun t _ => ?_
  have hw1 : rectWeight (smoothNonnegFactor F) (flipMultiWin (canonEdgeSet G hconn σ hodd S₁ hS₁) w) t =
      rectWeight (smoothNonnegFactor F) (castZ (flipMultiWin E0 w)) t := by
    rw [rectWeight_cast (smoothNonnegFactor F) (castZ (flipMultiWin E0 w))
        (flipMultiWin E0 w) (fun _ => rfl) t]
    refine rectWeight_smooth_eq_of_violSet_eq F w _ _ ?_ t
    rw [violSet_canonEdgeSet, hz_eq, hv1]
  have hw2 : rectWeight (smoothNonnegFactor F) (flipMultiWin (canonEdgeSet G hconn σ hodd S₂ hS₂) w) t =
      rectWeight (smoothNonnegFactor F) (flipMultiWin B (castZ (flipMultiWin E0 w))) t := by
    have hcomp : ∀ e : Fin G.numE,
        ((flipMultiWin B (castZ (flipMultiWin E0 w))) e).1 =
        ((flipMultiWin (symmDiff B E0) w) e).1 := by
      intro e; simp only [flipMultiWin, castZ, Finset.mem_symmDiff]
      by_cases h1 : e ∈ B <;> by_cases h2 : e ∈ E0 <;>
        simp [h1, h2, GadgetWindow.aliceFlipW_invol]
    rw [rectWeight_cast (smoothNonnegFactor F) (flipMultiWin B (castZ (flipMultiWin E0 w)))
        (flipMultiWin (symmDiff B E0) w) hcomp t]
    refine rectWeight_smooth_eq_of_violSet_eq F w _ _ ?_ t
    rw [violSet_canonEdgeSet, ← flipBoolSet_symmDiff, hz_eq, hv2]
  rw [hw1, hw2]; rfl

/-- Congruence of `canonOverlap` under equal violation sets. -/
theorem canonOverlap_congr {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ) {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {S₁ S₁' S₂ S₂' : Finset (Fin G.numV)} (h1 : S₁ = S₁') (h2 : S₂ = S₂')
    (hS₁ : Odd S₁.card) (hS₁' : Odd S₁'.card) (hS₂ : Odd S₂.card) (hS₂' : Odd S₂'.card) :
    canonOverlap hconn hodd F S₁ S₂ hS₁ hS₂ = canonOverlap hconn hodd F S₁' S₂' hS₁' hS₂' := by
  subst h1; subst h2; rfl

/-- Congruence of `canonOverflow` under equal violation sets. -/
theorem canonOverflow_congr {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ) {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {S₁ S₁' S₂ S₂' : Finset (Fin G.numV)} (h1 : S₁ = S₁') (h2 : S₂ = S₂')
    (hS₁ : Odd S₁.card) (hS₁' : Odd S₁'.card) (hS₂ : Odd S₂.card) (hS₂' : Odd S₂'.card) :
    canonOverflow hconn hodd F S₁ S₂ hS₁ hS₂ = canonOverflow hconn hodd F S₁' S₂' hS₁' hS₂' := by
  subst h1; subst h2; rfl

-- Helper: build a `TerminalPairing` from any injective list of `m` terminal pairs.
private noncomputable def mkPairingFromPerm {G : UrqGraph} {k m : ℕ}
    (R : KRoutable G k) (term : Fin (2 * k + 1) ≃ {v : Fin G.numV // v ∈ R.terminals})
    (a b : Fin m → Fin (2 * k + 1))
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ i j : Fin m, a i ≠ b j) :
    TerminalPairing G R.terminals where
  pairs := Finset.univ.image fun i : Fin m =>
    ({(term (a i)).1, (term (b i)).1} : Finset (Fin G.numV))
  card_two := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.card_pair fun heq => hab_disj i i (term.injective (Subtype.ext heq))
  subset_T := by
    intro p hp v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (term (a i)).2
    · exact (term (b i)).2
  pairwise_disj := by
    intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp₂
    have hij : i ≠ j := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hij (ha_inj (term.injective (Subtype.ext h)))
    · exact hab_disj i j (term.injective (Subtype.ext h))
    · exact hab_disj j i (term.injective (Subtype.ext h.symm))
    · exact hij (hb_inj (term.injective (Subtype.ext h)))

private def termSetOf3 {G : UrqGraph} {k : ℕ} (tv : Fin (2 * k + 1) → Fin G.numV)
    (π : Equiv.Perm (Fin (2 * k + 1))) (p0 p1 p2 : Fin (2 * k + 1)) : Finset (Fin G.numV) :=
  {tv (π p0), tv (π p1), tv (π p2)}

private theorem termSetOf3_card {G : UrqGraph} {k : ℕ} {tv : Fin (2 * k + 1) → Fin G.numV}
    (htv_inj : Function.Injective tv) (π : Equiv.Perm (Fin (2 * k + 1)))
    {p0 p1 p2 : Fin (2 * k + 1)} (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    (termSetOf3 tv π p0 p1 p2).card = 3 := by
  have n01 : tv (π p0) ≠ tv (π p1) := fun h => h01 (π.injective (htv_inj h))
  have n02 : tv (π p0) ≠ tv (π p2) := fun h => h02 (π.injective (htv_inj h))
  have n12 : tv (π p1) ≠ tv (π p2) := fun h => h12 (π.injective (htv_inj h))
  simp [termSetOf3, Finset.card_insert_of_notMem, n01, n02, n12]

private theorem termSetOf3_odd {G : UrqGraph} {k : ℕ} {tv : Fin (2 * k + 1) → Fin G.numV}
    (htv_inj : Function.Injective tv) (π : Equiv.Perm (Fin (2 * k + 1)))
    {p0 p1 p2 : Fin (2 * k + 1)} (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    Odd (termSetOf3 tv π p0 p1 p2).card :=
  ⟨1, by rw [termSetOf3_card htv_inj π h01 h02 h12] ; rfl⟩

private def termSetOf7 {G : UrqGraph} {k : ℕ} (tv : Fin (2 * k + 1) → Fin G.numV)
    (π : Equiv.Perm (Fin (2 * k + 1))) (a : Fin 7 → Fin (2 * k + 1)) : Finset (Fin G.numV) :=
  Finset.univ.image fun i : Fin 7 => tv (π (a i))

private theorem termSetOf7_card {G : UrqGraph} {k : ℕ} {tv : Fin (2 * k + 1) → Fin G.numV}
    (htv_inj : Function.Injective tv) (π : Equiv.Perm (Fin (2 * k + 1)))
    {a : Fin 7 → Fin (2 * k + 1)} (ha : Function.Injective a) :
    (termSetOf7 tv π a).card = 7 := by
  rw [termSetOf7, Finset.card_image_of_injective _ (fun i j h => ha (π.injective (htv_inj h))),
    Finset.card_univ, Fintype.card_fin]

private theorem termSetOf7_odd {G : UrqGraph} {k : ℕ} {tv : Fin (2 * k + 1) → Fin G.numV}
    (htv_inj : Function.Injective tv) (π : Equiv.Perm (Fin (2 * k + 1)))
    {a : Fin 7 → Fin (2 * k + 1)} (ha : Function.Injective a) :
    Odd (termSetOf7 tv π a).card :=
  ⟨3, by rw [termSetOf7_card htv_inj π ha]; rfl⟩

private abbrev termStdA {G : UrqGraph} {k : ℕ} (hk : 3 ≤ k) (tv : Fin (2 * k + 1) → Fin G.numV)
    (π : Equiv.Perm (Fin (2 * k + 1))) : Finset (Fin G.numV) :=
  termSetOf3 tv π ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩

private abbrev termStdB {G : UrqGraph} {k : ℕ} (hk : 3 ≤ k) (tv : Fin (2 * k + 1) → Fin G.numV)
    (π : Equiv.Perm (Fin (2 * k + 1))) : Finset (Fin G.numV) :=
  termSetOf3 tv π ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩

private abbrev termStd7 {G : UrqGraph} {k : ℕ} (hk : 3 ≤ k) (tv : Fin (2 * k + 1) → Fin G.numV)
    (π : Equiv.Perm (Fin (2 * k + 1))) : Finset (Fin G.numV) :=
  termSetOf7 tv π (fun i : Fin 7 => ⟨i.val, by omega⟩)

private theorem termStdA_odd {G : UrqGraph} {k : ℕ} (hk : 3 ≤ k)
    {tv : Fin (2 * k + 1) → Fin G.numV} (htv : Function.Injective tv)
    (π : Equiv.Perm (Fin (2 * k + 1))) : Odd (termStdA hk tv π).card :=
  termSetOf3_odd htv π (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)

private theorem termStdB_odd {G : UrqGraph} {k : ℕ} (hk : 3 ≤ k)
    {tv : Fin (2 * k + 1) → Fin G.numV} (htv : Function.Injective tv)
    (π : Equiv.Perm (Fin (2 * k + 1))) : Odd (termStdB hk tv π).card :=
  termSetOf3_odd htv π (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)

private theorem termStd7_odd {G : UrqGraph} {k : ℕ} (hk : 3 ≤ k)
    {tv : Fin (2 * k + 1) → Fin G.numV} (htv : Function.Injective tv)
    (π : Equiv.Perm (Fin (2 * k + 1))) : Odd (termStd7 hk tv π).card :=
  termSetOf7_odd htv π (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))

-- Step 1 helper for Theorem 3: `1-vs-3` bound on the `π`-average of `canonOverlap`.
private theorem thm3_overlap_std_le {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ)
    {k : ℕ} (hk : 3 ≤ k) (R : KRoutable G k)
    (term : Fin (2 * k + 1) ≃ {v : Fin G.numV // v ∈ R.terminals})
    {r : ℕ} (hr1 : 1 ≤ r) (F : NonnegMatFactor (tseitinGadgetSlack G σ) r) :
    ((Fintype.card (Equiv.Perm (Fin (2 * k + 1))) : ℝ))⁻¹ *
      ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverlap hconn hodd F
          (termStdA hk (fun idx => (term idx).1) π)
          (termStdB hk (fun idx => (term idx).1) π)
          (termStdA_odd hk (fun _ _ h => term.injective (Subtype.ext h)) π)
          (termStdB_odd hk (fun _ _ h => term.injective (Subtype.ext h)) π) ≤
    3072 * Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  classical
  let tv : Fin (2 * k + 1) → Fin G.numV := fun idx => (term idx).1
  have htv_inj : Function.Injective tv := fun _ _ h => term.injective (Subtype.ext h)
  let p : (i : ℕ) → i < 2 * k + 1 → Fin (2 * k + 1) := fun i hi => ⟨i, hi⟩
  let stdA := termStdA hk tv
  let stdB := termStdB hk tv
  let Fbar := smoothNonnegFactor F
  have hp_ne : ∀ {i j : ℕ} (hi : i < 2 * k + 1) (hj : j < 2 * k + 1), i ≠ j → p i hi ≠ p j hj :=
    fun _ _ hne heq => hne (congrArg Fin.val heq)
  have hstdA_odd := fun π => termStdA_odd hk htv_inj π
  have hstdB_odd := fun π => termStdB_odd hk htv_inj π
  let avgCard : ℝ := (Fintype.card (Equiv.Perm (Fin (2 * k + 1))) : ℝ)
  have havgCard_pos : 0 < avgCard := Nat.cast_pos.mpr Fintype.card_pos
  have hperPi : ∀ π : Equiv.Perm (Fin (2 * k + 1)),
      ((k * (k - 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        canonOverlap hconn hodd F
          (termSetOf3 tv π (p 0 (by omega)) (p (2 * i.val + 1) (by omega))
            (p (2 * i.val + 2) (by omega)))
          (termSetOf3 tv π (p 0 (by omega)) (p (2 * j.val + 1) (by omega))
            (p (2 * j.val + 2) (by omega)))
          (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
            (hp_ne _ _ (by omega)))
          (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
            (hp_ne _ _ (by omega))) ≤
      3072 * Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
    intro π
    let a : Fin k → Fin (2 * k + 1) := fun i => π (p (2 * i.val + 1) (by omega))
    let b : Fin k → Fin (2 * k + 1) := fun i => π (p (2 * i.val + 2) (by omega))
    have ha_inj : Function.Injective a := fun i j h => Fin.ext (by
      have := congrArg Fin.val (π.injective h); dsimp [p] at this; omega)
    have hb_inj : Function.Injective b := fun i j h => Fin.ext (by
      have := congrArg Fin.val (π.injective h); dsimp [p] at this; omega)
    have hab_disj : ∀ i j : Fin k, a i ≠ b j := fun i j h => by
      have := congrArg Fin.val (π.injective h); dsimp [p] at this; omega
    let P := mkPairingFromPerm R term a b ha_inj hb_inj hab_disj
    have hpmem : ∀ i : Fin k, ({tv (a i), tv (b i)} : Finset (Fin G.numV)) ∈ P.pairs :=
      fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    let B : Fin k → Finset (Fin G.numE) := fun i => R.route P _ (hpmem i)
    have hB_disj : ∀ i j : Fin k, i ≠ j → Disjoint (B i) (B j) := fun i j hij => by
      refine R.route_disjoint P _ (hpmem i) _ (hpmem j) fun heq => ?_
      have hmem : tv (a i) ∈ ({tv (a j), tv (b j)} : Finset (Fin G.numV)) :=
        heq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hij (ha_inj (htv_inj h1))
      · exact hab_disj i j (htv_inj h2)
    let S1 : Finset (Fin G.numV) := {tv (π (p 0 (by omega)))}
    have hS1_odd : Odd S1.card := ⟨0, by simp [S1]⟩
    let z1 : Fin G.numE → Bool :=
      flipBoolSet (canonEdgeSet G hconn σ hodd S1 hS1_odd) (fun _ => false)
    have hz1_viol : violSet G σ (boolToAssign z1) = S1 :=
      violSet_canonEdgeSet G hconn σ hodd S1 hS1_odd
    have hz1_card : (violSet G σ (boolToAssign z1)).card = 1 := by rw [hz1_viol]; simp [S1]
    have hBi_viol : ∀ i : Fin k,
        violSet G σ (boolToAssign (flipBoolSet (B i) z1)) =
          termSetOf3 tv π (p 0 (by omega)) (p (2 * i.val + 1) (by omega))
            (p (2 * i.val + 2) (by omega)) := by
      intro i
      rw [boolToAssign_flipBoolSet,
        violSet_add_parity_set G σ _ _ {tv (a i), tv (b i)} (R.route_parity P _ (hpmem i)),
        hz1_viol]
      have h0a : tv (π (p 0 (by omega))) ≠ tv (a i) := fun h => by
        have := congrArg Fin.val (π.injective (htv_inj h)); dsimp [a, p] at this; omega
      have h0b : tv (π (p 0 (by omega))) ≠ tv (b i) := fun h => by
        have := congrArg Fin.val (π.injective (htv_inj h)); dsimp [b, p] at this; omega
      ext v
      simp only [S1, termSetOf3, a, b, Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton] at h0a h0b ⊢
      by_cases h0 : v = tv (π (p 0 (by omega)))
      · subst h0; simp [h0a, h0b]
      · simp [h0]
    have hBi_card : ∀ i : Fin k, (violSet G σ (boolToAssign (flipBoolSet (B i) z1))).card = 3 :=
      fun i => by
        rw [hBi_viol i]
        exact termSetOf3_card htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
          (hp_ne _ _ (by omega))
    have h13 := one_vs_three_expectation_lb hr1 (by omega : 2 ≤ k) Fbar hz1_card B hB_disj hBi_card
    have heq_term : ∀ (i j : Fin k),
        ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z1,
          overlap Fbar (flipMultiWin (B i) w) (flipMultiWin (B j) w) =
        canonOverlap hconn hodd F
          (termSetOf3 tv π (p 0 (by omega)) (p (2 * i.val + 1) (by omega))
            (p (2 * i.val + 2) (by omega)))
          (termSetOf3 tv π (p 0 (by omega)) (p (2 * j.val + 1) (by omega))
            (p (2 * j.val + 2) (by omega)))
          (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
            (hp_ne _ _ (by omega)))
          (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
            (hp_ne _ _ (by omega))) :=
      fun i j => avg_overlap_eq_canonOverlap hconn hodd F (B i) (B j) _ _ _ _ (hBi_viol i) (hBi_viol j)
    simpa only [heq_term] using h13
  have hshift : ∀ (i j : Fin k), j ≠ i →
      (∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverlap hconn hodd F
          (termSetOf3 tv π (p 0 (by omega)) (p (2 * i.val + 1) (by omega))
            (p (2 * i.val + 2) (by omega)))
          (termSetOf3 tv π (p 0 (by omega)) (p (2 * j.val + 1) (by omega))
            (p (2 * j.val + 2) (by omega)))
          (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
            (hp_ne _ _ (by omega)))
          (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
            (hp_ne _ _ (by omega)))) =
      ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverlap hconn hodd F (stdA π) (stdB π) (hstdA_odd π) (hstdB_odd π) := by
    intro i j hji
    have hji_val : j.val ≠ i.val := fun h => hji (Fin.ext h)
    let f5 : Fin 5 → Fin (2 * k + 1) := fun q => match q.val with
      | 0 => p 0 (by omega) | 1 => p (2 * i.val + 1) (by omega) | 2 => p (2 * i.val + 2) (by omega)
      | 3 => p (2 * j.val + 1) (by omega) | _ => p (2 * j.val + 2) (by omega)
    have hf5_inj : Function.Injective f5 := by
      intro q₁ q₂ h
      have hv := congrArg Fin.val h
      fin_cases q₁ <;> fin_cases q₂ <;> simp [f5, p] at hv ⊢ <;> omega
    obtain ⟨τ, hτ⟩ := exists_perm_on_fin (by omega : 5 ≤ 2 * k + 1) f5 hf5_inj
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π => ?_
    refine canonOverlap_congr hconn hodd F ?_ ?_ _ _ _ _
    · simp only [termSetOf3, stdA, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
      have h0 : τ ⟨0, by omega⟩ = p 0 (by omega) := by simpa [f5] using hτ ⟨0, by decide⟩
      have h1 : τ ⟨1, by omega⟩ = p (2 * i.val + 1) (by omega) := by
        simpa [f5] using hτ ⟨1, by decide⟩
      have h2 : τ ⟨2, by omega⟩ = p (2 * i.val + 2) (by omega) := by
        simpa [f5] using hτ ⟨2, by decide⟩
      rw [h0, h1, h2]
    · simp only [termSetOf3, stdB, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
      have h0 : τ ⟨0, by omega⟩ = p 0 (by omega) := by simpa [f5] using hτ ⟨0, by decide⟩
      have h3 : τ ⟨3, by omega⟩ = p (2 * j.val + 1) (by omega) := by
        simpa [f5] using hτ ⟨3, by decide⟩
      have h4 : τ ⟨4, by omega⟩ = p (2 * j.val + 2) (by omega) := by
        simpa [f5] using hτ ⟨4, by decide⟩
      rw [h0, h3, h4]
  have havg_eq :
      avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverlap hconn hodd F (stdA π) (stdB π) (hstdA_odd π) (hstdB_odd π) =
      avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        ((k * (k - 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          canonOverlap hconn hodd F
            (termSetOf3 tv π (p 0 (by omega)) (p (2 * i.val + 1) (by omega))
              (p (2 * i.val + 2) (by omega)))
            (termSetOf3 tv π (p 0 (by omega)) (p (2 * j.val + 1) (by omega))
              (p (2 * j.val + 2) (by omega)))
            (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
              (hp_ne _ _ (by omega)))
            (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
              (hp_ne _ _ (by omega))) := by
    symm
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcomm :
        (∑ i : Fin k, ∑ π : Equiv.Perm (Fin (2 * k + 1)), ∑ j ∈ Finset.univ.erase i,
          canonOverlap hconn hodd F
            (termSetOf3 tv π (p 0 (by omega)) (p (2 * i.val + 1) (by omega))
              (p (2 * i.val + 2) (by omega)))
            (termSetOf3 tv π (p 0 (by omega)) (p (2 * j.val + 1) (by omega))
              (p (2 * j.val + 2) (by omega)))
            (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
              (hp_ne _ _ (by omega)))
            (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
              (hp_ne _ _ (by omega)))) =
        ((k * (k - 1) : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
          canonOverlap hconn hodd F (stdA π) (stdB π) (hstdA_odd π) (hstdB_odd π) := by
      have hperI : ∀ i : Fin k,
          (∑ π : Equiv.Perm (Fin (2 * k + 1)), ∑ j ∈ Finset.univ.erase i,
            canonOverlap hconn hodd F
              (termSetOf3 tv π (p 0 (by omega)) (p (2 * i.val + 1) (by omega))
                (p (2 * i.val + 2) (by omega)))
              (termSetOf3 tv π (p 0 (by omega)) (p (2 * j.val + 1) (by omega))
                (p (2 * j.val + 2) (by omega)))
              (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
                (hp_ne _ _ (by omega)))
              (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
                (hp_ne _ _ (by omega)))) =
          ((k - 1 : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
            canonOverlap hconn hodd F (stdA π) (stdB π) (hstdA_odd π) (hstdB_odd π) := fun i => by
        rw [Finset.sum_comm]
        have hcongr : ∀ j ∈ Finset.univ.erase i,
            (∑ π : Equiv.Perm (Fin (2 * k + 1)),
              canonOverlap hconn hodd F
                (termSetOf3 tv π (p 0 (by omega)) (p (2 * i.val + 1) (by omega))
                  (p (2 * i.val + 2) (by omega)))
                (termSetOf3 tv π (p 0 (by omega)) (p (2 * j.val + 1) (by omega))
                  (p (2 * j.val + 2) (by omega)))
                (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
                  (hp_ne _ _ (by omega)))
                (termSetOf3_odd htv_inj π (hp_ne _ _ (by omega)) (hp_ne _ _ (by omega))
                  (hp_ne _ _ (by omega)))) =
            ∑ π : Equiv.Perm (Fin (2 * k + 1)),
              canonOverlap hconn hodd F (stdA π) (stdB π) (hstdA_odd π) (hstdB_odd π) :=
          fun j hj => hshift i j (Finset.mem_erase.mp hj).1
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun i _ => hperI i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]; push_cast; rfl
    rw [hcomm]
    have hkpos : ((k * (k - 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega)))
    field_simp [hkpos, ne_of_gt havgCard_pos]
  calc avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverlap hconn hodd F (stdA π) (stdB π) (hstdA_odd π) (hstdB_odd π)
      = avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)), _ := havg_eq
    _ ≤ avgCard⁻¹ * ∑ _π : Equiv.Perm (Fin (2 * k + 1)),
          3072 * Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hperPi π) (by positivity)
    _ = 3072 * Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (ne_of_gt havgCard_pos), one_mul]

private def termIdx7 {k : ℕ} (hk : 3 ≤ k) (i j : Fin (k - 1)) : Fin 7 → Fin (2 * k + 1) :=
  fun q => match q.val with
    | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨2, by omega⟩
    | 3 => ⟨2 * i.val + 3, by omega⟩ | 4 => ⟨2 * i.val + 4, by omega⟩
    | 5 => ⟨2 * j.val + 3, by omega⟩ | _ => ⟨2 * j.val + 4, by omega⟩

private theorem termIdx7_inj {k : ℕ} (hk : 3 ≤ k) {i j : Fin (k - 1)} (hji : j ≠ i) :
    Function.Injective (termIdx7 hk i j) := by
  intro q₁ q₂ h
  have hji_val : j.val ≠ i.val := fun heq => hji (Fin.ext heq)
  have hv := congrArg Fin.val h
  fin_cases q₁ <;> fin_cases q₂ <;> simp [termIdx7] at hv ⊢ <;> omega

private theorem thm3_overflow_perPi {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ)
    {k : ℕ} (hk : 3 ≤ k) (R : KRoutable G k)
    (term : Fin (2 * k + 1) ≃ {v : Fin G.numV // v ∈ R.terminals})
    {r : ℕ} (hr1 : 1 ≤ r) (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    (π : Equiv.Perm (Fin (2 * k + 1))) :
    (((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i,
      (if hji : j ≠ i then
        canonOverflow hconn hodd F (termStdA hk (fun idx => (term idx).1) π)
          (termSetOf7 (fun idx => (term idx).1) π (termIdx7 hk i j))
          (termStdA_odd hk (fun _ _ h => term.injective (Subtype.ext h)) π)
          (termSetOf7_odd (fun _ _ h => term.injective (Subtype.ext h)) π (termIdx7_inj hk hji))
      else 0) ≤
    9216 * Real.sqrt (2 * log2 (r : ℝ) / (((k - 1) / 2 : ℕ) : ℝ)) := by
  classical
  let tv : Fin (2 * k + 1) → Fin G.numV := fun idx => (term idx).1
  have htv_inj : Function.Injective tv := fun _ _ h => term.injective (Subtype.ext h)
  let stdA := termStdA hk tv; let Fbar := smoothNonnegFactor F
  have hstdA_odd : Odd (stdA π).card := termStdA_odd hk htv_inj π
  let a : Fin (k - 1) → Fin (2 * k + 1) := fun i => π ⟨2 * i.val + 3, by omega⟩
  let b : Fin (k - 1) → Fin (2 * k + 1) := fun i => π ⟨2 * i.val + 4, by omega⟩
  have ha_inj : Function.Injective a := fun i j h => Fin.ext (by
    have := congrArg Fin.val (π.injective h); dsimp at this; omega)
  have hb_inj : Function.Injective b := fun i j h => Fin.ext (by
    have := congrArg Fin.val (π.injective h); dsimp at this; omega)
  have hab_disj : ∀ i j : Fin (k - 1), a i ≠ b j := fun i j h => by
    have := congrArg Fin.val (π.injective h); dsimp at this; omega
  let P := mkPairingFromPerm R term a b ha_inj hb_inj hab_disj
  have hpmem : ∀ i : Fin (k - 1), ({tv (a i), tv (b i)} : Finset (Fin G.numV)) ∈ P.pairs :=
    fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let B : Fin (k - 1) → Finset (Fin G.numE) := fun i => R.route P _ (hpmem i)
  have hB_disj : ∀ i j : Fin (k - 1), i ≠ j → Disjoint (B i) (B j) := fun i j hij => by
    refine R.route_disjoint P _ (hpmem i) _ (hpmem j) fun heq => ?_
    have hmem : tv (a i) ∈ ({tv (a j), tv (b j)} : Finset (Fin G.numV)) :=
      heq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hij (ha_inj (htv_inj h1))
    · exact hab_disj i j (htv_inj h2)
  let z3 : Fin G.numE → Bool :=
    flipBoolSet (canonEdgeSet G hconn σ hodd (stdA π) hstdA_odd) (fun _ => false)
  have hz3_viol : violSet G σ (boolToAssign z3) = stdA π :=
    violSet_canonEdgeSet G hconn σ hodd (stdA π) hstdA_odd
  have hz3_card : (violSet G σ (boolToAssign z3)).card = 3 := by
    rw [hz3_viol]
    exact termSetOf3_card htv_inj π (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
  have h37 := three_vs_seven_expectation_lb hr1 hk Fbar hz3_card B hB_disj
  have hBij_viol : ∀ (i j : Fin (k - 1)), j ≠ i →
      violSet G σ (boolToAssign (flipBoolSet (B i ∪ B j) z3)) =
        termSetOf7 tv π (termIdx7 hk i j) := by
    intro i j hji
    have hdij : Disjoint (B i) (B j) := hB_disj i j (Ne.symm hji)
    have hind_u : edgeIndicator (B i ∪ B j) = edgeIndicator (B i) + edgeIndicator (B j) := by
      funext e; simp only [edgeIndicator, Pi.add_apply, Finset.mem_union]
      by_cases h1 : e ∈ B i
      · simp [h1, Finset.disjoint_left.mp hdij h1]
      · by_cases h2 : e ∈ B j <;> simp [h1, h2]
    have hpar_u : ∀ v : Fin G.numV,
        vertexParity G (edgeIndicator (B i ∪ B j)) v =
          if v ∈ ({tv (a i), tv (b i), tv (a j), tv (b j)} : Finset (Fin G.numV)) then 1 else 0 := by
      intro v
      rw [hind_u, vertexParity_add, R.route_parity P _ (hpmem i) v, R.route_parity P _ (hpmem j) v]
      have hdisj_v : Disjoint ({tv (a i), tv (b i)} : Finset (Fin G.numV))
          ({tv (a j), tv (b j)} : Finset (Fin G.numV)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hji (ha_inj (htv_inj h)).symm
        · exact hab_disj i j (htv_inj h)
        · exact hab_disj j i (htv_inj h.symm)
        · exact hji (hb_inj (htv_inj h)).symm
      by_cases h1 : v ∈ ({tv (a i), tv (b i)} : Finset (Fin G.numV))
      · have h2 := Finset.disjoint_left.mp hdisj_v h1
        have hmem : v ∈ ({tv (a i), tv (b i), tv (a j), tv (b j)} : Finset (Fin G.numV)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢; tauto
        simp [h1, h2, hmem]
      · by_cases h2 : v ∈ ({tv (a j), tv (b j)} : Finset (Fin G.numV))
        · have hmem : v ∈ ({tv (a i), tv (b i), tv (a j), tv (b j)} : Finset (Fin G.numV)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢; tauto
          simp [h1, h2, hmem]
        · have hmem : v ∉ ({tv (a i), tv (b i), tv (a j), tv (b j)} : Finset (Fin G.numV)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢; tauto
          simp [h1, h2, hmem]
    rw [boolToAssign_flipBoolSet, violSet_add_parity_set G σ _ _ _ hpar_u, hz3_viol]
    have hdisj34 :
        Disjoint (stdA π) ({tv (a i), tv (b i), tv (a j), tv (b j)} : Finset (Fin G.numV)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [stdA, termSetOf3, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h | h <;>
        · have := congrArg Fin.val (π.injective (htv_inj h)); dsimp [a, b] at this; omega
    have hsd_eq : symmDiff (stdA π) ({tv (a i), tv (b i), tv (a j), tv (b j)} : Finset _) =
        stdA π ∪ {tv (a i), tv (b i), tv (a j), tv (b j)} := by
      ext v; simp only [Finset.mem_symmDiff, Finset.mem_union]
      exact ⟨fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1),
        fun h => h.elim (fun h1 => Or.inl ⟨h1, Finset.disjoint_left.mp hdisj34 h1⟩)
          (fun h2 => Or.inr ⟨h2, Finset.disjoint_right.mp hdisj34 h2⟩)⟩
    rw [hsd_eq]; ext v
    simp only [Finset.mem_union, stdA, termSetOf3, termSetOf7, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl⟩
      · exact ⟨⟨4, by decide⟩, rfl⟩
      · exact ⟨⟨5, by decide⟩, rfl⟩
      · exact ⟨⟨6, by decide⟩, rfl⟩
    · rintro ⟨q, rfl⟩; fin_cases q <;> simp [termIdx7, a, b]
  have hcongr :
      (∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i,
        ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z3,
          overflow Fbar w (flipMultiWin (B i ∪ B j) w)) =
      ∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i,
        if hji : j ≠ i then
          canonOverflow hconn hodd F (stdA π) (termSetOf7 tv π (termIdx7 hk i j)) hstdA_odd
            (termSetOf7_odd htv_inj π (termIdx7_inj hk hji))
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    split_ifs
    exact avg_overflow_eq_canonOverflow hconn hodd F (B i ∪ B j) _ _ _ _ hz3_viol (hBij_viol i j hji)
  rw [← hcongr]; exact h37

-- Step 2 helper for Theorem 3: `3-vs-7` bound on the `π`-average of `canonOverflow`.
private theorem thm3_overflow_std_le {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ)
    {k : ℕ} (hk : 3 ≤ k) (R : KRoutable G k)
    (term : Fin (2 * k + 1) ≃ {v : Fin G.numV // v ∈ R.terminals})
    {r : ℕ} (hr1 : 1 ≤ r) (F : NonnegMatFactor (tseitinGadgetSlack G σ) r) :
    ((Fintype.card (Equiv.Perm (Fin (2 * k + 1))) : ℝ))⁻¹ *
      ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverflow hconn hodd F
          (termStdA hk (fun idx => (term idx).1) π)
          (termStd7 hk (fun idx => (term idx).1) π)
          (termStdA_odd hk (fun _ _ h => term.injective (Subtype.ext h)) π)
          (termStd7_odd hk (fun _ _ h => term.injective (Subtype.ext h)) π) ≤
    9216 * Real.sqrt (2 * log2 (r : ℝ) / (((k - 1) / 2 : ℕ) : ℝ)) := by
  classical
  let tv : Fin (2 * k + 1) → Fin G.numV := fun idx => (term idx).1
  have htv_inj : Function.Injective tv := fun _ _ h => term.injective (Subtype.ext h)
  let stdA := termStdA hk tv; let std7 := termStd7 hk tv
  let hstdA_odd := fun π => termStdA_odd hk htv_inj π
  let hstd7_odd := fun π => termStd7_odd hk htv_inj π
  let avgCard : ℝ := (Fintype.card (Equiv.Perm (Fin (2 * k + 1))) : ℝ)
  have havgCard_pos : 0 < avgCard := Nat.cast_pos.mpr Fintype.card_pos
  have hshift : ∀ (i j : Fin (k - 1)) (hji : j ≠ i),
      (∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverflow hconn hodd F (stdA π) (termSetOf7 tv π (termIdx7 hk i j)) (hstdA_odd π)
          (termSetOf7_odd htv_inj π (termIdx7_inj hk hji))) =
      ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverflow hconn hodd F (stdA π) (std7 π) (hstdA_odd π) (hstd7_odd π) := by
    intro i j hji
    obtain ⟨τ, hτ⟩ := exists_perm_on_fin (by omega : 7 ≤ 2 * k + 1)
      (termIdx7 hk i j) (termIdx7_inj hk hji)
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π => ?_
    refine canonOverflow_congr hconn hodd F ?_ ?_ _ _ _ _
    · simp only [stdA, termSetOf3, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
      have h0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simpa [termIdx7] using hτ ⟨0, by decide⟩
      have h1 : τ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by simpa [termIdx7] using hτ ⟨1, by decide⟩
      have h2 : τ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by simpa [termIdx7] using hτ ⟨2, by decide⟩
      rw [h0, h1, h2]
    · exact Finset.image_congr fun q _ => by
        change tv (π (termIdx7 hk i j q)) = tv (π (τ ⟨q.val, by omega⟩)); rw [hτ q]
  have havg_eq :
      avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverflow hconn hodd F (stdA π) (std7 π) (hstdA_odd π) (hstd7_odd π) =
      avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        (((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i,
          if hji : j ≠ i then
            canonOverflow hconn hodd F (stdA π) (termSetOf7 tv π (termIdx7 hk i j)) (hstdA_odd π)
              (termSetOf7_odd htv_inj π (termIdx7_inj hk hji))
          else 0 := by
    symm; rw [← Finset.mul_sum, Finset.sum_comm]
    have hcomm :
        (∑ i : Fin (k - 1), ∑ π : Equiv.Perm (Fin (2 * k + 1)), ∑ j ∈ Finset.univ.erase i,
          if hji : j ≠ i then
            canonOverflow hconn hodd F (stdA π) (termSetOf7 tv π (termIdx7 hk i j)) (hstdA_odd π)
              (termSetOf7_odd htv_inj π (termIdx7_inj hk hji))
          else 0) =
        (((k - 1) * (k - 2) : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
          canonOverflow hconn hodd F (stdA π) (std7 π) (hstdA_odd π) (hstd7_odd π) := by
      have hperI : ∀ i : Fin (k - 1),
          (∑ π : Equiv.Perm (Fin (2 * k + 1)), ∑ j ∈ Finset.univ.erase i,
            if hji : j ≠ i then
              canonOverflow hconn hodd F (stdA π) (termSetOf7 tv π (termIdx7 hk i j)) (hstdA_odd π)
                (termSetOf7_odd htv_inj π (termIdx7_inj hk hji))
            else 0) =
          ((k - 2 : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
            canonOverflow hconn hodd F (stdA π) (std7 π) (hstdA_odd π) (hstd7_odd π) := fun i => by
        rw [Finset.sum_comm]
        have hcongr : ∀ j ∈ Finset.univ.erase i,
            (∑ π : Equiv.Perm (Fin (2 * k + 1)),
              if hji : j ≠ i then
                canonOverflow hconn hodd F (stdA π) (termSetOf7 tv π (termIdx7 hk i j))
                  (hstdA_odd π) (termSetOf7_odd htv_inj π (termIdx7_inj hk hji))
              else 0) =
            ∑ π : Equiv.Perm (Fin (2 * k + 1)),
              canonOverflow hconn hodd F (stdA π) (std7 π) (hstdA_odd π) (hstd7_odd π) :=
          fun j hj => by
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            rw [← hshift i j hji]; refine Finset.sum_congr rfl fun π _ => ?_; split_ifs; rfl
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, show k - 1 - 1 = k - 2 by omega]
      rw [Finset.sum_congr rfl fun i _ => hperI i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]; push_cast; rfl
    rw [hcomm]
    have hkpos : (((k - 1) * (k - 2) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega)))
    field_simp [hkpos, ne_of_gt havgCard_pos]
  calc avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverflow hconn hodd F (stdA π) (std7 π) (hstdA_odd π) (hstd7_odd π)
      = avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)), _ := havg_eq
    _ ≤ avgCard⁻¹ * ∑ _π : Equiv.Perm (Fin (2 * k + 1)),
          9216 * Real.sqrt (2 * log2 (r : ℝ) / (((k - 1) / 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun π _ => thm3_overflow_perPi hconn hodd hk R term hr1 F π)
          (by positivity)
    _ = 9216 * Real.sqrt (2 * log2 (r : ℝ) / (((k - 1) / 2 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (ne_of_gt havgCard_pos), one_mul]

-- Step 3–5 helper for Theorem 3: Fano 7-line budget averaged over all `π`.
private theorem thm3_fano_budget_avg {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ)
    {k : ℕ} (hk : 3 ≤ k) (R : KRoutable G k)
    (term : Fin (2 * k + 1) ≃ {v : Fin G.numV // v ∈ R.terminals})
    {r : ℕ} (F : NonnegMatFactor (tseitinGadgetSlack G σ) r) :
    (8 : ℝ) ≤
      7 * (((Fintype.card (Equiv.Perm (Fin (2 * k + 1))) : ℝ))⁻¹ *
            ∑ π : Equiv.Perm (Fin (2 * k + 1)),
              canonOverflow hconn hodd F
                (termStdA hk (fun idx => (term idx).1) π)
                (termStd7 hk (fun idx => (term idx).1) π)
                (termStdA_odd hk (fun _ _ h => term.injective (Subtype.ext h)) π)
                (termStd7_odd hk (fun _ _ h => term.injective (Subtype.ext h)) π)) +
      21 * (((Fintype.card (Equiv.Perm (Fin (2 * k + 1))) : ℝ))⁻¹ *
            ∑ π : Equiv.Perm (Fin (2 * k + 1)),
              canonOverlap hconn hodd F
                (termStdA hk (fun idx => (term idx).1) π)
                (termStdB hk (fun idx => (term idx).1) π)
                (termStdA_odd hk (fun _ _ h => term.injective (Subtype.ext h)) π)
                (termStdB_odd hk (fun _ _ h => term.injective (Subtype.ext h)) π)) := by
  classical
  let tv : Fin (2 * k + 1) → Fin G.numV := fun idx => (term idx).1
  have htv_inj : Function.Injective tv := fun _ _ h => term.injective (Subtype.ext h)
  let stdA := termStdA hk tv
  let stdB := termStdB hk tv
  let std7 := termStd7 hk tv
  let avgCard : ℝ := (Fintype.card (Equiv.Perm (Fin (2 * k + 1))) : ℝ)
  let Fbar := smoothNonnegFactor F
  have havgCard_pos : 0 < avgCard := Nat.cast_pos.mpr Fintype.card_pos
  let hstdA_odd := fun π => termStdA_odd hk htv_inj π
  let hstdB_odd := fun π => termStdB_odd hk htv_inj π
  let hstd7_odd := fun π => termStd7_odd hk htv_inj π
  let fanoSet (π : Equiv.Perm (Fin (2 * k + 1))) (ℓ : Fin 7) : Finset (Fin G.numV) :=
    (fanoLine ℓ).image fun q : Fin 7 => tv (π ⟨q.val, by omega⟩)
  have hfanoSet_card : ∀ π ℓ, (fanoSet π ℓ).card = 3 := fun π ℓ => by
    rw [Finset.card_image_of_injective _
        (fun q₁ q₂ h => Fin.ext (by simpa using congrArg Fin.val (π.injective (htv_inj h)))),
      fano_verified.1 ℓ]
  have hfanoSet_odd : ∀ π ℓ, Odd (fanoSet π ℓ).card := fun π ℓ => ⟨1, by rw [hfanoSet_card]; rfl⟩
  have hfano_pi : ∀ π : Equiv.Perm (Fin (2 * k + 1)),
      (8 : ℝ) ≤
        (∑ ℓ : Fin 7, canonOverflow hconn hodd F (fanoSet π ℓ) (std7 π)
          (hfanoSet_odd π ℓ) (hstd7_odd π)) +
        ∑ ℓ : Fin 7, ∑ ℓ' ∈ Finset.univ.filter (fun x : Fin 7 => ℓ < x),
          canonOverlap hconn hodd F (fanoSet π ℓ) (fanoSet π ℓ')
            (hfanoSet_odd π ℓ) (hfanoSet_odd π ℓ') := by
    intro π
    have hperW : ∀ w : MultiWindow G.numE (fun _ => false),
        (8 : ℝ) ≤
          (∑ ℓ : Fin 7, overflow Fbar
            (flipMultiWin (canonEdgeSet G hconn σ hodd (fanoSet π ℓ) (hfanoSet_odd π ℓ)) w)
            (flipMultiWin (canonEdgeSet G hconn σ hodd (std7 π) (hstd7_odd π)) w)) +
          ∑ ℓ : Fin 7, ∑ ℓ' ∈ Finset.univ.filter (fun x : Fin 7 => ℓ < x),
            overlap Fbar
              (flipMultiWin (canonEdgeSet G hconn σ hodd (fanoSet π ℓ) (hfanoSet_odd π ℓ)) w)
              (flipMultiWin (canonEdgeSet G hconn σ hodd (fanoSet π ℓ') (hfanoSet_odd π ℓ')) w) := by
      intro w
      let a (t : Fin r) (ℓ : Fin 7) : ℝ :=
        rectWeight Fbar
          (flipMultiWin (canonEdgeSet G hconn σ hodd (fanoSet π ℓ) (hfanoSet_odd π ℓ)) w) t
      let b (t : Fin r) : ℝ :=
        rectWeight Fbar (flipMultiWin (canonEdgeSet G hconn σ hodd (std7 π) (hstd7_odd π)) w) t
      have hsum_a : ∀ ℓ : Fin 7, ∑ t : Fin r, a t ℓ = 2 := fun ℓ => by
        dsimp only [a]; rw [sum_rectWeight_eq_viol_sub_one, violSet_canonEdgeSet, hfanoSet_card]
        norm_num
      have hsum_b : ∑ t : Fin r, b t = 6 := by
        dsimp only [b]
        rw [sum_rectWeight_eq_viol_sub_one, violSet_canonEdgeSet,
          termSetOf7_card htv_inj π (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
        norm_num
      have hLHS : ∑ t : Fin r, ((∑ ℓ : Fin 7, a t ℓ) - b t) = 8 := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm]
        simp_rw [hsum_a]
        rw [hsum_b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      have hpt : ∀ t : Fin r, ((∑ ℓ : Fin 7, a t ℓ) - b t) ≤
          (∑ ℓ : Fin 7, max (a t ℓ - b t) 0) +
          ∑ ℓ : Fin 7, ∑ ℓ' ∈ Finset.univ.filter (fun x : Fin 7 => ℓ < x), min (a t ℓ) (a t ℓ') :=
        fun t => fano_pointwise_budget (a t) (fun _ => rectWeight_nonneg _ _ _) (rectWeight_nonneg _ _ _)
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) fun t _ => hpt t
      rw [hLHS, Finset.sum_add_distrib, Finset.sum_comm] at hsum
      have hcomm2 :
          (∑ t : Fin r, ∑ ℓ : Fin 7, ∑ ℓ' ∈ Finset.univ.filter (fun x : Fin 7 => ℓ < x),
            min (a t ℓ) (a t ℓ')) =
          ∑ ℓ : Fin 7, ∑ ℓ' ∈ Finset.univ.filter (fun x : Fin 7 => ℓ < x),
            ∑ t : Fin r, min (a t ℓ) (a t ℓ') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_comm
      rw [hcomm2] at hsum
      exact hsum
    have havgW := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (MultiWindow G.numE (fun _ => false))))
        fun w _ => hperW w)
      (by positivity : (0 : ℝ) ≤ ((96 : ℝ) ^ G.numE)⁻¹)
    rw [Finset.sum_const, Finset.card_univ, card_multiWindow, nsmul_eq_mul] at havgW
    push_cast at havgW
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at havgW
    have hRHS_eq :
        ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE (fun _ => false),
          ((∑ ℓ : Fin 7, overflow Fbar
              (flipMultiWin (canonEdgeSet G hconn σ hodd (fanoSet π ℓ) (hfanoSet_odd π ℓ)) w)
              (flipMultiWin (canonEdgeSet G hconn σ hodd (std7 π) (hstd7_odd π)) w)) +
            ∑ ℓ : Fin 7, ∑ ℓ' ∈ Finset.univ.filter (fun x : Fin 7 => ℓ < x),
              overlap Fbar
                (flipMultiWin (canonEdgeSet G hconn σ hodd (fanoSet π ℓ) (hfanoSet_odd π ℓ)) w)
                (flipMultiWin (canonEdgeSet G hconn σ hodd (fanoSet π ℓ') (hfanoSet_odd π ℓ')) w)) =
        (∑ ℓ : Fin 7, canonOverflow hconn hodd F (fanoSet π ℓ) (std7 π)
          (hfanoSet_odd π ℓ) (hstd7_odd π)) +
        ∑ ℓ : Fin 7, ∑ ℓ' ∈ Finset.univ.filter (fun x : Fin 7 => ℓ < x),
          canonOverlap hconn hodd F (fanoSet π ℓ) (fanoSet π ℓ')
            (hfanoSet_odd π ℓ) (hfanoSet_odd π ℓ') := by
      rw [Finset.sum_add_distrib, mul_add]
      congr 1
      · rw [Finset.sum_comm, Finset.mul_sum]; rfl
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]; rfl
    linarith
  have hfano_of_eq : ∀ ℓ : Fin 7,
      (∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverflow hconn hodd F (fanoSet π ℓ) (std7 π) (hfanoSet_odd π ℓ) (hstd7_odd π)) =
      ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverflow hconn hodd F (stdA π) (std7 π) (hstdA_odd π) (hstd7_odd π) := by
    intro ℓ
    let f7 : Fin 7 → Fin (2 * k + 1) := fun i => ⟨(fanoOrder ℓ i).val, by omega⟩
    have hf7_inj : Function.Injective f7 := fun i j h =>
      fano_verified.2.2.1 ℓ (Fin.ext (by simpa using congrArg Fin.val h))
    obtain ⟨τ, hτ⟩ := exists_perm_on_fin (by omega : 7 ≤ 2 * k + 1) f7 hf7_inj
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π => ?_
    refine canonOverflow_congr hconn hodd F ?_ ?_ _ _ _ _
    · simp only [fanoSet, stdA, termSetOf3, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
      rw [← fano_verified.2.2.2 ℓ]
      have h0 : τ ⟨0, by omega⟩ = ⟨(fanoOrder ℓ 0).val, by omega⟩ := by
        simpa [f7] using hτ ⟨0, by decide⟩
      have h1 : τ ⟨1, by omega⟩ = ⟨(fanoOrder ℓ 1).val, by omega⟩ := by
        simpa [f7] using hτ ⟨1, by decide⟩
      have h2 : τ ⟨2, by omega⟩ = ⟨(fanoOrder ℓ 2).val, by omega⟩ := by
        simpa [f7] using hτ ⟨2, by decide⟩
      ext v; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨q, rfl | rfl | rfl, rfl⟩
        · exact Or.inl (by rw [h0])
        · exact Or.inr (Or.inl (by rw [h1]))
        · exact Or.inr (Or.inr (by rw [h2]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨fanoOrder ℓ 0, Or.inl rfl, by rw [h0]⟩
        · exact ⟨fanoOrder ℓ 1, Or.inr (Or.inl rfl), by rw [h1]⟩
        · exact ⟨fanoOrder ℓ 2, Or.inr (Or.inr rfl), by rw [h2]⟩
    · simp only [std7, termSetOf7, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
      have hsurj : Function.Surjective (fanoOrder ℓ) :=
        ((Fintype.bijective_iff_injective_and_card (fanoOrder ℓ)).mpr
          ⟨fano_verified.2.2.1 ℓ, rfl⟩).2
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨j, rfl⟩ := hsurj q
        refine ⟨j, ?_⟩; have hj := hτ j; dsimp [f7] at hj; rw [hj]
      · rintro ⟨j, rfl⟩
        refine ⟨fanoOrder ℓ j, ?_⟩; have hj := hτ j; dsimp [f7] at hj; rw [hj]
  have hfano_ov_eq : ∀ (ℓ ℓ' : Fin 7), ℓ ≠ ℓ' →
      (∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverlap hconn hodd F (fanoSet π ℓ) (fanoSet π ℓ')
          (hfanoSet_odd π ℓ) (hfanoSet_odd π ℓ')) =
      ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        canonOverlap hconn hodd F (stdA π) (stdB π) (hstdA_odd π) (hstdB_odd π) := by
    intro ℓ ℓ' hne
    have hinter := fano_verified.2.1 ℓ ℓ' hne
    obtain ⟨c0, hc0_eq⟩ := Finset.card_eq_one.mp hinter
    have hc0_in : c0 ∈ fanoLine ℓ ∩ fanoLine ℓ' := hc0_eq ▸ Finset.mem_singleton_self c0
    have hc0_1 : c0 ∈ fanoLine ℓ := (Finset.mem_inter.mp hc0_in).1
    have hc0_2 : c0 ∈ fanoLine ℓ' := (Finset.mem_inter.mp hc0_in).2
    have hrem1 : ((fanoLine ℓ).erase c0).card = 2 := by
      rw [Finset.card_erase_of_mem hc0_1, fano_verified.1 ℓ]
    have hrem2 : ((fanoLine ℓ').erase c0).card = 2 := by
      rw [Finset.card_erase_of_mem hc0_2, fano_verified.1 ℓ']
    obtain ⟨a1, a2, ha12, hrem1_eq⟩ := Finset.card_eq_two.mp hrem1
    obtain ⟨b1, b2, hb12, hrem2_eq⟩ := Finset.card_eq_two.mp hrem2
    have ha1_ne : a1 ≠ c0 := (Finset.mem_erase.mp (hrem1_eq ▸ Finset.mem_insert_self a1 {a2})).1
    have ha2_ne : a2 ≠ c0 :=
      (Finset.mem_erase.mp (hrem1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2))).1
    have hb1_ne : b1 ≠ c0 := (Finset.mem_erase.mp (hrem2_eq ▸ Finset.mem_insert_self b1 {b2})).1
    have hb2_ne : b2 ≠ c0 :=
      (Finset.mem_erase.mp (hrem2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))).1
    have hdisj_ab : ∀ x ∈ ({a1, a2} : Finset (Fin 7)), ∀ y ∈ ({b1, b2} : Finset (Fin 7)), x ≠ y := by
      intro x hx y hy hxy; subst hxy
      have hx1 : x ∈ (fanoLine ℓ).erase c0 := hrem1_eq ▸ hx
      have hx2 : x ∈ (fanoLine ℓ').erase c0 := hrem2_eq ▸ hy
      have hxin : x ∈ fanoLine ℓ ∩ fanoLine ℓ' :=
        Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1).2, (Finset.mem_erase.mp hx2).2⟩
      rw [hc0_eq, Finset.mem_singleton] at hxin
      exact (Finset.mem_erase.mp hx1).1 hxin
    let f5 : Fin 5 → Fin (2 * k + 1) := fun q => match q.val with
      | 0 => ⟨c0.val, by omega⟩ | 1 => ⟨a1.val, by omega⟩ | 2 => ⟨a2.val, by omega⟩
      | 3 => ⟨b1.val, by omega⟩ | _ => ⟨b2.val, by omega⟩
    have hf5_inj : Function.Injective f5 := by
      intro q₁ q₂ h
      have hfin : ∀ {x y : Fin 7},
          (⟨x.val, by omega⟩ : Fin (2 * k + 1)) = ⟨y.val, by omega⟩ → x = y :=
        fun h' => Fin.ext (by simpa using congrArg Fin.val h')
      fin_cases q₁ <;> fin_cases q₂ <;> simp only [f5] at h ⊢
      all_goals first
        | rfl | exact absurd (hfin h) ha1_ne.symm | exact absurd (hfin h) ha2_ne.symm
        | exact absurd (hfin h) hb1_ne.symm | exact absurd (hfin h) hb2_ne.symm
        | exact absurd (hfin h) ha1_ne | exact absurd (hfin h) ha2_ne
        | exact absurd (hfin h) hb1_ne | exact absurd (hfin h) hb2_ne
        | exact absurd (hfin h) ha12 | exact absurd (hfin h) ha12.symm
        | exact absurd (hfin h) hb12 | exact absurd (hfin h) hb12.symm
        | exact absurd (hfin h) (hdisj_ab a1 (by simp) b1 (by simp))
        | exact absurd (hfin h) (hdisj_ab a1 (by simp) b2 (by simp))
        | exact absurd (hfin h) (hdisj_ab a2 (by simp) b1 (by simp))
        | exact absurd (hfin h) (hdisj_ab a2 (by simp) b2 (by simp))
        | exact absurd (hfin h).symm (hdisj_ab a1 (by simp) b1 (by simp))
        | exact absurd (hfin h).symm (hdisj_ab a1 (by simp) b2 (by simp))
        | exact absurd (hfin h).symm (hdisj_ab a2 (by simp) b1 (by simp))
        | exact absurd (hfin h).symm (hdisj_ab a2 (by simp) b2 (by simp))
    obtain ⟨τ, hτ⟩ := exists_perm_on_fin (by omega : 5 ≤ 2 * k + 1) f5 hf5_inj
    have hL1 : fanoLine ℓ = {c0, a1, a2} := by
      rw [← Finset.insert_erase hc0_1, hrem1_eq]
    have hL2 : fanoLine ℓ' = {c0, b1, b2} := by
      rw [← Finset.insert_erase hc0_2, hrem2_eq]
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π => ?_
    refine canonOverlap_congr hconn hodd F ?_ ?_ _ _ _ _
    · simp only [fanoSet, hL1, stdA, termSetOf3, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
      have h0 : τ ⟨0, by omega⟩ = ⟨c0.val, by omega⟩ := by simpa [f5] using hτ ⟨0, by decide⟩
      have h1 : τ ⟨1, by omega⟩ = ⟨a1.val, by omega⟩ := by simpa [f5] using hτ ⟨1, by decide⟩
      have h2 : τ ⟨2, by omega⟩ = ⟨a2.val, by omega⟩ := by simpa [f5] using hτ ⟨2, by decide⟩
      ext v; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨q, rfl | rfl | rfl, rfl⟩
        · exact Or.inl (by rw [h0])
        · exact Or.inr (Or.inl (by rw [h1]))
        · exact Or.inr (Or.inr (by rw [h2]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨c0, Or.inl rfl, by rw [h0]⟩
        · exact ⟨a1, Or.inr (Or.inl rfl), by rw [h1]⟩
        · exact ⟨a2, Or.inr (Or.inr rfl), by rw [h2]⟩
    · simp only [fanoSet, hL2, stdB, termSetOf3, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
      have h0 : τ ⟨0, by omega⟩ = ⟨c0.val, by omega⟩ := by simpa [f5] using hτ ⟨0, by decide⟩
      have h3 : τ ⟨3, by omega⟩ = ⟨b1.val, by omega⟩ := by simpa [f5] using hτ ⟨3, by decide⟩
      have h4 : τ ⟨4, by omega⟩ = ⟨b2.val, by omega⟩ := by simpa [f5] using hτ ⟨4, by decide⟩
      ext v; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨q, rfl | rfl | rfl, rfl⟩
        · exact Or.inl (by rw [h0])
        · exact Or.inr (Or.inl (by rw [h3]))
        · exact Or.inr (Or.inr (by rw [h4]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨c0, Or.inl rfl, by rw [h0]⟩
        · exact ⟨b1, Or.inr (Or.inl rfl), by rw [h3]⟩
        · exact ⟨b2, Or.inr (Or.inr rfl), by rw [h4]⟩
  have havg := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin (2 * k + 1)))))
      fun π _ => hfano_pi π)
    (by positivity : (0 : ℝ) ≤ avgCard⁻¹)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (ne_of_gt havgCard_pos), one_mul] at havg
  have hsplit :
      avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
        ((∑ ℓ : Fin 7, canonOverflow hconn hodd F (fanoSet π ℓ) (std7 π)
            (hfanoSet_odd π ℓ) (hstd7_odd π)) +
          ∑ ℓ : Fin 7, ∑ ℓ' ∈ Finset.univ.filter (fun x : Fin 7 => ℓ < x),
            canonOverlap hconn hodd F (fanoSet π ℓ) (fanoSet π ℓ')
              (hfanoSet_odd π ℓ) (hfanoSet_odd π ℓ')) =
      7 * (avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
            canonOverflow hconn hodd F (stdA π) (std7 π) (hstdA_odd π) (hstd7_odd π)) +
      21 * (avgCard⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 1)),
            canonOverlap hconn hodd F (stdA π) (stdB π) (hstdA_odd π) (hstdB_odd π)) := by
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [Finset.sum_comm]
      simp_rw [hfano_of_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · rw [Finset.sum_comm]
      have hperL : ∀ ℓ : Fin 7,
          (∑ π : Equiv.Perm (Fin (2 * k + 1)),
            ∑ ℓ' ∈ Finset.univ.filter (fun x : Fin 7 => ℓ < x),
              canonOverlap hconn hodd F (fanoSet π ℓ) (fanoSet π ℓ')
                (hfanoSet_odd π ℓ) (hfanoSet_odd π ℓ')) =
          ((Finset.univ.filter (fun x : Fin 7 => ℓ < x)).card : ℝ) *
            ∑ π : Equiv.Perm (Fin (2 * k + 1)),
              canonOverlap hconn hodd F (stdA π) (stdB π) (hstdA_odd π) (hstdB_odd π) := fun ℓ => by
        rw [Finset.sum_comm]
        have hcongr : ∀ ℓ' ∈ Finset.univ.filter (fun x : Fin 7 => ℓ < x),
            (∑ π : Equiv.Perm (Fin (2 * k + 1)),
              canonOverlap hconn hodd F (fanoSet π ℓ) (fanoSet π ℓ')
                (hfanoSet_odd π ℓ) (hfanoSet_odd π ℓ')) =
            ∑ π : Equiv.Perm (Fin (2 * k + 1)),
              canonOverlap hconn hodd F (stdA π) (stdB π) (hstdA_odd π) (hstdB_odd π) :=
          fun ℓ' hℓ' => hfano_ov_eq ℓ ℓ' (ne_of_lt (Finset.mem_filter.mp hℓ').2)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun ℓ _ => hperL ℓ, ← Finset.sum_mul]
      have h21 :
          (∑ ℓ : Fin 7, ((Finset.univ.filter (fun x : Fin 7 => ℓ < x)).card : ℝ)) = 21 := by
        have hnat : (∑ ℓ : Fin 7, (Finset.univ.filter (fun x : Fin 7 => ℓ < x)).card) = 21 := by
          decide
        exact_mod_cast hnat
      rw [h21]; ring
  linarith

/-- **GJW16 Theorem 3 (`gjw16_theorem3_tseitin_nonneg_rank_lb`, Non-Asymptotic All-`k ≥ 3`):**
For every connected `k`-routable graph `G` (`k ≥ 3`) with odd charge `σ`, every rank-`r`
nonnegative factorization `F : NonnegMatFactor (tseitinGadgetSlack G σ) r` satisfies
`2 ≤ r` and `((k - 1 : ℕ) : ℝ) / (40320 ^ 2 : ℝ) ≤ log2 (r : ℝ)`. -/
theorem gjw16_theorem3_tseitin_nonneg_rank_lb {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ)
    {k : ℕ} (hk : 3 ≤ k) (R : KRoutable G k)
    {r : ℕ} (F : NonnegMatFactor (tseitinGadgetSlack G σ) r) :
    2 ≤ r ∧ ((k - 1 : ℕ) : ℝ) / (40320 ^ 2 : ℝ) ≤ log2 (r : ℝ) := by
  classical
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have hcardT : 3 ≤ R.terminals.card := by rw [R.terminals_card]; omega
    obtain ⟨S3, _, hS3⟩ := Finset.exists_subset_card_eq hcardT
    obtain ⟨z3, hz3⟩ := exists_edgeAssign_with_violSet G hconn σ hodd S3 ⟨1, by omega⟩
    let x0 : Fin G.numE → Fin 8 := fun e => if z3 e = 1 then 1 else 0
    let y0 : Fin G.numE → Fin 8 := fun _ => 0
    have h00 : gjwGadget 0 0 = false := by decide
    have h10 : gjwGadget 1 0 = true := by decide
    have hev : evalGadgetVec x0 y0 = z3 := by
      funext e; simp only [evalGadgetVec, x0, y0]
      rcases zmod2_eq_zero_or_one (z3 e) with h0 | h1
      · simp [h0, h00, boolToZMod2]
      · simp [h1, h10, boolToZMod2]
    have hfac := F.factor (vec8Equiv G.numE x0) (vec8Equiv G.numE y0)
    simp only [tseitinGadgetSlack, Equiv.symm_apply_apply, hev, hz3, hS3] at hfac
    norm_num at hfac
  have hterm_card :
      Fintype.card (Fin (2 * k + 1)) = Fintype.card {v : Fin G.numV // v ∈ R.terminals} := by
    rw [Fintype.card_fin, Fintype.card_coe, R.terminals_card]
  let term : Fin (2 * k + 1) ≃ {v : Fin G.numV // v ∈ R.terminals} :=
    Fintype.equivOfCardEq hterm_card
  have hov := thm3_overlap_std_le hconn hodd hk R term hr1 F
  have hof := thm3_overflow_std_le hconn hodd hk R term hr1 F
  have hbud := thm3_fano_budget_avg hconn hodd hk R term F
  have h8_le :
      (8 : ℝ) ≤
        7 * (9216 * Real.sqrt (2 * log2 (r : ℝ) / (((k - 1) / 2 : ℕ) : ℝ))) +
        21 * (3072 * Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ))) := by
    linarith
  have hlog_nn : 0 ≤ log2 (r : ℝ) := by
    have h1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have := log2_le_log2 (by norm_num) h1r
    rwa [log2_one] at this
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr_eq : r = 1 := by omega
    subst hr_eq
    simp only [Nat.cast_one, log2_one, mul_zero, zero_div, Real.sqrt_zero] at h8_le
    linarith
  refine ⟨hr2, ?_⟩
  have hm'_pos : (0 : ℝ) < (((k - 1) / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3m' : ((k - 1 : ℕ) : ℝ) ≤ 3 * (((k - 1) / 2 : ℕ) : ℝ) := by
    have : k - 1 ≤ 3 * ((k - 1) / 2) := by omega
    exact_mod_cast this
  have hratio : 2 * log2 (r : ℝ) / (((k - 1) / 2 : ℕ) : ℝ) ≤
      6 * (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
    rw [div_le_iff₀ hm'_pos]
    have hmul : 6 * (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) * (((k - 1) / 2 : ℕ) : ℝ) =
        2 * log2 (r : ℝ) * ((3 * (((k - 1) / 2 : ℕ) : ℝ)) / ((k - 1 : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hk1_pos]; ring
    rw [hmul]
    have hge1 : (1 : ℝ) ≤ 3 * (((k - 1) / 2 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) :=
      (one_le_div hk1_pos).mpr h3m'
    nlinarith
  have hsqrt1 : Real.sqrt (2 * log2 (r : ℝ) / (((k - 1) / 2 : ℕ) : ℝ)) ≤
      3 * Real.sqrt (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
    calc Real.sqrt (2 * log2 (r : ℝ) / (((k - 1) / 2 : ℕ) : ℝ))
        ≤ Real.sqrt (6 * (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ))) := Real.sqrt_le_sqrt hratio
      _ ≤ Real.sqrt (9 * (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ))) :=
          Real.sqrt_le_sqrt (by nlinarith [div_nonneg hlog_nn hk1_pos.le])
      _ = 3 * Real.sqrt (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤
      2 * Real.sqrt (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
    calc Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ))
        = Real.sqrt (2 * (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ))) := by ring_nf
      _ ≤ Real.sqrt (4 * (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ))) :=
          Real.sqrt_le_sqrt (by nlinarith [div_nonneg hlog_nn hk1_pos.le])
      _ = 2 * Real.sqrt (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have h1_le : (1 : ℝ) ≤ 40320 * Real.sqrt (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
    linarith
  have hsq : (1 : ℝ) ≤ (40320 : ℝ) ^ 2 * (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
    have hnn : 0 ≤ log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ) := div_nonneg hlog_nn hk1_pos.le
    have hpow : (1 : ℝ) ^ 2 ≤ (40320 * Real.sqrt (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ))) ^ 2 := by
      nlinarith
    rw [mul_pow, Real.sq_sqrt hnn] at hpow
    linarith
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (40320 ^ 2 : ℝ))]
  have hmul := mul_le_mul_of_nonneg_left hsq hk1_pos.le
  have hsimp : ((k - 1 : ℕ) : ℝ) * ((40320 : ℝ) ^ 2 * (log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ))) =
      log2 (r : ℝ) * (40320 ^ 2 : ℝ) := by
    field_simp [ne_of_gt hk1_pos]
  linarith

/-- Canonical odd vertex charge on any nonempty graph (`1` at vertex `0`, `0` elsewhere). -/
def canonicalOddCharge (n : ℕ) (_hn : 1 ≤ n) : VertexCharge n :=
  fun v => if v.val = 0 then 1 else 0

/-- `canonicalOddCharge` is an odd charge on any graph with `1 ≤ G.numV`. -/
theorem canonicalOddCharge_isOdd (G : UrqGraph) (hn : 1 ≤ G.numV) :
    IsOddCharge G (canonicalOddCharge G.numV hn) := by
  unfold IsOddCharge totalCharge canonicalOddCharge
  let v0 : Fin G.numV := ⟨0, by omega⟩
  have h0 : v0 ∈ (Finset.univ : Finset (Fin G.numV)) := Finset.mem_univ v0
  rw [← Finset.add_sum_erase _ _ h0]
  have hrest : ∑ x ∈ (Finset.univ : Finset (Fin G.numV)).erase v0,
      (if x.val = 0 then (1 : ZMod 2) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hne : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      simp [hne]
  simp [v0, hrest]

/-- **GJW16 Corollary 4 (`gjw16_corollary4_benes_nonneg_rank_lb`):**
For every `d ≥ 3`, on the explicit connected `4`-regular wrapped Beneš butterfly graph
`G_d = benesButterflyGraph d hd` (`(2d - 1) · 2^d` vertices, `2 · (2d - 1) · 2^d` edges), every
rank-`r` nonnegative factorization of `tseitinGadgetSlack G_d σ` (for any odd charge `σ`) satisfies
`2 ≤ r` and `((2 ^ (d - 1) - 2 : ℕ) : ℝ) / (40320 ^ 2 : ℝ) ≤ log2 (r : ℝ)`. -/
theorem gjw16_corollary4_benes_nonneg_rank_lb (d : ℕ) (hd : 3 ≤ d)
    {σ : VertexCharge (benesButterflyGraph d (by omega)).numV}
    (hodd : IsOddCharge (benesButterflyGraph d (by omega)) σ)
    {r : ℕ} (F : NonnegMatFactor (tseitinGadgetSlack (benesButterflyGraph d (by omega)) σ) r) :
    2 ≤ r ∧ (((2 ^ (d - 1) - 2 : ℕ) : ℝ) / (40320 ^ 2 : ℝ)) ≤ log2 (r : ℝ) := by
  have hk3 : 3 ≤ 2 ^ (d - 1) - 1 := by
    have hpow : 4 ≤ 2 ^ (d - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h := gjw16_theorem3_tseitin_nonneg_rank_lb
    (benesButterflyGraph_isConnected d (by omega)) hodd hk3
    (benesButterflyGraph_kRoutable d (by omega)) F
  simpa [show 2 ^ (d - 1) - 1 - 1 = 2 ^ (d - 1) - 2 by omega] using h

/-! ## Section 2: Monotone CSP-SAT, Bounded-Degree Conflict Graph `K`, & `Theorem 1` -/

/-- Input-bit coordinates of monotone CSP-SAT (`GJW16 Sec. 4.1–4.2`): pairs `(v, ψ)` where `v` is a
graph vertex (constraint) and `ψ : G.incEdges v → Fin 8` is a local Alice assignment on `var(v)`. -/
abbrev CSPBit (G : UrqGraph) : Type :=
  Σ v : Fin G.numV, (G.incEdges v → Fin 8)

/-- For every `4`-regular graph `G`, `|CSPBit G| = 4096 * G.numV`. -/
theorem card_cspBit_of_isRegular_four {G : UrqGraph} (hreg : G.IsRegular 4) :
    Fintype.card (CSPBit G) = 4096 * G.numV := by
  rw [Fintype.card_sigma]
  have hperV : ∀ v : Fin G.numV, Fintype.card (G.incEdges v → Fin 8) = 4096 := fun v => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    change 8 ^ G.degree v = 4096
    rw [hreg v]; norm_num
  simp_rw [hperV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Monotone CSP-SAT function `Sat : (CSPBit G → Bool) → Bool`: accepts iff some global assignment
`φ : Fin G.numE → Fin 8` satisfies every local constraint truth table. -/
noncomputable def cspSat (G : UrqGraph) (x : CSPBit G → Bool) : Bool := by
  classical
  exact decide (∃ φ : Fin G.numE → Fin 8, ∀ v : Fin G.numV, x ⟨v, fun e => φ e.1⟩ = true)

/-- `cspSat G` is a monotone Boolean function. -/
theorem cspSat_monotone (G : UrqGraph) {x x' : CSPBit G → Bool}
    (hle : ∀ b : CSPBit G, x b = true → x' b = true) :
    cspSat G x = true → cspSat G x' = true := by
  classical
  unfold cspSat; simp only [decide_eq_true_eq]
  rintro ⟨φ, hφ⟩
  exact ⟨φ, fun v => hle _ (hφ v)⟩

/-- Alice's reduction map `Tse_G ∘ g^n → Sat` (`GJW16 Sec. 4.2`): truth table at `v` has a single
`true` entry at `x|_{var(v)}`. -/
def aliceCSP (G : UrqGraph) (x : Fin G.numE → Fin 8) : CSPBit G → Bool :=
  fun b => decide (∀ e : G.incEdges b.1, b.2 e = x e.1)

/-- Bob's reduction map `Tse_G ∘ g^n → Sat` (`GJW16 Sec. 4.2`): truth table at `v` accepts `ψ` iff
`(g(ψ e, y e))_{e ∈ var(v)}` has parity equal to `σ v`. -/
def bobCSP (G : UrqGraph) (σ : VertexCharge G.numV) (y : Fin G.numE → Fin 8) : CSPBit G → Bool :=
  fun b => decide ((∑ e : G.incEdges b.1, boolToZMod2 (gjwGadget (b.2 e) (y e.1))) = σ b.1)

/-- Alice's CSP image is always a `1`-input of `cspSat G`. -/
theorem cspSat_aliceCSP (G : UrqGraph) (x : Fin G.numE → Fin 8) :
    cspSat G (aliceCSP G x) = true := by
  classical
  unfold cspSat; simp only [decide_eq_true_eq]
  exact ⟨x, fun v => by simp [aliceCSP]⟩

/-- Every `aliceCSP G x` is a minterm of `cspSat G`: flipping any `true` bit to `false` yields a
`0`-input (whenever `G` has no isolated edges, which holds for every `UrqGraph` since every edge has
two endpoints). -/
theorem aliceCSP_isMinterm (G : UrqGraph) (x : Fin G.numE → Fin 8)
    (b₀ : CSPBit G) (hb₀ : aliceCSP G x b₀ = true) :
    cspSat G (fun b => if b = b₀ then false else aliceCSP G x b) = false := by
  classical
  unfold cspSat; simp only [decide_eq_false_iff_not, not_exists]
  intro φ hφ
  have hagree : ∀ v : Fin G.numV, ∀ e : G.incEdges v, φ e.1 = x e.1 := fun v e => by
    have hv := hφ v
    by_cases heq : (⟨v, fun e' => φ e'.1⟩ : CSPBit G) = b₀
    · simp [heq] at hv
    · simp only [heq, ↓reduceIte, aliceCSP, decide_eq_true_eq] at hv
      exact hv e
  have hphi_eq : (⟨b₀.1, fun e => φ e.1⟩ : CSPBit G) = b₀ := by
    have hb0' : ∀ e : G.incEdges b₀.1, b₀.2 e = x e.1 := by simpa [aliceCSP] using hb₀
    refine Sigma.ext rfl (heq_of_eq (funext fun e => (hagree b₀.1 e).trans (hb0' e).symm))
  have hv0 := hφ b₀.1
  simp [hphi_eq] at hv0

/-- Bob's CSP image is always a `0`-input of `cspSat G` for any odd charge `σ`. -/
theorem cspSat_bobCSP_false (G : UrqGraph) {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ)
    (y : Fin G.numE → Fin 8) :
    cspSat G (bobCSP G σ y) = false := by
  classical
  unfold cspSat; simp only [decide_eq_false_iff_not, not_exists]
  intro φ hφ
  let z : EdgeAssign G.numE := evalGadgetVec φ y
  have hall : ∀ v : Fin G.numV, vertexParity G z v = σ v := fun v => by
    have hv := hφ v
    simp only [bobCSP, decide_eq_true_eq] at hv
    rw [← hv]
    unfold vertexParity z evalGadgetVec
    exact (Finset.sum_coe_sort (G.incEdges v) (fun e => boolToZMod2 (gjwGadget (φ e) (y e)))).symm
  have hsum0 : ∑ v : Fin G.numV, σ v = 0 := by
    calc ∑ v : Fin G.numV, σ v = ∑ v : Fin G.numV, vertexParity G z v :=
          Finset.sum_congr rfl fun v _ => (hall v).symm
      _ = 0 := sum_vertexParity_univ G z
  have h01 : (0 : ZMod 2) = 1 := hsum0.symm.trans hodd
  exact absurd h01 (by decide)

/-- **Parsimonious Reduction Witness Count (`GJW16 Sec. 4.2`):**
the number of witness coordinates `b : CSPBit G` with `aliceCSP G x b = true` and
`bobCSP G σ y b = false` equals `|(violSet G σ (evalGadgetVec x y))|` identically. -/
theorem card_csp_witnesses_eq_violSet (G : UrqGraph) (σ : VertexCharge G.numV)
    (x y : Fin G.numE → Fin 8) :
    (Finset.univ.filter fun b : CSPBit G =>
        aliceCSP G x b = true ∧ bobCSP G σ y b = false).card =
      (violSet G σ (evalGadgetVec x y)).card := by
  refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
  · intro ⟨v, ψ⟩ hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, aliceCSP, bobCSP, decide_eq_true_eq,
      decide_eq_false_iff_not] at hb
    rw [mem_violSet]
    have hpar : vertexParity G (evalGadgetVec x y) v =
        ∑ e : G.incEdges v, boolToZMod2 (gjwGadget (ψ e) (y e.1)) := by
      unfold vertexParity evalGadgetVec
      rw [← Finset.sum_coe_sort (G.incEdges v)]
      exact Finset.sum_congr rfl fun e _ => by rw [hb.1 e]
    rw [hpar]; exact hb.2
  · intro ⟨v₁, ψ₁⟩ hb₁ ⟨v₂, ψ₂⟩ hb₂ heq
    dsimp only at heq; subst heq
    have h1 : ∀ e : G.incEdges v₁, ψ₁ e = x e.1 := by
      simpa [aliceCSP] using (Finset.mem_filter.mp hb₁).2.1
    have h2 : ∀ e : G.incEdges v₁, ψ₂ e = x e.1 := by
      simpa [aliceCSP] using (Finset.mem_filter.mp hb₂).2.1
    exact Sigma.ext rfl (heq_of_eq (funext fun e => (h1 e).trans (h2 e).symm))
  · intro v hv
    rw [mem_violSet] at hv
    refine ⟨⟨v, fun e => x e.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, aliceCSP, bobCSP, decide_eq_true_eq,
      decide_eq_false_iff_not]
    refine ⟨fun _ => trivial, ?_⟩
    have hpar : (∑ e : G.incEdges v, boolToZMod2 (gjwGadget (x e.1) (y e.1))) =
        vertexParity G (evalGadgetVec x y) v := by
      unfold vertexParity evalGadgetVec
      exact Finset.sum_coe_sort (G.incEdges v) (fun e => boolToZMod2 (gjwGadget (x e) (y e)))
    rw [hpar]; exact hv

/-- Conflict graph `K = cspIndSetGraph G` adjacency (`GJW16 Sec. 4.3`): two distinct vertices
`(v₁, ψ₁)` and `(v₂, ψ₂)` are adjacent iff `v₁ = v₂` (same constraint clique) or they disagree on
some shared incident edge `e ∈ incEdges v₁ ∩ incEdges v₂`. -/
noncomputable def cspConflictAdj (G : UrqGraph) (b₁ b₂ : CSPBit G) : Bool := by
  classical
  exact decide (b₁ ≠ b₂ ∧
    (b₁.1 = b₂.1 ∨ ∃ (e : Fin G.numE) (h1 : e ∈ G.incEdges b₁.1) (h2 : e ∈ G.incEdges b₂.1),
      b₁.2 ⟨e, h1⟩ ≠ b₂.2 ⟨e, h2⟩))

/-- `cspConflictAdj G` is irreflexive and symmetric. -/
theorem cspConflictAdj_irrefl_symm (G : UrqGraph) :
    (∀ b : CSPBit G, cspConflictAdj G b b = false) ∧
    (∀ b₁ b₂ : CSPBit G, cspConflictAdj G b₁ b₂ = cspConflictAdj G b₂ b₁) := by
  classical
  refine ⟨fun b => by simp [cspConflictAdj], fun b₁ b₂ => ?_⟩
  unfold cspConflictAdj
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro ⟨hne, h | ⟨e, h1, h2, hne'⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨e, h2, h1, hne'.symm⟩⟩
  · rintro ⟨hne, h | ⟨e, h1, h2, hne'⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨e, h2, h1, hne'.symm⟩⟩

/-- **Constant Bounded Degree of Conflict Graph `K` (`cspConflictAdj_degree_le`):**
when `G` is `4`-regular, every vertex of `K = cspIndSetGraph G` has degree at most
`4095 + 4 * 4096 = 20479`. -/
theorem cspConflictAdj_degree_le {G : UrqGraph} (hreg : G.IsRegular 4) (b : CSPBit G) :
    (Finset.univ.filter fun b' : CSPBit G => cspConflictAdj G b b' = true).card ≤ 20479 := by
  classical
  let otherEnd (e : Fin G.numE) : Fin G.numV :=
    if (G.endpoints e).1 = b.1 then (G.endpoints e).2 else (G.endpoints e).1
  let nbrV : Finset (Fin G.numV) := (G.incEdges b.1).image otherEnd
  let sameClique : Finset (CSPBit G) :=
    (Finset.univ.filter fun b' : CSPBit G => b'.1 = b.1).erase b
  let crossNbrs : Finset (CSPBit G) :=
    Finset.univ.filter fun b' : CSPBit G => b'.1 ∈ nbrV
  have hsub : (Finset.univ.filter fun b' : CSPBit G => cspConflictAdj G b b' = true) ⊆
      sameClique ∪ crossNbrs := by
    intro b' hb'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cspConflictAdj, decide_eq_true_eq] at hb'
    rcases hb' with ⟨hne, hv | ⟨e, h1, h2, _⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne.symm,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩⟩)
    · by_cases hveq : b.1 = b'.1
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hveq.symm⟩⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        refine Finset.mem_image.mpr ⟨e, h1, ?_⟩
        rw [UrqGraph.mem_incEdges] at h1 h2
        dsimp only [otherEnd]
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact absurd (h1a.symm.trans h2a) hveq
        · simp [h1a, h2b]
        · split_ifs with hcond
          · exact absurd (hcond.symm.trans h2a) hveq
          · exact h2a
        · exact absurd (h1b.symm.trans h2b) hveq
  have hfiber_card : ∀ v : Fin G.numV,
      (Finset.univ.filter fun b' : CSPBit G => b'.1 = v).card = 4096 := fun v => by
    have hbij : (Finset.univ.filter fun b' : CSPBit G => b'.1 = v).card =
        (Finset.univ : Finset (G.incEdges v → Fin 8)).card := by
      refine Finset.card_bij (fun b' hb' => (Finset.mem_filter.mp hb').2 ▸ b'.2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro ⟨v₁, ψ₁⟩ h1 ⟨v₂, ψ₂⟩ h2 heq
        have hv1 : v₁ = v := (Finset.mem_filter.mp h1).2
        have hv2 : v₂ = v := (Finset.mem_filter.mp h2).2
        subst hv1; subst hv2; exact Sigma.ext rfl (heq_of_eq heq)
      · intro ψ _; exact ⟨⟨v, ψ⟩, by simp, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    change 8 ^ G.degree v = 4096
    rw [hreg v]; norm_num
  have hsame_card : sameClique.card = 4095 := by
    have hmem : b ∈ Finset.univ.filter fun b' : CSPBit G => b'.1 = b.1 := by simp
    rw [Finset.card_erase_of_mem hmem, hfiber_card b.1]
  have hcross_card : crossNbrs.card ≤ 4 * 4096 := by
    have hbiu : crossNbrs = nbrV.biUnion (fun v => Finset.univ.filter fun b' : CSPBit G => b'.1 = v) := by
      ext b'; simp [crossNbrs]
    rw [hbiu]
    calc (nbrV.biUnion fun v => Finset.univ.filter fun b' : CSPBit G => b'.1 = v).card
        ≤ ∑ v ∈ nbrV, (Finset.univ.filter fun b' : CSPBit G => b'.1 = v).card := Finset.card_biUnion_le
      _ = nbrV.card * 4096 := by simp_rw [hfiber_card, Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * 4096 := by
          refine Nat.mul_le_mul_right 4096 ?_
          calc nbrV.card ≤ (G.incEdges b.1).card := Finset.card_image_le
            _ = 4 := hreg b.1
  calc (Finset.univ.filter fun b' : CSPBit G => cspConflictAdj G b b' = true).card
      ≤ (sameClique ∪ crossNbrs).card := Finset.card_le_card hsub
    _ ≤ sameClique.card + crossNbrs.card := Finset.card_union_le _ _
    _ ≤ 20479 := by omega

/-- Independent set predicate in the conflict graph `K = cspIndSetGraph G`. -/
def IsIndSet (G : UrqGraph) (I : Finset (CSPBit G)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, cspConflictAdj G u v = false

/-- Every independent set `I` of `K` picks at most one vertex from each constraint clique, so
`I.card ≤ G.numV`. -/
theorem isIndSet_card_le (G : UrqGraph) {I : Finset (CSPBit G)} (hI : IsIndSet G I) :
    I.card ≤ G.numV := by
  classical
  have hinj : Set.InjOn (fun b : CSPBit G => b.1) (I : Set (CSPBit G)) := by
    intro u hu v hv heq
    by_contra hne
    have hadj : cspConflictAdj G u v = true := by
      unfold cspConflictAdj; rw [decide_eq_true_eq]; exact ⟨hne, Or.inl heq⟩
    have hfalse := hI u hu v hv
    rw [hadj] at hfalse; cases hfalse
  calc I.card = (I.image fun b : CSPBit G => b.1).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin G.numV)).card := Finset.card_le_univ _
    _ = G.numV := by simp

/-- Independent set `aliceIndSet G x` induced by Alice's input `x : Fin G.numE → Fin 8`. -/
def aliceIndSet (G : UrqGraph) (x : Fin G.numE → Fin 8) : Finset (CSPBit G) :=
  Finset.univ.image fun v : Fin G.numV => (⟨v, fun e => x e.1⟩ : CSPBit G)

/-- `aliceIndSet G x` is a maximum-size (`|I| = G.numV`) independent set of `K`, matching
`aliceCSP G x`. -/
theorem aliceIndSet_spec (G : UrqGraph) (x : Fin G.numE → Fin 8) :
    IsIndSet G (aliceIndSet G x) ∧
    (aliceIndSet G x).card = G.numV ∧
    (∀ b : CSPBit G, b ∈ aliceIndSet G x ↔ aliceCSP G x b = true) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hv
    unfold cspConflictAdj; simp only [decide_eq_false_iff_not]
    rintro ⟨hne, heq | ⟨e, h1, h2, hdis⟩⟩
    · subst heq; exact hne rfl
    · exact hdis rfl
  · rw [aliceIndSet, Finset.card_image_of_injective _ (fun _ _ h => congrArg Sigma.fst h),
      Finset.card_univ, Fintype.card_fin]
  · intro ⟨v, ψ⟩
    simp only [aliceIndSet, Finset.mem_image, Finset.mem_univ, true_and, aliceCSP, decide_eq_true_eq]
    constructor
    · rintro ⟨v', hv'⟩
      have hv : v' = v := congrArg Sigma.fst hv'
      subst hv
      have hψ : (fun e : G.incEdges v' => x e.1) = ψ := eq_of_heq (Sigma.ext_iff.mp hv').2
      intro e; rw [← hψ]
    · intro h; exact ⟨v, Sigma.ext rfl (heq_of_eq (funext fun e => (h e).symm))⟩

/-- **Minterms = Maximum Independent Sets (`indSet_card_eq_iff_aliceIndSet`):**
an independent set `I` of `K` has size `G.numV` iff `I = aliceIndSet G φ` for some global
assignment `φ : Fin G.numE → Fin 8`. -/
theorem indSet_card_eq_iff_aliceIndSet (G : UrqGraph) (I : Finset (CSPBit G)) :
    (IsIndSet G I ∧ I.card = G.numV) ↔ ∃ φ : Fin G.numE → Fin 8, I = aliceIndSet G φ := by
  classical
  constructor
  · rintro ⟨hI, hcard⟩
    have hinj : Set.InjOn (fun b : CSPBit G => b.1) (I : Set (CSPBit G)) := by
      intro u hu v hv heq; by_contra hne
      have := hI u hu v hv
      simp [cspConflictAdj, hne, heq] at this
    have himg : I.image (fun b : CSPBit G => b.1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin])
    have hexV : ∀ v : Fin G.numV, ∃ ψ : G.incEdges v → Fin 8, (⟨v, ψ⟩ : CSPBit G) ∈ I := by
      intro v
      have hv : v ∈ I.image (fun b : CSPBit G => b.1) := himg ▸ Finset.mem_univ v
      obtain ⟨⟨v', ψ⟩, hmem, heq⟩ := Finset.mem_image.mp hv
      dsimp only at heq; subst heq; exact ⟨ψ, hmem⟩
    choose ψV hψV using hexV
    let φ : Fin G.numE → Fin 8 := fun e =>
      ψV (G.endpoints e).1 ⟨e, (G.mem_incEdges _ _).mpr (Or.inl rfl)⟩
    refine ⟨φ, ?_⟩
    have hcons : ∀ (v : Fin G.numV) (e : G.incEdges v), ψV v e = φ e.1 := fun v ⟨e, he⟩ => by
      by_contra hne
      have hadj : cspConflictAdj G ⟨v, ψV v⟩ ⟨(G.endpoints e).1, ψV (G.endpoints e).1⟩ = true := by
        unfold cspConflictAdj; rw [decide_eq_true_eq]
        refine ⟨fun heq => ?_, Or.inr ⟨e, he, (G.mem_incEdges _ _).mpr (Or.inl rfl), hne⟩⟩
        have hv : v = (G.endpoints e).1 := congrArg Sigma.fst heq
        subst hv
        exact hne (congrFun (eq_of_heq (Sigma.ext_iff.mp heq).2) ⟨e, he⟩)
      have hfalse := hI _ (hψV v) _ (hψV (G.endpoints e).1)
      rw [hadj] at hfalse; cases hfalse
    ext b
    constructor
    · intro hb
      have hmem : b = ⟨b.1, ψV b.1⟩ := hinj hb (hψV b.1) rfl
      rw [hmem]
      refine Finset.mem_image.mpr ⟨b.1, Finset.mem_univ _, Sigma.ext rfl (heq_of_eq ?_)⟩
      funext e; exact (hcons b.1 e).symm
    · intro hb
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
      have heq : (⟨v, fun e => φ e.1⟩ : CSPBit G) = ⟨v, ψV v⟩ :=
        Sigma.ext rfl (heq_of_eq (funext fun e => (hcons v e).symm))
      rw [heq]; exact hψV v
  · rintro ⟨φ, rfl⟩
    exact ⟨(aliceIndSet_spec G φ).1, (aliceIndSet_spec G φ).2.1⟩

/-- **Validity of `GJW16` Equation `(2)` for the Independent Set Polytope `P_K` (`indSet_valid_ineq`):**
for every `y ∈ Sat⁻¹(0)` (`cspSat G y = false`) and every independent set `I` of `K`,
`∑_{b : y b = true} 1_{b ∈ I} ≤ G.numV - 1`. -/
theorem indSet_valid_ineq (G : UrqGraph) {y : CSPBit G → Bool} (hy : cspSat G y = false)
    {I : Finset (CSPBit G)} (hI : IsIndSet G I) :
    (I.filter fun b => y b = true).card ≤ G.numV - 1 := by
  have hle := isIndSet_card_le G hI
  by_cases hlt : I.card < G.numV
  · exact le_trans (Finset.card_filter_le I _) (by omega)
  · have heq : I.card = G.numV := by omega
    obtain ⟨φ, rfl⟩ := (indSet_card_eq_iff_aliceIndSet G I).mp ⟨hI, heq⟩
    have hex_false : ∃ v : Fin G.numV, y ⟨v, fun e => φ e.1⟩ = false := by
      classical
      unfold cspSat at hy; simp only [decide_eq_false_iff_not, not_exists] at hy
      have hnot := hy φ
      push Not at hnot
      obtain ⟨v, hv⟩ := hnot
      exact ⟨v, Bool.eq_false_iff.mpr hv⟩
    obtain ⟨v₀, hv₀⟩ := hex_false
    have hmem : (⟨v₀, fun e => φ e.1⟩ : CSPBit G) ∈ aliceIndSet G φ :=
      Finset.mem_image.mpr ⟨v₀, Finset.mem_univ v₀, rfl⟩
    have hsub : ((aliceIndSet G φ).filter fun b => y b = true) ⊆
        (aliceIndSet G φ).erase ⟨v₀, fun e => φ e.1⟩ := by
      intro b hb
      obtain ⟨hbI, hby⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_erase.mpr ⟨fun heq' => ?_, hbI⟩
      rw [heq', hv₀] at hby; cases hby
    calc ((aliceIndSet G φ).filter fun b => y b = true).card
        ≤ ((aliceIndSet G φ).erase ⟨v₀, fun e => φ e.1⟩).card := Finset.card_le_card hsub
      _ = G.numV - 1 := by rw [Finset.card_erase_of_mem hmem, (aliceIndSet_spec G φ).2.1]

/-- Exact slack of valid inequality `(2)` for `y = bobCSP G σ y_vec` at independent set
`I = aliceIndSet G x_vec`: equals `|violSet G σ (evalGadgetVec x_vec y_vec)| - 1`. -/
theorem indSet_ineq_slack_eq_tseitin (G : UrqGraph) (σ : VertexCharge G.numV)
    (hodd : IsOddCharge G σ) (x y : Fin G.numE → Fin 8) :
    ((G.numV - 1 : ℕ) : ℝ) -
        ∑ b : CSPBit G,
          (if bobCSP G σ y b = true then (1 : ℝ) else 0) *
            (if b ∈ aliceIndSet G x then (1 : ℝ) else 0) =
      (((violSet G σ (evalGadgetVec x y)).card - 1 : ℕ) : ℝ) := by
  have hsum :
      (∑ b : CSPBit G,
        (if bobCSP G σ y b = true then (1 : ℝ) else 0) *
          (if b ∈ aliceIndSet G x then (1 : ℝ) else 0)) =
      (((aliceIndSet G x).filter fun b => bobCSP G σ y b = true).card : ℝ) := by
    have hite : ∀ b : CSPBit G,
        (if bobCSP G σ y b = true then (1 : ℝ) else 0) *
          (if b ∈ aliceIndSet G x then (1 : ℝ) else 0) =
        if b ∈ (aliceIndSet G x).filter (fun b => bobCSP G σ y b = true) then 1 else 0 := fun b => by
      simp only [Finset.mem_filter]
      by_cases h1 : b ∈ aliceIndSet G x <;> by_cases h2 : bobCSP G σ y b = true <;> simp [h1, h2]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hpart :
      ((aliceIndSet G x).filter fun b => bobCSP G σ y b = true).card +
        ((aliceIndSet G x).filter fun b => bobCSP G σ y b = false).card = G.numV := by
    have hdisj : Disjoint ((aliceIndSet G x).filter fun b => bobCSP G σ y b = true)
        ((aliceIndSet G x).filter fun b => bobCSP G σ y b = false) := by
      rw [Finset.disjoint_left]
      intro b h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2
      have hb2 := (Finset.mem_filter.mp h2).2
      rw [hb1] at hb2; cases hb2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : ((aliceIndSet G x).filter fun b => bobCSP G σ y b = true) ∪
        ((aliceIndSet G x).filter fun b => bobCSP G σ y b = false) = aliceIndSet G x := by
      ext b; simp only [Finset.mem_union, Finset.mem_filter]
      cases bobCSP G σ y b <;> simp
    rw [hunion, (aliceIndSet_spec G x).2.1]
  have hwit : ((aliceIndSet G x).filter fun b => bobCSP G σ y b = false).card =
      (violSet G σ (evalGadgetVec x y)).card := by
    rw [← card_csp_witnesses_eq_violSet G σ x y]
    congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(aliceIndSet_spec G x).2.2 b |>.mp h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨(aliceIndSet_spec G x).2.2 b |>.mpr h1, h2⟩⟩
  have hv_pos : 1 ≤ (violSet G σ (evalGadgetVec x y)).card := by
    obtain ⟨t, ht⟩ := violSet_odd_card G σ hodd (evalGadgetVec x y); omega
  have hnumV_pos : 1 ≤ G.numV := by
    have := Finset.card_le_univ (violSet G σ (evalGadgetVec x y))
    simp only [Fintype.card_fin] at this; omega
  have hnat : (G.numV - 1 : ℕ) =
      ((aliceIndSet G x).filter fun b => bobCSP G σ y b = true).card +
        ((violSet G σ (evalGadgetVec x y)).card - 1) := by omega
  have hreal : ((G.numV - 1 : ℕ) : ℝ) =
      (((aliceIndSet G x).filter fun b => bobCSP G σ y b = true).card : ℝ) +
        (((violSet G σ (evalGadgetVec x y)).card - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Repaired `GJW16 Fact 2` (`polyhedralEF_relaxation_yields_nonnegFactor`, `Sec. 4.4 L469`):**
given any size-`r` polyhedral extended formulation `E : PolyhedralEF aP bP verts r` of a polytope
`P` and any outer polyhedron `Q` (`aQ · x ≤ bQ`) certified valid for `P` via nonnegative Farkas
multipliers `lam` plus slack shift `shift ≥ 0` (`∑_i lam j i * aP i = aQ j` and
`∑_i lam j i * bP i + shift j = bQ j`), the slack matrix `polytopeSlackMat aQ bQ verts` admits an
explicit nonnegative factorization of rank `r + 1` (certifying `rk_+(M(P; Q)) ≤ xc(P) + 1`, with
zero `r = 1` failure). -/
def polyhedralEF_relaxation_yields_nonnegFactor {d RP RQ C r : ℕ}
    {aP : Fin RP → Fin d → ℝ} {bP : Fin RP → ℝ}
    {aQ : Fin RQ → Fin d → ℝ} {bQ : Fin RQ → ℝ}
    {verts : Fin C → Fin d → ℝ}
    (E : PolyhedralEF aP bP verts r)
    (lam : Fin RQ → Fin RP → ℝ) (shift : Fin RQ → ℝ)
    (hlam_nn : ∀ j i, 0 ≤ lam j i) (hshift_nn : ∀ j, 0 ≤ shift j)
    (hdom_a : ∀ j p, ∑ i : Fin RP, lam j i * aP i p = aQ j p)
    (hdom_b : ∀ j, (∑ i : Fin RP, lam j i * bP i) + shift j = bQ j) :
    NonnegMatFactor (polytopeSlackMat aQ bQ verts) (r + 1) :=
  let F := polyhedralEF_yields_nonnegMatFactor E
  { u := fun j t =>
      if h : t.val < r then ∑ i : Fin RP, lam j i * F.u i ⟨t.val, h⟩
      else shift j
    v := fun c t =>
      if h : t.val < r then F.v c ⟨t.val, h⟩ else 1
    u_nonneg := fun j t => by
      split_ifs with h
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam_nn j i) (F.u_nonneg i _)
      · exact hshift_nn j
    v_nonneg := fun c t => by
      split_ifs with h
      · exact F.v_nonneg c _
      · exact zero_le_one
    factor := fun j c => by
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last r).val < r := by simp
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, hlast, mul_one]
      have hsum :
          (∑ t : Fin r, (∑ i : Fin RP, lam j i * F.u i t) * F.v c t) =
          ∑ i : Fin RP, lam j i * polytopeSlackMat aP bP verts i c := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← F.factor i c]
      rw [hsum]
      unfold polytopeSlackMat
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have ha_eq : (∑ p : Fin d, ∑ i : Fin RP, lam j i * (aP i p * verts c p)) =
          ∑ p : Fin d, aQ j p * verts c p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp_rw [← mul_assoc, ← Finset.sum_mul, hdom_a j p]
      rw [ha_eq, ← hdom_b j]; ring }

/-- Explicit conflict-graph independent-set polytope representation for `G` (`d = |CSPBit G|`):
inequalities `Q` indexed by Bob inputs `y : Fin (8 ^ G.numE)` (equation `(2)`), vertices indexed by
Alice inputs `x : Fin (8 ^ G.numE)` (maximal independent sets `aliceIndSet G x`). -/
noncomputable def cspIndSetPolyA (G : UrqGraph) (σ : VertexCharge G.numV) :
    Fin (8 ^ G.numE) → Fin (Fintype.card (CSPBit G)) → ℝ :=
  fun yIdx p =>
    if bobCSP G σ ((vec8Equiv G.numE).symm yIdx) ((Fintype.equivFin (CSPBit G)).symm p) = true
    then 1 else 0

/-- Right-hand side vector `b_y = |V(G)| - 1` of `GJW16` Equation `(2)`. -/
def cspIndSetPolyB (G : UrqGraph) : Fin (8 ^ G.numE) → ℝ :=
  fun _ => ((G.numV - 1 : ℕ) : ℝ)

/-- Vertex indicator matrix of maximal independent sets `aliceIndSet G x` in `ℝ^N`. -/
noncomputable def cspIndSetVerts (G : UrqGraph) :
    Fin (8 ^ G.numE) → Fin (Fintype.card (CSPBit G)) → ℝ :=
  fun xIdx p =>
    if (Fintype.equivFin (CSPBit G)).symm p ∈ aliceIndSet G ((vec8Equiv G.numE).symm xIdx)
    then 1 else 0

/-- Every vertex of `cspIndSetVerts G` is a genuine independent set of `K` and every inequality of
`(cspIndSetPolyA G σ, cspIndSetPolyB G)` is valid on EVERY independent set of `K`. -/
theorem cspIndSetPoly_sound (G : UrqGraph) {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ) :
    (∀ xIdx : Fin (8 ^ G.numE), IsIndSet G (aliceIndSet G ((vec8Equiv G.numE).symm xIdx))) ∧
    (∀ (yIdx : Fin (8 ^ G.numE)) (I : Finset (CSPBit G)), IsIndSet G I →
      ∑ p : Fin (Fintype.card (CSPBit G)),
        cspIndSetPolyA G σ yIdx p *
          (if (Fintype.equivFin (CSPBit G)).symm p ∈ I then (1 : ℝ) else 0) ≤
      cspIndSetPolyB G yIdx) := by
  refine ⟨fun xIdx => (aliceIndSet_spec G _).1, fun yIdx I hI => ?_⟩
  have hsum :
      (∑ p : Fin (Fintype.card (CSPBit G)),
        cspIndSetPolyA G σ yIdx p *
          (if (Fintype.equivFin (CSPBit G)).symm p ∈ I then (1 : ℝ) else 0)) =
      ∑ b : CSPBit G,
        (if bobCSP G σ ((vec8Equiv G.numE).symm yIdx) b = true then (1 : ℝ) else 0) *
          (if b ∈ I then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (Fintype.equivFin (CSPBit G)).symm _ _ fun _ => rfl
  rw [hsum]
  have hcard :
      (∑ b : CSPBit G,
        (if bobCSP G σ ((vec8Equiv G.numE).symm yIdx) b = true then (1 : ℝ) else 0) *
          (if b ∈ I then (1 : ℝ) else 0)) =
      ((I.filter fun b => bobCSP G σ ((vec8Equiv G.numE).symm yIdx) b = true).card : ℝ) := by
    have hite : ∀ b : CSPBit G,
        (if bobCSP G σ ((vec8Equiv G.numE).symm yIdx) b = true then (1 : ℝ) else 0) *
          (if b ∈ I then (1 : ℝ) else 0) =
        if b ∈ I.filter (fun b => bobCSP G σ ((vec8Equiv G.numE).symm yIdx) b = true)
          then 1 else 0 := fun b => by
      simp only [Finset.mem_filter]
      by_cases h1 : b ∈ I <;> by_cases h2 : bobCSP G σ ((vec8Equiv G.numE).symm yIdx) b = true <;>
        simp [h1, h2]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard, cspIndSetPolyB]
  exact_mod_cast indSet_valid_ineq G (cspSat_bobCSP_false G hodd _) hI

/-- Exact transpose identity between the independent-set polytope slack matrix `polytopeSlackMat` and
`tseitinGadgetSlack G σ`. -/
theorem polytopeSlackMat_cspIndSet_eq_tseitin (G : UrqGraph) {σ : VertexCharge G.numV}
    (hodd : IsOddCharge G σ) (xIdx yIdx : Fin (8 ^ G.numE)) :
    polytopeSlackMat (cspIndSetPolyA G σ) (cspIndSetPolyB G) (cspIndSetVerts G) yIdx xIdx =
      tseitinGadgetSlack G σ xIdx yIdx := by
  unfold polytopeSlackMat cspIndSetPolyB tseitinGadgetSlack
  have hsum :
      (∑ p : Fin (Fintype.card (CSPBit G)),
        cspIndSetPolyA G σ yIdx p * cspIndSetVerts G xIdx p) =
      ∑ b : CSPBit G,
        (if bobCSP G σ ((vec8Equiv G.numE).symm yIdx) b = true then (1 : ℝ) else 0) *
          (if b ∈ aliceIndSet G ((vec8Equiv G.numE).symm xIdx) then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (Fintype.equivFin (CSPBit G)).symm _ _ fun _ => rfl
  rw [hsum]
  exact indSet_ineq_slack_eq_tseitin G σ hodd _ _

/-- Transpose of a rank-`r` nonnegative matrix factorization. -/
def nonnegMatFactor_transpose {R C r : ℕ} {M : Fin R → Fin C → ℝ}
    (F : NonnegMatFactor M r) : NonnegMatFactor (fun j i => M i j) r where
  u := F.v
  v := F.u
  u_nonneg := F.v_nonneg
  v_nonneg := F.u_nonneg
  factor := fun j i => by
    rw [F.factor i j]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **GJW16 Theorem 1 (`gjw16_theorem1_indSet_polytope_ef_lb`):**
For every `d ≥ 3`, the explicit bounded-degree conflict graph `K_d = cspIndSetGraph (benesButterflyGraph d)`
has exact vertex count `N = 4096 * (2 * d - 1) * 2 ^ d`, maximum vertex degree `≤ 20479`, and
independent-set polytope `P_{K_d}` (with valid inequalities `(2)` forming outer polyhedron `Q_d`)
satisfying:
1. Every direct size-`r` `PolyhedralEF` of `(cspIndSetPolyA, cspIndSetPolyB, cspIndSetVerts)`
   satisfies `2 ≤ r` and `(N : ℝ) / (32768 * 40320 ^ 2 * log2 (N : ℝ)) ≤ log2 (r : ℝ)`.
2. Every size-`r` `PolyhedralEF` of any facet description `(aP, bP)` of `P_{K_d}` dominating `Q_d`
   via nonnegative Farkas multipliers (`Fact 2`) satisfies `2 ≤ r + 1` and
   `(N : ℝ) / (32768 * 40320 ^ 2 * log2 (N : ℝ)) ≤ log2 ((r + 1 : ℕ) : ℝ)`. -/
theorem gjw16_theorem1_indSet_polytope_ef_lb (d : ℕ) (hd : 3 ≤ d) :
    let G := benesButterflyGraph d (by omega)
    let σ := canonicalOddCharge G.numV (by
      change 1 ≤ (2 * d - 1) * 2 ^ d
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
    let N := Fintype.card (CSPBit G)
    N = 4096 * ((2 * d - 1) * 2 ^ d) ∧
    (∀ b : CSPBit G,
      (Finset.univ.filter fun b' : CSPBit G => cspConflictAdj G b b' = true).card ≤ 20479) ∧
    (∀ {r : ℕ},
      PolyhedralEF (cspIndSetPolyA G σ) (cspIndSetPolyB G) (cspIndSetVerts G) r →
      2 ≤ r ∧ (N : ℝ) / (32768 * (40320 ^ 2 : ℝ) * log2 (N : ℝ)) ≤ log2 (r : ℝ)) ∧
    (∀ {RP r : ℕ} {aP : Fin RP → Fin N → ℝ} {bP : Fin RP → ℝ}
      (E : PolyhedralEF aP bP (cspIndSetVerts G) r)
      (lam : Fin (8 ^ G.numE) → Fin RP → ℝ) (shift : Fin (8 ^ G.numE) → ℝ),
      (∀ j i, 0 ≤ lam j i) → (∀ j, 0 ≤ shift j) →
      (∀ j p, ∑ i : Fin RP, lam j i * aP i p = cspIndSetPolyA G σ j p) →
      (∀ j, (∑ i : Fin RP, lam j i * bP i) + shift j = cspIndSetPolyB G j) →
      2 ≤ r + 1 ∧
        (N : ℝ) / (32768 * (40320 ^ 2 : ℝ) * log2 (N : ℝ)) ≤ log2 ((r + 1 : ℕ) : ℝ)) := by
  intro G σ N
  have hreg : G.IsRegular 4 := benesButterflyGraph_isRegular_four d (by omega)
  have hodd : IsOddCharge G σ := canonicalOddCharge_isOdd G _
  have hN_eq : N = 4096 * ((2 * d - 1) * 2 ^ d) := card_cspBit_of_isRegular_four hreg
  have hN_div :
      (N : ℝ) / (32768 * (40320 ^ 2 : ℝ) * log2 (N : ℝ)) ≤
        ((2 ^ (d - 1) - 2 : ℕ) : ℝ) / (40320 ^ 2 : ℝ) := by
    have hpow_le_N : (2 : ℝ) ^ (d + 12) ≤ (N : ℝ) := by
      have hnat : 2 ^ (d + 12) ≤ N := by
        rw [hN_eq, pow_add]
        have h4096 : 2 ^ 12 = 4096 := by norm_num
        rw [h4096]
        have h2d : 1 ≤ 2 * d - 1 := by omega
        calc 2 ^ d * 4096 = 4096 * (1 * 2 ^ d) := by ring
          _ ≤ 4096 * ((2 * d - 1) * 2 ^ d) :=
              Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2 ^ d) h2d)
      exact_mod_cast hnat
    have hlogN_ge : (d + 12 : ℝ) ≤ log2 (N : ℝ) := by
      have h1 := log2_le_log2 (by positivity) hpow_le_N
      rw [log2_pow, log2_two, mul_one] at h1
      simpa using h1
    have hlogN_pos : (0 : ℝ) < log2 (N : ℝ) := by linarith
    have h2d_le : ((2 * d - 1 : ℕ) : ℝ) ≤ 2 * log2 (N : ℝ) := by
      have hnat : (2 * d - 1 : ℕ) ≤ 2 * (d + 12) := by omega
      have hr : ((2 * d - 1 : ℕ) : ℝ) ≤ 2 * ((d : ℝ) + 12) := by exact_mod_cast hnat
      linarith
    have hk_ge : (2 : ℝ) ^ d ≤ 4 * ((2 ^ (d - 1) - 2 : ℕ) : ℝ) := by
      have hpow2 : 2 ≤ 2 ^ (d - 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
        rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
      have h2 : 2 ^ d = 4 * 2 ^ (d - 2) := by
        conv_lhs => rw [show d = (d - 2) + 2 by omega]
        rw [pow_add]; ring
      have hnat : 2 ^ d ≤ 4 * (2 ^ (d - 1) - 2) := by omega
      exact_mod_cast hnat
    have hN_le : (N : ℝ) ≤ 32768 * log2 (N : ℝ) * ((2 ^ (d - 1) - 2 : ℕ) : ℝ) := by
      have hN_r : (N : ℝ) = 4096 * (((2 * d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ d) := by
        rw [hN_eq]; push_cast; rfl
      have hprod : ((2 * d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ d ≤
          (2 * log2 (N : ℝ)) * (4 * ((2 ^ (d - 1) - 2 : ℕ) : ℝ)) :=
        mul_le_mul h2d_le hk_ge (by positivity) (by positivity)
      calc (N : ℝ) = 4096 * (((2 * d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ d) := hN_r
        _ ≤ 4096 * ((2 * log2 (N : ℝ)) * (4 * ((2 ^ (d - 1) - 2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 32768 * log2 (N : ℝ) * ((2 ^ (d - 1) - 2 : ℕ) : ℝ) := by ring
    have hden1 : (0 : ℝ) < 32768 * (40320 ^ 2 : ℝ) * log2 (N : ℝ) := by positivity
    rw [div_le_div_iff₀ hden1 (by norm_num : (0 : ℝ) < (40320 ^ 2 : ℝ))]
    nlinarith
  have hfactor_bound : ∀ {r : ℕ},
      NonnegMatFactor (polytopeSlackMat (cspIndSetPolyA G σ) (cspIndSetPolyB G) (cspIndSetVerts G)) r →
      2 ≤ r ∧ (N : ℝ) / (32768 * (40320 ^ 2 : ℝ) * log2 (N : ℝ)) ≤ log2 (r : ℝ) := by
    intro r Fq
    let Ft : NonnegMatFactor (tseitinGadgetSlack G σ) r :=
      { u := Fq.v
        v := Fq.u
        u_nonneg := Fq.v_nonneg
        v_nonneg := Fq.u_nonneg
        factor := fun xIdx yIdx => by
          rw [← polytopeSlackMat_cspIndSet_eq_tseitin G hodd xIdx yIdx, Fq.factor yIdx xIdx]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _ }
    have hcor := gjw16_corollary4_benes_nonneg_rank_lb d hd hodd Ft
    exact ⟨hcor.1, le_trans hN_div hcor.2⟩
  refine ⟨hN_eq, fun b => cspConflictAdj_degree_le hreg b,
    fun E => hfactor_bound (polyhedralEF_yields_nonnegMatFactor E),
    fun E lam shift hlam hsh hda hdb =>
      hfactor_bound (polyhedralEF_relaxation_yields_nonnegFactor E lam shift hlam hsh hda hdb)⟩

/-! ## Section 3: Optimal `Ω(n)` Tseitin Conical-Junta & Randomized Query LB (`Theorem 13`) -/

/-- Reachability in `G \ S` via `S`-avoiding edge walks. -/
def ReachAvoid (G : UrqGraph) (S : Finset (Fin G.numE)) (u v : Fin G.numV) : Prop :=
  Nonempty {p : EdgeWalk G u v // p.Avoids S}

/-- `ReachAvoid G S` is an equivalence relation on `Fin G.numV`. -/
theorem reachAvoid_equiv (G : UrqGraph) (S : Finset (Fin G.numE)) :
    (∀ u, ReachAvoid G S u u) ∧
    (∀ u v, ReachAvoid G S u v → ReachAvoid G S v u) ∧
    (∀ u v w, ReachAvoid G S u v → ReachAvoid G S v w → ReachAvoid G S u w) :=
  ⟨fun u => ⟨⟨.nil u, trivial⟩⟩,
   fun _ _ ⟨⟨p, hp⟩⟩ => ⟨⟨p.reverse, hp.reverse⟩⟩,
   fun _ _ _ ⟨⟨p, hp⟩⟩ ⟨⟨q, hq⟩⟩ => ⟨⟨p.append q, hp.append hq⟩⟩⟩

/-- Connected component of vertex `v` in `G \ S`. -/
noncomputable def avoidComp (G : UrqGraph) (S : Finset (Fin G.numE)) (v : Fin G.numV) :
    Finset (Fin G.numV) := by
  classical
  exact Finset.univ.filter fun u => ReachAvoid G S v u

/-- Every edge in the boundary of any `avoidComp G S v` must belong to `S`. -/
theorem edgeBoundary_avoidComp_subset (G : UrqGraph) (S : Finset (Fin G.numE)) (v : Fin G.numV) :
    G.edgeBoundary (avoidComp G S v) ⊆ S := by
  classical
  intro e he
  by_contra hnotS
  rw [UrqGraph.mem_edgeBoundary] at he
  simp only [avoidComp, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨⟨⟨p, hp⟩⟩, hno⟩ | ⟨hno, ⟨⟨p, hp⟩⟩⟩
  · exact hno ⟨⟨p.append (.cons e (Or.inl ⟨rfl, rfl⟩) (.nil _)), hp.append ⟨hnotS, trivial⟩⟩⟩
  · exact hno ⟨⟨p.append (.cons e (Or.inr ⟨rfl, rfl⟩) (.nil _)), hp.append ⟨hnotS, trivial⟩⟩⟩

/-- **GJW16 Claim 14 (`exists_giant_component_avoid`):**
On any `h`-edge-expander `G` (`0 < h`), if edge set `S` satisfies `2 * |S| < h * G.numV`, then
`G \ S` has a unique giant component `Giant` (`2 * Giant.card > G.numV`), every pair of vertices in
`Giant` is joined by an `S`-avoiding walk, and the remaining vertices `Small = Giantᶜ` satisfy
`h * Small.card ≤ S.card`. -/
theorem exists_giant_component_avoid {G : UrqGraph} {h : ℝ} (_hh : 0 < h)
    (hexp : HasEdgeExpansion G h) (S : Finset (Fin G.numE))
    (hS : 2 * (S.card : ℝ) < h * (G.numV : ℝ)) :
    ∃ Giant : Finset (Fin G.numV),
      G.numV < 2 * Giant.card ∧
      (∀ u ∈ Giant, ∀ v ∈ Giant, ReachAvoid G S u v) ∧
      G.edgeBoundary Giant ⊆ S ∧
      h * (Giantᶜ.card : ℝ) ≤ (S.card : ℝ) := by
  classical
  let comps : Finset (Finset (Fin G.numV)) := Finset.univ.image (avoidComp G S)
  have hcomp_disj : ∀ U₁ ∈ comps, ∀ U₂ ∈ comps, U₁ ≠ U₂ → Disjoint U₁ U₂ := by
    intro U₁ h1 U₂ h2 hne
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [avoidComp, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    apply hne; ext y
    simp only [avoidComp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1y => (reachAvoid_equiv G S).2.2 v₂ x y hx2
        ((reachAvoid_equiv G S).2.2 x v₁ y ((reachAvoid_equiv G S).2.1 v₁ x hx1) h1y),
      fun h2y => (reachAvoid_equiv G S).2.2 v₁ x y hx1
        ((reachAvoid_equiv G S).2.2 x v₂ y ((reachAvoid_equiv G S).2.1 v₂ x hx2) h2y)⟩
  have hcomp_part : comps.biUnion id = Finset.univ := by
    ext v; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨avoidComp G S v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, (reachAvoid_equiv G S).1 v⟩⟩
  have hsum_card : ∑ U ∈ comps, U.card = G.numV := by
    have h := Finset.card_biUnion (s := comps) (t := id) (fun U₁ h1 U₂ h2 hne => hcomp_disj U₁ h1 U₂ h2 hne)
    rw [hcomp_part, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
  have hex_giant : ∃ U ∈ comps, G.numV < 2 * U.card := by
    by_contra hall
    push Not at hall
    have hsum_bd : ∑ U ∈ comps, ((G.edgeBoundary U).card : ℝ) ≤ 2 * (S.card : ℝ) := by
      have hnat : ∑ U ∈ comps, (G.edgeBoundary U).card ≤ 2 * S.card := by
        have hrew : ∀ U ∈ comps, (G.edgeBoundary U).card =
            ∑ e ∈ S, if e ∈ G.edgeBoundary U then 1 else 0 := fun U hU => by
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hU
          rw [← Finset.card_filter]
          congr 1; ext e; simp only [Finset.mem_filter]
          exact ⟨fun he => ⟨edgeBoundary_avoidComp_subset G S v he, he⟩, fun h => h.2⟩
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        have hperE : ∀ e ∈ S, (∑ U ∈ comps, if e ∈ G.edgeBoundary U then 1 else 0) ≤ 2 := fun e _ => by
          rw [← Finset.card_filter]
          have hsub : (comps.filter fun U => e ∈ G.edgeBoundary U) ⊆
              ({avoidComp G S (G.endpoints e).1, avoidComp G S (G.endpoints e).2} : Finset _) := by
            intro U hU
            obtain ⟨hUc, heU⟩ := Finset.mem_filter.mp hU
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hUc
            rw [UrqGraph.mem_edgeBoundary] at heU
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have hsame : ∀ x, x ∈ avoidComp G S v → avoidComp G S v = avoidComp G S x := fun x hx => by
              have hrx : ReachAvoid G S v x := (Finset.mem_filter.mp hx).2
              ext y; simp only [avoidComp, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => (reachAvoid_equiv G S).2.2 x v y ((reachAvoid_equiv G S).2.1 v x hrx) h,
                fun h => (reachAvoid_equiv G S).2.2 v x y hrx h⟩
            rcases heU with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl (hsame _ h1)
            · exact Or.inr (hsame _ h2)
          calc (comps.filter fun U => e ∈ G.edgeBoundary U).card
              ≤ ({avoidComp G S (G.endpoints e).1, avoidComp G S (G.endpoints e).2} : Finset _).card :=
                Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        calc ∑ e ∈ S, ∑ U ∈ comps, (if e ∈ G.edgeBoundary U then 1 else 0)
            ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum hperE
          _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    have hsum_exp : h * (G.numV : ℝ) ≤ ∑ U ∈ comps, ((G.edgeBoundary U).card : ℝ) := by
      calc h * (G.numV : ℝ) = ∑ U ∈ comps, h * (U.card : ℝ) := by
              rw [← Finset.mul_sum, ← Nat.cast_sum, hsum_card]
        _ ≤ ∑ U ∈ comps, ((G.edgeBoundary U).card : ℝ) :=
              Finset.sum_le_sum fun U hU => hexp U (hall U hU)
    linarith
  obtain ⟨Giant, hGc, hGbig⟩ := hex_giant
  obtain ⟨v0, _, rfl⟩ := Finset.mem_image.mp hGc
  refine ⟨avoidComp G S v0, hGbig, ?_, edgeBoundary_avoidComp_subset G S v0, ?_⟩
  · intro u hu w hw
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hw).2
    exact (reachAvoid_equiv G S).2.2 u v0 w ((reachAvoid_equiv G S).2.1 v0 u h1) h2
  · have hcompl_le : 2 * (avoidComp G S v0)ᶜ.card ≤ G.numV := by
      have hcard := Finset.card_compl (avoidComp G S v0)
      rw [Fintype.card_fin] at hcard; omega
    calc h * ((avoidComp G S v0)ᶜ.card : ℝ)
        ≤ ((G.edgeBoundary (avoidComp G S v0)ᶜ).card : ℝ) := hexp _ hcompl_le
      _ = ((G.edgeBoundary (avoidComp G S v0)).card : ℝ) := by rw [G.edgeBoundary_compl]
      _ ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card (edgeBoundary_avoidComp_subset G S v0)

/-- Parity elimination on a connected subset `Giant`: given any `z` and any two distinct vertices
`u, v ∈ Giant`, flipping an `S`-avoiding walk between `u` and `v` removes both from `violSet` (if
both were violated) without altering any edge in `S`. -/
theorem eliminate_viol_pair_in_giant {G : UrqGraph} {σ : VertexCharge G.numV}
    {S : Finset (Fin G.numE)} {Giant : Finset (Fin G.numV)}
    (hreach : ∀ u ∈ Giant, ∀ v ∈ Giant, ReachAvoid G S u v)
    (z : EdgeAssign G.numE) :
    ∃ z' : EdgeAssign G.numE,
      (∀ e ∈ S, z' e = z e) ∧
      (∀ v, v ∉ Giant → (v ∈ violSet G σ z' ↔ v ∈ violSet G σ z)) ∧
      ((violSet G σ z' ∩ Giant).card ≤ 1) := by
  classical
  suffices hind : ∀ k : ℕ, ∀ z0 : EdgeAssign G.numE,
      (violSet G σ z0 ∩ Giant).card = k →
      ∃ z' : EdgeAssign G.numE,
        (∀ e ∈ S, z' e = z0 e) ∧
        (∀ v, v ∉ Giant → (v ∈ violSet G σ z' ↔ v ∈ violSet G σ z0)) ∧
        ((violSet G σ z' ∩ Giant).card ≤ 1) by
    exact hind _ z rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z0 hk
    by_cases hle : k ≤ 1
    · exact ⟨z0, fun _ _ => rfl, fun _ _ => Iff.rfl, hk ▸ hle⟩
    · have h2 : 1 < (violSet G σ z0 ∩ Giant).card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
      obtain ⟨huV, huG⟩ := Finset.mem_inter.mp hu
      obtain ⟨hvV, hvG⟩ := Finset.mem_inter.mp hv
      obtain ⟨⟨p, hp⟩⟩ := hreach u huG v hvG
      let z1 := z0 + p.indicator
      have hz1_S : ∀ e ∈ S, z1 e = z0 e := fun e he => by
        simp [z1, Pi.add_apply, p.indicator_eq_zero_of_avoids hp he]
      have hz1_viol : violSet G σ z1 = ((violSet G σ z0).erase u).erase v := by
        ext x
        simp only [mem_violSet, Finset.mem_erase, z1, tseitin_flip_path_satisfies_except_endpoints]
        by_cases hxu : x = u
        · subst hxu
          have hne : vertexParity G z0 x ≠ σ x := (mem_violSet G σ z0 x).mp huV
          have heq := (zmod2_ne_iff_eq_add_one _ _).mp hne
          simp [huv, heq, add_assoc, zmod2_add_self]
        · by_cases hxv : x = v
          · subst hxv
            have hne : vertexParity G z0 x ≠ σ x := (mem_violSet G σ z0 x).mp hvV
            have heq := (zmod2_ne_iff_eq_add_one _ _).mp hne
            simp [hxu, heq, add_assoc, zmod2_add_self]
          · simp [hxu, hxv]
      have hz1_out : ∀ x, x ∉ Giant → (x ∈ violSet G σ z1 ↔ x ∈ violSet G σ z0) := fun x hx => by
        rw [hz1_viol]; simp only [Finset.mem_erase]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨fun heq => hx (heq ▸ hvG), fun heq => hx (heq ▸ huG), h⟩⟩
      have hcard1 : (violSet G σ z1 ∩ Giant).card < k := by
        have heq_inter : violSet G σ z1 ∩ Giant = ((violSet G σ z0 ∩ Giant).erase u).erase v := by
          rw [hz1_viol]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
        rw [heq_inter, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
          Finset.card_erase_of_mem hu]; omega
      obtain ⟨z', hz'S, hz'out, hz'le⟩ := ih _ hcard1 z1 rfl
      exact ⟨z', fun e he => (hz'S e he).trans (hz1_S e he),
        fun x hx => (hz'out x hx).trans (hz1_out x hx), hz'le⟩

/-- **GJW16 Claim 15, Lemma 16, & Claim 17 (`cube_mu5_ge_ratio_mu3`):**
For any connected `h`-edge-expander `G` (`5 ≤ G.numV`, `0 < h`) with odd charge `σ`, and any
conjunction `c : Cube G.numE` (`2 * c.width < h * G.numV`) that vanishes on all `1`-violation
inputs (`∀ z, |viol(z)| = 1 → c.mem z = false`), the counts of accepted `5`-violation and
`3`-violation assignments satisfy:
`((Finset.univ.filter (fun z => |viol(z)| = 5 ∧ c.mem z)).card : ℝ) / (G.numV.choose 5) ≥
  (10 / 3) * (1 - 2 * c.width / (h * (G.numV - 4))) *
  ((Finset.univ.filter (fun z => |viol(z)| = 3 ∧ c.mem z)).card : ℝ) / (G.numV.choose 3)`. -/
theorem cube_mu5_ge_ratio_mu3 {G : UrqGraph} (hn : 5 ≤ G.numV)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ)
    {h : ℝ} (hh : 0 < h) (hexp : HasEdgeExpansion G h)
    (c : Cube G.numE) (hcw : 2 * (c.width : ℝ) < h * (G.numV : ℝ))
    (hzero1 : ∀ z : Assignment G.numE, (violSet G σ (boolToAssign z)).card = 1 → c.mem z = false) :
    (10 / 3 : ℝ) * (1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) *
        (((Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = 3 ∧ c.mem z = true).card : ℝ) /
          (G.numV.choose 3 : ℝ)) ≤
      (((Finset.univ.filter fun z : Assignment G.numE =>
          (violSet G σ (boolToAssign z)).card = 5 ∧ c.mem z = true).card : ℝ) /
        (G.numV.choose 5 : ℝ)) := by
  classical
  let S : Finset (Fin G.numE) := c.fixed.toFinset
  have hScard : S.card = c.width := by
    rw [List.toFinset_card_of_nodup c.fixed_nodup]; rfl
  have hSlt : 2 * (S.card : ℝ) < h * (G.numV : ℝ) := by rw [hScard]; exact hcw
  obtain ⟨Giant, hGbig, hGreach, hGbd, hSmall_le⟩ := exists_giant_component_avoid hh hexp S hSlt
  let Small : Finset (Fin G.numV) := Giantᶜ
  have hq_le : (Small.card : ℝ) ≤ (c.width : ℝ) / h := by
    rw [le_div_iff₀ hh]; rw [hScard] at hSmall_le; linarith
  -- Refine `c` over all edges incident to `Small` (`S' = S ∪ E_small`).
  let Esmall : Finset (Fin G.numE) :=
    Finset.univ.filter fun e => (G.endpoints e).1 ∈ Small ∨ (G.endpoints e).2 ∈ Small
  let S' : Finset (Fin G.numE) := S ∪ Esmall
  have hGreach' : ∀ u ∈ Giant, ∀ v ∈ Giant, ReachAvoid G S' u v := by
    intro u hu v hv
    obtain ⟨⟨p, hp⟩⟩ := hGreach u hu v hv
    have hp' : ∀ {a b : Fin G.numV} (q : EdgeWalk G a b),
        a ∈ Giant → q.Avoids S → q.Avoids S' := by
      intro a b q
      induction q with
      | nil _ => intro _ _; trivial
      | @cons x y w e he rest ih =>
        intro hx hq
        have hy : y ∈ Giant := by
          by_contra hyS
          have hbe : e ∈ G.edgeBoundary Giant := by
            rw [UrqGraph.mem_edgeBoundary]
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hx, hyS⟩
            · exact Or.inr ⟨hyS, hx⟩
          exact hq.1 (hGbd hbe)
        have he_not_Esmall : e ∉ Esmall := by
          simp only [Esmall, Small, Finset.mem_filter, Finset.mem_univ, Finset.mem_compl, true_and,
            not_or, not_not]
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hx, hy⟩
          · exact ⟨hy, hx⟩
        exact ⟨Finset.notMem_union.mpr ⟨hq.1, he_not_Esmall⟩, ih hy hq.2⟩
    exact ⟨⟨p, hp' p hu hp⟩⟩
  -- For any fixed edge values `α : S' → Bool` compatible with `c`, define predicate `inSub α z`.
  let inSub (α : S' → Bool) (z : Assignment G.numE) : Prop :=
    c.mem z = true ∧ ∀ e : S', z e.1 = α e
  -- Claim 15 for each refined subcube `α`: if `inSub α` accepts any `z`, it witnesses `≥ 2`
  -- violated vertices in `Small` (which are identical for ALL `z` satisfying `inSub α`).
  have hsmall_fixed : ∀ (α : S' → Bool) (z₁ z₂ : Assignment G.numE),
      inSub α z₁ → inSub α z₂ →
      violSet G σ (boolToAssign z₁) ∩ Small = violSet G σ (boolToAssign z₂) ∩ Small := by
    intro α z₁ z₂ h1 h2
    ext v; simp only [Finset.mem_inter, mem_violSet]
    refine and_congr_left fun hvS => ?_
    have hpar : vertexParity G (boolToAssign z₁) v = vertexParity G (boolToAssign z₂) v := by
      unfold vertexParity boolToAssign
      refine Finset.sum_congr rfl fun e he => ?_
      have heS' : e ∈ S' := by
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩)
        rw [UrqGraph.mem_incEdges] at he
        rcases he with h1' | h2'
        · exact Or.inl (h1'.symm ▸ hvS)
        · exact Or.inr (h2'.symm ▸ hvS)
      rw [h1.2 ⟨e, heS'⟩, h2.2 ⟨e, heS'⟩]
    rw [hpar]
  have hclaim15 : ∀ (α : S' → Bool) (z : Assignment G.numE),
      inSub α z → 2 ≤ (violSet G σ (boolToAssign z) ∩ Small).card := by
    intro α z hz
    by_contra hlt
    have hle1 : (violSet G σ (boolToAssign z) ∩ Small).card ≤ 1 := by omega
    obtain ⟨z', hz'S', hz'out, hz'G⟩ := eliminate_viol_pair_in_giant hGreach' (boolToAssign z)
    let zb : Assignment G.numE := assignToBool z'
    have hzb_eq : boolToAssign zb = z' := boolToAssign_assignToBool z'
    have hzb_mem : c.mem zb = true := by
      have hcz := hz.1
      simp only [Cube.mem, List.all_eq_true, beq_iff_eq] at hcz ⊢
      intro e he
      have heS' : e ∈ S' := Finset.mem_union_left _ (List.mem_toFinset.mpr he)
      have heq := hz'S' e heS'
      rw [← hzb_eq] at heq
      have hbeq : zb e = z e := by
        cases h1 : zb e <;> cases h2 : z e <;> simp [boolToAssign, boolToZMod2, h1, h2] at heq ⊢
      rw [hbeq]; exact hcz e he
    have htot_le2 : (violSet G σ z').card ≤ 2 := by
      have hpart : (violSet G σ z').card =
          (violSet G σ z' ∩ Giant).card + (violSet G σ z' ∩ Small).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).2) (Finset.mem_inter.mp hx1).2)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      have hS_eq : violSet G σ z' ∩ Small = violSet G σ (boolToAssign z) ∩ Small := by
        ext v; simp only [Finset.mem_inter]
        exact and_congr_left fun hvS => hz'out v (Finset.mem_compl.mp hvS)
      rw [hpart, hS_eq]; omega
    have hodd' := violSet_odd_card G σ hodd z'
    have hcard1 : (violSet G σ (boolToAssign zb)).card = 1 := by
      rw [hzb_eq]; obtain ⟨t, ht⟩ := hodd'; omega
    have hfalse := hzero1 zb hcard1
    rw [hzb_mem] at hfalse; cases hfalse
  -- Lemma 16 & Claim 17 per subcube `α`: exact double counting via `S'`-avoiding walks in `Giant`.
  have hch3_pos : (0 : ℝ) < (G.numV.choose 3 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch5_pos : (0 : ℝ) < (G.numV.choose 5 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hperAlpha : ∀ α : S' → Bool,
      (10 / 3 : ℝ) * (1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) *
          (((Finset.univ.filter fun z : Assignment G.numE =>
              (violSet G σ (boolToAssign z)).card = 3 ∧ inSub α z).card : ℝ) /
            (G.numV.choose 3 : ℝ)) ≤
        (((Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = 5 ∧ inSub α z).card : ℝ) /
          (G.numV.choose 5 : ℝ)) := by
    intro α
    let A3 := Finset.univ.filter fun z : Assignment G.numE =>
      (violSet G σ (boolToAssign z)).card = 3 ∧ inSub α z
    let A5 := Finset.univ.filter fun z : Assignment G.numE =>
      (violSet G σ (boolToAssign z)).card = 5 ∧ inSub α z
    by_cases hA3_empty : A3 = ∅
    · change (10 / 3 : ℝ) * (1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) *
          ((A3.card : ℝ) / (G.numV.choose 3 : ℝ)) ≤
        ((A5.card : ℝ) / (G.numV.choose 5 : ℝ))
      rw [hA3_empty]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
      exact div_nonneg (Nat.cast_nonneg _) hch5_pos.le
    · obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr hA3_empty
      have hz0_sub : inSub α z0 := (Finset.mem_filter.mp hz0).2.2
      have hge2 := hclaim15 α z0 hz0_sub
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (violSet G σ (boolToAssign z0) ∩ Small).card)
      have hv1S : v1 ∈ Small := (Finset.mem_inter.mp hv1).2
      have hv2S : v2 ∈ Small := (Finset.mem_inter.mp hv2).2
      have hv12_in : ∀ z : Assignment G.numE, inSub α z →
          v1 ∈ violSet G σ (boolToAssign z) ∧ v2 ∈ violSet G σ (boolToAssign z) := fun z hz => by
        have hEq := hsmall_fixed α z z0 hz hz0_sub
        exact ⟨(Finset.mem_inter.mp (hEq.symm ▸ hv1)).1, (Finset.mem_inter.mp (hEq.symm ▸ hv2)).1⟩
      -- If `Giant.card ≤ 2`, the factor `1 - 2 * c.width / (h * (n - 4)) ≤ 0`, so LHS ≤ 0 ≤ RHS.
      by_cases hG3 : Giant.card ≤ 2
      · have hq_ge : G.numV - 2 ≤ Small.card := by
          have hc := Finset.card_compl Giant; rw [Fintype.card_fin] at hc; omega
        have hfac_le : 1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ)) ≤ 0 := by
          have hn4_pos : (0 : ℝ) < ((G.numV - 4 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have h1 : ((G.numV - 4 : ℕ) : ℝ) ≤ 2 * (Small.card : ℝ) := by
            have : G.numV - 4 ≤ 2 * Small.card := by omega
            exact_mod_cast this
          have h2 : h * ((G.numV - 4 : ℕ) : ℝ) ≤ 2 * (c.width : ℝ) := by
            have := mul_le_mul_of_nonneg_left hq_le (by positivity : (0 : ℝ) ≤ 2 * h)
            have hsimp : 2 * h * ((c.width : ℝ) / h) = 2 * (c.width : ℝ) := by
              field_simp [ne_of_gt hh]
            nlinarith
          have hge1 : (1 : ℝ) ≤ 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ)) :=
            (one_le_div (mul_pos hh hn4_pos)).mpr h2
          linarith
        have hLHS_le : (10 / 3 : ℝ) * (1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) *
            ((A3.card : ℝ) / (G.numV.choose 3 : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hfac_le)
            (div_nonneg (Nat.cast_nonneg _) hch3_pos.le)
        exact le_trans hLHS_le (div_nonneg (Nat.cast_nonneg _) hch5_pos.le)
      · -- Main case `3 ≤ Giant.card`: double-count pairs `(z3 ∈ A3, P ∈ powersetCard 2 (Giant \ viol(z3)))`.
        have hG_ge3 : 3 ≤ Giant.card := by omega
        -- For every `z3 ∈ A3` and every 2-set `{u, v} ⊆ Giant \ viol(z3)`, flipping an `S'`-avoiding
        -- walk from `u` to `v` gives a unique `z5 ∈ A5` with `viol(z5) = viol(z3) ∪ {u, v}`.
        let pickWalk (P : Finset (Fin G.numV)) : EdgeAssign G.numE :=
          if hP : ∃ u v, u ∈ Giant ∧ v ∈ Giant ∧ u ≠ v ∧ P = {u, v} then
            let u := Classical.choose hP
            let hPu := Classical.choose_spec hP
            let v := Classical.choose hPu
            let hPuv := Classical.choose_spec hPu
            (Classical.choice (hGreach' u hPuv.1 v hPuv.2.1)).1.indicator
          else 0
        have hpick_spec : ∀ {u v : Fin G.numV}, u ∈ Giant → v ∈ Giant → u ≠ v →
            (∀ e ∈ S', pickWalk {u, v} e = 0) ∧
            (∀ z : EdgeAssign G.numE,
              violSet G σ (z + pickWalk {u, v}) = symmDiff (violSet G σ z) {u, v}) := by
          intro u v hu hv huv
          have hP : ∃ u' v', u' ∈ Giant ∧ v' ∈ Giant ∧ u' ≠ v' ∧ ({u, v} : Finset _) = {u', v'} :=
            ⟨u, v, hu, hv, huv, rfl⟩
          simp only [pickWalk, hP, ↓reduceDIte]
          set u' := Classical.choose hP
          set v' := Classical.choose (Classical.choose_spec hP)
          have hspec := Classical.choose_spec (Classical.choose_spec hP)
          have hu'v' : u' ≠ v' := hspec.2.2.1
          have heqset : ({u, v} : Finset (Fin G.numV)) = {u', v'} := hspec.2.2.2
          set p := Classical.choice (hGreach' u' hspec.1 v' hspec.2.1)
          refine ⟨fun e he => p.1.indicator_eq_zero_of_avoids p.2 he, fun z => ?_⟩
          have hpar : ∀ x : Fin G.numV,
              vertexParity G p.1.indicator x = if x ∈ ({u, v} : Finset (Fin G.numV)) then 1 else 0 := by
            intro x
            have h0 := tseitin_flip_path_satisfies_except_endpoints p.1 0 x
            simp only [zero_add, vertexParity_zero] at h0
            rw [h0, heqset]
            by_cases h1 : x = u'
            · subst h1; simp [hu'v']
            · by_cases h2 : x = v'
              · subst h2; simp [h1]
              · simp [h1, h2]
          exact violSet_add_parity_set G σ z p.1.indicator {u, v} hpar
        -- Build the bipartite incidence set `Pairs = {(z3, P) | z3 ∈ A3 ∧ P ∈ powersetCard 2 (Giant \ viol(z3))}`.
        let Pairs : Finset (Assignment G.numE × Finset (Fin G.numV)) :=
          A3.biUnion fun z3 =>
            ((Giant \ violSet G σ (boolToAssign z3)).powersetCard 2).image fun P => (z3, P)
        have hPairs_ge : (Giant.card - 1).choose 2 * A3.card ≤ Pairs.card := by
          have hdisj : ∀ z1 ∈ A3, ∀ z2 ∈ A3, z1 ≠ z2 →
              Disjoint (((Giant \ violSet G σ (boolToAssign z1)).powersetCard 2).image fun P => (z1, P))
                (((Giant \ violSet G σ (boolToAssign z2)).powersetCard 2).image fun P => (z2, P)) := by
            intro z1 _ z2 _ hne
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
            exact hne (congrArg Prod.fst heq).symm
          rw [Finset.card_biUnion hdisj]
          have hperZ : ∀ z3 ∈ A3, (Giant.card - 1).choose 2 ≤
              (((Giant \ violSet G σ (boolToAssign z3)).powersetCard 2).image fun P => (z3, P)).card := by
            intro z3 hz3
            rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
              Finset.card_powersetCard]
            refine Nat.choose_le_choose 2 ?_
            have hsub : violSet G σ (boolToAssign z3) ∩ Giant ⊆
                ((violSet G σ (boolToAssign z3)).erase v1).erase v2 := by
              intro x hx
              obtain ⟨hxV, hxG⟩ := Finset.mem_inter.mp hx
              refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_compl.mp hv2S) (heq ▸ hxG),
                Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_compl.mp hv1S) (heq ▸ hxG), hxV⟩⟩
            have h12 := hv12_in z3 (Finset.mem_filter.mp hz3).2.2
            have hinter_le : (violSet G σ (boolToAssign z3) ∩ Giant).card ≤ 1 := by
              calc (violSet G σ (boolToAssign z3) ∩ Giant).card
                  ≤ (((violSet G σ (boolToAssign z3)).erase v1).erase v2).card := Finset.card_le_card hsub
                _ = 1 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, h12.2⟩),
                      Finset.card_erase_of_mem h12.1, (Finset.mem_filter.mp hz3).2.1]
            have hsdiff := Finset.card_sdiff_add_card_inter Giant (violSet G σ (boolToAssign z3))
            rw [Finset.inter_comm] at hsdiff
            omega
          calc (Giant.card - 1).choose 2 * A3.card
              = ∑ _z3 ∈ A3, (Giant.card - 1).choose 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ z3 ∈ A3, _ := Finset.sum_le_sum hperZ
        -- Map `(z3, P) ↦ assignToBool (boolToAssign z3 + pickWalk P) ∈ A5` has fibers of size `≤ 3`.
        let stepMap (pr : Assignment G.numE × Finset (Fin G.numV)) : Assignment G.numE :=
          assignToBool (boolToAssign pr.1 + pickWalk pr.2)
        have hstep_maps : ∀ pr ∈ Pairs, stepMap pr ∈ A5 := by
          intro ⟨z3, P⟩ hpr
          obtain ⟨z3', hz3', hmem⟩ := Finset.mem_biUnion.mp hpr
          obtain ⟨P', hP', heq⟩ := Finset.mem_image.mp hmem
          obtain ⟨hz3_eq, hP_eq⟩ := Prod.mk.inj heq
          subst hz3_eq; subst hP_eq
          obtain ⟨hPsub, hPcard⟩ := Finset.mem_powersetCard.mp hP'
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hPcard
          have huG : u ∈ Giant := (Finset.mem_sdiff.mp (hPsub (Finset.mem_insert_self u {v}))).1
          have hvG : v ∈ Giant :=
            (Finset.mem_sdiff.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).1
          have huN : u ∉ violSet G σ (boolToAssign z3') :=
            (Finset.mem_sdiff.mp (hPsub (Finset.mem_insert_self u {v}))).2
          have hvN : v ∉ violSet G σ (boolToAssign z3') :=
            (Finset.mem_sdiff.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).2
          obtain ⟨hS0, hviol_sym⟩ := hpick_spec huG hvG huv
          have hz3_f := Finset.mem_filter.mp hz3'
          simp only [A5, Finset.mem_filter, Finset.mem_univ, true_and, stepMap,
            boolToAssign_assignToBool]
          refine ⟨?_, ?_, ?_⟩
          · rw [hviol_sym]
            have hdisj : Disjoint (violSet G σ (boolToAssign z3')) ({u, v} : Finset (Fin G.numV)) := by
              rw [Finset.disjoint_right]
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hsd : symmDiff (violSet G σ (boolToAssign z3')) {u, v} =
                violSet G σ (boolToAssign z3') ∪ {u, v} := by
              ext x; simp only [Finset.mem_symmDiff, Finset.mem_union]
              exact ⟨fun h => h.elim (fun a => Or.inl a.1) (fun b => Or.inr b.1),
                fun h => h.elim (fun a => Or.inl ⟨a, Finset.disjoint_left.mp hdisj a⟩)
                  (fun b => Or.inr ⟨b, Finset.disjoint_right.mp hdisj b⟩)⟩
            rw [hsd, Finset.card_union_of_disjoint hdisj, hz3_f.2.1, Finset.card_pair huv]
          · have hcz := hz3_f.2.2.1
            simp only [Cube.mem, List.all_eq_true, beq_iff_eq] at hcz ⊢
            intro e he
            have heS' : e ∈ S' := Finset.mem_union_left _ (List.mem_toFinset.mpr he)
            simp only [assignToBool, Pi.add_apply, hS0 e heS', add_zero, boolToAssign,
              zmod2ToBool_boolToZMod2]
            exact hcz e he
          · intro e
            simp only [assignToBool, Pi.add_apply, hS0 e.1 e.2, add_zero, boolToAssign,
              zmod2ToBool_boolToZMod2]
            exact hz3_f.2.2.2 e
        have hPairs_le : Pairs.card ≤ 3 * A5.card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := stepMap) (t := A5) (fun pr hpr => hstep_maps pr hpr)]
          have hfib : ∀ z5 ∈ A5, (Pairs.filter fun pr => stepMap pr = z5).card ≤ 3 := by
            intro z5 hz5
            let rem : Finset (Fin G.numV) := ((violSet G σ (boolToAssign z5)).erase v1).erase v2
            have hrem_card : rem.card = 3 := by
              have h12 := hv12_in z5 (Finset.mem_filter.mp hz5).2.2
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, h12.2⟩),
                Finset.card_erase_of_mem h12.1, (Finset.mem_filter.mp hz5).2.1]
            have hinj : Set.InjOn (fun pr : Assignment G.numE × Finset (Fin G.numV) => pr.2)
                ((Pairs.filter fun pr => stepMap pr = z5) : Set _) := by
              intro ⟨z1, P1⟩ h1 ⟨z2, P2⟩ h2 hPeq
              dsimp only at hPeq; subst hPeq
              have hs1 := (Finset.mem_filter.mp h1).2
              have hs2 := (Finset.mem_filter.mp h2).2
              have hz_eq : boolToAssign z1 + pickWalk P1 = boolToAssign z2 + pickWalk P1 := by
                have := congrArg boolToAssign (hs1.trans hs2.symm)
                simpa only [stepMap, boolToAssign_assignToBool] using this
              have hba : boolToAssign z1 = boolToAssign z2 := by
                calc boolToAssign z1 = boolToAssign z1 + pickWalk P1 + pickWalk P1 := by
                        rw [add_assoc, edgeAssign_add_self, add_zero]
                  _ = boolToAssign z2 + pickWalk P1 + pickWalk P1 := by rw [hz_eq]
                  _ = boolToAssign z2 := by rw [add_assoc, edgeAssign_add_self, add_zero]
              have hz12 : z1 = z2 := by
                have := congrArg assignToBool hba
                simpa only [assignToBool_boolToAssign] using this
              rw [hz12]
            have hsub : (Pairs.filter fun pr => stepMap pr = z5).image Prod.snd ⊆
                rem.powersetCard 2 := by
              intro P hP
              obtain ⟨⟨z3, P'⟩, hmem, rfl⟩ := Finset.mem_image.mp hP
              obtain ⟨hpr, hstep_eq⟩ := Finset.mem_filter.mp hmem
              obtain ⟨z3', hz3', hbi⟩ := Finset.mem_biUnion.mp hpr
              obtain ⟨P'', hP'', heq⟩ := Finset.mem_image.mp hbi
              obtain ⟨hz3_eq, hP_eq⟩ := Prod.mk.inj heq
              subst hz3_eq; subst hP_eq
              obtain ⟨hPsub, hPcard⟩ := Finset.mem_powersetCard.mp hP''
              obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hPcard
              have huG : u ∈ Giant := (Finset.mem_sdiff.mp (hPsub (Finset.mem_insert_self u {v}))).1
              have hvG : v ∈ Giant :=
                (Finset.mem_sdiff.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).1
              have huN : u ∉ violSet G σ (boolToAssign z3') :=
                (Finset.mem_sdiff.mp (hPsub (Finset.mem_insert_self u {v}))).2
              have hvN : v ∉ violSet G σ (boolToAssign z3') :=
                (Finset.mem_sdiff.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).2
              obtain ⟨_, hviol_sym⟩ := hpick_spec huG hvG huv
              have hv5 : violSet G σ (boolToAssign z5) =
                  symmDiff (violSet G σ (boolToAssign z3')) {u, v} := by
                rw [← hstep_eq]; dsimp only [stepMap]; rw [boolToAssign_assignToBool, hviol_sym]
              refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair huv⟩
              intro x hx
              simp only [rem, Finset.mem_erase]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ⟨fun h => (Finset.mem_compl.mp hv2S) (h ▸ huG),
                  fun h => (Finset.mem_compl.mp hv1S) (h ▸ huG),
                  hv5.symm ▸ Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_insert_self _ _, huN⟩)⟩
              · exact ⟨fun h => (Finset.mem_compl.mp hv2S) (h ▸ hvG),
                  fun h => (Finset.mem_compl.mp hv1S) (h ▸ hvG),
                  hv5.symm ▸ Finset.mem_symmDiff.mpr
                    (Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hvN⟩)⟩
            calc (Pairs.filter fun pr => stepMap pr = z5).card
                = ((Pairs.filter fun pr => stepMap pr = z5).image Prod.snd).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (rem.powersetCard 2).card := Finset.card_le_card hsub
              _ = 3 := by rw [Finset.card_powersetCard, hrem_card]; decide
          calc ∑ z5 ∈ A5, (Pairs.filter fun pr => stepMap pr = z5).card
              ≤ ∑ _z5 ∈ A5, 3 := Finset.sum_le_sum hfib
            _ = 3 * A5.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hcount_nat : (Giant.card - 1).choose 2 * A3.card ≤ 3 * A5.card :=
          le_trans hPairs_ge hPairs_le
        have hcount_real : (((Giant.card - 1).choose 2 : ℕ) : ℝ) * (A3.card : ℝ) ≤
            3 * (A5.card : ℝ) := by exact_mod_cast hcount_nat
        -- Algebraic comparison `((g - 1).choose 2 / 3) * (n.choose 3 / n.choose 5) ≥ (10/3) * (1 - 2*w/(h*(n-4)))`.
        have hchoose_id :
            (G.numV.choose 5 : ℝ) * 20 =
              (G.numV.choose 3 : ℝ) * (((G.numV - 3 : ℕ) : ℝ) * ((G.numV - 4 : ℕ) : ℝ)) := by
          have hnat : G.numV.choose 5 * 20 = G.numV.choose 3 * ((G.numV - 3) * (G.numV - 4)) := by
            have h1 := Nat.choose_succ_right_eq G.numV 3
            have h2 := Nat.choose_succ_right_eq G.numV 4
            nlinarith
          exact_mod_cast hnat
        have hch2 : 2 * (((Giant.card - 1).choose 2 : ℕ) : ℝ) =
            ((Giant.card - 1 : ℕ) : ℝ) * ((Giant.card - 2 : ℕ) : ℝ) := by
          have hnat : 2 * (Giant.card - 1).choose 2 = (Giant.card - 1) * (Giant.card - 2) := by
            rw [Nat.choose_two_right]
            have heven : Even ((Giant.card - 1) * (Giant.card - 1 - 1)) := by
              rcases Nat.even_or_odd (Giant.card - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
              · exact ⟨t * (Giant.card - 1 - 1), by rw [ht]; ring⟩
              · have hsub : Giant.card - 1 - 1 = 2 * t := by omega
                exact ⟨(Giant.card - 1) * t, by rw [hsub]; ring⟩
            obtain ⟨t, ht⟩ := heven
            have : Giant.card - 1 - 1 = Giant.card - 2 := by omega
            rw [this] at ht ⊢; omega
          exact_mod_cast hnat
        have hq_ge2 : 2 ≤ Small.card := by
          have : ({v1, v2} : Finset (Fin G.numV)) ⊆ Small := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          calc 2 = ({v1, v2} : Finset (Fin G.numV)).card := (Finset.card_pair hv12).symm
            _ ≤ Small.card := Finset.card_le_card this
        have hG_add_q : Giant.card + Small.card = G.numV := by
          have hle : Giant.card ≤ G.numV := by simpa using Finset.card_le_univ Giant
          have hc := Finset.card_compl Giant; rw [Fintype.card_fin] at hc
          dsimp only [Small]; omega
        have hbernoulli :
            ((G.numV - 3 : ℕ) : ℝ) * ((G.numV - 4 : ℕ) : ℝ) *
              (1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) ≤
            ((Giant.card - 1 : ℕ) : ℝ) * ((Giant.card - 2 : ℕ) : ℝ) := by
          have hn4_pos : (0 : ℝ) < ((G.numV - 4 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          let a : ℝ := ((Small.card - 2 : ℕ) : ℝ)
          have ha_nn : 0 ≤ a := Nat.cast_nonneg _
          have ha_le : a ≤ (c.width : ℝ) / h := by
            have h1 : a ≤ (Small.card : ℝ) := by dsimp only [a]; exact_mod_cast Nat.sub_le Small.card 2
            exact le_trans h1 hq_le
          have hg1 : ((Giant.card - 1 : ℕ) : ℝ) = ((G.numV - 3 : ℕ) : ℝ) - a := by
            have h1 : Giant.card - 1 + (Small.card - 2) = G.numV - 3 := by omega
            have hr : ((Giant.card - 1 : ℕ) : ℝ) + a = ((G.numV - 3 : ℕ) : ℝ) := by
              dsimp only [a]; exact_mod_cast h1
            linarith
          have hg2 : ((Giant.card - 2 : ℕ) : ℝ) = ((G.numV - 4 : ℕ) : ℝ) - a := by
            have h1 : Giant.card - 2 + (Small.card - 2) = G.numV - 4 := by omega
            have hr : ((Giant.card - 2 : ℕ) : ℝ) + a = ((G.numV - 4 : ℕ) : ℝ) := by
              dsimp only [a]; exact_mod_cast h1
            linarith
          have hdiff : ((G.numV - 3 : ℕ) : ℝ) = ((G.numV - 4 : ℕ) : ℝ) + 1 := by
            have : G.numV - 3 = (G.numV - 4) + 1 := by omega
            exact_mod_cast this
          have hLHS_simp :
              ((G.numV - 3 : ℕ) : ℝ) * ((G.numV - 4 : ℕ) : ℝ) *
                (1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) =
              ((G.numV - 3 : ℕ) : ℝ) * ((G.numV - 4 : ℕ) : ℝ) -
                2 * ((G.numV - 3 : ℕ) : ℝ) * ((c.width : ℝ) / h) := by
            field_simp [ne_of_gt hh, ne_of_gt hn4_pos]
          rw [hLHS_simp, hg1, hg2]
          nlinarith [hdiff, ha_nn, ha_le, show (0 : ℝ) ≤ ((G.numV - 3 : ℕ) : ℝ) by positivity]
        have hstep1 :
            (10 / 3 : ℝ) * (1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) *
              ((G.numV.choose 5 : ℝ) / (G.numV.choose 3 : ℝ)) ≤
            (((Giant.card - 1).choose 2 : ℕ) : ℝ) / 3 := by
          have hmul :
              ((G.numV.choose 5 : ℝ) / (G.numV.choose 3 : ℝ)) =
                ((G.numV - 3 : ℕ) : ℝ) * ((G.numV - 4 : ℕ) : ℝ) / 20 := by
            field_simp [ne_of_gt hch3_pos]; linarith [hchoose_id]
          rw [hmul]
          nlinarith [hbernoulli, hch2]
        have hmulA3 := mul_le_mul_of_nonneg_right hstep1 (Nat.cast_nonneg A3.card)
        have hfin : (10 / 3 : ℝ) * (1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) *
            ((A3.card : ℝ) / (G.numV.choose 3 : ℝ)) * (G.numV.choose 5 : ℝ) ≤ (A5.card : ℝ) := by
          have heqL :
              (10 / 3 : ℝ) * (1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) *
                ((A3.card : ℝ) / (G.numV.choose 3 : ℝ)) * (G.numV.choose 5 : ℝ) =
              (10 / 3 : ℝ) * (1 - 2 * (c.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) *
                ((G.numV.choose 5 : ℝ) / (G.numV.choose 3 : ℝ)) * (A3.card : ℝ) := by ring
          rw [heqL]; linarith
        exact (le_div_iff₀ hch5_pos).mpr hfin
  -- Sum `hperAlpha` over all `α : S' → Bool` (exact partition of accepted inputs!).
  have hpart_card : ∀ t : ℕ,
      ((Finset.univ.filter fun z : Assignment G.numE =>
          (violSet G σ (boolToAssign z)).card = t ∧ c.mem z = true).card : ℝ) =
      ∑ α : S' → Bool,
        ((Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = t ∧ inSub α z).card : ℝ) := fun t => by
    have hnat :
        (Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = t ∧ c.mem z = true).card =
        ∑ α : S' → Bool,
          (Finset.univ.filter fun z : Assignment G.numE =>
              (violSet G σ (boolToAssign z)).card = t ∧ inSub α z).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun (z : Assignment G.numE) (e : S') => z e.1)
        (t := (Finset.univ : Finset (S' → Bool))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun α _ => congrArg Finset.card ?_
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, inSub, funext_iff]; tauto
    exact_mod_cast hnat
  rw [hpart_card 3, hpart_card 5, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => hperAlpha α

/-- **GJW16 Theorem 13 (`gjw16_theorem13_tseitin_conical_junta_lb`, Optimal `Ω(n)` Conical-Junta
LB, `Sec. 7.2`):**
For every connected `h`-edge-expander `G` (`5 ≤ G.numV`, `0 < h`) with odd charge `σ`, every
approximation error `0 ≤ ε < 1 / 4`, and every `J : ConicalJunta G.numE ℝ` that
`(1 ± ε)`-approximates `|violSet G σ (boolToAssign z)| - 1`,
`((1 - 4 * ε) / (5 * (1 - ε))) * h * ((G.numV - 4 : ℕ) : ℝ) ≤ (J.width : ℝ)`. -/
theorem gjw16_theorem13_tseitin_conical_junta_lb {G : UrqGraph} (hconn : G.IsConnected)
    (hn : 5 ≤ G.numV) {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ)
    {h : ℝ} (hh : 0 < h) (hexp : HasEdgeExpansion G h)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 4)
    (J : ConicalJunta G.numE ℝ)
    (hJ : ∀ z : Assignment G.numE,
      (1 - ε) * (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ) ≤ J.eval z ∧
      J.eval z ≤ (1 + ε) * (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ)) :
    ((1 - 4 * ε) / (5 * (1 - ε))) * h * ((G.numV - 4 : ℕ) : ℝ) ≤ (J.width : ℝ) := by
  classical
  have h1mε_pos : 0 < 1 - ε := by linarith
  by_cases hbig : h * (G.numV : ℝ) ≤ 2 * (J.width : ℝ)
  · have hcoef : (1 - 4 * ε) / (5 * (1 - ε)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 5 * (1 - ε))]; linarith
    have hn4 : ((G.numV - 4 : ℕ) : ℝ) ≤ (G.numV : ℝ) := by exact_mod_cast Nat.sub_le G.numV 4
    have hnn : 0 ≤ (1 - 4 * ε) / (5 * (1 - ε)) := div_nonneg (by linarith) (by linarith)
    calc ((1 - 4 * ε) / (5 * (1 - ε))) * h * ((G.numV - 4 : ℕ) : ℝ)
        ≤ (1 / 2 : ℝ) * h * ((G.numV - 4 : ℕ) : ℝ) := by
            have h1 : ((1 - 4 * ε) / (5 * (1 - ε))) * h ≤ (1 / 2 : ℝ) * h :=
              mul_le_mul_of_nonneg_right hcoef hh.le
            exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ (1 / 2 : ℝ) * h * (G.numV : ℝ) :=
            mul_le_mul_of_nonneg_left hn4 (by linarith)
      _ ≤ (J.width : ℝ) := by linarith
  · push Not at hbig
    -- Every term with positive weight vanishes on all `1`-violation inputs.
    have hzero1_term : ∀ t ∈ J.terms, 0 < t.weight →
        ∀ z : Assignment G.numE, (violSet G σ (boolToAssign z)).card = 1 →
          t.cube.mem z = false := by
      intro t ht htw z hz1
      by_contra htrue
      have hmt : t.cube.mem z = true := Bool.eq_true_of_not_eq_false htrue
      have hJ0 : J.eval z ≤ 0 := by
        have h := (hJ z).2; rw [hz1] at h; simpa using h
      have hle_eval : t.weight * t.cube.ind ℝ z ≤ J.eval z := by
        unfold ConicalJunta.eval
        have hgen : ∀ (l : List (ConicalTerm G.numE ℝ)),
            (∀ s ∈ l, 0 ≤ s.weight) → t ∈ l →
            t.weight * t.cube.ind ℝ z ≤ listSum l (fun s => s.weight * s.cube.ind ℝ z) := by
          intro l
          induction l with
          | nil => intro _ hmem; cases hmem
          | cons s ss ih =>
            intro hnn hmem
            simp only [listSum_cons]
            have hs_nn : 0 ≤ s.weight * s.cube.ind ℝ z := by
              refine mul_nonneg (hnn s List.mem_cons_self) ?_
              unfold Cube.ind; split_ifs <;> norm_num
            have hss_nn : 0 ≤ listSum ss (fun s => s.weight * s.cube.ind ℝ z) :=
              listSum_nonneg fun x hx => mul_nonneg (hnn x (List.mem_cons_of_mem s hx)) (by
                unfold Cube.ind; split_ifs <;> norm_num)
            rcases List.mem_cons.mp hmem with rfl | htail
            · linarith
            · linarith [ih (fun x hx => hnn x (List.mem_cons_of_mem s hx)) htail]
        exact hgen J.terms J.nonneg ht
      have hpos_term : 0 < t.weight * t.cube.ind ℝ z := by
        simp [Cube.ind, hmt, htw]
      linarith
    -- Compute exact sizes of `|viol| = 3` and `|viol| = 5` input sets: `C(n, i) * |cycleSpace G|`.
    have hviol_card : ∀ i : ℕ, Odd i → i ≤ G.numV →
        (Finset.univ.filter fun z : Assignment G.numE =>
          (violSet G σ (boolToAssign z)).card = i).card =
        G.numV.choose i * (cycleSpace G).card := by
      intro i hi hi_le
      have hbij : (Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = i).card =
          (Finset.univ.filter fun z : EdgeAssign G.numE => (violSet G σ z).card = i).card := by
        refine Finset.card_bij (fun z _ => boolToAssign z)
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
          (fun z₁ _ z₂ _ heq => by
            have := congrArg assignToBool heq; simpa only [assignToBool_boolToAssign] using this)
          (fun z hz => ⟨assignToBool z,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [boolToAssign_assignToBool]; exact (Finset.mem_filter.mp hz).2⟩,
            boolToAssign_assignToBool z⟩)
      rw [hbij]
      rw [Finset.card_eq_sum_card_fiberwise (f := violSet G σ)
        (t := (Finset.univ : Finset (Fin G.numV)).powersetCard i)
        (fun z hz => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hz).2⟩)]
      have hperS : ∀ S ∈ (Finset.univ : Finset (Fin G.numV)).powersetCard i,
          ((Finset.univ.filter fun z : EdgeAssign G.numE => (violSet G σ z).card = i).filter
            fun z => violSet G σ z = S).card = (cycleSpace G).card := fun S hS => by
        have hSc : S.card = i := (Finset.mem_powersetCard.mp hS).2
        have heq : ((Finset.univ.filter fun z : EdgeAssign G.numE => (violSet G σ z).card = i).filter
            fun z => violSet G σ z = S) = assignsWithViol G σ S := by
          ext z; simp only [assignsWithViol, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hSc, h⟩⟩
        rw [heq]; exact card_assignsWithViol G hconn σ hodd S (hSc.symm ▸ hi)
      rw [Finset.sum_congr rfl hperS, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcyc_pos : (0 : ℝ) < ((cycleSpace G).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (cycleSpace_nonempty G))
    have hch3_pos : (0 : ℝ) < (G.numV.choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch5_pos : (0 : ℝ) < (G.numV.choose 5 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    -- Express `∑_{|viol| = i} J.eval z` as `listSum` over `J.terms` of `t.weight * |A_i(t.cube)|`.
    have hsum_eval : ∀ i : ℕ,
        (∑ z ∈ Finset.univ.filter (fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = i), J.eval z) =
        listSum J.terms fun t =>
          t.weight * ((Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = i ∧ t.cube.mem z = true).card : ℝ) := by
      intro i
      let Vi := Finset.univ.filter fun z : Assignment G.numE =>
        (violSet G σ (boolToAssign z)).card = i
      have hgen : ∀ l : List (ConicalTerm G.numE ℝ),
          (∑ z ∈ Vi, listSum l fun t => t.weight * t.cube.ind ℝ z) =
          listSum l fun t =>
            t.weight * ((Finset.univ.filter fun z : Assignment G.numE =>
              (violSet G σ (boolToAssign z)).card = i ∧ t.cube.mem z = true).card : ℝ) := by
        intro l
        induction l with
        | nil => simp
        | cons t ts ih =>
          simp only [listSum_cons, Finset.sum_add_distrib, ih]
          congr 1
          rw [← Finset.mul_sum]
          congr 1
          have hite : ∀ z : Assignment G.numE,
              (if z ∈ Vi then t.cube.ind ℝ z else 0) =
              if z ∈ Finset.univ.filter (fun z : Assignment G.numE =>
                (violSet G σ (boolToAssign z)).card = i ∧ t.cube.mem z = true) then 1 else 0 := by
            intro z; simp only [Vi, Finset.mem_filter, Finset.mem_univ, true_and, Cube.ind]
            by_cases h1 : (violSet G σ (boolToAssign z)).card = i <;>
              by_cases h2 : t.cube.mem z = true <;> simp [h1, h2]
          rw [← Finset.univ_inter Vi, ← Finset.sum_ite_mem]
          simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            mul_one]
      exact hgen J.terms
    -- Bound termwise via `cube_mu5_ge_ratio_mu3`.
    let ρ : ℝ := (10 / 3 : ℝ) * (1 - 2 * (J.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ)))
    have hterm_ratio : ∀ t ∈ J.terms,
        ρ * (t.weight * (((Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = 3 ∧ t.cube.mem z = true).card : ℝ) /
          (G.numV.choose 3 : ℝ))) ≤
        t.weight * (((Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = 5 ∧ t.cube.mem z = true).card : ℝ) /
          (G.numV.choose 5 : ℝ)) := by
      intro t ht
      have hw_nn := J.nonneg t ht
      rcases eq_or_lt_of_le hw_nn with hw0 | hwpos
      · rw [← hw0]; simp
      · have htw_le : t.cube.width ≤ J.width := J.term_width_le ht
        have htw_lt : 2 * (t.cube.width : ℝ) < h * (G.numV : ℝ) := by
          have : (t.cube.width : ℝ) ≤ (J.width : ℝ) := by exact_mod_cast htw_le
          linarith
        have hcube := cube_mu5_ge_ratio_mu3 hn hodd hh hexp t.cube htw_lt (hzero1_term t ht hwpos)
        have hρ_le : ρ ≤ (10 / 3 : ℝ) * (1 - 2 * (t.cube.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) := by
          have htw_r : (t.cube.width : ℝ) ≤ (J.width : ℝ) := by exact_mod_cast htw_le
          have hden_pos : (0 : ℝ) < h * ((G.numV - 4 : ℕ) : ℝ) :=
            mul_pos hh (Nat.cast_pos.mpr (by omega))
          have hdiv : 2 * (t.cube.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ)) ≤
              2 * (J.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
          dsimp only [ρ]; linarith
        have hA3_nn : 0 ≤ (((Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = 3 ∧ t.cube.mem z = true).card : ℝ) /
          (G.numV.choose 3 : ℝ)) := div_nonneg (Nat.cast_nonneg _) hch3_pos.le
        have h1 : ρ * (((Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = 3 ∧ t.cube.mem z = true).card : ℝ) /
          (G.numV.choose 3 : ℝ)) ≤
          (((Finset.univ.filter fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = 5 ∧ t.cube.mem z = true).card : ℝ) /
          (G.numV.choose 5 : ℝ)) :=
          le_trans (mul_le_mul_of_nonneg_right hρ_le hA3_nn) hcube
        have h2 := mul_le_mul_of_nonneg_left h1 hwpos.le
        linarith
    have hsum_ratio :
        ρ * ((∑ z ∈ Finset.univ.filter (fun z : Assignment G.numE =>
              (violSet G σ (boolToAssign z)).card = 3), J.eval z) / (G.numV.choose 3 : ℝ)) ≤
        (∑ z ∈ Finset.univ.filter (fun z : Assignment G.numE =>
            (violSet G σ (boolToAssign z)).card = 5), J.eval z) / (G.numV.choose 5 : ℝ) := by
      rw [hsum_eval 3, hsum_eval 5]
      have hdivL :
          ρ * ((listSum J.terms fun t => t.weight *
              ((Finset.univ.filter fun z : Assignment G.numE =>
                (violSet G σ (boolToAssign z)).card = 3 ∧ t.cube.mem z = true).card : ℝ)) /
            (G.numV.choose 3 : ℝ)) =
          listSum J.terms fun t =>
            ρ * (t.weight * (((Finset.univ.filter fun z : Assignment G.numE =>
              (violSet G σ (boolToAssign z)).card = 3 ∧ t.cube.mem z = true).card : ℝ) /
            (G.numV.choose 3 : ℝ))) := by
        rw [div_eq_mul_inv, ← mul_assoc, ← listSum_mul_left]
        rw [mul_comm _ ((G.numV.choose 3 : ℝ)⁻¹), ← listSum_mul_left]
        refine listSum_congr fun t _ => by ring
      have hdivR :
          (listSum J.terms fun t => t.weight *
              ((Finset.univ.filter fun z : Assignment G.numE =>
                (violSet G σ (boolToAssign z)).card = 5 ∧ t.cube.mem z = true).card : ℝ)) /
            (G.numV.choose 5 : ℝ) =
          listSum J.terms fun t =>
            t.weight * (((Finset.univ.filter fun z : Assignment G.numE =>
              (violSet G σ (boolToAssign z)).card = 5 ∧ t.cube.mem z = true).card : ℝ) /
            (G.numV.choose 5 : ℝ)) := by
        rw [div_eq_mul_inv, mul_comm, ← listSum_mul_left]
        refine listSum_congr fun t _ => by ring
      rw [hdivL, hdivR]
      exact PNP.ConicalJuntaAndNonnegRankCore.listSum_le_listSum hterm_ratio
    -- Lower bound `∑_{|viol|=3} J.eval z` by `2 * (1 - ε) * C(n, 3) * |cycleSpace|` and upper bound `5`.
    have hE3_ge :
        2 * (1 - ε) * ((cycleSpace G).card : ℝ) ≤
          (∑ z ∈ Finset.univ.filter (fun z : Assignment G.numE =>
              (violSet G σ (boolToAssign z)).card = 3), J.eval z) / (G.numV.choose 3 : ℝ) := by
      rw [le_div_iff₀ hch3_pos]
      calc 2 * (1 - ε) * ((cycleSpace G).card : ℝ) * (G.numV.choose 3 : ℝ)
          = ∑ _z ∈ Finset.univ.filter (fun z : Assignment G.numE =>
                (violSet G σ (boolToAssign z)).card = 3), ((1 - ε) * 2) := by
              rw [Finset.sum_const, hviol_card 3 ⟨1, rfl⟩ (by omega), nsmul_eq_mul]
              push_cast; ring
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Assignment G.numE =>
              (violSet G σ (boolToAssign z)).card = 3), J.eval z :=
              Finset.sum_le_sum fun z hz => by
                have h := (hJ z).1
                rw [(Finset.mem_filter.mp hz).2] at h
                simpa using h
    have hE5_le :
        (∑ z ∈ Finset.univ.filter (fun z : Assignment G.numE =>
              (violSet G σ (boolToAssign z)).card = 5), J.eval z) / (G.numV.choose 5 : ℝ) ≤
          4 * (1 + ε) * ((cycleSpace G).card : ℝ) := by
      rw [div_le_iff₀ hch5_pos]
      calc ∑ z ∈ Finset.univ.filter (fun z : Assignment G.numE =>
              (violSet G σ (boolToAssign z)).card = 5), J.eval z
          ≤ ∑ _z ∈ Finset.univ.filter (fun z : Assignment G.numE =>
                (violSet G σ (boolToAssign z)).card = 5), ((1 + ε) * 4) :=
              Finset.sum_le_sum fun z hz => by
                have h := (hJ z).2
                rw [(Finset.mem_filter.mp hz).2] at h
                simpa using h
        _ = 4 * (1 + ε) * ((cycleSpace G).card : ℝ) * (G.numV.choose 5 : ℝ) := by
              rw [Finset.sum_const, hviol_card 5 ⟨2, rfl⟩ (by omega), nsmul_eq_mul]
              push_cast; ring
    have hρ_le_2 : ρ * (2 * (1 - ε)) ≤ 4 * (1 + ε) := by
      by_cases hρ_nn : 0 ≤ ρ
      · have h1 := mul_le_mul_of_nonneg_left hE3_ge hρ_nn
        have h2 : ρ * (2 * (1 - ε) * ((cycleSpace G).card : ℝ)) ≤ 4 * (1 + ε) * ((cycleSpace G).card : ℝ) :=
          le_trans h1 (le_trans hsum_ratio hE5_le)
        have h3 : (ρ * (2 * (1 - ε))) * ((cycleSpace G).card : ℝ) ≤
            (4 * (1 + ε)) * ((cycleSpace G).card : ℝ) := by linarith
        exact le_of_mul_le_mul_right h3 hcyc_pos
      · nlinarith
    have hden_pos : (0 : ℝ) < h * ((G.numV - 4 : ℕ) : ℝ) :=
      mul_pos hh (Nat.cast_pos.mpr (by omega))
    have hfinal : 2 * (1 - 4 * ε) ≤
        10 * (1 - ε) * ((J.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) := by
      dsimp only [ρ] at hρ_le_2
      have : 2 * (J.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ)) =
          2 * ((J.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) := by ring
      rw [this] at hρ_le_2
      linarith
    have hstep := mul_le_mul_of_nonneg_right hfinal hden_pos.le
    have hn4_pos : (0 : ℝ) < ((G.numV - 4 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsimp : 10 * (1 - ε) * ((J.width : ℝ) / (h * ((G.numV - 4 : ℕ) : ℝ))) *
        (h * ((G.numV - 4 : ℕ) : ℝ)) = 10 * (1 - ε) * (J.width : ℝ) := by
      field_simp [ne_of_gt hh, ne_of_gt hn4_pos]
    rw [hsimp] at hstep
    have hdiv_eq : ((1 - 4 * ε) / (5 * (1 - ε))) * h * ((G.numV - 4 : ℕ) : ℝ) =
        (2 * (1 - 4 * ε) * (h * ((G.numV - 4 : ℕ) : ℝ))) / (10 * (1 - ε)) := by
      field_simp [ne_of_gt h1mε_pos]; ring
    rw [hdiv_eq, div_le_iff₀ (by linarith : (0 : ℝ) < 10 * (1 - ε))]
    linarith

/-- Unconditional instantiation of `Theorem 13` on `Urquhart87`'s `8`-regular `1/80`-expander
family (`n = 2m`, `m ≥ 80`). -/
theorem gjw16_theorem13_expander_family (m : ℕ) (hm : 80 ≤ m) :
    ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
      G.numV = 2 * m ∧
      G.numE = 8 * m ∧
      G.IsRegular 8 ∧
      G.IsConnected ∧
      IsOddCharge G σ ∧
      ∀ {ε : ℝ}, 0 ≤ ε → ε < 1 / 4 →
        ∀ J : ConicalJunta G.numE ℝ,
          (∀ z : Assignment G.numE,
            (1 - ε) * (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ) ≤ J.eval z ∧
            J.eval z ≤ (1 + ε) * (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ)) →
          ((1 - 4 * ε) / (400 * (1 - ε))) * ((2 * m - 4 : ℕ) : ℝ) ≤ (J.width : ℝ) := by
  obtain ⟨G, hV, hE, hreg, hconn, hexp⟩ := urquhart87_exists_linear_expander_family m hm
  let σ := canonicalOddCharge G.numV (by omega)
  have hodd : IsOddCharge G σ := canonicalOddCharge_isOdd G (by omega)
  refine ⟨G, σ, hV, hE, hreg, hconn, hodd, fun {ε} hε0 hε J hJ => ?_⟩
  have h := gjw16_theorem13_tseitin_conical_junta_lb hconn (by omega) hodd
    (by norm_num : (0 : ℝ) < 1 / 80) hexp hε0 hε J hJ
  rw [hV] at h
  have hcoef : ((1 - 4 * ε) / (400 * (1 - ε))) * ((2 * m - 4 : ℕ) : ℝ) =
      ((1 - 4 * ε) / (5 * (1 - ε))) * (1 / 80) * ((2 * m - 4 : ℕ) : ℝ) := by
    field_simp [show (1 : ℝ) - ε ≠ 0 by linarith]; ring
  linarith

/-- A randomized query decision tree over `m` coin outcomes `Fin m` with probability distribution
`dist` and deterministic trees `trees i : QueryDT n α` of worst-case depth at most `depth`. -/
structure RandQueryDT (n m : ℕ) (α : Type) where
  -- Distribution over random coin outcomes.
  dist : FinDist (Fin m)
  -- Deterministic query tree executed on coin outcome `i`.
  trees : Fin m → QueryDT n α
  -- Maximum query depth across all coin outcomes.
  depth : ℕ
  -- Depth bound certificate.
  depth_le : ∀ i : Fin m, dtDepth (trees i) ≤ depth

-- Helper: list of all cubes fixing a duplicate-free list `es` of edges to a parity-checked pattern.
private def fixEdgeList {n : ℕ} (w : ℝ) :
    (es : List (Fin n)) → (fixed : List (Fin n)) → fixed.Nodup → (Fin n → Bool) →
      (List (Fin n) → (Fin n → Bool) → Bool) → List (ConicalTerm n ℝ)
  | [], fixed, hnd, assign, check =>
      if check fixed assign then [⟨w, ⟨fixed, hnd, assign⟩⟩] else []
  | e :: rest, fixed, hnd, assign, check =>
      if he : e ∈ fixed then
        fixEdgeList w rest fixed hnd assign check
      else
        fixEdgeList w rest (e :: fixed) (List.nodup_cons.mpr ⟨he, hnd⟩)
          (fun x => if x = e then false else assign x) check ++
        fixEdgeList w rest (e :: fixed) (List.nodup_cons.mpr ⟨he, hnd⟩)
          (fun x => if x = e then true else assign x) check

private theorem fixEdgeList_nonneg {n : ℕ} {w : ℝ} (hw : 0 ≤ w) :
    ∀ (es fixed : List (Fin n)) (hnd : fixed.Nodup) (assign : Fin n → Bool)
      (check : List (Fin n) → (Fin n → Bool) → Bool) (ct : ConicalTerm n ℝ),
      ct ∈ fixEdgeList w es fixed hnd assign check → 0 ≤ ct.weight
  | [], fixed, hnd, assign, check, ct, hct => by
      dsimp only [fixEdgeList] at hct
      split_ifs at hct
      · rcases List.mem_singleton.mp hct with rfl; exact hw
      · cases hct
  | e :: rest, fixed, hnd, assign, check, ct, hct => by
      dsimp only [fixEdgeList] at hct
      split_ifs at hct with he
      · exact fixEdgeList_nonneg hw rest fixed hnd assign check ct hct
      · rcases List.mem_append.mp hct with hL | hR
        · exact fixEdgeList_nonneg hw rest _ _ _ check ct hL
        · exact fixEdgeList_nonneg hw rest _ _ _ check ct hR

private theorem fixEdgeList_width_le {n : ℕ} (w : ℝ) :
    ∀ (es fixed : List (Fin n)) (hnd : fixed.Nodup) (assign : Fin n → Bool)
      (check : List (Fin n) → (Fin n → Bool) → Bool) (ct : ConicalTerm n ℝ),
      ct ∈ fixEdgeList w es fixed hnd assign check → ct.cube.width ≤ fixed.length + es.length
  | [], fixed, hnd, assign, check, ct, hct => by
      dsimp only [fixEdgeList] at hct
      split_ifs at hct
      · rcases List.mem_singleton.mp hct with rfl; simp [Cube.width]
      · cases hct
  | e :: rest, fixed, hnd, assign, check, ct, hct => by
      dsimp only [fixEdgeList] at hct
      split_ifs at hct with he
      · have ih := fixEdgeList_width_le w rest fixed hnd assign check ct hct
        simp only [List.length_cons]; omega
      · rcases List.mem_append.mp hct with hL | hR
        · have ih := fixEdgeList_width_le w rest _ _ _ check ct hL
          simp only [List.length_cons] at ih ⊢; omega
        · have ih := fixEdgeList_width_le w rest _ _ _ check ct hR
          simp only [List.length_cons] at ih ⊢; omega

-- Compile a single deterministic tree `T : QueryDT G.numE (Fin G.numV)` with weight `w ≥ 0` into
-- conical terms computing `w * (if T.eval z ∈ viol(z) then |viol(z)| - 1 else 0)`.
private noncomputable def dtToTseitinTerms (G : UrqGraph) (σ : VertexCharge G.numV) (w : ℝ) :
    QueryDT G.numE (Fin G.numV) → (fixed : List (Fin G.numE)) → fixed.Nodup → (Fin G.numE → Bool) →
      List (ConicalTerm G.numE ℝ)
  | .leaf v, fixed, hnd, assign =>
      let incV := (G.incEdges v).toList
      (List.finRange G.numV).flatMap fun u =>
        if u == v then []
        else
          let incU := (G.incEdges u).toList
          fixEdgeList w (incV ++ incU) fixed hnd assign fun _ a =>
            decide (vertexParity G (boolToAssign a) v ≠ σ v ∧
              vertexParity G (boolToAssign a) u ≠ σ u)
  | .branch e k, fixed, hnd, assign =>
      if he : e ∈ fixed then
        dtToTseitinTerms G σ w (k (assign e)) fixed hnd assign
      else
        dtToTseitinTerms G σ w (k false) (e :: fixed) (List.nodup_cons.mpr ⟨he, hnd⟩)
          (fun x => if x = e then false else assign x) ++
        dtToTseitinTerms G σ w (k true) (e :: fixed) (List.nodup_cons.mpr ⟨he, hnd⟩)
          (fun x => if x = e then true else assign x)

private theorem dtToTseitinTerms_nonneg {G : UrqGraph} {σ : VertexCharge G.numV} {w : ℝ}
    (hw : 0 ≤ w) :
    ∀ (T : QueryDT G.numE (Fin G.numV)) (fixed : List (Fin G.numE)) (hnd : fixed.Nodup)
      (assign : Fin G.numE → Bool) (ct : ConicalTerm G.numE ℝ),
      ct ∈ dtToTseitinTerms G σ w T fixed hnd assign → 0 ≤ ct.weight
  | .leaf v, fixed, hnd, assign, ct, hct => by
      dsimp only [dtToTseitinTerms] at hct
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hct
      split_ifs at hu
      · cases hu
      · exact fixEdgeList_nonneg hw _ _ _ _ _ ct hu
  | .branch e k, fixed, hnd, assign, ct, hct => by
      dsimp only [dtToTseitinTerms] at hct
      split_ifs at hct with he
      · exact dtToTseitinTerms_nonneg hw (k (assign e)) fixed hnd assign ct hct
      · rcases List.mem_append.mp hct with hL | hR
        · exact dtToTseitinTerms_nonneg hw (k false) _ _ _ ct hL
        · exact dtToTseitinTerms_nonneg hw (k true) _ _ _ ct hR

private theorem dtToTseitinTerms_width_le {G : UrqGraph} {σ : VertexCharge G.numV}
    {Δ : ℕ} (hdeg : G.IsBoundedDeg Δ) (w : ℝ) :
    ∀ (T : QueryDT G.numE (Fin G.numV)) (fixed : List (Fin G.numE)) (hnd : fixed.Nodup)
      (assign : Fin G.numE → Bool) (ct : ConicalTerm G.numE ℝ),
      ct ∈ dtToTseitinTerms G σ w T fixed hnd assign →
        ct.cube.width ≤ fixed.length + dtDepth T + 2 * Δ
  | .leaf v, fixed, hnd, assign, ct, hct => by
      dsimp only [dtToTseitinTerms] at hct
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hct
      split_ifs at hu
      · cases hu
      · have hle := fixEdgeList_width_le w _ fixed hnd assign _ ct hu
        have hlenV : (G.incEdges v).toList.length ≤ Δ := by
          rw [Finset.length_toList]; exact hdeg v
        have hlenU : (G.incEdges u).toList.length ≤ Δ := by
          rw [Finset.length_toList]; exact hdeg u
        simp only [List.length_append, dtDepth] at hle ⊢; omega
  | .branch e k, fixed, hnd, assign, ct, hct => by
      dsimp only [dtToTseitinTerms] at hct
      split_ifs at hct with he
      · have ih := dtToTseitinTerms_width_le hdeg w (k (assign e)) fixed hnd assign ct hct
        dsimp only [dtDepth]
        cases ha : assign e <;> rw [ha] at ih <;> omega
      · dsimp only [dtDepth]
        rcases List.mem_append.mp hct with hL | hR
        · have ih := dtToTseitinTerms_width_le hdeg w (k false) (e :: fixed) _ _ ct hL
          simp only [List.length_cons] at ih; omega
        · have ih := dtToTseitinTerms_width_le hdeg w (k true) (e :: fixed) _ _ ct hR
          simp only [List.length_cons] at ih; omega

private theorem dtToTseitinTerms_eval {G : UrqGraph} {σ : VertexCharge G.numV} (w : ℝ)
    (z : Assignment G.numE) :
    ∀ (T : QueryDT G.numE (Fin G.numV)) (fixed : List (Fin G.numE)) (hnd : fixed.Nodup)
      (assign : Fin G.numE → Bool),
      listSum (dtToTseitinTerms G σ w T fixed hnd assign) (fun t => t.weight * t.cube.ind ℝ z) =
        if fixed.all (fun e => z e == assign e) then
          if T.eval z ∈ violSet G σ (boolToAssign z) then
            w * (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ)
          else 0
        else 0
  | .leaf v, fixed, hnd, assign => by
      dsimp only [dtToTseitinTerms, PNP.QueryTFNP.QueryDT.eval]
      have hflat : ∀ (l : List (Fin G.numV)) (g : Fin G.numV → List (ConicalTerm G.numE ℝ)),
          listSum (l.flatMap g) (fun t => t.weight * t.cube.ind ℝ z) =
            listSum l (fun u => listSum (g u) (fun t => t.weight * t.cube.ind ℝ z)) := by
        intro l g; induction l with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_cons, listSum_append, ih]
      rw [hflat]
      have hperU : ∀ u ∈ List.finRange G.numV,
          listSum (if u == v then [] else
            fixEdgeList w ((G.incEdges v).toList ++ (G.incEdges u).toList) fixed hnd assign
              fun _ a => decide (vertexParity G (boolToAssign a) v ≠ σ v ∧
                vertexParity G (boolToAssign a) u ≠ σ u))
            (fun t => t.weight * t.cube.ind ℝ z) =
          if fixed.all (fun e => z e == assign e) then
            if u ≠ v ∧ v ∈ violSet G σ (boolToAssign z) ∧ u ∈ violSet G σ (boolToAssign z)
              then w else 0
          else 0 := by
        intro u _
        by_cases huv : u = v
        · subst huv; simp
        · have hbne : (u == v) = false := beq_false_of_ne huv
          simp only [hbne, Bool.false_eq_true, ↓reduceIte]
          let check : List (Fin G.numE) → (Fin G.numE → Bool) → Bool := fun _ a =>
            decide (vertexParity G (boolToAssign a) v ≠ σ v ∧
              vertexParity G (boolToAssign a) u ≠ σ u)
          -- Note: `fixEdgeList_eval` requires `check` to be invariant on extensions agreeing on
          -- `fixed ++ incV ++ incU`; we prove the leaf formula directly by induction on `es`.
          have hleaf : ∀ (es : List (Fin G.numE)) (fx : List (Fin G.numE)) (hfx : fx.Nodup)
              (asgn : Fin G.numE → Bool),
              (∀ e ∈ G.incEdges v, e ∈ es ∨ e ∈ fx) →
              (∀ e ∈ G.incEdges u, e ∈ es ∨ e ∈ fx) →
              listSum (fixEdgeList w es fx hfx asgn check) (fun t => t.weight * t.cube.ind ℝ z) =
              if (fx.all fun e => z e == asgn e) && check fx z then w else 0 := by
            intro es
            induction es with
            | nil =>
              intro fx hfx asgn hv_in hu_in
              dsimp only [fixEdgeList]
              by_cases hm : fx.all (fun e => z e == asgn e) = true
              · have hag : ∀ e ∈ fx, asgn e = z e := fun e he =>
                  (beq_iff_eq.mp ((List.all_eq_true.mp hm) e he)).symm
                have hparV : vertexParity G (boolToAssign asgn) v = vertexParity G (boolToAssign z) v :=
                  Finset.sum_congr rfl fun e he => by
                    have hfx_e : e ∈ fx := (hv_in e he).resolve_left (by simp)
                    simp [boolToAssign, hag e hfx_e]
                have hparU : vertexParity G (boolToAssign asgn) u = vertexParity G (boolToAssign z) u :=
                  Finset.sum_congr rfl fun e he => by
                    have hfx_e : e ∈ fx := (hu_in e he).resolve_left (by simp)
                    simp [boolToAssign, hag e hfx_e]
                have hceq : check fx asgn = check fx z := by simp [check, hparV, hparU]
                rw [hceq]
                cases hcz : check fx z
                · simp [hm]
                · simp only [hm, Bool.and_self, ↓reduceIte, listSum_cons, listSum_nil, add_zero,
                    Cube.ind, Cube.mem, mul_one]
              · have hmf : fx.all (fun e => z e == asgn e) = false := Bool.eq_false_iff.mpr hm
                simp only [hmf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                split_ifs
                · simp only [listSum_cons, listSum_nil, add_zero, Cube.ind, Cube.mem, hmf,
                    Bool.false_eq_true, ↓reduceIte, mul_zero]
                · rfl
            | cons e rest ih =>
              intro fx hfx asgn hv_in hu_in
              dsimp only [fixEdgeList]
              by_cases he : e ∈ fx
              · simp only [he, ↓reduceDIte]
                refine ih fx hfx asgn ?_ ?_
                · intro x hx; rcases hv_in x hx with h1 | h2
                  · rcases List.mem_cons.mp h1 with rfl | hr
                    · exact Or.inr he
                    · exact Or.inl hr
                  · exact Or.inr h2
                · intro x hx; rcases hu_in x hx with h1 | h2
                  · rcases List.mem_cons.mp h1 with rfl | hr
                    · exact Or.inr he
                    · exact Or.inl hr
                  · exact Or.inr h2
              · simp only [he, ↓reduceDIte, listSum_append]
                have hsubV : ∀ x ∈ G.incEdges v, x ∈ rest ∨ x ∈ e :: fx := fun x hx => by
                  rcases hv_in x hx with h1 | h2
                  · rcases List.mem_cons.mp h1 with rfl | hr
                    · exact Or.inr List.mem_cons_self
                    · exact Or.inl hr
                  · exact Or.inr (List.mem_cons_of_mem e h2)
                have hsubU : ∀ x ∈ G.incEdges u, x ∈ rest ∨ x ∈ e :: fx := fun x hx => by
                  rcases hu_in x hx with h1 | h2
                  · rcases List.mem_cons.mp h1 with rfl | hr
                    · exact Or.inr List.mem_cons_self
                    · exact Or.inl hr
                  · exact Or.inr (List.mem_cons_of_mem e h2)
                rw [ih (e :: fx) _ _ hsubV hsubU, ih (e :: fx) _ _ hsubV hsubU]
                have hall_b : ∀ b : Bool,
                    ((e :: fx).all fun x => z x == if x = e then b else asgn x) =
                    ((z e == b) && fx.all fun x => z x == asgn x) := fun b => by
                  simp only [List.all_cons, ↓reduceIte]
                  congr 1
                  have hcongr : ∀ (l : List (Fin G.numE)), e ∉ l →
                      (l.all fun x => z x == if x = e then b else asgn x) =
                      (l.all fun x => z x == asgn x) := by
                    intro l hl; induction l with
                    | nil => rfl
                    | cons y ys ihl =>
                      simp only [List.mem_cons, not_or] at hl
                      have hne : y ≠ e := Ne.symm hl.1
                      simp only [List.all_cons, hne, ↓reduceIte, ihl hl.2]
                  exact hcongr fx he
                rw [hall_b false, hall_b true]
                have hck : check (e :: fx) z = check fx z := rfl
                rw [hck]
                cases hze : z e <;> cases hfa : (fx.all fun x => z x == asgn x) <;>
                  cases hcz : check fx z <;> simp
          rw [hleaf ((G.incEdges v).toList ++ (G.incEdges u).toList) fixed hnd assign
            (fun e he => Or.inl (List.mem_append_left _ (Finset.mem_toList.mpr he)))
            (fun e he => Or.inl (List.mem_append_right _ (Finset.mem_toList.mpr he)))]
          by_cases hm : fixed.all (fun e => z e == assign e) = true
          · simp only [hm, Bool.true_and, ↓reduceIte, check, mem_violSet, huv, ne_eq, not_false_eq_true,
              true_and]
            by_cases hvu : vertexParity G (boolToAssign z) v ≠ σ v ∧
                vertexParity G (boolToAssign z) u ≠ σ u <;> simp [hvu]
          · have hmf : fixed.all (fun e => z e == assign e) = false := Bool.eq_false_iff.mpr hm
            simp [hmf]
      rw [listSum_congr hperU]
      by_cases hm : fixed.all (fun e => z e == assign e) = true
      · simp only [hm, ↓reduceIte]
        rw [listSum_eq_fin_sum]
        have hfin_eq :
            (∑ i : Fin (List.finRange G.numV).length,
              if PNP.ConicalJuntaAndNonnegRankCore.listAt (List.finRange G.numV) i ≠ v ∧
                  v ∈ violSet G σ (boolToAssign z) ∧
                  PNP.ConicalJuntaAndNonnegRankCore.listAt (List.finRange G.numV) i ∈
                    violSet G σ (boolToAssign z) then w else 0) =
            ∑ u : Fin G.numV,
              if u ≠ v ∧ v ∈ violSet G σ (boolToAssign z) ∧ u ∈ violSet G σ (boolToAssign z)
                then w else 0 := by
          let eFin : Fin (List.finRange G.numV).length ≃ Fin G.numV :=
            finCongr (List.length_finRange)
          refine Fintype.sum_equiv eFin _ _ fun i => ?_
          have heq : PNP.ConicalJuntaAndNonnegRankCore.listAt (List.finRange G.numV) i = eFin i := by
            simp [PNP.ConicalJuntaAndNonnegRankCore.listAt, eFin, List.getElem_finRange]
          simp only [heq]
        rw [hfin_eq]
        by_cases hv : v ∈ violSet G σ (boolToAssign z)
        · simp only [hv, true_and, ↓reduceIte]
          have hfilt : (Finset.univ.filter fun u : Fin G.numV =>
              u ≠ v ∧ u ∈ violSet G σ (boolToAssign z)) = (violSet G σ (boolToAssign z)).erase v := by
            ext u; simp [Finset.mem_erase]
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_erase_of_mem hv,
            nsmul_eq_mul, mul_comm]
        · simp [hv]
      · have hmf : fixed.all (fun e => z e == assign e) = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        exact listSum_eq_zero fun _ _ => rfl
  | .branch e k, fixed, hnd, assign => by
      dsimp only [dtToTseitinTerms, PNP.QueryTFNP.QueryDT.eval]
      by_cases he : e ∈ fixed
      · simp only [he, ↓reduceDIte]
        rw [dtToTseitinTerms_eval w z (k (assign e)) fixed hnd assign]
        by_cases hm : fixed.all (fun x => z x == assign x) = true
        · have hag : z e = assign e := beq_iff_eq.mp ((List.all_eq_true.mp hm) e he)
          simp [hm, hag]
        · have hmf : fixed.all (fun x => z x == assign x) = false := Bool.eq_false_iff.mpr hm
          simp [hmf]
      · simp only [he, ↓reduceDIte, listSum_append]
        rw [dtToTseitinTerms_eval w z (k false) (e :: fixed) _ _,
            dtToTseitinTerms_eval w z (k true) (e :: fixed) _ _]
        have hall_b : ∀ b : Bool,
            ((e :: fixed).all fun x => z x == if x = e then b else assign x) =
            ((z e == b) && fixed.all fun x => z x == assign x) := fun b => by
          simp only [List.all_cons, ↓reduceIte]
          congr 1
          have hcongr : ∀ (l : List (Fin G.numE)), e ∉ l →
              (l.all fun x => z x == if x = e then b else assign x) =
              (l.all fun x => z x == assign x) := by
            intro l hl; induction l with
            | nil => rfl
            | cons y ys ihl =>
              simp only [List.mem_cons, not_or] at hl
              have hne : y ≠ e := Ne.symm hl.1
              simp only [List.all_cons, hne, ↓reduceIte, ihl hl.2]
          exact hcongr fixed he
        rw [hall_b false, hall_b true]
        rcases Bool.eq_false_or_eq_true (z e) with hze | hze <;>
          cases hfa : (fixed.all fun x => z x == assign x) <;> simp [hze]

/-- **Randomized Decision Tree → `(1 ± ε)` Conical Junta Compilation (`randDT_to_approx_conicalJunta`):**
every randomized `ε`-error decision tree `R : RandQueryDT G.numE m (Fin G.numV)` of depth `≤ d`
solving the Tseitin search problem on a `Δ`-bounded-degree graph `G` compiles to a
`ConicalJunta G.numE ℝ` of width `≤ d + 2 * Δ` that `(1 ± ε)`-approximates `|viol(z)| - 1`. -/
noncomputable def randDT_to_approx_conicalJunta (G : UrqGraph) (σ : VertexCharge G.numV) {m : ℕ}
    (R : RandQueryDT G.numE m (Fin G.numV)) : ConicalJunta G.numE ℝ where
  terms := (List.finRange m).flatMap fun i =>
    dtToTseitinTerms G σ (R.dist.prob i) (R.trees i) [] List.nodup_nil (fun _ => false)
  nonneg ct hct := by
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hct
    exact dtToTseitinTerms_nonneg (R.dist.nonneg i) _ _ _ _ ct hi

/-- Exact width bound and `(1 ± ε)` approximation guarantee for `randDT_to_approx_conicalJunta`. -/
theorem randDT_to_approx_conicalJunta_spec {G : UrqGraph} {σ : VertexCharge G.numV}
    {Δ m : ℕ} (hdeg : G.IsBoundedDeg Δ) (R : RandQueryDT G.numE m (Fin G.numV))
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hsol : ∀ z : Assignment G.numE,
      1 - ε ≤ ∑ i : Fin m, if (R.trees i).eval z ∈ violSet G σ (boolToAssign z)
        then R.dist.prob i else 0) :
    (randDT_to_approx_conicalJunta G σ R).width ≤ R.depth + 2 * Δ ∧
    ∀ z : Assignment G.numE,
      (1 - ε) * (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ) ≤
        (randDT_to_approx_conicalJunta G σ R).eval z ∧
      (randDT_to_approx_conicalJunta G σ R).eval z ≤
        (1 + ε) * (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ) := by
  refine ⟨?_, ?_⟩
  · refine ConicalJunta.width_le_of_all _ _ fun ct hct => ?_
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hct
    have hle := dtToTseitinTerms_width_le hdeg (R.dist.prob i) (R.trees i) [] List.nodup_nil _ ct hi
    have hdi := R.depth_le i
    simp only [List.length_nil, zero_add] at hle; omega
  · intro z
    unfold ConicalJunta.eval randDT_to_approx_conicalJunta
    dsimp only
    have hflat : ∀ (l : List (Fin m)) (g : Fin m → List (ConicalTerm G.numE ℝ)),
        listSum (l.flatMap g) (fun t => t.weight * t.cube.ind ℝ z) =
          listSum l (fun i => listSum (g i) (fun t => t.weight * t.cube.ind ℝ z)) := by
      intro l g; induction l with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_cons, listSum_append, ih]
    rw [hflat, listSum_eq_fin_sum]
    have hsum_eq :
        (∑ j : Fin (List.finRange m).length,
          listSum (dtToTseitinTerms G σ
            (R.dist.prob (PNP.ConicalJuntaAndNonnegRankCore.listAt (List.finRange m) j))
            (R.trees (PNP.ConicalJuntaAndNonnegRankCore.listAt (List.finRange m) j))
            [] List.nodup_nil fun _ => false)
            (fun t => t.weight * t.cube.ind ℝ z)) =
        (∑ i : Fin m, if (R.trees i).eval z ∈ violSet G σ (boolToAssign z)
          then R.dist.prob i else 0) *
          (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ) := by
      let eFin : Fin (List.finRange m).length ≃ Fin m := finCongr List.length_finRange
      rw [Fintype.sum_equiv eFin _ (fun i =>
        listSum (dtToTseitinTerms G σ (R.dist.prob i) (R.trees i) [] List.nodup_nil fun _ => false)
          (fun t => t.weight * t.cube.ind ℝ z)) (fun j => by
            have heq : PNP.ConicalJuntaAndNonnegRankCore.listAt (List.finRange m) j = eFin j := by
              simp [PNP.ConicalJuntaAndNonnegRankCore.listAt, eFin, List.getElem_finRange]
            simp only [heq])]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dtToTseitinTerms_eval]
      simp only [List.all_nil, ↓reduceIte]
      split_ifs <;> ring
    rw [hsum_eq]
    have hprob_le1 : (∑ i : Fin m, if (R.trees i).eval z ∈ violSet G σ (boolToAssign z)
        then R.dist.prob i else 0) ≤ 1 := by
      calc _ ≤ ∑ i : Fin m, R.dist.prob i := Finset.sum_le_sum fun i _ => by
              split_ifs
              · exact le_rfl
              · exact R.dist.nonneg i
        _ = 1 := R.dist.sum_one
    have hnn : (0 : ℝ) ≤ (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨mul_le_mul_of_nonneg_right (hsol z) hnn,
      mul_le_mul_of_nonneg_right (by linarith) hnn⟩

/-- **Optimal `Ω(n)` Randomized Query Complexity Lower Bound for Tseitin (`gjw16_tseitin_rand_query_lb`,
resolving the Lovász–Naor–Newman–Wigderson conjecture, `GJW16 Sec. 7.2`):**
on every connected `Δ`-bounded-degree `h`-edge-expander `G` (`5 ≤ G.numV`, `0 < h`) with odd
charge `σ`, every randomized `ε`-error decision tree (`0 ≤ ε < 1 / 4`) solving `Tse_G` satisfies
`((1 - 4 * ε) / (5 * (1 - ε))) * h * ((G.numV - 4 : ℕ) : ℝ) ≤ (R.depth : ℝ) + 2 * (Δ : ℝ)`. -/
theorem gjw16_tseitin_rand_query_lb {G : UrqGraph} (hconn : G.IsConnected) (hn : 5 ≤ G.numV)
    {Δ : ℕ} (hdeg : G.IsBoundedDeg Δ) {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ)
    {h : ℝ} (hh : 0 < h) (hexp : HasEdgeExpansion G h)
    {m : ℕ} (R : RandQueryDT G.numE m (Fin G.numV))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 4)
    (hsol : ∀ z : Assignment G.numE,
      1 - ε ≤ ∑ i : Fin m, if (R.trees i).eval z ∈ violSet G σ (boolToAssign z)
        then R.dist.prob i else 0) :
    ((1 - 4 * ε) / (5 * (1 - ε))) * h * ((G.numV - 4 : ℕ) : ℝ) ≤
      (R.depth : ℝ) + 2 * (Δ : ℝ) := by
  obtain ⟨hw, hap⟩ := randDT_to_approx_conicalJunta_spec hdeg R hε0 hsol
  have hlb := gjw16_theorem13_tseitin_conical_junta_lb hconn hn hodd hh hexp hε0 hε
    (randDT_to_approx_conicalJunta G σ R) hap
  have hwr : ((randDT_to_approx_conicalJunta G σ R).width : ℝ) ≤ (R.depth : ℝ) + 2 * (Δ : ℝ) := by
    exact_mod_cast hw
  linarith

/-! ## Section 4: Sharp Boundary Refutations & Parameter Necessity Witnesses -/

/-- **Boundary Refutation 1 (`Sec. 4.4 L469` `r = 1` Failure):**
at `r = 1`, the inequality `r / 2 ≤ r - 1` (equivalently `log2 r - 1 ≤ log2 (r - 1)`) fails
strictly (`1 / 2 > 0`), showing that the repaired `Fact 2` bound `xc(P_K) + 1 ≥ rk_+(M(P_K; Q))`
or explicit `2 ≤ r` guard is mathematically necessary. -/
theorem refutation_sec44_r_eq_one :
    ¬ ((1 : ℝ) / 2 ≤ ((1 - 1 : ℕ) : ℝ)) ∧
    ∀ r : ℕ, 2 ≤ r → (r : ℝ) / 2 ≤ ((r - 1 : ℕ) : ℝ) := by
  refine ⟨by norm_num, fun r hr => ?_⟩
  have hnat : r ≤ 2 * (r - 1) := by omega
  have hreal : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Boundary Refutation 2 (`Sec. 6.7 L1041` Odd `k - 1` Parity):**
at `k = 4`, `k - 1 = 3` is odd so `(k - 1) / 2` is not exact (`2 * ((4 - 1) / 2) = 2 ≠ 3`),
whereas the repaired floor `m' = (k - 1) / 2 ≥ 1` satisfies `k - 1 ≤ 3 * m'` for every `k ≥ 3`. -/
theorem refutation_sec67_odd_k_minus_one :
    2 * ((4 - 1) / 2) ≠ 4 - 1 ∧
    ∀ k : ℕ, 3 ≤ k → 1 ≤ (k - 1) / 2 ∧ k - 1 ≤ 3 * ((k - 1) / 2) := by
  refine ⟨by decide, fun k hk => by omega⟩

/-- **Boundary Refutation 3 (`Sec. 6.4 L732` Fano `k ≥ 3` Threshold):**
at `k = 2`, a `k`-routable graph only guarantees `2 * k + 1 = 5 < 7` terminals, so no injective
embedding of the `7`-point Fano plane `PG(2, 2)` into `Fin (2 * 2 + 1)` exists. -/
theorem refutation_sec64_k_eq_two_no_fano :
    ¬ ∃ f : Fin 7 → Fin (2 * 2 + 1), Function.Injective f := by
  rintro ⟨f, hf⟩
  have h := Fintype.card_le_of_injective f hf
  simp at h

/-- **Boundary Refutation 4 (`Sec. 7.2` Sharp `ε = 1 / 4` Threshold & `n = 3` Exclusion):**
at `ε = 1 / 4`, the `Lemma 16` ratio `(10 / 3) * (1 - ε) / (1 + ε)` collapses to exactly `2`
(failing the strict `> 2` contradiction against `4 / 2 = 2`), while `n = 3` admits zero `5`-subsets
(`(3).choose 5 = 0`), confirming necessity of both `ε < 1 / 4` and `5 ≤ n`. -/
theorem refutation_sec72_eps_quarter_and_n3 :
    (10 / 3 : ℝ) * (1 - 1 / 4) / (1 + 1 / 4) = 2 ∧
    ¬ (2 < (10 / 3 : ℝ) * (1 - 1 / 4) / (1 + 1 / 4)) ∧
    Nat.choose 3 5 = 0 ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 / 4 → 2 < (10 / 3 : ℝ) * (1 - ε) / (1 + ε)) := by
  refine ⟨by norm_num, by norm_num, by decide, fun ε hε0 hε => ?_⟩
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
  linarith

/-- **Boundary Refutation 5 (`Claim 14` Sharp `2 * |S| < h * n` Threshold):**
on the `2`-vertex single-edge graph `K_2` (`n = 2`, `1`-edge-expander `h = 1`), deleting the single
edge `S = {0}` achieves exact equality `2 * |S| = h * n` (`2 * 1 = 1 * 2`) and splits `K_2 \ S`
into two components of size `1` (no giant component with `2 * |Giant| > 2`). -/
theorem refutation_claim14_equal_halves_cut :
    let G : UrqGraph :=
      { numV := 2
        numE := 1
        endpoints := fun _ => (0, 1)
        no_loop := fun _ => by decide }
    HasEdgeExpansion G 1 ∧
    2 * ((Finset.univ : Finset (Fin G.numE)).card : ℝ) = (1 : ℝ) * (G.numV : ℝ) ∧
    ∀ v : Fin G.numV, ¬ (G.numV < 2 * (avoidComp G Finset.univ v).card) := by
  intro G
  refine ⟨?_, by simp [G], ?_⟩
  · intro U hU
    have hle1 : U.card ≤ 1 := by dsimp only [G] at hU; omega
    by_cases h0 : U.card = 0
    · simp [h0]
    · have h1 : U.card = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      have hbd : (0 : Fin G.numE) ∈ G.edgeBoundary {v} := by
        rw [UrqGraph.mem_edgeBoundary]
        fin_cases v <;> simp [G]
      have hpos : 1 ≤ (G.edgeBoundary {v}).card := Finset.card_pos.mpr ⟨0, hbd⟩
      simp only [Finset.card_singleton, Nat.cast_one, mul_one]
      exact_mod_cast hpos
  · intro v
    have hsing : avoidComp G Finset.univ v = {v} := by
      ext u; simp only [avoidComp, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨p, hp⟩⟩
        cases p with
        | nil _ => rfl
        | cons e _ _ => exact absurd (Finset.mem_univ e) hp.1
      · rintro rfl; exact ⟨⟨.nil u, trivial⟩⟩
    rw [hsing, Finset.card_singleton]; simp [G]

end PNP.GJW16IndSetPolytopeAndQueryLBTheorem

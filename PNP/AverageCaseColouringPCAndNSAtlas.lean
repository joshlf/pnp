/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CdRNPRSparseGraphClosureCore
import PNP.CdRNPRColouringSupportPseudoReduction
import PNP.CdRNPRRandomGraphColouringPCDegreeLB
import PNP.BCMMSubcriticalColoringWidthLB
import PNP.AlgebraicGraphColoringAtlas
import PNP.PolynomialCalculusSizeDegreeAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Average-Case Graph 3-Colouring Polynomial Calculus & Nullstellensatz Proof-Complexity Atlas

Grand capstone synthesis unifying the Conneryd–de Rezende–Nordström–Pang–Risse (*FOCS '23*,
`doi:10.1109/FOCS57990.2023.00007`) linear `Ω(n)` average-case Polynomial Calculus (`PC`) and
Nullstellensatz (`NS`) degree lower bounds for 3-colouring sparse random graphs over every field
(including characteristic `3`) with the repository's Resolution, Gröbner-basis, IPS size–degree,
and complexity-barrier suites:

1. **Pillar I — Sparse Graph Closure Core (`pillar_I_sparse_graph_closure_core`):**
   Formalizes `(ℓ, 1 / (3 * Δ))`-sparsity, local `3`- and `k`-colourability (Lemma 2.6) alongside
   its sharp `K_4` boundary at `ε = 1 / 2`, the `2 ≤ Δ` geometric descendant bound together with
   its sharp `Δ = 1, a = 3` counterexample (`3 > 2`), unique hop/lasso-free closure (Proposition
   5.2), star-contraction structured 3-colouring (Lemma 5.3), and closure-as-descendants bounding
   (Lemma 5.4).
2. **Pillar II — All-Field Deterministic `PC` / `NS` Lower Bound & IPS Size Lift
   (`pillar_II_deterministic_colouring_pc_ns_lb`):**
   Formalizes admissible monomial orders, ideal reduction `R_I`, Boolean-cube ideal membership
   (Lemma 2.4), Razborov's abstract `R`-operator (Lemma 2.2), Alekhnovich–Razborov support
   (Lemma 4.6), the colouring reducibility lemma (Lemma 6.5), monomial closure bounding (Lemma 6.7),
   and deterministic Main Theorem 6.1 yielding `PC_F` and `AlgNS_F` degree
   `> ℓ / (50 * Δ ^ (c - 1)) - |T_Δ|` over EVERY field `F` (explicitly including `ZMod 3`),
   lifted to `FuncCNF`, Bayer roots-of-unity, and IPS `2 ^ ((D - 2)^2 / (4 * n * k))` `PC_F`
   monomial size.
3. **Pillar III — Erdős–Rényi `G(n, d / n)` Average-Case `Ω(n)` Degree & `2^{Ω(n)}` Size
   (`pillar_III_random_graph_3col_pc_ns_lb`):**
   Instantiates Main Theorem 6.1 on `G(n, d / n)` (`d ≥ 7`) via elementary first-moment
   non-3-colourability (`χ(G) ≥ 4`), `(4 * d)`-degeneracy colouring (`χ(G) ≤ 4 * d`), Lemma B.1
   local sparsity, and Lemma 6.3 small high-degree deletion `T_Δ`, proving Corollary 6.4 both
   quantitatively (`≥ 1 - erBadProbBound d n`), asymptotically (`1 - ε`), in parameterized
   `c`-colourable form, and as deterministic non-3-colourable existence witnesses across all
   fields.
4. **Pillar IV — Cross-Domain Resolution, Worst-Case Algebraic Coloring, & IPS Trade-Off Bridge
   (`pillar_IV_coloring_and_pc_cross_domain_bridge`):**
   Connects the average-case `PC`/`NS` lower bounds on `G(n, d / n)` to Beame–Culberson–Mitchell–
   Moore (*DAM* **153**, 2005, `doi:10.1016/j.dam.2005.05.004`) Resolution width/size lower bounds
   (`BCMMSubcriticalColoringWidthLB`), Lauria–Nordström (*CCC 2017*,
   `doi:10.4230/LIPIcs.CCC.2017.2`) worst-case bounded-degree algebraic `k`-colouring & `k = 2`
   vs. `k ≥ 3` phase transition (`AlgebraicGraphColoringAtlas`), and Impagliazzo–Pudlák–Sgall
   (*Comput. Complex.* **8**(2), 1999, `doi:10.1007/s000370050024`) `PC`/`PCR` size–degree
   trade-offs (`PolynomialCalculusSizeDegreeAtlas`).
5. **Pillar V — Peano-Free Complexity Barriers & Strictly Isolated Grand Barrier Capstone:**
   Connects the average-case proof-complexity lower-bound suite to algebrization
   (`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`), bounded-
   arithmetic witnessing (`PichVTC0AndVNC1Unprovability`), and the seven-way `¬InP satWord`
   equivalence (`GrandBarrierSynthesis`), while keeping `[FFL.Entailment.Consistent Peano]`
   strictly isolated in the single standalone capstone theorem
   `average_case_colouring_pc_ns_grand_barrier_capstone`.

## Verification Notes
- Zero direct `import Mathlib.*` lines; complete kernel-checked proofs with zero placeholders;
  relies only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

set_option autoImplicit false

namespace PNP.AverageCaseColouringPCAndNSAtlas

open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.AlgebraicProofCore
open PNP.AlgebraicGraphColoringEncodingCore
open PNP.CdRNPRSparseGraphClosureCore
open PNP.CdRNPRColouringSupportPseudoReduction
open PNP.CdRNPRRandomGraphColouringPCDegreeLB
open PNP.BCMMSubcriticalColoringWidthLB
open PNP.AlgebraicGraphColoringAtlas
open PNP.PolynomialCalculusSizeDegreeAtlas
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-! ## Pillar I: Sparse Graph Closure Core -/

/-- **Pillar I (`pillar_I_sparse_graph_closure_core`):**
Packages the Conneryd–de Rezende–Nordström–Pang–Risse (*FOCS '23*,
`doi:10.1109/FOCS57990.2023.00007`) sparse-graph closure core: local `3`- and `k`-colourability
(Lemma 2.6) with its sharp `K_4` boundary at `ε = 1 / 2`, the `2 ≤ Δ` geometric descendant bound
with its sharp `Δ = 1, a = 3` counterexample (`3 > 2`), unique hop/lasso-free closure
(Proposition 5.2), star-contraction structured 3-colouring (Lemma 5.3), and closure-as-descendants
cardinality control (Lemma 5.4). -/
theorem pillar_I_sparse_graph_closure_core :
    (∀ {n ℓ num den k : Nat} (G : SimpleGraphSpec n),
      IsEdgeSparse G ℓ num den → 2 * num < den → 3 ≤ k →
      ∀ U : Finset (Fin n), U.card ≤ ℓ → ∃ χ : Fin n → Fin k, IsProperOn G U χ) ∧
    (IsEdgeSparse completeGraph4 4 1 2 ∧ ¬ IsKColorable completeGraph4 3) ∧
    ((∀ {Δ a : Nat}, 2 ≤ Δ → 1 ≤ a → (∑ j ∈ Finset.range a, Δ ^ j) ≤ 2 * Δ ^ (a - 1)) ∧
      2 * (1 : Nat) ^ (3 - 1) < ∑ j ∈ Finset.range 3, (1 : Nat) ^ j) ∧
    (∀ {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) (U W : Finset (Fin n)),
      IsClosed G ord W → U ⊆ W →
      (∀ W' : Finset (Fin n), IsClosed G ord W' → U ⊆ W' → W ⊆ W') →
      W = closure G ord U) ∧
    (∀ {n ℓ Δ : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) (U W : Finset (Fin n)),
      IsEdgeSparse G ℓ 1 (3 * Δ) → U.card ≤ ℓ → IsClosed G ord W →
      ((3 ≤ Δ ∧ ∀ u ∈ extNbrs G U W, inducedDeg G (U \ W) u ≤ Δ) ∨
        (1 ≤ Δ ∧ ∀ u ∈ extNbrs G U W, inducedDeg G (U \ W) u ≤ Δ - 1)) →
      ∃ χ : Fin n → Fin 3,
        IsProperOn G ((U \ W) \ extNbrs G U W) χ ∧
        ∀ u ∈ extNbrs G U W, ∃ c : Fin 3, ∀ x ∈ starLeaves G U W u, χ x = c) ∧
    (∀ {n ℓ a : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) (T U : Finset (Fin n)),
      2 ≤ a → IsEdgeSparse G ℓ 1 (3 * a) → T ⊆ U →
      (∀ u ∈ T, ∀ v : Fin n, G.adj u v = true → ord.lt v u → v ∈ T) →
      (∀ P : List (Fin n), IsDecPath G ord P → (∀ v ∈ P, v ∉ T) → P.length ≤ a) →
      25 * a * U.card ≤ ℓ →
      ∃ Z : Finset (Fin n), U ⊆ Z ∧ Z.card ≤ 25 * U.card ∧
        closure G ord U = descSet G ord Z) :=
  ⟨fun G hsp heps hk U hU => isEdgeSparse_local_kColorable G hsp heps hk U hU,
   completeGraph4_sparse_half_not_threeColorable,
   ⟨fun hΔ ha => geom_sum_le_two_mul_pow hΔ ha, geom_sum_fails_at_deg_one⟩,
   fun G ord U W hW hUW hmin =>
     (closure_unique G ord U W).mp ⟨hUW, hW, fun W' hUW' hW' => hmin W' hW' hUW'⟩,
   fun G ord U W hsp hU hW hdeg => lemma5_3_structured_threeColoring G ord U W hsp hU hW hdeg,
   fun G ord T U ha hsp hTU hTd hpl hUc =>
     lemma5_4_closure_eq_desc_small G ord T U ha hsp hTU hTd hpl hUc⟩

/-! ## Pillar II: Deterministic All-Field `PC` / `NS` Lower Bound & IPS Size Lift -/

/-- **Pillar II (`pillar_II_deterministic_colouring_pc_ns_lb`):**
Packages Main Theorem 6.1 over every field `F` (including explicit characteristic `3` via `ZMod 3`),
covering Boolean-indicator `PC_F` and `AlgNS_F`, `FuncCNF`, Bayer roots-of-unity encodings, and
the Impagliazzo–Pudlák–Sgall exponential `PC_F` monomial-size lift, together with the colouring
reducibility lemma (Lemma 6.5). -/
theorem pillar_II_deterministic_colouring_pc_ns_lb :
    (∀ (F : Type) [Field F] {n ℓ Δ c k : Nat} (G : SimpleGraphSpec n) (T_Δ : Finset (Fin n)),
      3 ≤ k → k < c → c ≤ Δ → IsEdgeSparse G ℓ 1 (3 * Δ) →
      (∃ χ_c : Fin n → Fin c, IsProperOn G (Finset.univ \ T_Δ) χ_c) →
      (∀ v : Fin n, v ∉ T_Δ → inducedDeg G (Finset.univ \ T_Δ) v ≤ Δ) →
      let D := ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card
      (∀ π : PCProof F (kColorBoolPoly F G k),
        D < π.deg ∧ 2 ^ ((D - 2) ^ 2 / (4 * (n * k))) ≤ π.size) ∧
      (∀ π : AlgNSRefutation F (kColorBoolPoly F G k), D < π.deg) ∧
      (∀ π : PCProof F ((kColorFuncCNF G k).map (clausePoly F)),
        D < max (max 2 k) (π.deg + 1)) ∧
      (∀ π : AlgNSRefutation F ((kColorFuncCNF G k).map (clausePoly F)),
        D < π.deg + max 2 k) ∧
      (∀ {ω : F}, IsPrimKthRoot ω k →
        (∀ π : PurePCProof F (kColorRootPoly F G k ω), D < max (max 2 k) (π.deg + 1)) ∧
        (∀ π : PureNSRefutation F (kColorRootPoly F G k ω), D < π.deg + max 2 k))) ∧
    (∀ {n ℓ Δ c : Nat} (G : SimpleGraphSpec n) (T_Δ : Finset (Fin n)),
      3 < c → c ≤ Δ → IsEdgeSparse G ℓ 1 (3 * Δ) →
      (∃ χ_c : Fin n → Fin c, IsProperOn G (Finset.univ \ T_Δ) χ_c) →
      (∀ v : Fin n, v ∉ T_Δ → inducedDeg G (Finset.univ \ T_Δ) v ≤ Δ) →
      let D := ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card
      (∀ π : PCProof (ZMod 3) (kColorBoolPoly (ZMod 3) G 3),
        D < π.deg ∧ 2 ^ ((D - 2) ^ 2 / (4 * (n * 3))) ≤ π.size) ∧
      (∀ π : AlgNSRefutation (ZMod 3) (kColorBoolPoly (ZMod 3) G 3), D < π.deg)) ∧
    (∀ (F : Type) [Field F] {n ℓ Δ k : Nat} (G : SimpleGraphSpec n)
      (ord : VertexOrder n) (O : AdmissibleOrder (n * k)),
      3 ≤ k → RespectsVertexOrder k ord O → IsEdgeSparse G ℓ 1 (3 * Δ) →
      ∀ {W U : Finset (Fin n)}, W ⊆ U → U.card ≤ ℓ → IsClosed G ord W →
      ((3 ≤ Δ ∧ ∀ u ∈ extNbrs G U W, inducedDeg G (U \ W) u ≤ Δ) ∨
        (1 ≤ Δ ∧ ∀ u ∈ extNbrs G U W, inducedDeg G (U \ W) u ≤ Δ - 1)) →
      ∀ (m : Fin (n * k) →₀ Nat), monomialVerts k m ⊆ W →
      (IsReducible O (Ideal.span (colSubgraphPolys F G k U)) m ↔
        IsReducible O (Ideal.span (colSubgraphPolys F G k W)) m)) :=
  ⟨fun F _ {_ _ _ _ _} G T_Δ hk hkc hcΔ hsp hcol hmd =>
     cdrnpr_thm6_1_all_encodings_and_size_lb F G T_Δ hk hkc hcΔ hsp hcol hmd,
   fun {_ _ _ _} G T_Δ hc hcΔ hsp hcol hmd =>
     cdrnpr_thm6_1_char3_pc_and_ns_lb G T_Δ hc hcΔ hsp hcol hmd,
   fun F _ {_ _ _ _} G ord O hk hresp hsp {_ _} hWU hU hW hdeg m hmW =>
     lemma6_5_reducibility F G ord O hk hresp hsp hWU hU hW hdeg m hmW⟩

/-! ## Pillar III: Erdős–Rényi `G(n, d / n)` Average-Case `Ω(n)` Degree & `2^{Ω(n)}` Size -/

/-- **Pillar III (`pillar_III_random_graph_3col_pc_ns_lb`):**
Packages Corollary 6.4 for sparse Erdős–Rényi random graphs `G(n, d / n)` (`d ≥ 7`, elementary
`c = 4 * d` degeneracy colouring): the quantitative finite-`n` bound, the asymptotically almost
sure `1 - ε` theorem across every field (including `ZMod 3`), deterministic non-3-colourable
hard graph existence witnesses, and the parameterized `c`-colourable `G(n, d / n)` theorem. -/
theorem pillar_III_random_graph_3col_pc_ns_lb :
    (∀ {n d : Nat}, 7 ≤ d → 6 * erLinearDivisor d (4 * d) ≤ n →
      1 - erBadProbBound d n ≤
        erProb n ((d : ℝ) / (n : ℝ))
          (fun g => IsAllFieldLinearHard3Color (configToGraph g) (erLinearDivisor d (4 * d)))) ∧
    (∀ {d : Nat}, 7 ≤ d →
      1 ≤ erLinearDivisor d (4 * d) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        1 - ε ≤ erProb n ((d : ℝ) / (n : ℝ))
          (fun g => IsAllFieldLinearHard3Color (configToGraph g) (erLinearDivisor d (4 * d)))) ∧
    (∀ {d : Nat}, 7 ≤ d →
      1 ≤ erLinearDivisor d (4 * d) ∧
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        ∃ G : SimpleGraphSpec n, IsAllFieldLinearHard3Color G (erLinearDivisor d (4 * d))) ∧
    (∀ {d c : Nat}, 7 ≤ d → 3 < c → 6 * c ≤ erDelta d →
      1 ≤ erLinearDivisor d c ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        erProb n ((d : ℝ) / (n : ℝ))
          (fun g => IsKColorable (configToGraph g) c ∧
            ¬ IsAllFieldLinearHard3Color (configToGraph g) (erLinearDivisor d c)) ≤ ε) :=
  ⟨fun hd hn => cdrnpr_cor6_4_random_3col_pc_ns_quantitative hd hn,
   fun hd => cdrnpr_cor6_4_random_3col_pc_ns_aas hd,
   fun hd => cdrnpr_cor6_4_random_3col_existence_witness hd,
   fun hd hc3 hcΔ => cdrnpr_cor6_4_parameterized_c hd hc3 hcΔ⟩

/-! ## Pillar IV: Cross-Domain Resolution, Algebraic Coloring, & IPS Trade-Off Bridge -/

/-- **Pillar IV (`pillar_IV_coloring_and_pc_cross_domain_bridge`):**
Unifies the average-case `PC`/`NS` 3-colouring lower bounds with:
1. Beame–Culberson–Mitchell–Moore (*DAM* **153**, 2005, `doi:10.1016/j.dam.2005.05.004`)
   subcritical-sparse `DAGRes`, `TreeRes`, and `CDCL` lower bounds (`BCMMSubcriticalColoringWidthLB`);
2. Lauria–Nordström (*CCC 2017*, `doi:10.4230/LIPIcs.CCC.2017.2`) worst-case bounded-degree
   algebraic `k`-colouring lower bounds and `k = 2` vs. `k ≥ 3` phase transition
   (`AlgebraicGraphColoringAtlas`);
3. Impagliazzo–Pudlák–Sgall (*Comput. Complex.* **8**(2), 1999, `doi:10.1007/s000370050024`)
   general `PC`/`PCR` size–degree trade-offs and Knapsack / expander lower bounds
   (`PolynomialCalculusSizeDegreeAtlas`). -/
theorem pillar_IV_coloring_and_pc_cross_domain_bridge :
    (∀ {k Δ C_s n₀ : Nat}, 3 ≤ k → 1 ≤ C_s →
      ∀ G_fam : (n : Nat) → SimpleGraphSpec n,
        (∀ n : Nat, edgeCount (G_fam n) ≤ Δ * n) →
        (∀ n : Nat, n₀ ≤ n → IsSubcriticalEdgeSparse (G_fam n) (n / C_s) 5 4) →
        (∀ n : Nat, max n₀ (48 * k * C_s) ≤ n →
          (∀ π : PNP.DAGResolutionWidthSize.DAGResProof (kColorCNF (G_fam n) k),
            n / (24 * C_s) ≤ π.width ∧ 2 ^ (n / (73728 * k * C_s ^ 2)) ≤ π.size) ∧
          (∀ π : PNP.DAGResolutionWidthSize.DAGResProof (kColorFuncCNF (G_fam n) k),
            n / (24 * C_s) ≤ π.width ∧ 2 ^ (n / (73728 * k * C_s ^ 2)) ≤ π.size) ∧
          (∀ t : PNP.PigeonholeTreeResolution.TreeResProof (kColorCNF (G_fam n) k),
            n / (24 * C_s) ≤ PNP.DAGResolutionWidthSize.treeResWidth t.tree ∧
              2 ^ (n / (48 * C_s)) ≤ t.tree.size)) ∧
        (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
          ∀ π : PNP.CDCLAssertingLearningCore.CDCLRefutation (kColorCNF (G_fam n) k),
            2 ^ (n / C) ≤ π.size)) ∧
    AlgebraicGraphColoringAtlasPackage ∧
    PolynomialCalculusSizeDegreeAtlasPackage :=
  ⟨fun hk hCs G_fam hedge hsp => bcmm_sparse_family_exp_dagRes_and_cdcl_lb hk hCs G_fam hedge hsp,
   algebraic_graph_coloring_grand_atlas,
   polynomial_calculus_size_degree_grand_atlas⟩

/-! ## Pillar V: Peano-Free Complexity Barriers & Unconditional Atlas -/

/-- **Pillar V (`pillar_V_peano_free_complexity_barriers`):**
Packages the Peano-consistency-free Boolean and proof-complexity barrier witnesses alongside the
average-case colouring `PC`/`NS` suite: Razborov–Rudich natural proofs and PA switching
equivalences (`NaturalProofsBarrier`), algebrization (`AlgebrizationBarrier`), bounded-arithmetic
witnessing (`PichVTC0AndVNC1Unprovability`), and the seven-way `¬InP satWord` equivalence
(`GrandBarrierSynthesis`). -/
theorem pillar_V_peano_free_complexity_barriers :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (Peano ⊢
      PNP.NaturalProofsBarrier.switchedGuardASTSentence 🡘 Peano.consistent.val) ∧
    (Peano ⊢
      PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence 🡘 Peano.consistent.val) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
        (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    ((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ))) :=
  ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   PNP.NaturalProofsBarrier.pa_switchedGuardAST_iff_consistent,
   PNP.NaturalProofsBarrier.pa_switchedNonCollapse_iff_consistent,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.1⟩⟩

/-- **Unconditional Peano-Free Average-Case Colouring `PC` & `NS` Atlas
(`average_case_colouring_pc_ns_unconditional_atlas`):**
Combines all five Peano-consistency-free pillars (sparse closure core with `K_4` and `Δ = 1`
sharpness witnesses, all-field deterministic Main Theorem 6.1 including `ZMod 3`, Erdős–Rényi
`G(n, d / n)` a.a.s. `Ω(n)` degree and `2^{Ω(n)}` size Corollary 6.4, cross-domain `BCMM` /
`LN17` / `IPS` bridges, and Peano-free complexity barriers) with zero consistency assumptions
beyond Lean's core logic. -/
theorem average_case_colouring_pc_ns_unconditional_atlas :
    (IsEdgeSparse completeGraph4 4 1 2 ∧ ¬ IsKColorable completeGraph4 3) ∧
    (2 * (1 : Nat) ^ (3 - 1) < ∑ j ∈ Finset.range 3, (1 : Nat) ^ j) ∧
    (∀ {n ℓ Δ c : Nat} (G : SimpleGraphSpec n) (T_Δ : Finset (Fin n)),
      3 < c → c ≤ Δ → IsEdgeSparse G ℓ 1 (3 * Δ) →
      (∃ χ_c : Fin n → Fin c, IsProperOn G (Finset.univ \ T_Δ) χ_c) →
      (∀ v : Fin n, v ∉ T_Δ → inducedDeg G (Finset.univ \ T_Δ) v ≤ Δ) →
      let D := ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card
      (∀ π : PCProof (ZMod 3) (kColorBoolPoly (ZMod 3) G 3),
        D < π.deg ∧ 2 ^ ((D - 2) ^ 2 / (4 * (n * 3))) ≤ π.size) ∧
      (∀ π : AlgNSRefutation (ZMod 3) (kColorBoolPoly (ZMod 3) G 3), D < π.deg)) ∧
    (∀ {d : Nat}, 7 ≤ d →
      1 ≤ erLinearDivisor d (4 * d) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        1 - ε ≤ erProb n ((d : ℝ) / (n : ℝ))
          (fun g => IsAllFieldLinearHard3Color (configToGraph g) (erLinearDivisor d (4 * d)))) ∧
    (∀ {d : Nat}, 7 ≤ d →
      1 ≤ erLinearDivisor d (4 * d) ∧
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        ∃ G : SimpleGraphSpec n, IsAllFieldLinearHard3Color G (erLinearDivisor d (4 * d))) ∧
    AlgebraicGraphColoringAtlasPackage ∧
    PolynomialCalculusSizeDegreeAtlasPackage ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨pillar_I_sparse_graph_closure_core.2.1,
   pillar_I_sparse_graph_closure_core.2.2.1.2,
   pillar_II_deterministic_colouring_pc_ns_lb.2.1,
   pillar_III_random_graph_3col_pc_ns_lb.2.1,
   pillar_III_random_graph_3col_pc_ns_lb.2.2.1,
   pillar_IV_coloring_and_pc_cross_domain_bridge.2.1,
   pillar_IV_coloring_and_pc_cross_domain_bridge.2.2,
   ⟨pillar_V_peano_free_complexity_barriers.2.2.2.1.1,
    pillar_V_peano_free_complexity_barriers.2.2.2.2.1⟩⟩

/-! ## Strictly Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **Strictly Isolated Grand Barrier Capstone
(`average_case_colouring_pc_ns_grand_barrier_capstone`):**
The sole theorem in this four-module average-case graph-colouring `PC`/`NS` suite carrying the
explicit consistency hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
Pairs the unconditional average-case 3-colouring `PC`/`NS` atlas with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization vs.
non-extensionality, natural proofs, time–space trade-offs, and meta-complexity thresholds). -/
theorem average_case_colouring_pc_ns_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {d : Nat}, 7 ≤ d →
      1 ≤ erLinearDivisor d (4 * d) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        1 - ε ≤ erProb n ((d : ℝ) / (n : ℝ))
          (fun g => IsAllFieldLinearHard3Color (configToGraph g) (erLinearDivisor d (4 * d)))) ∧
    (∀ {d : Nat}, 7 ≤ d →
      1 ≤ erLinearDivisor d (4 * d) ∧
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        ∃ G : SimpleGraphSpec n, IsAllFieldLinearHard3Color G (erLinearDivisor d (4 * d))) ∧
    AlgebraicGraphColoringAtlasPackage ∧
    PolynomialCalculusSizeDegreeAtlasPackage ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : List Bool,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨average_case_colouring_pc_ns_unconditional_atlas.2.2.2.1,
   average_case_colouring_pc_ns_unconditional_atlas.2.2.2.2.1,
   average_case_colouring_pc_ns_unconditional_atlas.2.2.2.2.2.1,
   average_case_colouring_pc_ns_unconditional_atlas.2.2.2.2.2.2.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1⟩

end PNP.AverageCaseColouringPCAndNSAtlas

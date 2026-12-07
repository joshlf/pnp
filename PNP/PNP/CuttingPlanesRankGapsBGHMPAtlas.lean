/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGHMPIntegralityGapsAndLSRank
import PNP.TreeLikeLovaszSchrijverGapsAtlas
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.RandomCNFCuttingPlanesFPPRAtlas

/-!
# Atlas: Rank Bounds and Integrality Gaps for Cutting-Planes Procedures

This atlas collects the results of the three modules that formalize the rank framework of
Buresh-Oppenheim, Galesi, Hoory, Magen, and Pitassi, *Rank bounds and integrality gaps for
cutting planes procedures* (Theory of Computing 2 (2006), 65–90; FOCS 2003). It connects them
to the neighboring Cutting Planes and Lovász–Schrijver atlases.

1. **`PNP.BGHMPChvatalGomoryProtectionCore`.** The exact Chvátal–Gomory rank `cnfCGRank`. The
   theorem that the rank equals the minimum division depth of a Cutting Planes refutation. The
   bound `rank ≤ n`. The `1/q`-grid protection lemma and the grid Prover–Adversary game, which
   contains the half-integral game.
2. **`PNP.BGHMPTseitinAndKCnfRankLB`.** Rank at least `W - 1` for CNFs of minimum clause width
   `W`. Exact rank `n - 1` for the hypercube and parity CNFs. Expander Tseitin lower bounds as
   reusable Prover wins, and the complete-graph sandwich
   `(n/2 - 2)(n/2) ≤ rank ≤ #edges`.
3. **`PNP.BGHMPIntegralityGapsAndLSRank`.** Convexity of `N_+^r(P)`. Transfer of every
   half-integral Prover win to the `LS₊`, linear `LS`, and tree-like `LS₊` hierarchies.
   Expander Tseitin and wide-CNF round lower bounds. The satisfiability gap and the
   independent-set gaps on `K_n` (`n / 2^{r+1}` for Chvátal–Gomory and `n / (r + 2)` for
   linear `LS`, against integral optimum `1`).

This module adds three contrasts.

- **Pigeonhole (`php_rank_landscape`).** The Chvátal–Gomory rank of `PHP_n` is at most
  `log₂ n + 1`, every linear `LS` refutation needs at least `n - 1` rounds, and `LS₊` refutes
  it in one round. So the Chvátal–Gomory rank is logarithmic while the linear Lovász–Schrijver
  rank is linear.
- **Tseitin on `K_n` (`completeGraphTseitin_rank_landscape`).** Both the Chvátal–Gomory rank
  and the `LS₊` rank are at least `(n/2 - 2)(n/2)`, and the Chvátal–Gomory rank is at most the
  number of edges.
- **Size versus rank (`random_kcnf_size_vs_rank`).** For the random `Θ(log n)`-CNFs of the
  Fleming–Pankratov–Pitassi–Robere / Hrubeš–Pudlák development, every Cutting Planes
  refutation has exponential size, yet some refutation has division depth at most the number
  of variables. So exponential size does not require large rank.

The packaged statement is `bghmp_rank_and_gaps_atlas`. The combination with the tree-like
Lovász–Schrijver and real-interpolation atlases is `bghmp_atlas_with_neighbors`.

## Scope

The paper's `Ω(n)` rank bound for random `k`-CNFs with constant `k`, and its examples of
constant Cutting Planes / Lovász–Schrijver rank against linear resolution rank, are not
formalized in this development. The contrasts above use the pigeonhole principle, Tseitin
formulas on `K_n`, and the random `Θ(log n)`-CNFs instead.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CuttingPlanesRankGapsBGHMPAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds
open PNP.LovaszSchrijverPSDCore
open PNP.CliqueCardinalityLSPlusSeparation
open PNP.LSPlusProtectionAndPHPLowerBound
open PNP.TreeLikeLSAndProtectionMatrixCore
open PNP.BGHMPChvatalGomoryProtectionCore
open PNP.BGHMPTseitinAndKCnfRankLB
open PNP.BGHMPIntegralityGapsAndLSRank
open PNP.HrubesPudlakRandomCNFCPLB (KCNF hpParamK hpParamM hpParamT)

/-! ## Section 1: Pigeonhole — Logarithmic `CG` Rank vs. Linear `LS` Rank -/

/-- The exact Chvátal–Gomory rank of `PHP_n` is at most `log₂ n + 1`. -/
theorem phpCNF_cnfCGRank_le_log (n : Nat) :
    cnfCGRank (phpCNF n) (phpCNF_unsat n) ≤ Nat.log 2 n + 1 :=
  cgRank_le_of_hasCGRefutation _ (php_cgRank_natLog_upper_bound n).1

/-- **Pigeonhole rank landscape.** The Chvátal–Gomory rank of `PHP_n` is at most `log₂ n + 1`,
every linear Lovász–Schrijver refutation of `PHP_n` uses at least `n - 1` rounds, and some
`LS₊` refutation uses one round. -/
theorem php_rank_landscape (n : Nat) :
    cnfCGRank (phpCNF n) (phpCNF_unsat n) ≤ Nat.log 2 n + 1 ∧
      (∀ π : PNP.SheraliAdamsCore.LSProof (phpCNF n), n - 1 ≤ π.rounds) ∧
      (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1) := by
  obtain ⟨_, ⟨pf, hpf, _⟩, hls, _, _⟩ := php_lsPlus_vs_ls_and_cg n
  exact ⟨phpCNF_cnfCGRank_le_log n, fun pr => (hls pr).1, ⟨pf, hpf⟩⟩

/-! ## Section 2: Tseitin on `K_n` — Quadratic `CG` and `LS₊` Rank -/

/-- **Complete-graph Tseitin rank landscape.** For `n ≥ 6`, the odd-charge Tseitin CNF of `K_n`
has Chvátal–Gomory rank between `(n/2 - 2)(n/2)` and the number of edges, and every `LS₊`
refutation uses at least `(n/2 - 2)(n/2)` rounds. -/
theorem completeGraphTseitin_rank_landscape {n : Nat} (hn : 6 ≤ n) :
    ((n / 2 - 2) * (n / 2) ≤
        cnfCGRank (tseitinCNF (completeGraph n) (completeOddCharge n))
          (tseitinCNF_unsat _ _ (completeOddCharge_total (by omega))) ∧
      cnfCGRank (tseitinCNF (completeGraph n) (completeOddCharge n))
          (tseitinCNF_unsat _ _ (completeOddCharge_total (by omega))) ≤
        (completeGraph n).numE) ∧
      ∀ π : LSPlusCNFProof (tseitinCNF (completeGraph n) (completeOddCharge n)),
        (n / 2 - 2) * (n / 2) ≤ π.rounds :=
  ⟨completeGraphTseitin_cnfCGRank_sandwich hn, completeGraphTseitin_lsPlus_rounds_lb hn⟩

/-! ## Section 3: Size versus Rank -/

/-- **Exponential size with at most linear rank.** For every `n₀` with `112 ≤ log₂ n₀`, there is
an unsatisfiable `Θ(log n₀)`-CNF on `2 n₀` variables such that every Cutting Planes refutation
has size at least `2 ^ (t - 1)` with `t = hpParamT n₀`, while its Chvátal–Gomory rank is at most
`2 n₀` and some refutation attains division depth equal to the rank. -/
theorem random_kcnf_size_vs_rank {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    ∃ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀), ∃ hunsat : F.toCNF.Unsatisfiable,
      (∀ π : CPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) ∧
      cnfCGRank F.toCNF hunsat ≤ n₀ + n₀ ∧
      ∃ π : CPProof F.toCNF, cpDivisionDepth π = cnfCGRank F.toCNF hunsat := by
  obtain ⟨F, hunsat, hcp, _, _⟩ :=
    PNP.RandomCNFCuttingPlanesFPPRAtlas.fppr_random_cnf_stabbing_planes_tradeoff hln
  exact ⟨F, hunsat, hcp, cnfCGRank_le_numVars hunsat, exists_cpProof_depth_eq_cnfCGRank hunsat⟩

/-! ## Section 4: Packaged Atlas -/

/-- The packaged statement of the rank and integrality-gap results. -/
structure BGHMPRankAndGapsAtlasPackage : Prop where
  -- The rank equals the minimum division depth of a Cutting Planes refutation.
  rankEqMinDepth : ∀ (n : Nat) (cnf : CNF n) (h : cnf.Unsatisfiable),
    (∀ π : CPProof cnf, cnfCGRank cnf h ≤ cpDivisionDepth π) ∧
      ∃ π : CPProof cnf, cpDivisionDepth π = cnfCGRank cnf h
  -- The rank never exceeds the number of variables.
  rankLeVars : ∀ (n : Nat) (cnf : CNF n) (h : cnf.Unsatisfiable), cnfCGRank cnf h ≤ n
  -- The `1/q`-grid protection lemma.
  gridProtection : ∀ (n q r : Nat) (P : PolySystem n) (x : Fin n → ℚ), 0 < q → OnGrid q x →
    (∀ y : Fin n → ℚ, IsRounding (q - 1) x y → CGPolytope r P y) → CGPolytope (r + 1) P x
  -- A half-integral Prover win bounds every hierarchy at once.
  gameTransfer : ∀ (n : Nat) (cnf : CNF n) (h : cnf.Unsatisfiable) (x : Fin n → ℚ) (m : Nat),
    ProverWin (cnfToPolySystem cnf) x m →
      m < cnfCGRank cnf h ∧ (∀ π : LSPlusCNFProof cnf, m < π.rounds) ∧
        (∀ π : PNP.SheraliAdamsCore.LSProof cnf, m < π.rounds) ∧
        (∀ π : TreeLSPlusProof cnf, m < π.tree.rounds)
  -- Minimum clause width `W` forces rank and `LS₊` rounds at least `W - 1`.
  minWidth : ∀ (n W : Nat) (cnf : CNF n) (h : cnf.Unsatisfiable), 2 ≤ W →
    MinClauseWidth W cnf →
      W - 1 ≤ cnfCGRank cnf h ∧ ∀ π : LSPlusCNFProof cnf, W - 1 ≤ π.rounds
  -- Exact rank `n - 1` of the hypercube and parity CNFs.
  cubeAndParity : ∀ n : Nat, 2 ≤ n →
    cnfCGRank (allCubeCNF n) (allCubeCNF_unsat n) = n - 1 ∧
      cnfCGRank (unsatParityCNF n) (unsatParityCNF_unsat n) = n - 1
  -- Expander Tseitin lower bounds for Chvátal–Gomory, `LS₊`, and linear `LS`.
  tseitinExpander : ∀ (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (r p q m : Nat), 1 ≤ r → EdgeExpander G r p q →
      q * m < p * r →
        m + 1 ≤ cnfCGRank (tseitinCNF G charge) (tseitinCNF_unsat G charge hodd) ∧
          (∀ π : LSPlusCNFProof (tseitinCNF G charge), m < π.rounds) ∧
          (∀ π : PNP.SheraliAdamsCore.LSProof (tseitinCNF G charge), m < π.rounds)
  -- Independent-set integrality gaps on `K_n`.
  cliqueGaps : ∀ n r : Nat,
    (∀ a : Assignment n, IntSol (cliquePolytope n) a → ∑ i, assignToRat a i ≤ 1) ∧
      (∃ x : Fin n → ℚ, CGPolytope r (cliquePolytope n) x ∧
        ∑ i, x i = (n : ℚ) / ((2 ^ (r + 1) : Nat) : ℚ)) ∧
      (∃ x : Fin n → ℚ, LSPolytope r (cliquePolytope n) x ∧
        ∑ i, x i = (n : ℚ) / ((r + 2 : Nat) : ℚ))
  -- Pigeonhole: logarithmic Chvátal–Gomory rank against linear `LS` rank.
  pigeonhole : ∀ n : Nat,
    cnfCGRank (phpCNF n) (phpCNF_unsat n) ≤ Nat.log 2 n + 1 ∧
      (∀ π : PNP.SheraliAdamsCore.LSProof (phpCNF n), n - 1 ≤ π.rounds) ∧
      (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1)

/-- **Rank bounds and integrality gaps atlas.** All fields of `BGHMPRankAndGapsAtlasPackage`
hold. -/
theorem bghmp_rank_and_gaps_atlas : BGHMPRankAndGapsAtlasPackage where
  rankEqMinDepth := fun _ _ h => cnfCGRank_eq_min_depth h
  rankLeVars := fun _ _ h => cnfCGRank_le_numVars h
  gridProtection := fun _ _ _ _ _ hq hx hS => grid_protection_step hq hx hS
  gameTransfer := fun _ _ h _ _ hw => by
    obtain ⟨hcg, _, hlsp, hls, htree⟩ := proverWin_rank_bounds h hw
    exact ⟨hcg, hlsp, hls, htree⟩
  minWidth := fun _ _ _ h hW2 hW =>
    ⟨(minWidth_cgRank_lb h hW2 hW).2.1, minWidth_lsPlus_rounds_lb hW2 hW⟩
  cubeAndParity := fun _ hn => ⟨allCubeCNF_cnfCGRank_eq hn, unsatParityCNF_cnfCGRank_eq hn⟩
  tseitinExpander := fun G charge hodd _ _ _ _ hr hexp hm =>
    ⟨tseitin_cnfCGRank_ge G charge hodd hr hexp hm, (tseitin_lsPlus_rounds_lb G charge hr hexp hm).2⟩
  cliqueGaps := cliquePolytope_integrality_gaps
  pigeonhole := php_rank_landscape

/-- **Combined atlas.** The rank and integrality-gap package together with the tree-like
Lovász–Schrijver gaps atlas and the Cutting Planes real-interpolation atlas. -/
theorem bghmp_atlas_with_neighbors :
    BGHMPRankAndGapsAtlasPackage ∧
      PNP.TreeLikeLovaszSchrijverGapsAtlas.TreeLikeLovaszSchrijverGapsAtlasPackage ∧
      PNP.CuttingPlanesRealInterpolationAtlas.CuttingPlanesRealInterpolationAtlasPackage :=
  ⟨bghmp_rank_and_gaps_atlas,
    PNP.TreeLikeLovaszSchrijverGapsAtlas.tree_like_lovasz_schrijver_gaps_atlas,
    PNP.CuttingPlanesRealInterpolationAtlas.cutting_planes_real_interpolation_and_random_sat_atlas⟩

end PNP.CuttingPlanesRankGapsBGHMPAtlas

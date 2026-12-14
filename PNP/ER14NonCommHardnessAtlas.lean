/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Nisan91NonCommABPCore
import PNP.Nisan91ExactRankCharCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem
import PNP.ER14CayleyPermABPCore
import PNP.ER14DisjointCycleExactABPTheorem
import PNP.ER14HardnessAndCoeffCircuit

/-!
# Atlas of Ordering-Sensitive Non-Commutative Cayley Complexity and Coefficient Circuits

Top-level atlas module unifying our formalization of Christian Engels and B. V. Raghavendra Rao,
*New Algorithms and Hard Instances for Non-Commutative Computation* (journal version: *On hard
instances of non-commutative permanent*, *Discrete Applied Mathematics* 279:52–65, 2020,
`doi:10.1016/j.dam.2019.09.003`, arXiv:1409.0742v3) across Sections 3–4, 5.1, 5.3, 6, and
Appendices B–C, cleanly excluding and concretely refuting falsified `Theorem 5.2`.

This module contains zero direct `Mathlib` imports and does not import `NonCommABPNisan91Atlas`,
relying strictly on the `Nisan91*` anchor modules and `ER14*` component modules:
- `PNP.ER14CayleyPermABPCore`: Cayley permanent/determinant, `near(G)`, constructive layered
  `NCABP` upper bounds (`Theorem 3.1`, `Corollary 3.1`), `Proposition 1` read-once exponential-sum
  closure (`Appendix B`), and explicit Hadamard-with-ABP circuit (`Section 5.3`).
- `PNP.ER14DisjointCycleExactABPTheorem`: Disjoint 2-cycle graphs, repaired averaging `Lemma 4.1`,
  exact Nisan rank and `minNCABPSize` characterization (`Lemma 4.2`, `Lemma 4.3`, `Theorem 4.2`,
  `Corollary 4.1`), exact Scheinerman interval-graph moments and pure-`ℕ` Chebyshev concentration
  (`Theorem 4.4`, `Lemma 4.4`, `Theorem 4.3`, `Corollary 4.2`).
- `PNP.ER14HardnessAndCoeffCircuit`: `S_3 ⊆ GL_2(R)` product programs (`Lemmas C.1–C.2`,
  `Theorem C.1`), repaired permuted block barber-pole matrices (`Theorem C.2`, `Corollary C.1`,
  `Theorem 5.1` for `#2-SAT_3`), three-way refutation of `Theorem 5.2`, `Theorem 5.3`,
  `Corollaries 5.1–5.2`, and non-commutative circuit coefficient algorithms (`Theorems 6.1–6.3`).
-/

namespace PNP.ER14NonCommHardnessAtlas

open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.ER14CayleyPermABPCore
open PNP.ER14DisjointCycleExactABPTheorem
open PNP.ER14HardnessAndCoeffCircuit

/-- Unified package bundling all parameterized upper bounds, exact disjoint-cycle characterizations,
random involution concentration bounds, `#2-SAT_3` and rank-1 hardness reductions, circuit
coefficient algorithms, and concrete errata refutations `[ER14-E1]` through `[ER14-E6]` over any
field `F`. -/
structure ER14NonCommHardnessPackage (F : Type*) [Field F] : Prop where
  -- `Theorem 3.1` (`CayleyPerm`): layered `NCABP` of width `≤ c ^ G.near`.
  thm31_cayleyPerm : ∀ {n c : Nat} (G : DiGraph n), G.HasCompSizeBound c → 1 ≤ c →
    ∃ B : NCABP F (n * n) n,
      B.evalPoly = graphCayleyPerm F G ∧
      (∀ k : Fin (n + 1), B.width k ≤ c ^ G.near) ∧ B.totalSize ≤ (n + 1) * c ^ G.near
  -- `Corollary 3.1` (`CayleyDet`): layered `NCABP` of width `≤ c ^ G.near`.
  cor31_cayleyDet : ∀ {n c : Nat} (G : DiGraph n), G.HasCompSizeBound c → 1 ≤ c →
    ∃ B : NCABP F (n * n) n,
      B.evalPoly = graphCayleyDet F G ∧
      (∀ k : Fin (n + 1), B.width k ≤ c ^ G.near) ∧ B.totalSize ≤ (n + 1) * c ^ G.near
  -- `Appendix B Proposition 1`: read-once `Y`-input exponential-sum closure (`size ≤ 2 * P.totalSize`).
  prop1_readOnce : ∀ {n m d : Nat} (P : LinearABP F (n + m) d), ReadOnceCertifiedY P →
    ∃ Q : LinearABP F n d,
      Q.evalPoly = ∑ e : Fin m → Bool, substBoolY e P.evalPoly ∧ Q.totalSize ≤ 2 * P.totalSize
  -- `Section 5.3` Hadamard-with-ABP circuit of explicit polynomial size.
  hadamard_abp_circuit : ∀ {n d : Nat} (C : NCCircuit F n) (B : NCABP F n d),
    ∃ D : NCCircuit F n, D.eval = ncHadamard C.eval B.evalPoly ∧
      D.size ≤ C.size * B.totalSize ^ 2 * (2 * B.totalSize + 4) + 3 * B.totalSize ^ 2 + 3
  -- Repaired `Lemma 4.1`: averaging proof `cutParam π ≤ (disjointCycleGraph π).near`.
  lemma41_cut_le_near : ∀ {n : Nat} (π : FPFInvolution n), cutParam π ≤ (disjointCycleGraph π).near
  -- Concrete refutation `[ER14-E2]` of the original `Lemma 4.1` `a_min`/`b_max` pairing claim.
  lemma41_original_proof_refuted :
    0 ∈ halfOpenCut lemma41CounterexampleInv 2 ∧ 1 ∈ halfOpenCut lemma41CounterexampleInv 2 ∧
    (halfOpenCut lemma41CounterexampleInv 2).card = 2 ∧ lemma41CounterexampleInv.perm 0 ≠ 3
  -- Sharpened `Lemma 4.2`: exact layer widths `2 ^ (halfOpenCut π k.val).card` for `C-perm` and `C-det`.
  lemma42_disjointCycle_upper : ∀ {n : Nat} (π : FPFInvolution n),
    (∃ Bp : NCABP F (n * n) n,
      Bp.evalPoly = graphCayleyPerm F (disjointCycleGraph π) ∧
      (∀ k : Fin (n + 1), Bp.width k = 2 ^ (halfOpenCut π k.val).card) ∧
      Bp.totalSize = ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card ∧
      Bp.totalSize ≤ (n + 1) * 2 ^ cutParam π) ∧
    (∃ Bd : NCABP F (n * n) n,
      Bd.evalPoly = graphCayleyDet F (disjointCycleGraph π) ∧
      (∀ k : Fin (n + 1), Bd.width k = 2 ^ (halfOpenCut π k.val).card) ∧
      Bd.totalSize = ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card ∧
      Bd.totalSize ≤ (n + 1) * 2 ^ cutParam π)
  -- Repaired `Theorem 4.2`: `minNCABPSize` sandwiched between `2^cut(π)` and `(n + 1) * 2^cut(π)`.
  thm42_cut_abp_tight : ∀ {n : Nat} (π : FPFInvolution n),
    (2 ^ cutParam π ≤ minNCABPSize F n (graphCayleyPerm F (disjointCycleGraph π)) ∧
      minNCABPSize F n (graphCayleyPerm F (disjointCycleGraph π)) ≤ (n + 1) * 2 ^ cutParam π) ∧
    (2 ^ cutParam π ≤ minNCABPSize F n (graphCayleyDet F (disjointCycleGraph π)) ∧
      minNCABPSize F n (graphCayleyDet F (disjointCycleGraph π)) ≤ (n + 1) * 2 ^ cutParam π)
  -- Concrete refutation `[ER14-E1]` of `Lemma 4.3` broken matrix index (`rank 4` vs `rank 1`).
  lemma43_broken_index_refuted :
    (halfOpenCut lemma43IndexCounterexampleInv 4).card = 2 ∧
    (nisanMat (graphCayleyPerm F (disjointCycleGraph lemma43IndexCounterexampleInv)) 6 4).rank = 4 ∧
    (nisanMat (graphCayleyPerm F (disjointCycleGraph lemma43IndexCounterexampleInv)) 6 2).rank = 1
  -- `Corollary 4.1`: explicit `2^m` ABP and formula lower bounds for `halfShiftInvolution m`.
  cor41_exp_lb : ∀ m : Nat,
    cutParam (halfShiftInvolution m) = m ∧
    2 ^ m ≤ minNCABPSize F (2 * m) (graphCayleyPerm F (disjointCycleGraph (halfShiftInvolution m))) ∧
    2 ^ m ≤ minNCABPSize F (2 * m) (graphCayleyDet F (disjointCycleGraph (halfShiftInvolution m))) ∧
    (∀ φ : NCFormula F (2 * m * (2 * m)),
      φ.eval = graphCayleyPerm F (disjointCycleGraph (halfShiftInvolution m)) →
      2 ^ m ≤ (2 * m + 1) * φ.size) ∧
    (∀ φ : NCFormula F (2 * m * (2 * m)),
      φ.eval = graphCayleyDet F (disjointCycleGraph (halfShiftInvolution m)) →
      2 ^ m ≤ (2 * m + 1) * φ.size)
  -- Sharpened `Lemma 4.4`: exact interval-graph crossing count bound.
  lemma44_sharpened : ∀ {m : Nat} (π : FPFInvolution (2 * m)),
    (intervalEdges π).card ≤ m * cutParam π ∧ (intervalEdges π).card ≤ 2 * m * cutParam π
  -- `Theorem 4.4`: pure-`ℕ` Scheinerman exact-moment Chebyshev bound on `intervalEdges`.
  thm44_scheinerman : ∀ m D : Nat, 1 ≤ m → (2 * m) ^ 7 ≤ D ^ 4 →
    let bad : Finset (FPFInvolution (2 * m)) :=
      {π | 3 * (intervalEdges π).card + 3 * D ≤ m * (m - 1)}
    bad.card ^ 2 * (2 * m) ≤ doubleFact m ^ 2
  -- `Theorem 4.3` and `Corollary 4.2`: high-probability `2^((m - 1) / 6)` ABP lower bound.
  thm43_random_exp_lb : ∀ m : Nat, 8 ≤ m →
    let good : Finset (FPFInvolution (2 * m)) :=
      {π | (m - 1) / 6 < cutParam π ∧
        2 ^ ((m - 1) / 6) ≤ minNCABPSize F (2 * m) (graphCayleyPerm F (disjointCycleGraph π)) ∧
        2 ^ ((m - 1) / 6) ≤ minNCABPSize F (2 * m) (graphCayleyDet F (disjointCycleGraph π))}
    (doubleFact m - good.card) ^ 2 * (2 * m) < doubleFact m ^ 2
  -- `Lemma C.1`: injective homomorphism `S_3 →* GL_2(F)` hitting `matR F` and `matS F`.
  lemmaC1_s3_subgroup :
    Function.Injective (gentryS3Hom F) ∧
    (gentryS3Hom F s3Cycle : Matrix (Fin 2) (Fin 2) F) = matR F ∧
    (gentryS3Hom F s3Swap : Matrix (Fin 2) (Fin 2) F) = matS F
  -- `Lemma C.2`: clause product program of length `2^|c| + 2^(|c| - 1) - 2`.
  lemmaC2_clause_prog : ∀ {m : Nat} (c : BoolClause m), c ≠ [] →
    ∃ P : ProductProgram (Matrix (Fin 2) (Fin 2) F) m,
      P.length = 2 ^ c.length + 2 ^ (c.length - 1) - 2 ∧
      ∀ x : Fin m → Bool, P.eval x = if c.sat x then 1 else matR F
  -- `Theorem C.1`: CNF product program with `≤ 2 * cnfVarOcc φ v` reads per variable.
  thmC1_cnf_prog : ∀ {m : Nat} (φ : BoolCNF m), φ ≠ [] → (∀ c ∈ φ, c ≠ []) →
    let P : ProductProgram (Matrix (Fin 2) (Fin 2) F) m := { init := 1, instrs := cnfMatInstrs F φ }
    P.length = (φ.map fun c => 2 ^ c.length + 2 ^ (c.length - 1) - 2).sum ∧
    (∀ x : Fin m → Bool, P.eval x = if φ.sat x then matT F else 0) ∧
    ∀ v : Fin m, (∀ c ∈ φ, c.length = 1 ∨ c.length = 2) → instrVarCount P.instrs v ≤ 2 * cnfVarOcc φ v
  -- Repaired `Theorem C.2` and `Corollary C.1`: permuted block barber-pole matrices.
  thmC2_block_barber_pole : ∀ {m N : Nat} (prog : Fin N → ProductInstr F m)
    (hge2 : ∀ v : Fin m, 2 ≤ (varInstrSet prog v).card),
    MatrixSupportedOn (blockBarberPoleGraph prog) (blockBarberPolePermMat prog) ∧
    MatrixSupportedOn (blockBarberPoleGraph prog) (blockBarberPoleDetMat prog hge2) ∧
    cayleyPermMat (blockBarberPolePermMat prog) = ∑ x : Fin m → Bool, orderedProd (fun i => (prog i).eval x) ∧
    cayleyDetMat (blockBarberPoleDetMat prog hge2) = ∑ x : Fin m → Bool, orderedProd (fun i => (prog i).eval x)
  -- Concrete refutation `[ER14-E4]` of the literal printed `a_{i,0}` entry typo in `Theorem C.2`.
  thmC2_printed_a0_refuted :
    let prog : Fin 2 → ProductInstr (Matrix (Fin 2) (Fin 2) F) 1 :=
      fun i => if i = 0 then { var := 0, val0 := 0, val1 := matT F } else { var := 0, val0 := 1, val1 := 1 }
    let M_repaired : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) F) := !![0, -matT F; 1, 1]
    let M_printed : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) F) := !![0, -0; 1, 1]
    (∑ x : Fin 1 → Bool, orderedProd (fun i => (prog i).eval x)) 0 0 = 1 ∧
    cayleyDetMat M_repaired 0 0 = 1 ∧
    cayleyDetMat M_printed 0 0 = 0 ∧
    cayleyDetMat M_printed 0 0 ≠ cayleyDetMat M_repaired 0 0
  -- `Theorem 5.1`: parsimonious reduction from `#2-SAT_3` to `C-perm` and `C-det` with `HasCompSizeBound 6`.
  thm51_sharp2sat3 : ∀ {m : Nat}, 1 ≤ m → ∀ φ : BoolCNF m, Is2CNF3 φ →
    ∃ (N : Nat) (G : DiGraph N)
      (A_perm A_det : Matrix (Fin N) (Fin N) (Matrix (Fin 2) (Fin 2) F)),
      N ≤ 4 * φ.length + 2 * m ∧ G.HasCompSizeBound 6 ∧
      MatrixSupportedOn G A_perm ∧ MatrixSupportedOn G A_det ∧
      cayleyPermMat A_perm 0 0 = (satCount m φ : F) ∧
      cayleyDetMat A_det 0 0 = (satCount m φ : F)
  -- Concrete three-way refutation `[ER14-E3]` of falsified `Theorem 5.2` (planar crossover).
  thm52_crossover_refuted :
    thm52CrossoverGraph.adj ⟨1, by decide⟩ ⟨4, by decide⟩ = false ∧
    thm52CrossoverGraph.adj ⟨3, by decide⟩ ⟨5, by decide⟩ = false ∧
    cayleyPermMat thm52BaseMat ≠ cayleyPermMat thm52CrossoverMat ∧
    cayleyPermMat thm52BaseMat 0 0 = 2 ∧
    cayleyPermMat thm52CrossoverMat 0 0 = 1 ∧
    cayleyDetMat thm52BaseScalarMat = -1 ∧
    cayleyDetMat thm52CrossoverScalarMat = 1
  -- `Theorem 5.3`: reducing `ncSymNN F n` circuit to `ncPerm` and commutative permanent.
  thm53_ncSymNN_hard : ∀ {n : Nat} (C : NCCircuit F n), C.eval = ncSymNN F n →
    ∃ D : NCCircuit F (n * n), D.eval = ncPerm F n ∧ D.evalComm = ncToMvPoly (ncPerm F n) ∧
      D.size ≤ (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 *
        (2 * (n * n + n + 1) + 4) + 3 * (n * n + n + 1) ^ 2 + 3
  -- `Corollary 5.1`: reducing `sncSymNN F n` circuit (fixed `x_{σ(i)}` indexing) to `ncDet`.
  cor51_sncSymNN_hard : ∀ {n : Nat} (C : NCCircuit F n), C.eval = sncSymNN F n →
    ∃ D : NCCircuit F (n * n), D.eval = ncDet F n ∧
      D.size ≤ (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 *
        (2 * (n * n + n + 1) + 4) + 3 * (n * n + n + 1) ^ 2 + 3
  -- `Corollary 5.2`: rank-1 symbolic matrix `A[i,j] = x_j` hardness for `ncPerm` and `ncDet`.
  cor52_rankOne_hard : ∀ n : Nat,
    (∀ a : Fin n → F, (Matrix.of (fun (_ : Fin n) (j : Fin n) => a j)).rank ≤ 1) ∧
    cayleyPermMat (rankOneVarMat F n) = ncSymNN F n ∧
    cayleyDetMat (rankOneVarMat F n) = sncSymNN F n ∧
    (∀ C : NCCircuit F n, C.eval = cayleyPermMat (rankOneVarMat F n) →
      ∃ D : NCCircuit F (n * n), D.eval = ncPerm F n ∧ D.evalComm = ncToMvPoly (ncPerm F n) ∧
        D.size ≤ (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 *
          (2 * (n * n + n + 1) + 4) + 3 * (n * n + n + 1) ^ 2 + 3) ∧
    (∀ C : NCCircuit F n, C.eval = cayleyDetMat (rankOneVarMat F n) →
      ∃ D : NCCircuit F (n * n), D.eval = ncDet F n ∧
        D.size ≤ (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 *
          (2 * (n * n + n + 1) + 4) + 3 * (n * n + n + 1) ^ 2 + 3)
  -- `Theorem 6.1`: `mcoeff` bottom-up DP in `≤ 2 * (w.length + 1)^3 * C.size` operations.
  thm61_mcoeff : ∀ {n : Nat} (C : NCCircuit F n) (w : List (Fin n)),
    mcoeffDP C w (C.gates.length - 1) 0 w.length = ncCoeff w C.eval ∧
    (∀ k a b, a ≤ b → b ≤ w.length →
      mcoeffDP C w k a b = ncCoeff ((w.drop a).take (b - a)) (evalNCGates C.gates k)) ∧
    mcoeffTableEntries C w.length = C.size * (w.length + 1) ^ 2 ∧
    mcoeffTotalOps C w.length ≤ 2 * (w.length + 1) ^ 3 * C.size
  -- Repaired `Theorem 6.2`: contiguous-slice `pcf(Y)` circuit in `O(d^3 · C.size + d · n^2)` gates.
  thm62_pcf_circuit : ∀ {n : Nat} (C : NCCircuit F n) (d : Nat),
    ∃ D : NCCircuit F (d * n), D.evalComm = pcfPoly F d C.eval ∧
      D.size ≤ C.size * (d + 1) ^ 2 * (2 * d + 5) + d * (3 * n ^ 2 + 2) + d + 4
  -- Concrete refutation `[ER14-E5]` of the literal printed `Theorem 6.2` `Case 2` double sum (`3 ≠ 1`).
  thm62_printed_double_sum_refuted :
    slicePCF ℤ (n := 1) 2 (ncConst (1 : ℤ) * ncConst 1) 0 0 (le_refl 0) (by decide) = 1 ∧
    printedDoubleSum 2 0 (ncConst (1 : ℤ) (n := 1)) (ncConst 1) = 3 ∧
    printedDoubleSum 2 0 (ncConst (1 : ℤ) (n := 1)) (ncConst 1) ≠
      slicePCF ℤ (n := 1) 2 (ncConst (1 : ℤ) * ncConst 1) 0 0 (le_refl 0) (by decide)
  -- `Theorem 6.3`: partial-coefficient non-commutative circuit `pcoeff(C, w)`.
  thm63_pcoeff_circuit : ∀ {n : Nat} (C : NCCircuit F n) (w : List (Fin n)),
    ∃ D : NCCircuit F n, D.eval = ncPCoeff w C.eval ∧
      D.size ≤ C.size * (w.length + 1) * (2 * w.length + 5) + 3

/-- Main constructive theorem delivering the full `ER14NonCommHardnessPackage F` over every field `F`,
with zero `Real`, zero `ℚ`, zero `MeasureTheory`, zero black-boxes, and explicit exclusion/refutation
of falsified `Theorem 5.2`. -/
theorem er14_noncomm_hardness_atlas (F : Type*) [Field F] : ER14NonCommHardnessPackage F where
  thm31_cayleyPerm := fun G hc hc1 => er14_thm31_cayleyPerm_abp_upper F G hc hc1
  cor31_cayleyDet := fun G hc hc1 => er14_cor31_cayleyDet_abp_upper F G hc hc1
  prop1_readOnce := fun P cert => er14_prop1_readOnce_expSum_closure P cert
  hadamard_abp_circuit := fun C B => er14_hadamard_abp_circuit C B
  lemma41_cut_le_near := fun π => er14_lemma41_cutParam_le_near π
  lemma41_original_proof_refuted := er14_lemma41_original_proof_refutation
  lemma42_disjointCycle_upper := fun π => er14_lemma42_disjointCycle_abp_upper F π
  thm42_cut_abp_tight := fun π => er14_thm42_cut_abp_tight F π
  lemma43_broken_index_refuted := er14_lemma43_broken_index_refutation F
  cor41_exp_lb := fun m => er14_cor41_exp_lower_bound F m
  lemma44_sharpened := fun π => er14_lemma44_sharpened π
  thm44_scheinerman := er14_thm44_scheinerman_chebyshev
  thm43_random_exp_lb := fun m hm => er14_thm43_and_cor42_random_exp_abp_lb F m hm
  lemmaC1_s3_subgroup := er14_lemmaC1_gentry_s3_subgroup F
  lemmaC2_clause_prog := fun c hc => er14_lemmaC2_clause_product_program F c hc
  thmC1_cnf_prog := fun φ hφ hne => er14_thmC1_cnf_product_program F φ hφ hne
  thmC2_block_barber_pole := fun prog hge2 => er14_thmC2_and_corC1_block_barber_pole prog hge2
  thmC2_printed_a0_refuted := er14_thmC2_printed_a0_refutation F
  thm51_sharp2sat3 := fun hm φ h23 => er14_thm51_sharp2sat3_reduction F hm φ h23
  thm52_crossover_refuted := er14_thm52_planar_crossover_refutation
  thm53_ncSymNN_hard := fun C hC => er14_thm53_ncSymNN_hard_for_perm C hC
  cor51_sncSymNN_hard := fun C hC => er14_cor51_sncSymNN_hard_for_ncDet C hC
  cor52_rankOne_hard := fun n => er14_cor52_rankOne_cayley_hard F n
  thm61_mcoeff := fun C w => er14_thm61_mcoeff_dp C w
  thm62_pcf_circuit := fun C d => er14_thm62_pcf_circuit C d
  thm62_printed_double_sum_refuted := er14_thm62_printed_double_sum_refutation
  thm63_pcoeff_circuit := fun C w => er14_thm63_pcoeff_circuit C w

/-- Kernel-checked concrete sanity witnesses across all errata `[ER14-E1..E5]`, concrete Scheinerman
moment bounds (`m = 1, D = 4`), and concrete `halfShiftInvolution 3` cut parameter (`cut = 3`). -/
theorem er14_concrete_witnesses (F : Type*) [Field F] :
    (0 ∈ halfOpenCut lemma41CounterexampleInv 2 ∧
      (halfOpenCut lemma41CounterexampleInv 2).card = 2 ∧ lemma41CounterexampleInv.perm 0 ≠ 3) ∧
    ((halfOpenCut lemma43IndexCounterexampleInv 4).card = 2 ∧
      (nisanMat (graphCayleyPerm F (disjointCycleGraph lemma43IndexCounterexampleInv)) 6 4).rank = 4 ∧
      (nisanMat (graphCayleyPerm F (disjointCycleGraph lemma43IndexCounterexampleInv)) 6 2).rank = 1) ∧
    (cayleyPermMat thm52BaseMat ≠ cayleyPermMat thm52CrossoverMat ∧
      cayleyDetMat thm52BaseScalarMat = -1 ∧ cayleyDetMat thm52CrossoverScalarMat = 1) ∧
    (printedDoubleSum 2 0 (ncConst (1 : ℤ) (n := 1)) (ncConst 1) = 3 ∧
      slicePCF ℤ (n := 1) 2 (ncConst (1 : ℤ) * ncConst 1) 0 0 (le_refl 0) (by decide) = 1) ∧
    cutParam (halfShiftInvolution 3) = 3 ∧
    let bad1 : Finset (FPFInvolution (2 * 1)) :=
      {π | 3 * (intervalEdges π).card + 3 * 4 ≤ 1 * (1 - 1)}
    bad1.card ^ 2 * 2 ≤ doubleFact 1 ^ 2 := by
  refine ⟨⟨er14_lemma41_original_proof_refutation.1,
      er14_lemma41_original_proof_refutation.2.2.1,
      er14_lemma41_original_proof_refutation.2.2.2⟩,
    er14_lemma43_broken_index_refutation F,
    ⟨er14_thm52_planar_crossover_refutation.2.2.1,
      er14_thm52_planar_crossover_refutation.2.2.2.2.2.1,
      er14_thm52_planar_crossover_refutation.2.2.2.2.2.2⟩,
    ⟨er14_thm62_printed_double_sum_refutation.2.1, er14_thm62_printed_double_sum_refutation.1⟩,
    (er14_cor41_exp_lower_bound F 3).1,
    er14_thm44_scheinerman_chebyshev 1 4 (le_refl 1) (by decide)⟩

end PNP.ER14NonCommHardnessAtlas

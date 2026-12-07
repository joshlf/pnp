/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LovaszSchrijverPSDCore
import PNP.CliqueCardinalityLSPlusSeparation
import PNP.LSPlusProtectionAndPHPLowerBound

/-!
# Lift-and-Project & Semidefinite Proof Complexity Grand Atlas

Synthesizes the five-system polyhedral, lift-and-project, and semidefinite proof complexity
hierarchy across exact rational `ℚ` formalizations:

- **Chvátal–Gomory (`CG`) and Cutting Planes (`CP`):** `ChvatalGomoryRankCore`,
  `ChvatalGomoryRankBounds` (`CP` division depth `↔` `CG`-rank, `n`-round completeness, `O(log n)`
  `PHP_n` upper bound, `Ω(log n)` clique lower bound, `Ω(n^2)` complete-graph Tseitin rank,
  and exact `n - 1` rank on `allCubeCNF` / `unsatParityCNF`).
- **Linear Lovász–Schrijver (`LS`) and Sherali–Adams (`SA` / `TreeSA`):** `SheraliAdamsCore`,
  `SheraliAdamsPHPLowerBound`, `CliqueCardinalityLSPlusSeparation` (`n - 2` round clique
  lower bound, `n - 1` round `PHP_n` lower bound, degree-`n` `O(n^4)` static `SA` on `PHP_n`,
  and `2^(n - 1)` `TreeSA` lower bound).
- **Dynamic Semidefinite Lovász–Schrijver (`LS₊`):** `LovaszSchrijverPSDCore`,
  `CliqueCardinalityLSPlusSeparation`, `LSPlusProtectionAndPHPLowerBound` (rational SOS
  quadratic cuts `sqCutMod01`, exact `L D Lᵀ` matrix-protection operator `LSPlusMatPolytope`,
  `1`-round `O(n^2)` `Clique_n` refutation, `1`-round `O(n^3)` clausal `PHP_n` refutation,
  `1`-round `LS₊ ≡ SoS_2`, `LS ≤_p LS₊`, `LS₊ → SoS` degree `2r + 2`, `n`-round completeness,
  and `Ω(n)`-round `LS₊` lower bounds on `allCubeCNF`, `unsatParityCNF`, and expander Tseitin).
- **Static Sum-of-Squares (`SoS`) and Resolution (`DAGRes`):** `SumOfSquaresCoreAndDuality`,
  `ExpanderSoSLowerBounds`, `SoSAndSheraliAdamsAtlas` (`DAGRes ≤_p SA ≤_p SoS`,
  degree-`2` linear-axiom `O(n^3)` `PHP` refutation, Atserias–Hakoniemi trade-offs, and `2^Ω(n)`
  expander `SA`/`SoS` lower bounds).

External Lean 4 prior art in related algebraic/combinatorial directions includes
`cslib-community/cslib-frontier` (`SimpleGraph/LovaszTheta.lean` for graph-theoretic `ϑ(G)` and
`Logics/Propositional/Algebraic/SumOfSquares/` for static degree-2 `SoS` on linear pigeonhole
axioms) and `open-goat/pequalnp-proofs` (`Defs/SearchSoS.lean`); this atlas integrates dynamic
multi-round `LS₊` lift-and-project, constructive rational `L D Lᵀ` matrix protection, `LS` vs.
`LS₊` round/size separations, and cross-paradigm `CG`/`CP`/`LS`/`LS₊`/`TreeSA`/`SA`/`SoS` bounds.

References:
* Lovász & Schrijver, *Cones of matrices and set-functions and 0-1 optimization*, SIOPT 1991.
* Grigoriev, Hirsch, & Pasechnik, *Complexity of semi-algebraic proofs*, MMJ 2002.
* Buresh-Oppenheim, Galesi, Hoory, Magen, & Pitassi, *Rank bounds and integrality gaps*, ToC 2006.
* Chvátal, *Edmonds polytopes and a hierarchy of combinatorial problems*, Discrete Math. 1973.
* Sherali & Adams, *A hierarchy of relaxations*, SIAM J. Discrete Math. 1990.
* Atserias & Hakoniemi, *Size-degree trade-offs for sums-of-squares and Positivstellensatz*,
  SICOMP 2021.
-/

namespace PNP.LiftAndProjectGrandAtlas

open PNP.FiniteSearch (Assignment)
open PNP.LovaszSchrijverPSDCore
open PNP.CliqueCardinalityLSPlusSeparation
open PNP.LSPlusProtectionAndPHPLowerBound
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.BoundedDepthFregeAndInterpolation (CPProof)
open PNP.ChvatalGomoryRankCore (PolySystem InUnitCube IntSol cnfToPolySystem HasCGRefutation
  CGRankAtLeast CGClosure cpDivisionDepth)
open PNP.ChvatalGomoryRankBounds
open PNP.DAGResolutionWidthSize (DAGResProof tseitinCNF)
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas
open PNP.ExpanderSoSLowerBounds
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)

/-! ## Section 1: Constructive Rational PSD Duality, Simulation Hierarchy, & Soundness Bridge -/

/-- **Constructive Rational SOS PSD & `L D Lᵀ` Matrix-Protection Duality
(`lsPlus_rat_sos_psd_and_ldlt_duality`):**
1. A symmetric rational matrix `Y : Fin m → Fin m → ℚ` is rational sum-of-squares PSD
   (`IsRatSOSPSD Y`) if and only if it admits an explicit unit-lower-triangular `L D Lᵀ`
   factorization (`Nonempty (LDLTFactorization Y)`).
2. `IsRatSOSPSD` is closed under addition, nonnegative scaling of rank-one outer products
   `c · u uᵀ`, and nonnegative diagonal matrices.
3. The matrix-protection operator `LSPlusMatPolytope` (`N_+^r`) stays inside `[0, 1]^n`, is
   antitone in the round parameter `r`, and refines both `LSPlusPolytope` and `LSPolytope`. -/
theorem lsPlus_rat_sos_psd_and_ldlt_duality :
    (∀ {m : Nat} (Y : Fin m → Fin m → ℚ),
      (∀ i j : Fin m, Y i j = Y j i) → (IsRatSOSPSD Y ↔ Nonempty (LDLTFactorization Y))) ∧
    (∀ {m : Nat} {Y₁ Y₂ : Fin m → Fin m → ℚ},
      IsRatSOSPSD Y₁ → IsRatSOSPSD Y₂ → IsRatSOSPSD (fun i j => Y₁ i j + Y₂ i j)) ∧
    (∀ {m : Nat} {c : ℚ}, 0 ≤ c → ∀ (u : Fin m → ℚ),
      IsRatSOSPSD (fun i j => c * (u i * u j))) ∧
    (∀ {m : Nat} {d : Fin m → ℚ}, (∀ i, 0 ≤ d i) →
      IsRatSOSPSD (fun i j => if i = j then d i else 0)) ∧
    (∀ {n r : Nat} (P : PolySystem n) (y : Fin n → ℚ),
      LSPlusMatPolytope r P y → InUnitCube y) ∧
    (∀ {n r₁ r₂ : Nat}, r₁ ≤ r₂ → ∀ (P : PolySystem n) (y : Fin n → ℚ),
      LSPlusMatPolytope r₂ P y → LSPlusMatPolytope r₁ P y) ∧
    (∀ {n r : Nat} (P : PolySystem n) (y : Fin n → ℚ),
      LSPlusMatPolytope r P y → LSPlusPolytope r P y ∧ LSPolytope r P y) :=
  ⟨fun _ hsym => isRatSOSPSD_iff_exists_ldlt _ hsym,
   fun h1 h2 => isRatSOSPSD_add h1 h2,
   fun hc u => isRatSOSPSD_rankOne _ hc u,
   fun hd => isRatSOSPSD_diag _ hd,
   fun P y hy => lsPlusMatPolytope_inUnitCube _ P y hy,
   fun h P y hy => lsPlusMatPolytope_mono_le h P y hy,
   fun P y hy => ⟨lsPlusMatPolytope_subset_lsPlusPolytope _ P y hy,
     lsPlusMatPolytope_subset_lsPolytope _ P y hy⟩⟩

/-- **Derived Bridge — Degree-Lower-Bound Transfer to `LS₊` Rounds (`lsPlus_round_lb_of_sos_deg_lb`):**
Because `lsPlus_embeds_in_sos` compiles every `LSPlusCNFProof cnf` of `r` rounds into a
`SoSProof cnf` of degree at most `2 * r + 2`, any unconditional `SoS` degree lower bound `D < π_sos.degree`
immediately forces `D < 2 * π.rounds + 2` for every dynamic `LS₊` refutation `π`. -/
theorem lsPlus_round_lb_of_sos_deg_lb {n D : Nat} {cnf : CNF n}
    (hsos : ∀ σ : SoSProof cnf, D < σ.degree) (π : LSPlusCNFProof cnf) :
    D < 2 * π.rounds + 2 := by
  have hdeg := hsos (lsPlusToSoS π)
  have hemb := lsPlus_embeds_in_sos π
  omega

/-- **Derived Bridge — Pseudo-Expectation & Matrix Protection Obstruction
(`lsPlus_pseudoExpectation_soundness_bridge`):**
Unifies all four semantic obstruction routes against `LSPlusDeriv`, `LSPlusCNFProof`, and `{0, 1}^n`:
1. Every valid `r`-round `LS₊` derivation from `polySystemToQMLAxioms P` evaluates nonnegatively on
   every `y ∈ LSPlusMatPolytope r P`.
2. Any point `y ∈ LSPlusMatPolytope r (cnfToPolySystem cnf)` prevents `LSPlusCNFProof cnf` from
   finishing in `≤ r` rounds (`r < π.rounds`).
3. Every degree-`D` `SoSPseudoExpectation D cnf` with `2 * r + 2 ≤ D` projects directly to
   `LSPlusMatPolytope r (cnfToPolySystem cnf)`, and therefore blocks every `≤ r`-round `LS₊` proof.
4. Every `LSPlusCNFProof cnf` unconditionally certifies `cnf.Unsatisfiable`. -/
theorem lsPlus_pseudoExpectation_soundness_bridge :
    (∀ {n r : Nat} {P : PolySystem n} {target : QMLPoly n},
      HasLSPlusRoundDeriv (polySystemToQMLAxioms P) r target →
      ∀ {y : Fin n → ℚ}, LSPlusMatPolytope r P y → 0 ≤ evalPointQ y target) ∧
    (∀ {n r : Nat} {cnf : CNF n} (π : LSPlusCNFProof cnf) {y : Fin n → ℚ},
      LSPlusMatPolytope r (cnfToPolySystem cnf) y → r < π.rounds) ∧
    (∀ {n r D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf),
      2 * r + 2 ≤ D →
      LSPlusMatPolytope r (cnfToPolySystem cnf) (fun i => E.eval (QMLPoly.var i)) ∧
      ∀ π : LSPlusCNFProof cnf, r < π.rounds) ∧
    (∀ {n : Nat} {cnf : CNF n}, LSPlusCNFProof cnf → cnf.Unsatisfiable) := by
  refine ⟨fun hD _ hy => lsPlusDeriv_sound_lsPlusMatPolytope hD hy,
    fun π _ hy => Nat.lt_of_not_le (lsPlusCNFProof_sound_lsPlusMatPolytope π hy),
    fun E hle => ?_,
    fun π => lsPlusCNF_sound π⟩
  have hmat := sosPseudo_to_lsPlusMatPolytope E hle
  refine ⟨hmat, fun π => Nat.lt_of_not_le (lsPlusCNFProof_sound_lsPlusMatPolytope π hmat)⟩

/-- **Complete Simulation, Degree, & Completeness Chain (`lsPlus_simulation_and_completeness_chain`):**
1. **`LS ≤_p LS₊`:** `LSProof cnf` compiles to `LSPlusCNFProof cnf` with identical round count and size.
2. **`1`-Round `LS₊ ≡ SoS_2`:** `1`-round `LSPlusProof axioms` exists iff a bilinear degree-`2`
   `SoS` refutation exists, and every degree-`≤ 2` `SoSProof cnf` compiles to a `≤ 1`-round
   `LSPlusCNFProof cnf`.
3. **`LS₊` to `SoS` Degree Bound:** Every `r`-round `LSPlusCNFProof cnf` embeds into a `SoSProof cnf`
   of degree at most `2 * r + 2`.
4. **`n`-Round `LS₊` Completeness:** Over `n` variables, every unsatisfiable linear `QMLPoly` list,
   unsatisfiable `CNF n`, and empty `0`-`1` `PolySystem n` is refuted in `≤ n` `LS₊` rounds.
5. **`CP ↔ CG` & `DAGRes ≤_p SA ≤_p SoS`:** `CPProof` division depth `≤ r` equals `HasCGRefutation r`
   (with `≤ n`-round completeness), and `DAGResProof` embeds polynomially into `SAProof` and `SoSProof`.
6. **Strict `TreeSA` Weakness:** Both `LS₊` and static `SA` strictly `p`-dominate `TreeSAProof`. -/
theorem lsPlus_simulation_and_completeness_chain :
    (∀ {n : Nat} {cnf : CNF n} (π : LSProof cnf),
      (lsToLSPlus π).rounds = π.rounds ∧ (lsToLSPlus π).size = π.size) ∧
    (∀ {n : Nat} (axioms : List (QMLPoly n)),
      (∃ π : LSPlusProof axioms, π.rounds ≤ 1) ↔ Nonempty (Deg2BilinearSoSRefutation axioms)) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : SoSProof cnf) (hdeg : π.degree ≤ 2),
      (deg2_sosProof_to_lsPlus_round1 π hdeg).rounds ≤ 1) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : LSPlusCNFProof cnf),
      (lsPlusToSoS π).degree ≤ 2 * π.rounds + 2) ∧
    (∀ {n : Nat} (cnf : CNF n), cnf.Unsatisfiable →
      ∃ π : LSPlusCNFProof cnf, π.rounds ≤ n) ∧
    (∀ {n : Nat} (P : PolySystem n), (∀ a : Assignment n, ¬ IntSol P a) →
      HasLSPlusPolyRefutation n P ∧ ∃ π : LSPlusProof (polySystemToQMLAxioms P), π.rounds ≤ n) ∧
    ((∀ (n : Nat) (cnf : CNF n) (r : Nat),
        (∃ π : CPProof cnf, cpDivisionDepth π ≤ r) ↔ HasCGRefutation r (cnfToPolySystem cnf)) ∧
      (∀ (n : Nat) (P : PolySystem n), (∀ a : Assignment n, ¬ IntSol P a) → HasCGRefutation n P)) ∧
    ((∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
        (dagResToSA π).denom = 1 ∧ (dagResToSA π).degree ≤ π.width + 1 ∧
        (dagResToSA π).termCount ≤ (4 * n + 3) * π.size) ∧
      (∀ {n : Nat} {cnf : CNF n} (π : SAProof cnf),
        (saToSoS π).degree ≤ 2 * π.degree ∧
        (saToSoS π).monomialSize ≤ 2 ^ π.degree * π.termCount ∧
        (saToSoS π).termCount ≤ 2 ^ π.degree * π.termCount)) ∧
    (∀ n : Nat,
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
      (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20) ∧
      (∃ π : SAProof (phpCNF n),
        π.degree = n ∧ π.denom = 1 ∧ π.termCount ≤ 2 * (n + 1) ^ 3 ∧
        π.size ≤ 64 * (n + 1) ^ 4)) := by
  have hcg := chvatal_gomory_rank_synthesis
  have hds := dagRes_le_p_sa_le_p_sos
  refine ⟨fun π => ls_simulates_in_lsPlus π,
    fun axioms => lsPlus_round1_iff_deg2_sos axioms,
    fun π hdeg => deg2_sosProof_to_lsPlus_round1_rounds_le π hdeg,
    fun π => lsPlus_embeds_in_sos π,
    fun cnf hunsat => lsPlus_cnf_complete_in_n_rounds cnf hunsat,
    fun P hunsat => lsPlus_polySystem_complete_in_n_rounds P hunsat,
    ⟨hcg.1, hcg.2.1⟩,
    ⟨fun π => ⟨(hds.1 π).1, (hds.1 π).2.1, (hds.1 π).2.2.1⟩, hds.2.1⟩,
    fun n => ?_⟩
  have htree := treesa_strictly_weaker_than_sa n
  exact ⟨htree.2.1, php_lsPlus_round1_poly_refutation n, htree.1⟩

/-! ## Section 2: Canonical Polytope & CNF Separations Across Five Paradigms -/

/-- **Clique / Independent-Set Three-System Separation (`clique_lsPlus_vs_ls_and_cg_separation`):**
On the pairwise conflict polytope `cliquePolytope n` (`x_i + x_j ≤ 1` for `i < j`) and its
contradictory `≥ 2`-cardinality counterparts (`clique2Axioms n`, `clique2ClausalCNF n`):
1. **`LS₊` Round `1` (`O(n²)` size):** derives the clique inequality `1 - ∑ x_i ≥ 0` in Round `1`
   (`≤ 4n² + 8` steps), and refutes both `clique2Axioms n` (`≤ 4n² + 12` steps) and
   `clique2ClausalCNF n` (`≤ 5n² + 12` steps for `2 ≤ n`) in Round `1`.
2. **Linear `LS` `n - 2` Round Lower Bound:** no linear `LS` proof derives `cliqueIneqQ n` in fewer
   than `n - 2` rounds (`r + 2 < n → ¬ HasLSPSRoundDeriv (cliquePolytope n) r (cliqueIneqQ n)`).
3. **Chvátal–Gomory `Θ(log n)` Rank Lower Bound:** `cliqueIneq n ∉ CGClosure r (cliquePolytope n)`
   whenever `2 ^ (r + 1) < n`. -/
theorem clique_lsPlus_vs_ls_and_cg_separation (n : Nat) :
    ((∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
        D.steps.length ≤ 4 * n * n + 8) ∧
      (∃ π : LSPlusProof (polySystemToQMLAxioms (clique2Axioms n)),
        π.rounds ≤ 1 ∧ π.size ≤ 4 * n * n + 12) ∧
      (2 ≤ n → (clique2ClausalCNF n).Unsatisfiable ∧
        ∃ π : LSPlusCNFProof (clique2ClausalCNF n), π.rounds ≤ 1 ∧ π.size ≤ 5 * n * n + 12)) ∧
    (∀ r : Nat, r + 2 < n → ¬ HasLSPSRoundDeriv (cliquePolytope n) r (cliqueIneqQ n)) ∧
    (∀ r : Nat, 2 ^ (r + 1) < n → ¬ CGClosure r (cliquePolytope n) (cliqueIneq n)) :=
  ⟨⟨cliquePolytope_lsPlus_cliqueIneq_round1 n,
    clique2Axioms_lsPlus_round1_refutation n,
    fun hn => ⟨clique2ClausalCNF_unsat n hn, clique2ClausalCNF_lsPlus_round1_refutation n hn⟩⟩,
   fun _ hlt => clique_linear_ls_round_lb hlt,
   fun _ hlt => clique_inequality_cgRank_log_lower_bound hlt⟩

/-- **Five-System Pigeonhole Principle (`PHP_n`) Separation (`php_five_system_separation_atlas`):**
On `phpCNF n` (and linear-axiom `PHP_n`), unites all five proof-complexity paradigms:
1. **`LS₊` Round-`1` Collapse & `O(n³)` Refutation:** `LSPlusMatPolytope r (cnfToPolySystem (phpCNF n))`
   is empty for all `r ≥ 1`, and dynamic `LS₊` refutes `phpCNF n` in `≤ 1` round and
   `≤ 6 * (n + 1)^3 + 20` steps (while `LinearPHPSoSRefutation n` refutes linear `PHP` at degree
   `≤ 2` and `≤ 8 * (n + 1)^3` terms).
2. **Linear `LS` `n - 1` Round Lower Bound:** every `LSProof (phpCNF n)` requires `n - 1` rounds.
3. **Static `SA` Degree `n` vs. `TreeSA` `2 ^ (n - 1)`:** every `SAProof (phpCNF n)` requires degree
   `≥ n` (with a degree-`n`, `O(n^4)`-size refutation), while every `TreeSAProof (phpCNF n)` needs
   `≥ 2 ^ (n - 1)` leaves and size.
4. **Chvátal–Gomory / Cutting Planes `O(log n)` Rank & `O(n³)` Size:** `phpCNF n` has `CG`-rank
   and `CP` division depth `≤ Nat.log 2 n + 1`, with an explicit `CPProof` of size `≤ 3 * (n + 1)^3`
   for every `1 ≤ n`. -/
theorem php_five_system_separation_atlas (n : Nat) :
    ((∀ r : Nat, 1 ≤ r → ∀ y, ¬ LSPlusMatPolytope r (cnfToPolySystem (phpCNF n)) y) ∧
      (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20) ∧
      (∃ π : LinearPHPSoSRefutation n, π.degree ≤ 2 ∧ π.termCount ≤ 8 * (n + 1) ^ 3)) ∧
    (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds ∧ n ≤ π.rounds + 1) ∧
    ((∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
      (∃ π : SAProof (phpCNF n),
        π.degree = n ∧ π.denom = 1 ∧ π.termCount ≤ 2 * (n + 1) ^ 3 ∧
        π.size ≤ 64 * (n + 1) ^ 4) ∧
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size)) ∧
    (HasCGRefutation (Nat.log 2 n + 1) (cnfToPolySystem (phpCNF n)) ∧
      (∃ π : CPProof (phpCNF n), cpDivisionDepth π ≤ Nat.log 2 n + 1) ∧
      (1 ≤ n → ∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3)) := by
  have h5 := php_lsPlus_vs_ls_and_cg n
  have htree := treesa_strictly_weaker_than_sa n
  exact ⟨⟨h5.1, h5.2.1, linearPhp_deg2_sos_refutation n⟩,
    h5.2.2.1,
    ⟨htree.2.2, htree.1, h5.2.2.2.2⟩,
    ⟨h5.2.2.2.1.1, h5.2.2.2.1.2,
      fun hn => (cp_strictly_beats_bounded_degree_sa_on_php 0 n hn).1⟩⟩

/-- **Linear `Ω(n)`-Round `LS₊` & `CG` / `2^Ω(n)` `SA`/`SoS` Lower Bounds on Cube, Parity, & Tseitin
(`cube_parity_and_tseitin_linear_lsPlus_cg_atlas`):**
Establishes that dynamic semidefinite `LS₊` does NOT universally collapse to bounded rounds:
1. **`allCubeCNF n` (`n ≥ 2`):** exact linear `n - 1` `CG`-rank (`allCubeCNF_cgRank_exact`),
   surviving midpoint `(1/2, ..., 1/2) ∈ LSPlusMatPolytope (n - 2)`, and `n - 1 ≤ π.rounds` for every
   `LSPlusCNFProof (allCubeCNF n)`.
2. **`unsatParityCNF n` (`n ≥ 2`):** exact linear `n - 1` `CG`-rank (`unsatParityCNF_cgRank_exact`),
   surviving midpoint `(1/2, ..., 1/2) ∈ LSPlusMatPolytope (n - 2)`, and `n - 1 ≤ π.rounds` for every
   `LSPlusCNFProof (unsatParityCNF n)`.
3. **Complete-Graph Tseitin (`n ≥ 6`):** quadratic `Ω(n²) = Ω(|E|)` `CG`-rank and `CP` division
   depth lower bound `(n / 2 - 2) * (n / 2)`.
4. **Explicit Expander `𝔽₂`-Tseitin (`n ≥ 12080`):** nonempty `LSPlusMatPolytope ((n / 604 - 1) / 2 - 9)`
   forcing `n / 1208 - 9 ≤ π.rounds` (`n / 604 - 18 < 2 * π.rounds + 2`) in `LS₊`, alongside
   Atserias–Hakoniemi / Grigoriev–Schoenebeck `2^Ω(n)` `SoS` and `SA` size lower bounds. -/
theorem cube_parity_and_tseitin_linear_lsPlus_cg_atlas :
    (∀ {n : Nat}, 2 ≤ n →
      (allCubeCNF n).Unsatisfiable ∧
      HasCGRefutation (n - 1) (cnfToPolySystem (allCubeCNF n)) ∧
      CGRankAtLeast (n - 1) (cnfToPolySystem (allCubeCNF n)) ∧
      (LSPlusMatPolytope (n - 2) (cnfToPolySystem (allCubeCNF n)) (fun _ => 1 / 2)) ∧
      (∀ π : LSPlusCNFProof (allCubeCNF n), n - 1 ≤ π.rounds)) ∧
    (∀ {n : Nat}, 2 ≤ n →
      (unsatParityCNF n).Unsatisfiable ∧
      HasCGRefutation (n - 1) (cnfToPolySystem (unsatParityCNF n)) ∧
      CGRankAtLeast (n - 1) (cnfToPolySystem (unsatParityCNF n)) ∧
      (LSPlusMatPolytope (n - 2) (cnfToPolySystem (unsatParityCNF n)) (fun _ => 1 / 2)) ∧
      (∀ π : LSPlusCNFProof (unsatParityCNF n), n - 1 ≤ π.rounds)) ∧
    (∀ {n : Nat}, 6 ≤ n →
      (tseitinCNF (completeGraph n) (completeOddCharge n)).Unsatisfiable ∧
      CGRankAtLeast ((n / 2 - 2) * (n / 2))
        (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n))) ∧
      (∀ π : CPProof (tseitinCNF (completeGraph n) (completeOddCharge n)),
        (n / 2 - 2) * (n / 2) ≤ cpDivisionDepth π)) ∧
    (∀ (n : Nat), 12080 ≤ n → ∀ b : Fin (2 * n) → Bool,
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      (∃ y, LSPlusMatPolytope ((n / 604 - 1) / 2 - 9)
        (cnfToPolySystem (f2LinearSystemCNF (explicitExpanderMat n) b)) y) ∧
      (∀ π : LSPlusCNFProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        n / 604 - 18 < 2 * π.rounds + 2 ∧ n / 1208 - 9 ≤ π.rounds)) ∧
    ((∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n → ∀ b : Fin (2 * n) → Bool,
        (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
        ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n → ∀ b : Fin (2 * n) → Bool,
        (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
        ∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size)) := by
  have hah := ah_tradeoffs_and_expander_bounds
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => completeGraphTseitin_cgRank_lower_bound hn,
    fun n hn b hunsat => lsPlus_expander_tseitin_linear_round_lb n hn b hunsat,
    ⟨?_, ?_⟩⟩
  · have hcg := allCubeCNF_cgRank_exact hn
    have hls := allCubeCNF_lsPlus_linear_round_lb hn
    exact ⟨hls.1, hcg.1, hcg.2.1, hls.2.1, hls.2.2⟩
  · have hcg := unsatParityCNF_cgRank_exact hn
    have hls := unsatParityCNF_lsPlus_linear_round_lb hn
    exact ⟨hls.1, hcg.1, hcg.2.1, hls.2.1, hls.2.2⟩
  · rcases hah.2.2.2.1 with ⟨C, hC, hbd⟩
    exact ⟨C, hC, fun n hn b hunsat π => (hbd n hn b hunsat).2 π⟩
  · rcases hah.2.2.2.2 with ⟨C, hC, hbd⟩
    exact ⟨C, hC, fun n hn b hunsat π => (hbd n hn b hunsat).2 π⟩

/-! ## Section 3: Master Lift-and-Project & Semidefinite Grand Atlas -/

/-- **Master Lift-and-Project & Semidefinite Proof Complexity Grand Atlas
(`lift_and_project_semidefinite_grand_atlas`):**
Top-level theorem combining:
1. Rational SOS PSD ↔ `L D Lᵀ` duality, conic closure, and `LSPlusMatPolytope` containment
   (`lsPlus_rat_sos_psd_and_ldlt_duality`);
2. Matrix-protection and `SoSPseudoExpectation` soundness bridge against dynamic `LS₊`
   (`lsPlus_pseudoExpectation_soundness_bridge`);
3. Complete simulation, degree, equivalence, and completeness chain across `CP`, `CG`, `LS`,
   `TreeSA`, `LS₊`, `DAGRes`, `SA`, and `SoS` (`lsPlus_simulation_and_completeness_chain`);
4. Canonical `Clique_n` separation (`1`-round `O(n²)` `LS₊` vs `n - 2` `LS` rounds vs `Θ(log n)` `CG`)
   (`clique_lsPlus_vs_ls_and_cg_separation`);
5. Canonical five-system `PHP_n` separation (`1`-round `O(n³)` `LS₊`, `n - 1` `LS` rounds, degree-`n`
   `SA`, `2^(n - 1)` `TreeSA`, `O(log n)` `CG`/`CP` depth, and degree-`2` linear-axiom `SoS`)
   (`php_five_system_separation_atlas`);
6. Unconditional linear `Ω(n)`-round `LS₊` & `CG` and `2^Ω(n)` `SA`/`SoS` lower bounds on `allCubeCNF`,
   `unsatParityCNF`, `completeGraphTseitin`, and `explicitExpanderMat` Tseitin systems
   (`cube_parity_and_tseitin_linear_lsPlus_cg_atlas`). -/
theorem lift_and_project_semidefinite_grand_atlas :
    ((∀ {m : Nat} (Y : Fin m → Fin m → ℚ),
        (∀ i j : Fin m, Y i j = Y j i) → (IsRatSOSPSD Y ↔ Nonempty (LDLTFactorization Y))) ∧
      (∀ {n r : Nat} {cnf : CNF n} (π : LSPlusCNFProof cnf) {y : Fin n → ℚ},
        LSPlusMatPolytope r (cnfToPolySystem cnf) y → r < π.rounds) ∧
      (∀ {n r D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf),
        2 * r + 2 ≤ D →
        LSPlusMatPolytope r (cnfToPolySystem cnf) (fun i => E.eval (QMLPoly.var i)))) ∧
    ((∀ {n : Nat} {cnf : CNF n} (π : LSProof cnf),
        (lsToLSPlus π).rounds = π.rounds ∧ (lsToLSPlus π).size = π.size) ∧
      (∀ {n : Nat} (axioms : List (QMLPoly n)),
        (∃ π : LSPlusProof axioms, π.rounds ≤ 1) ↔ Nonempty (Deg2BilinearSoSRefutation axioms)) ∧
      (∀ {n : Nat} {cnf : CNF n} (π : LSPlusCNFProof cnf),
        (lsPlusToSoS π).degree ≤ 2 * π.rounds + 2) ∧
      (∀ {n : Nat} (cnf : CNF n), cnf.Unsatisfiable →
        ∃ π : LSPlusCNFProof cnf, π.rounds ≤ n)) ∧
    (∀ n : Nat,
      ((∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
          D.steps.length ≤ 4 * n * n + 8) ∧
        (∀ r : Nat, r + 2 < n → ¬ HasLSPSRoundDeriv (cliquePolytope n) r (cliqueIneqQ n)) ∧
        (∀ r : Nat, 2 ^ (r + 1) < n → ¬ CGClosure r (cliquePolytope n) (cliqueIneq n)))) ∧
    (∀ n : Nat,
      ((∀ r : Nat, 1 ≤ r → ∀ y, ¬ LSPlusMatPolytope r (cnfToPolySystem (phpCNF n)) y) ∧
        (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20) ∧
        (∃ π : LinearPHPSoSRefutation n, π.degree ≤ 2 ∧ π.termCount ≤ 8 * (n + 1) ^ 3) ∧
        (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds ∧ n ≤ π.rounds + 1) ∧
        (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
        (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
        (HasCGRefutation (Nat.log 2 n + 1) (cnfToPolySystem (phpCNF n)) ∧
          ∃ π : CPProof (phpCNF n), cpDivisionDepth π ≤ Nat.log 2 n + 1))) ∧
    ((∀ {n : Nat}, 2 ≤ n →
        (allCubeCNF n).Unsatisfiable ∧
        CGRankAtLeast (n - 1) (cnfToPolySystem (allCubeCNF n)) ∧
        (∀ π : LSPlusCNFProof (allCubeCNF n), n - 1 ≤ π.rounds) ∧
        (unsatParityCNF n).Unsatisfiable ∧
        CGRankAtLeast (n - 1) (cnfToPolySystem (unsatParityCNF n)) ∧
        (∀ π : LSPlusCNFProof (unsatParityCNF n), n - 1 ≤ π.rounds)) ∧
      (∀ (n : Nat), 12080 ≤ n → ∀ b : Fin (2 * n) → Bool,
        (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
        (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
        (∀ π : LSPlusCNFProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          n / 604 - 18 < 2 * π.rounds + 2 ∧ n / 1208 - 9 ≤ π.rounds))) := by
  have hd := lsPlus_rat_sos_psd_and_ldlt_duality
  have hs := lsPlus_pseudoExpectation_soundness_bridge
  have hc := lsPlus_simulation_and_completeness_chain
  have hct := cube_parity_and_tseitin_linear_lsPlus_cg_atlas
  refine ⟨⟨hd.1, hs.2.1, fun E hle => (hs.2.2.1 E hle).1⟩,
    ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩,
    fun n => ?_, fun n => ?_, ⟨fun hn => ?_, fun n hn b hunsat => ?_⟩⟩
  · have hcl := clique_lsPlus_vs_ls_and_cg_separation n
    exact ⟨hcl.1.1, hcl.2.1, hcl.2.2⟩
  · rcases php_five_system_separation_atlas n with ⟨⟨h1, h2, h3⟩, h4, ⟨h5, _, h7⟩, ⟨h8, h9, _⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h7, h8, h9⟩
  · have ha := hct.1 hn
    have hp := hct.2.1 hn
    exact ⟨ha.1, ha.2.2.1, ha.2.2.2.2, hp.1, hp.2.2.1, hp.2.2.2.2⟩
  · have ht := hct.2.2.2.1 n hn b hunsat
    exact ⟨ht.1, ht.2.2⟩

/-- **Three-by-Five Benchmark Separation Matrix (`lsPlus_grand_separation_matrix`):**
Projects the headline separation tuple comparing `Clique_n`, `PHP_n`, and `Expander Tseitin` across
`LS`, `LS₊`, `TreeSA` / `SA`, `CG` / `CP`, and `SoS`, together with `TreeSA ⊊_p LS₊` and `DAGRes ≤_p
SA ≤_p SoS`. -/
theorem lsPlus_grand_separation_matrix :
    (∀ n : Nat,
      (∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
        D.steps.length ≤ 4 * n * n + 8) ∧
      (∀ r : Nat, r + 2 < n → ¬ HasLSPSRoundDeriv (cliquePolytope n) r (cliqueIneqQ n)) ∧
      (∀ r : Nat, 2 ^ (r + 1) < n → ¬ CGClosure r (cliquePolytope n) (cliqueIneq n))) ∧
    (∀ n : Nat,
      (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20) ∧
      (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds) ∧
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
      (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
      (∃ π : CPProof (phpCNF n), cpDivisionDepth π ≤ Nat.log 2 n + 1) ∧
      (1 ≤ n → ∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3)) ∧
    (∀ (n : Nat), 12080 ≤ n → ∀ b : Fin (2 * n) → Bool,
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (∀ π : LSPlusCNFProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        n / 1208 - 9 ≤ π.rounds) ∧
      (∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b), n / 604 - 18 < π.degree)) ∧
    (∀ n : Nat,
      (∀ {m : Nat} {cnf : CNF m} (π : LSProof cnf),
        ∃ π' : LSPlusCNFProof cnf, π'.rounds ≤ π.rounds ∧ π'.size ≤ π.size + 1) ∧
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
      (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20)) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n hn b hunsat => ?_,
    fun n => treeSA_strictly_p_dominated_by_lsPlus n⟩
  · have h := clique_lsPlus_vs_ls_and_cg_separation n
    exact ⟨h.1.1, h.2.1, h.2.2⟩
  · rcases php_five_system_separation_atlas n with ⟨⟨_, h2, _⟩, h4, ⟨h5, _, h7⟩, ⟨_, h9, h10⟩⟩
    exact ⟨h2, fun π => (h4 π).1, h7, h5, h9, h10⟩
  · have hl := lsPlus_expander_tseitin_linear_round_lb n hn b hunsat
    have hs : ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        n / 604 - 18 < π.degree := by
      have hah := ah_tradeoffs_and_expander_bounds.2.2.1 n (by omega) b
      intro π
      rcases hah π with h | h
      · exact h
      · omega
    exact ⟨fun π => (hl.2.2 π).2, hs⟩

end PNP.LiftAndProjectGrandAtlas

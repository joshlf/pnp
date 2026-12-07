/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cook74PathSystemCore
import PNP.Cook74PyramidPebbleLowerBoundCore
import PNP.Cook74PCompletenessAndTradeoffTheorem
import PNP.SuperconcentratorGraphCore
import PNP.SuperconcentratorPebblingAtlas
import PNP.SATTimeSpaceTradeoff
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Cook (1974) Solvable Path Systems, `P`-Completeness, and Pebbling Time–Space Trade-Offs

This capstone atlas assembles the three preceding Cook (1974) modules
(`PNP.Cook74PathSystemCore`, `PNP.Cook74PyramidPebbleLowerBoundCore`,
`PNP.Cook74PCompletenessAndTradeoffTheorem`) and connects them through five live cross-module
bridges across the complexity-theoretic landscape of this repository:

1. **Superconcentrator & Paul–Tarjan–Celoni Pebbling Progression
   (`cook74_pyramid_vs_ptc_superconcentrator_bridge`):**
   Bridges `PNP.SuperconcentratorGraphCore` and `PNP.SuperconcentratorPebblingAtlas`, contrasting
   Cook (1974)'s exact `h + 1 = Θ(√n)` marking-game space on height-`h` pyramids (`pyramidPS h`)
   against Paul–Tarjan–Celoni (1977)'s `Θ(m / log m)` worst-case black-pebble space on
   superconcentrator-based fan-in-2 DAGs (`ptcPebDAG m`), and proving unconditionally that
   `Ω(m / log m)` asymptotically dominates `C * √m` for every constant `C`.
2. **Time–Storage Trade-Offs vs. Indirect-Diagonalization `SAT` Lower Bounds
   (`cook74_timespace_vs_sat_indirect_diag_bridge`):**
   Bridges `PNP.SATTimeSpaceTradeoff`, juxtaposing Cook (1974)'s unconditional `Ω(√n)`
   marking-machine barrier against `O(log^k n)` space (`cook74_marking_pebble_barrier_vs_logspace`)
   with Fortnow–Van Melkebeek indirect-diagonalization `SAT` time–space lower bounds (`c^2 < 2`,
   `c^3 < 2`) and the `c ≥ 2` finite-round ceiling barrier.
3. **Deterministic Pebbling vs. Alternating Log-Space (`P = ALOGSPACE`, `APSPACE = EXPTIME`)
   (`cook74_path_systems_vs_cks_alternation_bridge`):**
   Bridges `PNP.CKSAPTimeEqPSPACETheorem`, placing `P`-complete `SOLVABLE PATH SYSTEMS` inside
   the Chandra–Kozen–Stockmeyer alternating hierarchy (`P = ALOGSPACE ⊆ PSPACE = APTIME`,
   `EXPTIME = APSPACE`) and contrasting deterministic marking-game `Ω(√n)` space on pyramids
   against `O(log n)` *alternating* space simulation of deterministic Turing machine tableaux.
4. **`P`-Complete `SOLVABLE PATH SYSTEMS` vs. `PSPACE`-Complete `OracleQBF`
   (`cook74_p_complete_vs_pspace_qbf_bridge`):**
   Bridges `PNP.SelfReduciblePSPACE`, contrasting `P`-complete `SOLVABLE PATH SYSTEMS` (decidable
   in `O(n^4)` queries via `decidePathSystem` and complete for `P` under `LogSpaceRed`) against
   `PSPACE`-complete `OracleQBF` and the refutation of uniform polynomial-time QBF-collapsing
   oracle solvers.
5. **Grand Barrier Atlas Synthesis (`cook74_path_systems_grand_atlas`):**
   Bridges `PNP.GrandBarrierSynthesis`, uniting Cook (1974)'s `P`-completeness, exact
   pyramid/tree/chain pebbling hierarchy, marking-machine barrier, and kernel-verified concrete
   witnesses (`pyramidPS 0 .. 3`, `unsolvableCycle3PS`) with the repository's four-barrier
   synthesis and seven-way `¬ InP satWord` equivalence.

## Prior Art and Honest Scope

- **Prior-art credit:** Pyramid black-pebbling lower bounds have been mechanized previously in
  `cslib-frontier`'s `Computability/Pebbling/Pyramid.lean`. The present development formalizes
  Cook (1974)'s distinct **Path-System** model (`PathSystem n`, ternary admissibility `R`,
  inductive `Solvable`, monotonic least fixed-point `decidePathSystem`, and the marking game
  with sliding), establishes **`P`-completeness of `SOLVABLE PATH SYSTEMS`** via Cook's direct
  log-space Turing machine tableau reduction (`tmToPathSystem`), proves the `DSPACE(log^k n)`,
  `L`, and `SC` collapse corollaries (`SOLVABLE PATH SYSTEMS ∈ L ↔ P = L`), establishes the
  three-way exact pebbling space hierarchy (`Θ(√n)` pyramid vs. `Θ(log n)` complete binary tree
  vs. `O(1)` chain), and integrates these theorems live with `SuperconcentratorPebblingAtlas`
  and four additional complexity-theoretic pillars.
- **Honest scope on machine models:**
  - `InP_TM` is defined via concrete uniform single-tape deterministic Turing machines (`DetTM`),
    and Cook's tableau reduction `tmToPathSystem` plus its explicit `LogSpaceBitEval` are proved
    unconditionally with zero extra hypotheses.
  - `DTIME_SPACE`, `DSPACE`, `InDSPACEPolyLog`, `InL`, `InSC`, and `InP_SpaceTime` are modeled
    by off-line read-only-input `BitSpaceMachine`s with explicit bit-width `S(n)` and step
    budget `T(n)`; downward closure under `LogSpaceRed` and the collapse implications
    `SOLVABLE PATH SYSTEMS ∈ DSPACE(log^k n) → InP_TM ⊆ DSPACE(log^k n)` (including `L` and `SC`)
    hold unconditionally. The reverse directions of `SOLVABLE PATH SYSTEMS ∈ L ↔ P = L` and
    `∈ SC ↔ P = SC` on single-tape `InP_TM` are stated explicitly under the routine machine
    simulation hypotheses `InP_TM solvablePathSystemsLang` and `InL ⊆ InP_TM` (resp. `InSC ⊆ InP_TM`),
    avoiding unverified claims about single-tape Turing-machine compilation boilerplate.

## References

- Stephen A. Cook (1974), *An observation on time-storage trade off*, J. Comput. System Sci.
  9(3):308–316 (`doi:10.1016/s0022-0000(74)80046-2`).
- Wolfgang J. Paul, Robert Endre Tarjan, and James R. Celoni (1977), *Space bounds for a game on
  graphs*, Math. Systems Theory 10(1):239–251 (`doi:10.1007/bf01683275`).
- Ashok K. Chandra, Dexter C. Kozen, and Larry J. Stockmeyer (1981), *Alternation*, J. Assoc.
  Comput. Mach. 28(1):114–133.
-/

namespace PNP

namespace PathSystemsCook74Atlas

open Cook74PathSystemCore
open Cook74PyramidPebbleLowerBoundCore
open Cook74PCompletenessAndTradeoffTheorem
open SuperconcentratorGraphCore
open SuperconcentratorPebblingAtlas
open SATTimeSpaceTradeoff
open CKSAPTimeEqPSPACETheorem
open SelfReduciblePSPACE
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Bridge 1: Cook (1974) `Θ(√n)` Pyramids vs. Paul–Tarjan–Celoni `Θ(m / log m)` DAGs -/

/-- Asymptotic domination of Paul–Tarjan–Celoni `Ω(m / log m)` black pebbling over Cook (1974)'s
`Θ(√m)` pyramid pebbling scale: for every constant `C`, there exists a scale `m` such that every
valid black pebbling of `ptcPebDAG m` uses strictly more than `C * (Nat.sqrt m + 1)` pebbles. -/
theorem ptc_pebbling_dominates_sqrt (C : Nat) :
    ∃ m : Nat, ∀ s : Nat,
      BSIWGraphPebblingHardDAGCore.BlackPebblable (PTCOmegaNOverLogNPebblingLB.ptcPebDAG m) s →
      C * (Nat.sqrt m + 1) < s + 1 := by
  obtain ⟨r, hr1, hgt⟩ := exists_two_pow_gt_poly (4 * C) 1
  refine ⟨2 ^ (2 * r), fun s hs => ?_⟩
  have hlb := (ptc_black_pebbling_tight_landscape.2.1 (2 ^ (2 * r))).2.2.2 s hs
  have hlog : Nat.log 2 (2 ^ (2 * r)) = 2 * r := Nat.log_pow (by omega) _
  rw [hlog] at hlb
  have hsqrt : Nat.sqrt (2 ^ (2 * r)) = 2 ^ r := by
    have hsq : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [two_mul, pow_add]
    rw [hsq]
    exact Nat.sqrt_eq (2 ^ r)
  rw [hsqrt]
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hpow_le : (2 * r + 1) ≤ 2 * r + 3 := by omega
  have h2r_le : 2 ^ r + 1 ≤ 2 * 2 ^ r := by omega
  have hprod : 2 * (C * (2 ^ r + 1)) * (2 * r + 1) < 2 ^ (2 * r) := by
    have h1 : 2 * (C * (2 ^ r + 1)) * (2 * r + 1) ≤
        (4 * C * (2 * r + 3) ^ 1) * 2 ^ r := by
      simp only [pow_one]
      have hmul : C * (2 ^ r + 1) ≤ C * (2 * 2 ^ r) := Nat.mul_le_mul_left C h2r_le
      nlinarith
    have h2 : (4 * C * (2 * r + 3) ^ 1) * 2 ^ r < 2 ^ r * 2 ^ r :=
      Nat.mul_lt_mul_of_pos_right hgt (Nat.pos_of_ne_zero (by positivity))
    have h3 : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by rw [two_mul, pow_add]
    omega
  by_contra hle
  have hge : s + 1 ≤ C * (2 ^ r + 1) := by omega
  have hmul : 2 * (s + 1) * (2 * r + 1) ≤ 2 * (C * (2 ^ r + 1)) * (2 * r + 1) := by
    nlinarith
  omega

/-- **Live Bridge 1 (`cook74_pyramid_vs_ptc_superconcentrator_bridge`):**
Unites Cook (1974)'s exact `h + 1 = Θ(√n)` marking-game pebbling on pyramids (`pyramidPS h`)
with Valiant–Pippenger superconcentrators (`SuperconcentratorGraphCore`) and Paul–Tarjan–Celoni's
tight `Θ(m / log m)` black-pebbling family (`SuperconcentratorPebblingAtlas`), together with the
unconditional asymptotic separation `Ω(m / log m) ≫ Θ(√m)`. -/
theorem cook74_pyramid_vs_ptc_superconcentrator_bridge :
    (∀ h : Nat,
      HasMinPebbleSpace (pyramidPS h) (h + 1) ∧
      (h + 1) ^ 2 ≤ 2 * pyramidSize h ∧
      2 * pyramidSize h ≤ 2 * (h + 1) ^ 2) ∧
    (∀ n : Nat, (valiantSC n).size ≤ 512 * n ∧ IsSuperconcentratorCut (valiantSC n)) ∧
    (∀ m : Nat, m ≤ (PTCOmegaNOverLogNPebblingLB.ptcPebDAG m).numVerts ∧
      (PTCOmegaNOverLogNPebblingLB.ptcPebDAG m).numVerts ≤ 205002 * (m + 1) ∧
      BSIWGraphPebblingHardDAGCore.BlackPebblable (PTCOmegaNOverLogNPebblingLB.ptcPebDAG m)
        (206000 * (m / (Nat.log 2 m + 1) + 1) + 3) ∧
      ∀ s, BSIWGraphPebblingHardDAGCore.BlackPebblable
        (PTCOmegaNOverLogNPebblingLB.ptcPebDAG m) s →
        m ≤ 2 * (s + 1) * (Nat.log 2 m + 1)) ∧
    (∀ C : Nat, ∃ m : Nat, ∀ s : Nat,
      BSIWGraphPebblingHardDAGCore.BlackPebblable (PTCOmegaNOverLogNPebblingLB.ptcPebDAG m) s →
      C * (Nat.sqrt m + 1) < s + 1) :=
  ⟨cook74_pyramid_exact_min_space.1,
   valiant_pippenger_superconcentrator_landscape.2.1,
   ptc_black_pebbling_tight_landscape.2.1,
   ptc_pebbling_dominates_sqrt⟩

/-! ## Bridge 2: Cook (1974) Time–Storage Trade-Off vs. `SAT` Indirect Diagonalization -/

/-- **Live Bridge 2 (`cook74_timespace_vs_sat_indirect_diag_bridge`):**
Connects Cook (1974)'s marking-machine time–storage barrier (`Ω(√n)` pebbles and `Ω(√n · log n)`
bits exceeding `O(log^k n)` for every `k`) with Fortnow–Van Melkebeek indirect-diagonalization
`SAT` time–space lower bounds (`one_round_indirect_diag_contradiction`,
`two_round_indirect_diag_contradiction`) and the `c ≥ 2` ceiling barrier
(`indirect_diag_ceiling_barrier`) from `PNP.SATTimeSpaceTradeoff`. -/
theorem cook74_timespace_vs_sat_indirect_diag_bridge :
    (∀ C k : Nat, ∃ h : Nat, ∀ strat : MarkingStrategy (pyramidPS h),
      PebblesTarget (pyramidPS h) strat →
      C * (Nat.log 2 (pyramidSize h + 2) + 1) ^ k < strat.pebSpace ∧
      C * (Nat.log 2 (pyramidSize h + 2) + 1) ^ k <
        strat.pebSpace * (Nat.log 2 (pyramidSize h) + 1)) ∧
    (∀ {Lang : Type} (sys : TimeSpaceSystem Lang) {c ε : ℚ},
      0 ≤ c → 0 ≤ ε → SATInDTIMESpace sys c ε →
      sys.D ^ 2 * c * (c + ε) < 2 → False) ∧
    (∀ {Lang : Type} (sys : TimeSpaceSystem Lang) {c ε : ℚ},
      0 ≤ c → 0 ≤ ε → SATInDTIMESpace sys c ε →
      sys.D ^ 3 * c ^ 2 * (c + ε) < 2 → False) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1)) :=
  ⟨cook74_marking_pebble_barrier_vs_logspace.2,
   fun {_} sys {_ _} hc hε hsat hexp => one_round_indirect_diag_contradiction sys hc hε hsat hexp,
   fun {_} sys {_ _} hc hε hsat hexp => two_round_indirect_diag_contradiction sys hc hε hsat hexp,
   indirect_diag_ceiling_barrier⟩

/-! ## Bridge 3: Cook (1974) Path Systems vs. CKS Alternating Hierarchy (`P = ALOGSPACE`) -/

/-- **Live Bridge 3 (`cook74_path_systems_vs_cks_alternation_bridge`):**
Places `P`-complete `SOLVABLE PATH SYSTEMS` alongside Chandra–Kozen–Stockmeyer's
`P = ALOGSPACE` (`alogspace_p_simulations`) and `EXPTIME = APSPACE`
(`apspace_exptime_simulations`) from `PNP.CKSAPTimeEqPSPACETheorem`: whereas every deterministic
black-pebble marking algorithm for `SOLVABLE PATH SYSTEMS` requires `Ω(√n)` pebbles on pyramids,
*alternation* collapses polynomial-time deterministic Turing machine tableaux down to `O(log n)`
alternating space (`p_subset_alogspace_tableau`). -/
theorem cook74_path_systems_vs_cks_alternation_bridge :
    (∀ L : List Bool → Bool, InP_TM L → LogSpaceRed L solvablePathSystemsLang) ∧
    (∀ (h : Nat) (strat : MarkingStrategy (pyramidPS h)),
      PebblesTarget (pyramidPS h) strat → h + 1 ≤ strat.pebSpace) ∧
    (∀ L, PTIME1 L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : CKSAlternatingTimeVsSpaceCore.DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ)
        (T : ℕ → ℕ) (k : ℕ), ∀ x : List Bool,
        (L x = true ↔
          (CKSAlternatingTimeVsSpaceCore.tableauATM
              (M.tableau (inputCfg q₀ blank sym x))
              (Finset.univ : Finset (Γ × Option Q)).toList
              ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
            (2 * T x.length + 1) (.root (T x.length)) = true) ∧
        (CKSAlternatingTimeVsSpaceCore.tableauATM
            (M.tableau (inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound
          CKSAlternatingTimeVsSpaceCore.TabCfg.size
          (2 * (k * Nat.size x.length + Nat.size k + 3) + 4) (.root (T x.length))) ∧
    (∀ L, EXPTIME1 L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : CKSAlternatingTimeVsSpaceCore.DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ)
        (T : ℕ → ℕ) (k : ℕ), ∀ x : List Bool,
        (L x = true ↔
          (CKSAlternatingTimeVsSpaceCore.tableauATM
              (M.tableau (inputCfg q₀ blank sym x))
              (Finset.univ : Finset (Γ × Option Q)).toList
              ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
            (2 * T x.length + 1) (.root (T x.length)) = true) ∧
        (CKSAlternatingTimeVsSpaceCore.tableauATM
            (M.tableau (inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound
          CKSAlternatingTimeVsSpaceCore.TabCfg.size
          (2 * (x.length ^ k + k) + 7) (.root (T x.length))) :=
  ⟨cook74_path_systems_p_complete.2.2,
   cook74_pyramid_pebble_exact_lb,
   alogspace_p_simulations.2,
   apspace_exptime_simulations.2⟩

/-! ## Bridge 4: `P`-Complete `SOLVABLE PATH SYSTEMS` vs. `PSPACE`-Complete `OracleQBF` -/

/-- **Live Bridge 4 (`cook74_p_complete_vs_pspace_qbf_bridge`):**
Contrasts `P`-complete `SOLVABLE PATH SYSTEMS` (decidable in `O(n^4)` queries via
`decidePathSystem` and complete for `P` under `LogSpaceRed`, with `L`/`SC` collapse corollaries)
against `PSPACE`-complete `OracleQBF` from `PNP.SelfReduciblePSPACE`
(`qbfOracleSatBool_iff_sat`, `bstarQBF_collapsing`, and `no_uniform_qbf_collapsing_solver`). -/
theorem cook74_p_complete_vs_pspace_qbf_bridge :
    (∀ {n : Nat} (P : PathSystem n),
      (decidePathSystem P = true ↔ Solvable P) ∧ decidePathSystemQueries n = n ^ 4 + n) ∧
    (InL solvablePathSystemsLang → ∀ L, InP_TM L → InL L) ∧
    (InSC solvablePathSystemsLang → ∀ L, InP_TM L → InSC L) ∧
    (∀ (A : Word → Bool) (xs : Word),
      qbfOracleSatBool A xs = true ↔ OracleQBF.Sat A xs) ∧
    QBFCollapsingOracle bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x)) :=
  ⟨cook74_path_systems_p_complete.1,
   cook74_path_systems_in_logspace_iff_p_eq_l.2.1,
   cook74_path_systems_in_logspace_iff_p_eq_l.2.2.1,
   qbfOracleSatBool_iff_sat,
   bstarQBF_collapsing,
   no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 5: Master Synthesis with `PNP.GrandBarrierSynthesis` -/

/-- **Live Bridge 5 & Master Atlas (`cook74_path_systems_grand_atlas`):**
Integrates the entire Cook (1974) path-system formalization (`P`-completeness, `L`/`SC`/polylog
collapse, exact `Θ(√n)` pyramid vs. `Θ(log n)` tree vs. `O(1)` chain hierarchy, marking-machine
barrier, kernel-verified witnesses on `pyramidPS 0 .. 3` and `unsolvableCycle3PS`) with
`SuperconcentratorPebblingAtlas`, `SATTimeSpaceTradeoff`, `CKSAPTimeEqPSPACETheorem`,
`SelfReduciblePSPACE`, and `GrandBarrierSynthesis` (`seven_way_not_inP_satWord_equivalence` and
`four_barrier_and_escape_route_synthesis`). -/
theorem cook74_path_systems_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Cook (1974) Theorem 1: `P`-completeness of `SOLVABLE PATH SYSTEMS` & collapse
    ((∀ L : List Bool → Bool, InP_TM L → LogSpaceRed L solvablePathSystemsLang) ∧
      (∀ k : Nat, 1 ≤ k → InDSPACEPolyLog k solvablePathSystemsLang →
        ∀ L, InP_TM L → InDSPACEPolyLog k L) ∧
      InP_SpaceTime solvablePathSystemsLang) ∧
    -- (2) Cook (1974) Theorem 2: Exact `Θ(√n)` pyramid vs. `Θ(log n)` tree vs. `O(1)` chain
    ((∀ h : Nat, HasMinPebbleSpace (pyramidPS h) (h + 1)) ∧
      (∀ h : Nat, HasMinPebbleSpace (completeBinTree h) (h + 1)) ∧
      (∀ m : Nat, HasMinPebbleSpace (chainPS m) 1)) ∧
    -- (3) Marking-machine barrier vs. polylog space & concrete kernel-verified witnesses
    ((∀ C k : Nat, ∃ h : Nat, ∀ strat : MarkingStrategy (pyramidPS h),
        PebblesTarget (pyramidPS h) strat →
        C * (Nat.log 2 (pyramidSize h + 2) + 1) ^ k < strat.pebSpace) ∧
      (pyramidSize 3 = 10 ∧ decidePathSystem (pyramidPS 3) = true ∧
        HasMinPebbleSpace (pyramidPS 3) 4) ∧
      (¬ Solvable unsolvableCycle3PS ∧ decidePathSystem unsolvableCycle3PS = false)) ∧
    -- (4) Pebbling progression: Cook `Θ(√n)` vs. Paul–Tarjan–Celoni `Θ(m / log m)`
    (∀ C : Nat, ∃ m : Nat, ∀ s : Nat,
      BSIWGraphPebblingHardDAGCore.BlackPebblable (PTCOmegaNOverLogNPebblingLB.ptcPebDAG m) s →
      C * (Nat.sqrt m + 1) < s + 1) ∧
    -- (5) Grand Barrier Synthesis: `¬ InP satWord` equivalence and indirect-diag ceiling
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      SATInDTIMESpace barrierModel 2 0) := by
  have hgrand := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h7 := GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  refine ⟨⟨cook74_path_systems_p_complete.2.2,
      cook74_path_systems_in_logspace_iff_p_eq_l.1,
      cook74_path_systems_p_complete.2.1⟩,
    ⟨fun h => (cook74_pyramid_exact_min_space.1 h).1,
      fun h => (cook74_pyramid_exact_min_space.2.1 h).1,
      cook74_pyramid_exact_min_space.2.2.1⟩,
    ⟨fun C k => by
        obtain ⟨h, hh⟩ := cook74_marking_pebble_barrier_vs_logspace.2 C k
        exact ⟨h, fun strat hT => (hh strat hT).1⟩,
      cook74_concrete_witnesses.2.2.2.1,
      cook74_concrete_witnesses.2.2.2.2⟩,
    ptc_pebbling_dominates_sqrt,
    ⟨h7.1, hgrand.2.2.1.2.1, hgrand.2.2.1.2.2⟩⟩

end PathSystemsCook74Atlas

end PNP

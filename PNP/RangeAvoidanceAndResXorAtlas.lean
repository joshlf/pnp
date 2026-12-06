/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GLWGVToNC0AvoidCore
import PNP.RWZDemiBitsAvoidAndAPC1Core
import PNP.ResXorStiflingBoundedDepthLB
import PNP.TreeResXorAndAtlas
import PNP.AvoidAndIntuitionisticBounds
import PNP.RangeAvoidanceAndNktAsymmetry
import PNP.WeakPigeonholeTFNPSubclasses
import PNP.ResXorLinearAlgebraCore

/-!
# Range Avoidance (`GV -> NC⁰_4`, `LPN` Demi-Bits, `APC₁`) & `Res(⊕)` Stifling / Bounded-Depth Atlas

This capstone atlas synthesizes three core formalizations across constant-depth Range Avoidance,
demi-bits / bounded arithmetic, and parity resolution proof complexity:

- **Guruswami–Lyu–Wang (*RANDOM* 2022, `ECCC TR22-102`):** `PNP.GLWGVToNC0AvoidCore` —
  constructive Gilbert–Varshamov (`GV`) code existence, deterministic polynomial-time `NC⁰_2 ∈ P`
  Range Avoidance via skewed-gate elimination and `𝔽₂` RREF dual kernels, stretch-preserving
  `GV -> NC⁰_4` prefix-XOR lifting, and non-degenerate `4`-local bilinear rank-2 generators
  avoiding `𝔽₂`-rank `≥ 3` matrices.
- **Ren–Wang–Zhong (`arXiv:2511.14061` / `ECCC TR25-191`):** `PNP.RWZDemiBitsAvoidAndAPC1Core` —
  `LPN`-to-`GV` avoidance duality, coordinate-shift `LPN` search-to-decision, Rudich's demi-bits
  with exact `k`-fold product amplification, `coNP`/`NP`-hardness of `AVOID` verification via
  `rwzSwitchGen`, KPT `AVOID` witness extraction, `PV₁ ⊊ APC₁` separation, and strict
  disambiguation of `Σ₂ᵇ` `dWPHP`/`AVOID` from `TFNP` `sWPHP`/`LossyCode`.
- **Alekseev–Itsykson (*STOC* 2025, `doi:10.1145/3717823.3718150`, `ECCC TR24-128`) &
  Efremenko–Itsykson (`ECCC TR25-188`):** `PNP.ResXorStiflingBoundedDepthLB` —
  `Maj₅` `2`-stifling vs. `Maj₃` `1`-stifling, `2`-pivot-per-block `𝔽₂` RREF lifting, Regular
  `Res(⊕)` soundness and `2 ^ (3 * k)` bottleneck lower bounds, unbounded `DAG-Res(⊕)` linear-size
  `GF(2)` refutations, binary-depth `pebMaj3CNF` lower bounds (`h - 2 ≤ d`), and `SETH → 2^{(1-ε)n}`
  bounded-depth layered DAG `Res(⊕)` lower bounds.

together with **five live cross-module bridges** across `PNP.TreeResXorAndAtlas`,
`PNP.AvoidAndIntuitionisticBounds`, `PNP.RangeAvoidanceAndNktAsymmetry`,
`PNP.WeakPigeonholeTFNPSubclasses`, and `PNP.ResXorLinearAlgebraCore`, three sharpness contrasts,
and executable finite witnesses.

## Honest Scope Notes

- **No unconditional `P ≠ NP` or full `Frege`/`EF` claim:** All `SETH`-based `2^{(1 - ε) n}`
  bounded-depth DAG `Res(⊕)` lower bounds are explicitly conditional on `SETH` and a
  `BoundedDepthResXorSearchCompiler`; Regular `Res(⊕)` lower bounds are stated explicitly in terms
  of the `Maj₅` `2`-stifling bottleneck invariant; and `PV₁ ⊊ APC₁` relies on the repository's
  verified relativized separation (`pv1_unprovable_rwphp` vs. `pv1_apc1_proves_rwphp`). Nothing in
  this atlas claims super-polynomial lower bounds for unbounded `Res(⊕)`, `Frege`, or `EF`, nor
  an unconditional separation of `P` from `NP`.
- **Zero extra consistency assumptions:** Every theorem in this atlas compiles strictly within
  standard Lean axioms `[propext, Classical.choice, Quot.sound]` without requiring Peano
  consistency hypotheses.

## Attribution & Prior Art

- Guruswami, Lyu, & Wang, *RANDOM* 2022 (`ECCC TR22-102`).
- Ren, Wang, & Zhong (`arXiv:2511.14061` / `ECCC TR25-191`).
- Alekseev & Itsykson, *STOC* 2025 (`doi:10.1145/3717823.3718150`, `ECCC TR24-128`).
- Efremenko & Itsykson (`ECCC TR25-188`).
- Credits `https://github.com/cslib-community/cslib-frontier` (`RangeAvoidance/*` and
  `LWENormalSearchToDecisionAndLPN.lean`), `arXiv:2610.00837` /
  `https://github.com/Attia-Ahmed/resxor-degree-size`, and `arXiv:2609.23015v2`.
-/

namespace PNP.RangeAvoidanceAndResXorAtlas

open PNP
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.FregeTreeAndLogDepth
open PNP.ResXorLinearAlgebraCore
open PNP.TreeResXorAndAtlas
open PNP.RangeAvoidanceAndNktAsymmetry
open PNP.AvoidAndIntuitionisticBounds
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.GLWGVToNC0AvoidCore
open PNP.RWZDemiBitsAvoidAndAPC1Core
open PNP.ResXorStiflingBoundedDepthLB

/-! ## Section 1: Five Live Cross-Module Bridges -/

/-- **Bridge 1 (`bridge_tree_resxor_and_atlas`):**
Connects `PNP.ResXorStiflingBoundedDepthLB` (`Maj₅` `2`-stifling, Regular `Res(⊕)` soundness,
binary-depth `pebMaj3CNF` lower bound `h - 2 ≤ d`, and `SETH → 2^{(1-ε)n}` layered DAG `Res(⊕)`
bounds) with `PNP.TreeResXorAndAtlas` (`treeResXor_strictly_p_dominated_by_dagResXor` and
`master_tree_vs_dag_phase_transition_atlas`). -/
theorem bridge_tree_resxor_and_atlas :
    -- (A) New `Res(⊕)` stifling, binary-depth, and `SETH` bounded-depth results:
    ((∀ (b : Fin 5 → Bool) (s : Bool) (p₁ p₂ : Fin 5),
        (∀ j : Fin 5, j ≠ p₁ → j ≠ p₂ → b j = s) → maj5 b = s) ∧
      (∀ (h d : Nat) (hh : 2 ≤ h), BinaryDepthResXorProof (pebMaj3CNF h (by omega)) d →
        h - 2 ≤ d) ∧
      (SETH → ∀ (d num den : Nat), 0 < num → num < den →
        ∃ k : Nat, BoundedDepthResXorSearchCompiler k d → ∀ C : Nat,
          ∃ (n : Nat) (cnf : CNF n), IsKCNF k n cnf ∧ cnf.Unsatisfiable ∧
            ∀ π : LayeredResXorProof cnf d, C * 2 ^ ((den - num) * n) < π.size ^ den)) ∧
    -- (B) Live `PNP.TreeResXorAndAtlas` `TreeRes(⊕) ⊊_p DAG-Res(⊕)` & TreeFrege ≡_p DAGFrege:
    ((PSimulates dagResXorSystem treeResXorSystem ∧
        ¬ PSimulates treeResXorSystem dagResXorSystem ∧
        ¬ PSimulates treeResXorSystem dagResSystem) ∧
      (PSimulates dagFregeCNFSystem treeFregeCNFSystem ∧
        PSimulates treeFregeCNFSystem dagFregeCNFSystem)) :=
  ⟨⟨maj5_two_stifle, binary_depth_resxor_pebMaj3_lb,
    ei25_seth_implies_bounded_depth_resxor_exp_lb⟩,
   ⟨master_tree_vs_dag_phase_transition_atlas.2.2.2.2.1,
    master_tree_vs_dag_phase_transition_atlas.2.2.2.2.2.1⟩⟩

/-- **Bridge 2 (`bridge_avoid_and_intuitionistic_bounds`):**
Connects `PNP.GLWGVToNC0AvoidCore` (`NC0Circuit → MultiOutputCircuit` avoidance equivalence) and
`PNP.RWZDemiBitsAvoidAndAPC1Core` (`rwzSwitchGen` `coNP`-completeness & `PV₁ ⊊ APC₁`) with
`PNP.AvoidAndIntuitionisticBounds` (`dwphp_reduces_to_avoid`, Korten `AVOID` ↔ `E` hard truth
tables, `dwphp_no_surjection_from_avoid`, and intuitionistic Kripke circuit-bound separation). -/
theorem bridge_avoid_and_intuitionistic_bounds :
    -- (A) GLW `NC⁰` → `MultiOutputCircuit` & RWZ `coNP`-completeness of `AVOID` verification:
    ((∀ {k n m : Nat} (C : NC0Circuit k n m) (y : F2Vec m),
        IsAvoidSolution (nc0ToMultiOutputCircuit C) (vecToWord y) ↔ IsAvoidNC0 C y) ∧
      (∀ {n k m : Nat} (φ : CNF n) (G : F2Vec k → F2Vec m) (y₀ : F2Vec m),
        (∀ s : F2Vec k, G s ≠ y₀) →
        ((∀ w s, rwzSwitchGen φ G y₀ w s ≠ y₀) ↔ φ.Unsatisfiable))) ∧
    -- (B) Live `PNP.AvoidAndIntuitionisticBounds` `dWPHP ≤_p AVOID`, Korten equivalence, & Kripke:
    (HeytingRefutationLattice.PolyReduces
        dwphpSearchProblem.toSearchProblem avoidSearchProblem.toSearchProblem ∧
      (∀ (s : Nat → Nat), (∀ k : Nat, 1 ≤ s k) →
        ((∃ f : AvoidAndIntuitionisticBounds.Word → AvoidAndIntuitionisticBounds.Word,
          HeytingRefutationLattice.PolyTimeFn f ∧
          ∀ k : Nat, IsAvoidSolution (universalTTGen k (s k)) (f (ttAvoidInput k))) ↔
        (∃ T : AvoidAndIntuitionisticBounds.Word → AvoidAndIntuitionisticBounds.Word,
          ExpTimeFn T ∧
          ∀ k : Nat, (T (List.replicate k true)).length = 2 ^ k ∧
            ¬ ∃ C : OracleCircuit.Circuit,
              IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s k ∧
                ConstructiveKarpLipton.circuitTable k C = T (List.replicate k true)))) ∧
      ¬ HeytingRefutationLattice.InFP HeytingRefutationLattice.diagSearch.toSearchProblem) :=
  ⟨⟨fun C y => nc0ToMultiOutputCircuit_avoid_iff C y,
    fun φ G y₀ h => rwzSwitchGen_avoid_iff_unsat φ G y₀ h⟩,
   ⟨dwphp_reduces_to_avoid,
    avoid_in_fp_iff_explicit_hard_truth_table,
    intuitionistic_vs_classical_circuit_bound_separation.2.2.1⟩⟩

/-- **Bridge 3 (`bridge_range_avoidance_and_nkt_asymmetry`):**
Connects `PNP.GLWGVToNC0AvoidCore` (`GV` code existence, `NC⁰_2 ∈ P` solver, `GV -> NC⁰_4` lift,
and rank-3 witness `concreteId5Vec`) with `PNP.RangeAvoidanceAndNktAsymmetry`
(`avoid_always_has_solution`, `universalTTGen` explicit hardness, and top-down `AC⁰` parity
lower bounds via `l13_range_avoidance_nkt_plasticity_synthesis`). -/
theorem bridge_range_avoidance_and_nkt_asymmetry :
    -- (A) GLW `GV` existence, `NC⁰_2` collapse, & `NC⁰_4` lift:
    ((∀ r n d : Nat, hammingBallSize n (d - 1) < 2 ^ r →
        ∃ H : Fin r → F2Vec n, MinDistAtLeast H d) ∧
      (∀ {n m : Nat} (C : NC0Circuit 2 n m), n < m → IsAvoidNC0 C (solveNC02Avoid C)) ∧
      IsAvoidNC0 (glwRank2BilinearNC04 5 5 (by decide)) concreteId5Vec) ∧
    -- (B) Live `PNP.RangeAvoidanceAndNktAsymmetry` totality, Korten hardness, & top-down `AC⁰`:
    ((∀ G : MultiOutputCircuit, IsStretchingGenerator G → ∃ y, IsAvoidSolution G y) ∧
      (∀ (k s : Nat) (y : RangeAvoidanceAndNktAsymmetry.Word),
        IsAvoidSolution (universalTTGen k s) y →
        y.length = 2 ^ k ∧
        (¬ ∃ C : OracleCircuit.Circuit,
          IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s ∧
          ConstructiveKarpLipton.circuitTable k C = y) ∧
        ¬ PureHasCircuitOfBitSize (ConstructiveKarpLipton.evalTable k y) k (3 * s)) ∧
      (∀ (d A k : Nat) (C : Nat → AC0ParityLowerBound.AC0Circuit),
        (∀ n, (C n).WellFormed) → (∀ n, IsPureAC0 (C n)) →
        (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
        (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ ∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n,
          (C n).eval x = AC0ParityLowerBound.parityWord x)) :=
  ⟨⟨gilbert_varshamov_parity_check_exists,
    fun C h => solveNC02Avoid_sound C h,
    concrete_id5_avoids_glwRank2⟩,
   ⟨l13_range_avoidance_nkt_plasticity_synthesis.1,
    l13_range_avoidance_nkt_plasticity_synthesis.2.1,
    l13_range_avoidance_nkt_plasticity_synthesis.2.2.2.2.2.2.2.2.2⟩⟩

/-- **Bridge 4 (`bridge_weak_pigeonhole_tfnp_subclasses`):**
Connects `PNP.RWZDemiBitsAvoidAndAPC1Core` (`LPN`-to-`GV` duality, demi-bit product amplification,
`PV₁ ⊊ APC₁`, and injective-stretching vs. surjective-lossy disambiguation) with
`PNP.WeakPigeonholeTFNPSubclasses` (`weak_pigeonhole_tfnp_lattice_synthesis`: totality and `PV₁`
many-one reductions across `sWPHP`, `LossyCode`, `dWPHP`, `RamseyTFNP`, and `PPLS`). -/
theorem bridge_weak_pigeonhole_tfnp_subclasses :
    -- (A) RWZ `LPN`/demi-bits & `PV₁ ⊊ APC₁`:
    ((∀ {n m : Nat} (A : Fin m → F2Vec n) (t : Nat) (y : F2Vec m),
        ¬ lpnSparseRange A t y ↔ IsGVAvoidWitness A (t + 1) y) ∧
      (¬ PV1BoundedArithmetic.PV1SeqProof true [] [] PV1BoundedArithmetic.pv1RwphpBody ∧
        PV1BoundedArithmetic.PV1APC1Proof [] [] PV1BoundedArithmetic.pv1RwphpBody)) ∧
    -- (B) Live `PNP.WeakPigeonholeTFNPSubclasses` `TFNP` lattice & `APC₁` `dWPHP` provability:
    ((∀ {ctx : Nat} (I : PV1SWPHPInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
      (∀ {ctx : Nat} (I : PV1LossyCodeInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
      (∀ {ctx : Nat} (I : PV1DWPHPInstance ctx) (ρ : Fin ctx → Nat), ∃ y, I.IsAvoided ρ y) ∧
      (∀ {ctx : Nat} (I : PV1LossyCodeInstance ctx),
        Nonempty (TFNPBoundedArithLattice.ManyOneReduces I.toSearchProblem
          I.toSWPHP.toSearchProblem)) ∧
      (∀ {ctx : Nat} (I : PV1DWPHPInstance ctx)
        {Γ Δ : List (BussS12Witnessing.BussForm ctx)},
        .neg (.eq (TFNPBoundedArithLattice.twoPowTerm (PV1BoundedArithmetic.s1Term I.lenParam))
          PV1BoundedArithmetic.zeroTerm) ∈ Γ →
        I.totalityFormula ∈ Δ → APC1ApproxCounting.APC1Proof Γ Δ)) :=
  ⟨⟨fun A t y => lpn_avoid_iff_gv_avoid A t y,
    ⟨PV1BoundedArithmetic.pv1_unprovable_rwphp, PV1BoundedArithmetic.pv1_apc1_proves_rwphp⟩⟩,
   ⟨weak_pigeonhole_tfnp_lattice_synthesis.1.1,
    weak_pigeonhole_tfnp_lattice_synthesis.1.2.1,
    weak_pigeonhole_tfnp_lattice_synthesis.1.2.2.1,
    fun I => (weak_pigeonhole_tfnp_lattice_synthesis.2.2.2.2.1 I).1,
    dwphpInstance_provable_in_apc1⟩⟩

/-- **Bridge 5 (`bridge_resxor_linear_algebra_core`):**
Connects the RREF engines used across `PNP.GLWGVToNC0AvoidCore` (`solveAffineAvoid_sound`),
`PNP.ResXorStiflingBoundedDepthLB` (`f2_two_pivot_stifling_solution`, `falsifies_count_le`,
`f2_inconsistent_linear_dagResXor_linear`), and live `PNP.ResXorLinearAlgebraCore`
(`treeResXor_sound`, `dagResXor_sound`, `dagResXor_p_simulates_dagRes`, `rref_sols_length`). -/
theorem bridge_resxor_linear_algebra_core :
    (∀ {n m : Nat} (M : Fin m → F2Vec n) (bias : F2Vec m), n < m →
      ∀ x : F2Vec n, f2Add (evalLinear M x) bias ≠ solveAffineAvoid M bias) ∧
    (∀ {N : Nat} {B : List (Fin (5 * N) × LinLit (5 * N))}, IsRREF B →
      (∀ v : Fin N, blockPivotCount B v ≤ 2) → ∀ σ : Fin N → Bool,
      ∃ a : F2Vec (5 * N), (∀ pr ∈ B, pr.2.eval a = true) ∧
        ∀ v : Fin N, maj5 (fun j => a (maj5Var N v j)) = σ v) ∧
    (∀ {n : Nat} {B : List (Fin n × LinLit n)}, IsRREF B →
      ((allF2Vecs n).filter (fun a => B.all fun pr => pr.2.eval a)).length =
        2 ^ (n - B.length)) ∧
    (∀ {n : Nat} {cnf : CNF n}, TreeResXorProof cnf → cnf.Unsatisfiable) ∧
    (∀ {n : Nat} {cnf : CNF n}, DAGResXorProof cnf → cnf.Unsatisfiable) ∧
    PSimulates dagResXorSystem dagResSystem :=
  ⟨fun M bias h => solveAffineAvoid_sound M bias h,
   fun hB hp σ => f2_two_pivot_stifling_solution hB hp σ,
   fun hB => rref_sols_length hB,
   fun π => treeResXor_sound π,
   fun π => dagResXor_sound π,
   dagResXor_p_simulates_dagRes⟩

/-! ## Section 2: Three Sharpness Contrasts & Concrete Executable `decide` Witnesses -/

/-- **Three Sharpness Contrasts (`range_avoidance_and_resxor_three_sharpness_contrasts`):**
1. **`NC⁰_2` vs. `NC⁰_4` Range Avoidance Boundary:**
   Every stretching `NC⁰_2` circuit is solved deterministically by `solveNC02Avoid`, whereas
   `NC⁰_4` lifts arbitrary linear/`GV` generators (`glw_lift_avoid_iff_linear_avoid`) and contains
   non-affine, 4-essential bilinear gates (`quad4Gate_not_affine`, `quad4Gate_essential_all_4`,
   `glwRank2_avoid_iff_not_rank_le_2`).
2. **`TreeRes(⊕)` vs. Regular / Bounded-Depth DAG `Res(⊕)` vs. Unbounded `DAG-Res(⊕)` (`GF(2)`):**
   `TreeRes(⊕) ⊊_p DAG-Res(⊕)`, binary depth-`d` `DAG-Res(⊕)` requires `h - 2 ≤ d` on
   `pebMaj3CNF h`, `Maj₅` is `2`-stifling while `Maj₃` is not (`maj5_two_stifle` vs.
   `maj3_not_two_stifle`), layered depth-`d` `DAG-Res(⊕)` requires `2^{(1-ε)n}` under `SETH`,
   whereas unbounded `DAG-Res(⊕)` refutes certified inconsistent `𝔽₂` linear systems in linear size.
3. **`PV₁` vs. `APC₁` Pseudo-Surjectivity & `sWPHP`/`LossyCode` Disambiguation:**
   `PV₁` fails to prove `rWPHP` where `APC₁` succeeds (`pv1_unprovable_rwphp`,
   `pv1_apc1_proves_rwphp`), KPT witnessing extracts demi-bit rejectors, and `injStretch`
   (zero collisions, `2^n` avoided) separates `dWPHP`/`AVOID` (`Σ₂ᵇ`) from `surjLossy`
   (zero avoided, universal collisions, `sWPHP`/`LossyCode` in `TFNP`). -/
theorem range_avoidance_and_resxor_three_sharpness_contrasts :
    -- (1) `NC⁰_2` vs. `NC⁰_4` boundary:
    ((∀ {n m : Nat} (C : NC0Circuit 2 n m), n < m → IsAvoidNC0 C (solveNC02Avoid C)) ∧
      (¬ ∃ (v : F2Vec 4) (c : Bool), ∀ b : F2Vec 4, quad4Gate b = xor (f2Dot v b) c) ∧
      (∀ i : Fin 4, ∃ b : F2Vec 4, quad4Gate b ≠ quad4Gate (f2Add b (f2Unit 4 i))) ∧
      (∀ {p q : Nat} (hq : 1 ≤ q) (y : F2Vec (p * q)),
        IsAvoidNC0 (glwRank2BilinearNC04 p q hq) y ↔ ¬ HasF2RankLe2 (unflattenMat y))) ∧
    -- (2) `TreeRes(⊕)` vs. Regular / Bounded-Depth DAG `Res(⊕)` vs. Unbounded `DAG-Res(⊕)`:
    ((PSimulates dagResXorSystem treeResXorSystem ∧
        ¬ PSimulates treeResXorSystem dagResXorSystem) ∧
      ((∀ (b : Fin 5 → Bool) (s : Bool) (p₁ p₂ : Fin 5),
          (∀ j : Fin 5, j ≠ p₁ → j ≠ p₂ → b j = s) → maj5 b = s) ∧
        (∃ (b : Fin 3 → Bool) (s : Bool) (p₁ p₂ : Fin 3),
          (∀ j : Fin 3, j ≠ p₁ → j ≠ p₂ → b j = s) ∧ maj3 b ≠ s)) ∧
      (∀ (h d : Nat) (hh : 2 ≤ h), BinaryDepthResXorProof (pebMaj3CNF h (by omega)) d →
        h - 2 ≤ d) ∧
      (∀ {n : Nat} (cnf : CNF n) (ls : List (Lit n)), (∀ l ∈ ls, [l] ∈ cnf) →
        isLinTautCert (ls.map fun l => (litToLinLit l).neg)
          (ls.map fun l => (litToLinLit l).neg) = true →
        ∃ π : DAGResXorProof cnf, π.size ≤ 2 * ls.length + 1)) ∧
    -- (3) `PV₁` vs. `APC₁` pseudo-surjectivity & `sWPHP`/`LossyCode` disambiguation:
    ((¬ PV1BoundedArithmetic.PV1SeqProof true [] [] PV1BoundedArithmetic.pv1RwphpBody ∧
        PV1BoundedArithmetic.PV1APC1Proof [] [] PV1BoundedArithmetic.pv1RwphpBody) ∧
      (∀ n : Nat, Function.Injective (injStretch n) ∧
        ((allF2Vecs (n + 1)).filter (fun y => y ⟨n, Nat.lt_succ_self n⟩)).length = 2 ^ n) ∧
      (∀ n : Nat, (∀ y : F2Vec n, ∃ x : F2Vec (n + 1), surjLossy n x = y) ∧
        (∀ y : F2Vec n, ∃ u v : F2Vec (n + 1), u ≠ v ∧ surjLossy n u = y ∧ surjLossy n v = y))) :=
  ⟨⟨fun C h => solveNC02Avoid_sound C h, quad4Gate_not_affine, quad4Gate_essential_all_4,
    fun hq y => glwRank2_avoid_iff_not_rank_le_2 hq y⟩,
   ⟨⟨treeResXor_strictly_p_dominated_by_dagResXor.1,
      treeResXor_strictly_p_dominated_by_dagResXor.2.1⟩,
    ⟨maj5_two_stifle, maj3_not_two_stifle⟩,
    binary_depth_resxor_pebMaj3_lb,
    fun cnf ls hm ht => f2_inconsistent_linear_dagResXor_linear cnf ls hm ht⟩,
   ⟨⟨PV1BoundedArithmetic.pv1_unprovable_rwphp, PV1BoundedArithmetic.pv1_apc1_proves_rwphp⟩,
    dwphp_vs_swphp_lossyCode_disambiguation.1,
    dwphp_vs_swphp_lossyCode_disambiguation.2.1⟩⟩

/-- Executable `decide` witness verifying `concreteId5Vec` has Hamming weight `5`,
`concreteNC02Circuit` is avoided by `solveNC02Avoid`, `Vol₂(4, 1) = 5 < 8`, `pointReject` rejects
exactly `1` vector of `𝔽₂^3`, and `Maj₅` is `2`-stifled while `Maj₃` fails `2`-stifling. -/
theorem witness_atlas_finite_decide_bundle :
    hammingWeight concreteId5Vec = 5 ∧
    hammingBallSize 4 1 = 5 ∧
    (allF2Vecs 2).all (fun x =>
      pointReject (solveNC02Avoid concreteNC02Circuit) (concreteNC02Circuit.eval x)) = true ∧
    rejectCount (pointReject (f2Zero 3)) = 1 ∧
    maj5 (fun j => if j.val = 0 ∨ j.val = 1 then false else true) = true ∧
    maj3 (fun j => decide (j.val = 2)) = false := by
  decide

/-! ## Section 3: Unified Capstone Atlas -/

/-- **Unified Capstone Atlas (`range_avoidance_and_resxor_atlas`):**
Synthesizes all three core theorems (`glw_gv_to_nc04_avoid_synthesis`,
`rwz_demibits_avoid_and_apc1_synthesis`, `resxor_stifling_and_bounded_depth_synthesis`), all three
sharpness contrasts, all five live cross-module bridges (`TreeResXorAndAtlas`,
`AvoidAndIntuitionisticBounds`, `RangeAvoidanceAndNktAsymmetry`, `WeakPigeonholeTFNPSubclasses`,
`ResXorLinearAlgebraCore`), and concrete executable witnesses, strictly without Peano consistency
hypotheses and within standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem range_avoidance_and_resxor_atlas :
    -- (1) GLW (`ECCC TR22-102`) `GV -> NC⁰_4-AVOID` & `NC⁰_2 ∈ P` escape:
    ((∀ r n d : Nat, hammingBallSize n (d - 1) < 2 ^ r →
        ∃ H : Fin r → F2Vec n, MinDistAtLeast H d) ∧
      (∀ {n m : Nat} (C : NC0Circuit 2 n m), n < m → IsAvoidNC0 C (solveNC02Avoid C)) ∧
      (∀ {k m : Nat} (hk : 1 ≤ k) (G : Fin m → F2Vec k) (y : F2Vec (m + m * k)),
        IsAvoidNC0 (glwLinearLiftNC04 hk G) y ↔
          ∀ x : F2Vec k, evalLinear G x ≠ foldLiftAvoid k m y) ∧
      IsAvoidNC0 (glwRank2BilinearNC04 5 5 (by decide)) concreteId5Vec) ∧
    -- (2) RWZ (`arXiv:2511.14061` / `TR25-191`) `LPN`, demi-bits, `PV₁ ⊊ APC₁`, & `sWPHP` contrast:
    ((∀ {n m : Nat} (A : Fin m → F2Vec n) (t : Nat) (y : F2Vec m),
        ¬ lpnSparseRange A t y ↔ IsGVAvoidWitness A (t + 1) y) ∧
      (∀ {α : Type} {m : Nat} (k : Nat) (G : α → F2Vec m) (D : F2Vec m → Bool),
        IsOneSidedDist G D →
        (∀ xs : Fin k → α, prodDist k D (prodGen k G xs) = true) ∧
        ((allProdVecs k m).filter (prodDist k D)).length = (acceptCount D) ^ k) ∧
      (¬ PV1BoundedArithmetic.PV1SeqProof true [] [] PV1BoundedArithmetic.pv1RwphpBody ∧
        PV1BoundedArithmetic.PV1APC1Proof [] [] PV1BoundedArithmetic.pv1RwphpBody) ∧
      HeytingRefutationLattice.PolyReduces
        dwphpSearchProblem.toSearchProblem avoidSearchProblem.toSearchProblem) ∧
    -- (3) Alekseev–Itsykson (*STOC* 2025) `Maj₅` `2`-stifling & Efremenko–Itsykson (`TR25-188`):
    ((∀ {N : Nat} {B : List (Fin (5 * N) × LinLit (5 * N))}, IsRREF B →
        (∀ v : Fin N, blockPivotCount B v ≤ 2) → ∀ σ : Fin N → Bool,
        ∃ a : F2Vec (5 * N), (∀ pr ∈ B, pr.2.eval a = true) ∧
          ∀ v : Fin N, maj5 (fun j => a (maj5Var N v j)) = σ v) ∧
      (∀ {n : Nat} {cnf : CNF n}, RegularResXorDAG cnf → cnf.Unsatisfiable) ∧
      (∀ (h d : Nat) (hh : 2 ≤ h), BinaryDepthResXorProof (pebMaj3CNF h (by omega)) d →
        h - 2 ≤ d) ∧
      (SETH → ∀ (d num den : Nat), 0 < num → num < den →
        ∃ k : Nat, BoundedDepthResXorSearchCompiler k d → ∀ C : Nat,
          ∃ (n : Nat) (cnf : CNF n), IsKCNF k n cnf ∧ cnf.Unsatisfiable ∧
            ∀ π : LayeredResXorProof cnf d, C * 2 ^ ((den - num) * n) < π.size ^ den)) ∧
    -- (4) Live repository bridges (`TreeRes(⊕) ⊊_p DAG-Res(⊕)`, `AVOID` totality, `TFNP` lattice):
    ((PSimulates dagResXorSystem treeResXorSystem ∧
        ¬ PSimulates treeResXorSystem dagResXorSystem) ∧
      (∀ G : MultiOutputCircuit, IsStretchingGenerator G → ∃ y, IsAvoidSolution G y) ∧
      (∀ {ctx : Nat} (I : PV1LossyCodeInstance ctx),
        Nonempty (TFNPBoundedArithLattice.ManyOneReduces I.toSearchProblem
          I.toSWPHP.toSearchProblem)) ∧
      (∀ {n : Nat} {B : List (Fin n × LinLit n)}, IsRREF B →
        ((allF2Vecs n).filter (fun a => B.all fun pr => pr.2.eval a)).length =
          2 ^ (n - B.length))) ∧
    -- (5) Concrete executable finite witnesses (`decide` + `isLinTautCert`):
    (hammingWeight concreteId5Vec = 5 ∧
      hammingBallSize 4 1 = 5 ∧
      (allF2Vecs 2).all (fun x =>
        pointReject (solveNC02Avoid concreteNC02Circuit) (concreteNC02Circuit.eval x)) = true ∧
      rejectCount (pointReject (f2Zero 3)) = 1 ∧
      maj5 (fun j => if j.val = 0 ∨ j.val = 1 then false else true) = true ∧
      maj3 (fun j => decide (j.val = 2)) = false ∧
      let ls : List (Lit 2) := [⟨⟨0, by decide⟩, true⟩, ⟨⟨0, by decide⟩, false⟩]
      isLinTautCert (ls.map fun l => (litToLinLit l).neg)
        (ls.map fun l => (litToLinLit l).neg) = true) :=
  ⟨⟨glw_gv_to_nc04_avoid_synthesis.1,
    glw_gv_to_nc04_avoid_synthesis.2.1,
    glw_gv_to_nc04_avoid_synthesis.2.2.1,
    glw_gv_to_nc04_avoid_synthesis.2.2.2.1.2.2⟩,
   ⟨rwz_demibits_avoid_and_apc1_synthesis.1,
    rwz_demibits_avoid_and_apc1_synthesis.2.2.1,
    rwz_demibits_avoid_and_apc1_synthesis.2.2.2.2.2.1,
    dwphp_reduces_to_avoid⟩,
   ⟨resxor_stifling_and_bounded_depth_synthesis.2.1,
    resxor_stifling_and_bounded_depth_synthesis.2.2.1,
    resxor_stifling_and_bounded_depth_synthesis.2.2.2.2.1,
    resxor_stifling_and_bounded_depth_synthesis.2.2.2.2.2⟩,
   ⟨⟨bridge_tree_resxor_and_atlas.2.1.1, bridge_tree_resxor_and_atlas.2.1.2.1⟩,
    bridge_range_avoidance_and_nkt_asymmetry.2.1,
    bridge_weak_pigeonhole_tfnp_subclasses.2.2.2.2.1,
    bridge_resxor_linear_algebra_core.2.2.1⟩,
   ⟨witness_atlas_finite_decide_bundle.1,
    witness_atlas_finite_decide_bundle.2.1,
    witness_atlas_finite_decide_bundle.2.2.1,
    witness_atlas_finite_decide_bundle.2.2.2.1,
    witness_atlas_finite_decide_bundle.2.2.2.2.1,
    witness_atlas_finite_decide_bundle.2.2.2.2.2,
    witness_f2_taut_cert⟩⟩

end PNP.RangeAvoidanceAndResXorAtlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekImplicitRamseyHardness
import PNP.WeakPigeonholeResolutionAtlas

/-!
# Grand Atlas of Structured Pigeonhole Principles, Pullbacks, Iterability, & Implicit Proofs

This capstone atlas unifies the four-module formalization of Jan Krajíček's structured pigeonhole
principle, pullback reductions, generator iterability, implicit proof compression, and weak-system
lower bounds (`PNP.StructuredPHPCore`, `PNP.KrajicekPullbackAndIterability`, and
`PNP.KrajicekImplicitRamseyHardness`) with the published implicit-proof, proof-complexity-generator,
and weak-pigeonhole resolution atlases (`PNP.ImplicitProofComplexityAtlas`,
`PNP.ProofComplexityGenerators`, and `PNP.WeakPigeonholeResolutionAtlas`):

1. **Pillar I — Combinatorial Principles, Paradoxical Phase Transition, & Propositional CNFs
   (`structured_php_combinatorial_pillar`):**
   - Unconditional tournament dominating-set theorem (`tournament_domset_exists`,
     `tournament_domset_exact_size`: every tournament on `2 ^ n` vertices has a dominating set of
     size `≤ n`), finite diagonal Ramsey theorem (`ramsey_homog_exists`), and Erdős's paradoxical
     tournament existence theorem (`erdos_paradoxical_tournament_exists`).
   - Propositional CNF phase transition: `domSetCNF (2 ^ n) n` and `fixedTourDomSetCNF T n` are
     unsatisfiable for all `n ≥ 1`, `ramseyExpCNF m` is unsatisfiable for all `m`, while
     `domSetCNF M k` is satisfiable for all `M ≥ paradoxThreshold k`.
2. **Pillar II — Pullback Search Reductions, Tree-Iterated KPT Games, & Iterability
   (`pullback_and_iterability_pillar`):**
   - General relational and circuit-preserving pullbacks (`pullback_witness_forces_collision`,
     `circuitPullbackStruct_evalRel`).
   - Explicit search reductions from `WPHP` / `dWPHP` to Ramsey (`wphp_collision_reduces_to_ramsey`),
     tournament dominating sets (`dwphp_nonimage_reduces_to_domset`, `dwphp_bits_reduces_to_domset`),
     and linear orders (`wphp_collision_reduces_to_linear_order`).
   - Exact binary-tree KPT Student–Teacher equivalence (`treeIterMap_non_image_iff_kptWins`,
     `treeIterTauCNF_unsat_iff`), generator iterability (`isIterable_implies_hardFor`,
     `isIterable_implies_treeIter_hard`), and Krajíček's conditional hardness theorem
     (`hard_domset_of_iterable_map`: explicit `IsIterable P g` + `DomSetIterSimulation` interface
     implies super-polynomial `P`-proof size for pullback dominating-set CNFs `domSetGenCNF`).
3. **Pillar III — Implicit Proof Compression, Strong-to-Implicit Reductions, & Weak-System Lower
   Bounds (`implicit_compression_and_weak_lb_pillar`):**
   - Circuit-compressed dominating-set certificates (`domCertCNF_unsat_iff_isDominatingSet`,
     `domCertCNF_size_le`, `succinctDomSetCert_sound`), witnessed concretely by
     `kingExpTournament_implicit_cert` (`O(n ^ 2)`-size `[TreeRes, ER]` proof unfolding to `≥ 2 ^ n`
     explicit resolution lines).
   - Unconditional polynomial-in-`|CNF|` implicit proofs (`[TreeRes, ER]`, `[TreeRes, EF]`,
     `[DAGRes, EF]`, `iEF`) of `diagRamseyCNF k N` (`implicit_proves_diagRamsey_poly`) separated
     unconditionally from `DAGRes` and constant-depth `AC⁰`-Frege
     (`diagRamsey_weak_vs_implicit_separation`), plus strong-to-implicit reductions and hardness /
     iterability transfer (`strong_to_implicit_reduction`, `strong_to_implicit_hardness_transfer`,
     `strong_iterability_from_implicit_iterability`).
   - Unconditional weak-system lower bounds on `domSetCNF`: exponential Prover–Delayer `TreeRes`
     size `≥ 2 ^ ((N - k) / max k 1)` (`domSetCNF_treeRes_exp_lb`, `domSetCNF_exp_treeRes_lb`),
     linear Atserias–Dalmau `DAGRes` narrow-width lower bound `> N - 2`
     (`domSetCNF_dagRes_narrowWidth_lb`, `domSetCNF_exp_dagRes_width_lb`), and Pudlák's
     doubly-exponential-in-`K` Ramsey lower bounds (`ramsey_weak_systems_lb_bundle`).
4. **Pillar IV — Proof-Complexity Context (`proof_complexity_context_pillar`):**
   - Joins Krajíček's implicit-proof lattice (`krajicek_implicit_proofs_grand_atlas`,
     `krajicek_php_exponential_compression`), the proof-complexity-generators synthesis
     (`proof_complexity_generators_synthesis`), and the weak-pigeonhole resolution atlas
     (`weak_pigeonhole_resolution_atlas`).
5. **Grand Synthesis (`krajicek_structured_php_grand_atlas`):**
   - Conjunction of all four pillars in a single exported capstone theorem.

## References

- Jan Krajíček, *Implicit proofs*, Journal of Symbolic Logic 69(2):387–397, 2004,
  `doi:10.2178/jsl/1082418532`.
- Jan Krajíček, *Structured pigeonhole principle, search problems and hard tautologies*,
  Journal of Symbolic Logic 70(2):619–630, 2005, `doi:10.2178/jsl/1120224731`.
- Paul Erdős, *On a problem in graph theory*, Mathematical Gazette 47(361):220–223, 1963.
- Pavel Pudlák and Russell Impagliazzo, *A lower bound for DLL algorithms for k-SAT*,
  SODA 2000, pp. 128–136.
- Albert Atserias and Víctor Dalmau, *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3):323–334, 2008.
- Pavel Pudlák, *A lower bound on the size of resolution proofs of the Ramsey theorem*,
  Information Processing Letters 112(14–15):610–611, 2012.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.StructuredPHPAndHardTautologiesAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize hiding tseitinCNF
open PNP.BoundedDepthFregeAndInterpolation hiding Word cnf_eval_append
open PNP.ExtendedResAndPR
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP (FregeRefutation pkFregeSystem cnfSize PSimulates treeResSystem)
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.PropositionalRamseyCore
open PNP.RamseyBoundedArithAndTFNP
open PNP.ProofComplexityGenerators hiding PSimulates
open PNP.ImplicitProofs
open PNP.AtseriasDalmauWidthDuality
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.WeakPigeonholeResolutionAtlas
open PNP.StructuredPHP
open PNP.KrajicekPullbackAndIterability
open PNP.KrajicekImplicitRamseyHardness

/-! ## Section 1: Pillar I — Structured PHP Combinatorial Principles & CNF Phase Transition -/

/-- **Pillar I (`structured_php_combinatorial_pillar`):**
Unites the unconditional tournament dominating-set theorem (`tournament_domset_exists`,
`tournament_domset_exact_size`), finite diagonal Ramsey theorem (`ramsey_homog_exists`), Erdős's
paradoxical tournament existence (`erdos_paradoxical_tournament_exists`), and the exact
propositional CNF unsatisfiability / paradoxical-satisfiability dichotomy (`domSetCNF_unsat`,
`domSetCNF_sat_paradoxical`, `fixedTourDomSetCNF_unsat`, `ramseyExpCNF_unsat`). -/
theorem structured_php_combinatorial_pillar :
    (∀ {n : Nat}, 1 ≤ n → ∀ {T : Fin (2 ^ n) → Fin (2 ^ n) → Bool}, IsTournament T →
      ∃ D : List (Fin (2 ^ n)), D.Nodup ∧ D.length ≤ n ∧ IsDominatingSet T D) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ {T : Fin (2 ^ n) → Fin (2 ^ n) → Bool}, IsTournament T →
      ∃ D : List (Fin (2 ^ n)), D.Nodup ∧ D.length = n ∧ IsDominatingSet T D) ∧
    (∀ (m : Nat) {G : Fin (4 ^ m) → Fin (4 ^ m) → Bool}, IsIrrefl G → IsSymm G →
      ∃ (c : Bool) (S : List (Fin (4 ^ m))),
        S.length = m + 1 ∧ S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G u v = c) ∧
    (∀ {k M : Nat}, 1 ≤ k → paradoxThreshold k ≤ M →
      ∃ σ : Assignment (ramseyNumVars M),
        ∀ D : List (Fin M), D.length ≤ k → ¬ IsDominatingSet (tourEdge σ) D) ∧
    (∀ {n : Nat}, 1 ≤ n → (domSetCNF (2 ^ n) n).Unsatisfiable) ∧
    (∀ {k M : Nat}, 1 ≤ k → paradoxThreshold k ≤ M →
      ∃ a : Assignment (domSetNumVars M k), (domSetCNF M k).eval a = true) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ {T : Fin (2 ^ n) → Fin (2 ^ n) → Bool}, IsTournament T →
      (fixedTourDomSetCNF T n).Unsatisfiable) ∧
    (∀ m : Nat, (ramseyExpCNF m).Unsatisfiable) :=
  ⟨fun hn _ hT => tournament_domset_exists hn hT,
   fun hn _ hT => tournament_domset_exact_size hn hT,
   fun m _ hI hS => ramsey_homog_exists m hI hS,
   fun hk hM => erdos_paradoxical_tournament_exists hk hM,
   fun hn => domSetCNF_unsat hn,
   fun hk hM => domSetCNF_sat_paradoxical hk hM,
   fun hn _ hT => fixedTourDomSetCNF_unsat hn hT,
   ramseyExpCNF_unsat⟩

/-! ## Section 2: Pillar II — Pullback Reductions, Tree Iteration, & Generator Iterability -/

/-- **Pillar II (`pullback_and_iterability_pillar`):**
Unites Krajíček's general relational pullback collision principle
(`pullback_witness_forces_collision`), circuit-size-preserving pullback composition
(`circuitPullbackStruct_evalRel`), search reductions `WPHP → Ramsey`, `dWPHP → DomSet`, and
`WPHP → LinearOrder` (`wphp_collision_reduces_to_ramsey`, `dwphp_nonimage_reduces_to_domset`,
`dwphp_bits_reduces_to_domset`, `wphp_collision_reduces_to_linear_order`), binary-tree KPT
Student–Teacher equivalence (`treeIterMap_non_image_iff_kptWins`, `treeIterTauCNF_unsat_iff`),
and Krajíček's conditional hardness theorem (`hard_domset_of_iterable_map`). -/
theorem pullback_and_iterability_pillar :
    (∀ {N M k : Nat} {R : RelStruct M} {Φ : (Fin k → Fin k → Bool) → Prop},
      ForbidsPattern R k Φ →
      ∀ (f : PullbackMap N M) (tie : Fin N → Fin N → Bool),
        (∀ u : Fin N, tie u u = R.rel (f u) (f u)) →
        ∀ xs : Fin k → Fin N,
          Φ (fun i j => (pullbackRelStruct R f tie).rel (xs i) (xs j)) →
          ∃ i j : Fin k, i ≠ j ∧ f (xs i) = f (xs j)) ∧
    (∀ {n m : Nat} (g : CircuitPullbackMap n m) (R : ExpStruct m) (u v : Fin (2 ^ n)),
      (circuitPullbackStruct g R).evalRel u v = R.evalRel (g.evalFin u) (g.evalFin v)) ∧
    (∀ {k M_bits N_bits : Nat}, 4 ≤ k → 2 * k ≤ M_bits → N_bits ≤ k / 2 →
      ∃ H : Assignment (ramseyNumVars (2 ^ N_bits)),
        (diagRamseyCNF k (2 ^ N_bits)).eval H = true ∧
        ∀ f : Fin (2 ^ M_bits) → Fin (2 ^ N_bits),
          (∃ w : QueryRamseyWitness (2 ^ M_bits),
            checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true) ∧
          ∀ w : QueryRamseyWitness (2 ^ M_bits),
            checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true →
            w.color = false ∧
            ∃ p : Fin (2 ^ M_bits) × Fin (2 ^ M_bits),
              findCollisionInList f w.verts = some p ∧
              p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2) ∧
    (∀ {n M : Nat}, 1 ≤ n → ∀ {T : Fin M → Fin M → Bool}, IsTournament T →
      (∀ L : List (Fin M), L.length ≤ n → ¬ IsDominatingSet T L) →
      ∀ g : Fin (2 ^ n) → Fin M,
        IsTournament (pullbackTournament T g) ∧
        (∃ D : List (Fin (2 ^ n)), D.Nodup ∧ D.length ≤ n ∧
          IsDominatingSet (pullbackTournament T g) D) ∧
        ∀ D : List (Fin (2 ^ n)), D.length ≤ n → IsDominatingSet (pullbackTournament T g) D →
          (∃ b : Fin M, b ∉ D.map g ∧ ∀ u ∈ D, T (g u) b = false) ∧
          ∀ b : Fin M, b ∉ D.map g → (∀ u ∈ D, T (g u) b = false) →
            ∀ x : Fin (2 ^ n), g x ≠ b) ∧
    (∀ {n m : Nat}, 1 ≤ n → 3 * n + 4 ≤ m →
      ∃ T : Fin (2 ^ m) → Fin (2 ^ m) → Bool,
        IsTournament T ∧
        ∀ g : (Fin n → Bool) → (Fin m → Bool),
          let gf : Fin (2 ^ n) → Fin (2 ^ m) := fun u => bitsToVertex m (g (vertexBits n u))
          (∃ D : List (Fin (2 ^ n)), D.Nodup ∧ D.length ≤ n ∧
            IsDominatingSet (pullbackTournament T gf) D) ∧
          ∀ D : List (Fin (2 ^ n)), D.length ≤ n → IsDominatingSet (pullbackTournament T gf) D →
            ∃ b : Fin m → Bool, ∀ x : Fin n → Bool, g x ≠ b) ∧
    (∀ {N M : Nat} (f : Fin N → Fin M) {S : List (Fin N)}, S.Nodup → M < S.length →
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ f u = f v) ∧
    (∀ (G : MultiOutputCircuit) (n : Nat), G.inLen = n → G.outputs.length = 2 * n →
      ∀ (d : Nat) {b : Word}, b.length = 2 ^ d * n →
        ((treeIterTauCNF G n b d).Unsatisfiable ↔
          ∀ x : Word, x.length = n → treeIterMap G n d x ≠ b)) ∧
    (∀ {P : CNFProofSystem} {g : PCGen}
      {T : ∀ n, RelStruct (2 ^ (g.circ n).outputs.length)},
      IsIterable P g → DomSetIterSimulation P g T →
      ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n →
        ∀ π : P.Proof (domSetGenCNF (g.circ n) (T n)),
          c * (g.tauSize n + 1) ^ d < P.size π) :=
  ⟨fun hF f tie hdiag xs hwit => pullback_witness_forces_collision hF f tie hdiag xs hwit,
   fun g R u v => circuitPullbackStruct_evalRel g R u v,
   fun hk hM hN => wphp_collision_reduces_to_ramsey hk hM hN,
   fun hn _ hT hpara g => dwphp_nonimage_reduces_to_domset hn hT hpara g,
   fun hn hm => dwphp_bits_reduces_to_domset hn hm,
   fun f _ hnd hlen => wphp_collision_reduces_to_linear_order f hnd hlen,
   treeIterTauCNF_unsat_iff,
   fun hIter hSim => hard_domset_of_iterable_map hIter hSim⟩

/-! ## Section 3: Pillar III — Implicit Compression, Strong-to-Implicit Reductions, & Weak LBs -/

/-- **Pillar III (`implicit_compression_and_weak_lb_pillar`):**
Unites:
1. Circuit-compressed dominating-set certificate soundness and polynomial size
   (`domCertCNF_unsat_iff_isDominatingSet`, `domCertCNF_size_le`, `succinctDomSetCert_sound`),
2. Concrete `O(n ^ 2)` implicit compression with `≥ 2 ^ n` explicit unfolding on
   `kingExpTournament n` (`kingExpTournament_implicit_cert`),
3. Unconditional polynomial-in-`|CNF|` implicit proofs of `diagRamseyCNF k N`
   (`implicit_proves_diagRamsey_poly`) and separation from `DAGRes` and `AC⁰`-Frege
   (`diagRamsey_weak_vs_implicit_separation`),
4. Strong-to-implicit reductions and reflection-parametric iterability transfer
   (`strong_to_implicit_reduction`, `strong_iterability_from_implicit_iterability`),
5. Unconditional Prover–Delayer exponential `TreeRes` lower bounds on `domSetCNF`
   (`domSetCNF_treeRes_exp_lb`, `domSetCNF_exp_treeRes_lb`),
6. Unconditional Atserias–Dalmau linear `DAGRes` narrow-width lower bounds on `domSetCNF`
   (`domSetCNF_dagRes_narrowWidth_lb`, `domSetCNF_exp_dagRes_width_lb`), and
7. Bundled Ramsey weak-system lower bounds (`ramsey_weak_systems_lb_bundle`). -/
theorem implicit_compression_and_weak_lb_pillar :
    (∀ {n : Nat} (E : ExpTournament n) (D : List (Fin (2 ^ n))),
      ((domCertCNF E D).Unsatisfiable ↔ IsDominatingSet E.toTournament D) ∧
      cnfSize (domCertCNF E D) ≤ 12 * (D.length * (2 * E.size + 48 * n + 61)) + 2) ∧
    (∀ {n : Nat}, 1 ≤ n →
      ∃ (c : SuccinctDomSetCert erSystem (kingExpTournament n)),
        c.domSet = [⟨0, Nat.two_pow_pos n⟩] ∧
        c.cert.size ≤ 14 * n + 8 ∧
        ∃ ρ : ImplicitProof resFormat erSystem .tree (domCertCNF (kingExpTournament n) c.domSet),
          (unfoldGens ρ.gens).Valid resFormat (domCertCNF (kingExpTournament n) c.domSet) ∧
          2 ^ n ≤ Fintype.card (Fin (ρ.L + 1) × (Fin ρ.k → Bool)) ∧
          ρ.size ≤ 300000 * (n + 2) ^ 2) ∧
    (∃ C D : Nat, ∀ k N : Nat, 2 ≤ k → 4 ^ k ≤ N →
      (∃ ρ : ImplicitProof resFormat erSystem .tree (diagRamseyCNF k N),
        ρ.k = ramseyNumVars N ∧ ρ.L = ramseyNumVars N ∧
        Fintype.card (Fin (ρ.L + 1) × (Fin ρ.k → Bool)) =
          (ramseyNumVars N + 1) * 2 ^ (ramseyNumVars N) ∧
        ρ.size ≤ C * ((diagRamseyCNF k N).length + 2) ^ D) ∧
      (∃ π : (iTreeResSystem efSystem).Proof (diagRamseyCNF k N),
        (iTreeResSystem efSystem).size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D) ∧
      (∃ π : (iResSystem efSystem).Proof (diagRamseyCNF k N),
        (iResSystem efSystem).size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D) ∧
      (∃ π : iEFSystem.Proof (diagRamseyCNF k N),
        iEFSystem.size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D)) ∧
    ((PSimulates (iTreeResSystem efSystem) pkFregeSystem ∧
      PSimulates (iResSystem efSystem) pkFregeSystem ∧
      PSimulates iEFSystem pkFregeSystem) ∧
     (∀ (P : LocalFormat) (Q : CNFProofSystem) (shape : Shape) (S : CNFProofSystem),
       LocalReflection P Q shape S → PSimulates (implicitSystem P Q shape) S)) ∧
    (∀ (P : LocalFormat) (Q : CNFProofSystem) (shape : Shape) (S : CNFProofSystem),
      LocalReflection P Q shape S → ∀ g : PCGen,
        IsIterable (implicitSystem P Q shape) g → IsIterable S g) ∧
    (∀ (N k : Nat) (t : TreeResProof (domSetCNF N k)),
      2 ^ ((N - k) / max k 1) ≤ t.tree.leaves ∧ 2 ^ ((N - k) / max k 1) ≤ t.tree.size) ∧
    (∀ {n : Nat}, 1 ≤ n →
      (domSetCNF (2 ^ n) n).Unsatisfiable ∧
      ∀ t : TreeResProof (domSetCNF (2 ^ n) n), 2 ^ ((2 ^ n - n) / n) ≤ t.tree.size) ∧
    (∀ {N k w : Nat}, w + 1 < N →
      ¬ HasNarrowWidthRefutation (domSetCNF N k) w ∧
      ∀ π : DAGResProof (domSetCNF N k), w < narrowWidth π ∧ w < π.width) ∧
    (∀ {n : Nat}, 1 ≤ n →
      (domSetCNF (2 ^ n) n).Unsatisfiable ∧
      ∀ π : DAGResProof (domSetCNF (2 ^ n) n), 2 ^ n - 1 ≤ narrowWidth π ∧ 2 ^ n - 1 ≤ π.width) ∧
    ((let E := 5 ^ 6
      ∀ K : Nat, 8 * E ≤ K →
        (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
        (∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
          2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (13 * K ^ 2) * π.size) ∧
        (∀ t : TreeResProof (diagRamseyCNF K (diagRamseyNumber K)),
          2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (13 * K ^ 2) * t.tree.size)) ∧
     (∀ C D : Nat, ∃ K : Nat, 4 ≤ K ∧
       (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
       ∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
         C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.size) ∧
     (∀ d C D : Nat, ∃ K : Nat, 4 ≤ K ∧
       (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
       ∀ π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d,
         C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.symbolSize)) :=
  ⟨fun E D => ⟨domCertCNF_unsat_iff_isDominatingSet E D, domCertCNF_size_le E D⟩,
   fun hn => kingExpTournament_implicit_cert hn,
   implicit_proves_diagRamsey_poly,
   strong_to_implicit_reduction,
   fun _ _ _ _ hrefl g hiter => strong_iterability_from_implicit_iterability hrefl g hiter,
   domSetCNF_treeRes_exp_lb,
   fun hn => domSetCNF_exp_treeRes_lb hn,
   fun hw => domSetCNF_dagRes_narrowWidth_lb hw,
   fun hn => domSetCNF_exp_dagRes_width_lb hn,
   ⟨ramsey_weak_systems_lb_bundle.1, ramsey_weak_systems_lb_bundle.2.2.1,
    ramsey_weak_systems_lb_bundle.2.2.2⟩⟩

/-! ## Section 4: Pillar IV — Published Proof-Complexity Context & Grand Synthesis -/

/-- **Pillar IV (`proof_complexity_context_pillar`):**
Embeds the structured-PHP suite alongside the published implicit-proof lattice
(`krajicek_implicit_proofs_grand_atlas`, `krajicek_php_exponential_compression`), the
proof-complexity-generator synthesis (`proof_complexity_generators_synthesis`), and the
unconditional weak-pigeonhole resolution atlas (`weak_pigeonhole_resolution_atlas`). -/
theorem proof_complexity_context_pillar :
    ((PSimulates (iTreeResSystem efSystem) treeResSystem ∧
      ¬ PSimulates treeResSystem (iTreeResSystem efSystem)) ∧
     (PSimulates (iResSystem efSystem) dagResSystem ∧
      ¬ PSimulates dagResSystem (iResSystem efSystem)) ∧
     (PSimulates iEFSystem dagResSystem ∧ ¬ PSimulates dagResSystem iEFSystem)) ∧
    (∃ C K : Nat, ∀ n : Nat,
      ∃ ρ : ImplicitProof resFormat erSystem .tree (phpCNF n),
        ρ.k = (n + 1) * n ∧ ρ.L = (n + 1) * n ∧
        Fintype.card (Fin (ρ.L + 1) × (Fin ρ.k → Bool)) = ((n + 1) * n + 1) * 2 ^ ((n + 1) * n) ∧
        ρ.size ≤ 2 * ((n + 1) * n) + 1 +
          ((n + 1) * n + 1) * (4 * ((n + 1) * n) +
            (C * (n + 2) ^ K + 5 * (4 * (n + 2) ^ 3) + 1))) ∧
    ((∀ (G : MultiOutputCircuit) (St : Student) (k : Nat),
        (gameCNF (k * blockWidth G St) G St k).Unsatisfiable ↔
          KPTWins G k (St.strategy G.inLen G.outputs.length)) ∧
     (∀ (P : CNFProofSystem) (g : PCGen), IterHardFor P g → HardFor P g) ∧
     (∀ (P : CNFProofSystem) (g : PCGen), HardFor P g → ¬ PolyBoundedSystem P)) ∧
    ((∀ (m n : Nat), (∀ t : TreeResProof (wphpCNF m n), 2 ^ n ≤ t.tree.size) ∧
        (∀ t : TreeResProof (fwphpCNF m n), 2 ^ n ≤ t.tree.size)) ∧
     (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
       ∀ π : DAGResProof (wphpCNF m n), 2 ^ natRoot 2 n < 55 * (n + 1) ^ 4 * π.size)) := by
  have himp := krajicek_implicit_proofs_grand_atlas
  have hphp := krajicek_php_exponential_compression
  have hgen := proof_complexity_generators_synthesis
  have hwphp := weak_pigeonhole_resolution_atlas
  exact ⟨⟨himp.2.2.2.1, himp.2.2.2.2.1, himp.2.2.2.2.2.2.2.2.2.1⟩,
    hphp.1,
    ⟨hgen.2.2.2.2.1, hgen.2.2.2.2.2.2.2.1, hgen.2.2.2.2.2.1⟩,
    ⟨hwphp.1, hwphp.2.2.2.1⟩⟩

/-- **Grand Atlas of Krajíček's Structured Pigeonhole Principle & Hard Tautologies
(`krajicek_structured_php_grand_atlas`):**
Unified conjunction of all four pillars:
1. Combinatorial principles (`tournament_domset_exists`, `ramsey_homog_exists`,
   `erdos_paradoxical_tournament_exists`) and propositional CNF phase transition;
2. Relational/circuit pullback reductions (`WPHP → Ramsey`, `dWPHP → DomSet`,
   `WPHP → LinearOrder`), binary-tree KPT Student–Teacher games, generator iterability, and
   conditional `DomSet` hardness (`hard_domset_of_iterable_map`);
3. Implicit proof compression (`domCertCNF`, `kingExpTournament_implicit_cert`,
   `implicit_proves_diagRamsey_poly`), strong-to-implicit reductions and iterability transfer, and
   unconditional exponential `TreeRes` and linear `DAGRes` narrow-width lower bounds on `domSetCNF`
   and `diagRamseyCNF`;
4. Published implicit-proof, proof-complexity-generator, and weak-pigeonhole resolution context. -/
theorem krajicek_structured_php_grand_atlas :
    ((∀ {n : Nat}, 1 ≤ n → ∀ {T : Fin (2 ^ n) → Fin (2 ^ n) → Bool}, IsTournament T →
        ∃ D : List (Fin (2 ^ n)), D.Nodup ∧ D.length ≤ n ∧ IsDominatingSet T D) ∧
     (∀ (m : Nat) {G : Fin (4 ^ m) → Fin (4 ^ m) → Bool}, IsIrrefl G → IsSymm G →
        ∃ (c : Bool) (S : List (Fin (4 ^ m))),
          S.length = m + 1 ∧ S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G u v = c) ∧
     (∀ {n : Nat}, 1 ≤ n → (domSetCNF (2 ^ n) n).Unsatisfiable) ∧
     (∀ {k M : Nat}, 1 ≤ k → paradoxThreshold k ≤ M →
        ∃ a : Assignment (domSetNumVars M k), (domSetCNF M k).eval a = true) ∧
     (∀ m : Nat, (ramseyExpCNF m).Unsatisfiable)) ∧
    ((∀ {n m : Nat} (g : CircuitPullbackMap n m) (R : ExpStruct m) (u v : Fin (2 ^ n)),
        (circuitPullbackStruct g R).evalRel u v = R.evalRel (g.evalFin u) (g.evalFin v)) ∧
     (∀ {n m : Nat}, 1 ≤ n → 3 * n + 4 ≤ m →
        ∃ T : Fin (2 ^ m) → Fin (2 ^ m) → Bool,
          IsTournament T ∧
          ∀ g : (Fin n → Bool) → (Fin m → Bool),
            let gf : Fin (2 ^ n) → Fin (2 ^ m) := fun u => bitsToVertex m (g (vertexBits n u))
            (∃ D : List (Fin (2 ^ n)), D.Nodup ∧ D.length ≤ n ∧
              IsDominatingSet (pullbackTournament T gf) D) ∧
            ∀ D : List (Fin (2 ^ n)), D.length ≤ n → IsDominatingSet (pullbackTournament T gf) D →
              ∃ b : Fin m → Bool, ∀ x : Fin n → Bool, g x ≠ b) ∧
     (∀ (G : MultiOutputCircuit) (n : Nat), G.inLen = n → G.outputs.length = 2 * n →
        ∀ (d : Nat) {b : Word}, b.length = 2 ^ d * n →
          ((treeIterTauCNF G n b d).Unsatisfiable ↔
            ∀ x : Word, x.length = n → treeIterMap G n d x ≠ b)) ∧
     (∀ {P : CNFProofSystem} {g : PCGen}
        {T : ∀ n, RelStruct (2 ^ (g.circ n).outputs.length)},
        IsIterable P g → DomSetIterSimulation P g T →
        ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n →
          ∀ π : P.Proof (domSetGenCNF (g.circ n) (T n)),
            c * (g.tauSize n + 1) ^ d < P.size π)) ∧
    ((∀ {n : Nat}, 1 ≤ n →
        ∃ (c : SuccinctDomSetCert erSystem (kingExpTournament n)),
          c.domSet = [⟨0, Nat.two_pow_pos n⟩] ∧
          c.cert.size ≤ 14 * n + 8 ∧
          ∃ ρ : ImplicitProof resFormat erSystem .tree (domCertCNF (kingExpTournament n) c.domSet),
            (unfoldGens ρ.gens).Valid resFormat (domCertCNF (kingExpTournament n) c.domSet) ∧
            2 ^ n ≤ Fintype.card (Fin (ρ.L + 1) × (Fin ρ.k → Bool)) ∧
            ρ.size ≤ 300000 * (n + 2) ^ 2) ∧
     (∃ C D : Nat, ∀ k N : Nat, 2 ≤ k → 4 ^ k ≤ N →
        (∃ π : (iTreeResSystem efSystem).Proof (diagRamseyCNF k N),
          (iTreeResSystem efSystem).size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D) ∧
        (∃ π : iEFSystem.Proof (diagRamseyCNF k N),
          iEFSystem.size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D)) ∧
     (∀ {n : Nat}, 1 ≤ n →
        (domSetCNF (2 ^ n) n).Unsatisfiable ∧
        ∀ t : TreeResProof (domSetCNF (2 ^ n) n), 2 ^ ((2 ^ n - n) / n) ≤ t.tree.size) ∧
     (∀ {n : Nat}, 1 ≤ n →
        (domSetCNF (2 ^ n) n).Unsatisfiable ∧
        ∀ π : DAGResProof (domSetCNF (2 ^ n) n), 2 ^ n - 1 ≤ narrowWidth π ∧ 2 ^ n - 1 ≤ π.width)) ∧
    ((PSimulates iEFSystem dagResSystem ∧ ¬ PSimulates dagResSystem iEFSystem) ∧
     (∀ (P : CNFProofSystem) (g : PCGen), IterHardFor P g → HardFor P g) ∧
     (∀ (m n : Nat), (∀ t : TreeResProof (wphpCNF m n), 2 ^ n ≤ t.tree.size) ∧
        (∀ t : TreeResProof (fwphpCNF m n), 2 ^ n ≤ t.tree.size))) := by
  have p1 := structured_php_combinatorial_pillar
  have p2 := pullback_and_iterability_pillar
  have p3 := implicit_compression_and_weak_lb_pillar
  have p4 := proof_complexity_context_pillar
  refine ⟨⟨p1.1, p1.2.2.1, p1.2.2.2.2.1, p1.2.2.2.2.2.1, p1.2.2.2.2.2.2.2⟩,
    ⟨p2.2.1, p2.2.2.2.2.1, p2.2.2.2.2.2.2.1, p2.2.2.2.2.2.2.2⟩,
    ⟨p3.2.1, ?_, p3.2.2.2.2.2.2.1, p3.2.2.2.2.2.2.2.2.1⟩,
    ⟨p4.1.2.2, p4.2.2.1.2.1, p4.2.2.2.1⟩⟩
  obtain ⟨C, D, hU⟩ := p3.2.2.1
  exact ⟨C, D, fun k N hk hN => let h := hU k N hk hN; ⟨h.2.1, h.2.2.2⟩⟩

end PNP.StructuredPHPAndHardTautologiesAtlas

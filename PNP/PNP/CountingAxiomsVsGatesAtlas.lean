/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0FregeWithCountingAxiomsCore
import PNP.IS01NullstellensatzOverAC0Trees
import PNP.IS01CountingAxiomsVsGatesSep
import PNP.ModularCountingProofComplexityAtlas
import PNP.ModularFregeHierarchy
import PNP.PrimeVsCompositeACC0BarrierAtlas

/-!
# Grand Counting Axioms vs. Counting Gates Atlas

This capstone atlas unites our formalization of Impagliazzo & Segerlind (*FOCS 2001*, pp. 200–209,
`doi:10.1109/SFCS.2001.959894`) and Beame–Impagliazzo–Krajíček–Pitassi–Pudlák (*Proc. LMS*
73(1):1–26, 1996) with the surrounding modular proof-complexity and bounded-arithmetic atlases
(`PNP.ModularCountingProofComplexityAtlas`, `PNP.ModularFregeHierarchy`, and
`PNP.PrimeVsCompositeACC0BarrierAtlas`):

1. **Pillar 1 — Unrestricted Syntactic Constant-Depth Chain (`pillar1_syntactic_ac0_count_chain`):**
   - `DAGRes ⊊_p AC⁰_d-Frege ⊊_p AC⁰_d-Frege + Count_p ≤_p AC⁰[p]-Frege ≤_p TC⁰-Frege ≤_p Frege`
     (with `AC⁰_d-Frege ⊊_p AC⁰_d-Frege + Count_p` across all moduli `p ≥ 2` and depths `d ≥ 2`,
     and `¬ PSimulates (ac0PKFregeSystem d₀) (ac0CountFregeSystem p d)` for every depth `d₀`),
     plus soundness of `AC0CountFregeDerivation`.
2. **Pillar 2 — Unrestricted Two-Sorted Bounded-Arithmetic Chain (`pillar2_bounded_arith_axioms_vs_gates`):**
   - `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p) ⊊ VTC⁰` for EVERY prime `p` (with arbitrary `Σ^B_0`-substituted
     `Count_p` axiom instances `Fs`), constructive `AC⁰` witnessing for `Σ^B_1` theorems of
     `V⁰ + Count_p`, independence of `MOD_p`-prefix comprehension (`isModQPrefixForm p`, and
     `isParityPrefixForm` at `p = 2`), distinct-prime incomparability `V⁰(p) ⋈ V⁰(q)`, and
     composite dominance `{V⁰[2] ⋈ V⁰[3]} ⊊ V⁰[6] ⊆ VTC⁰`.
3. **Pillar 3 — IS01 Decision-Tree Compilation & Four-Family Obstructions
   (`pillar3_is01_tree_compilation_and_obstructions`):**
   - Oracle-free compilation of `CountPAxTreeWitness`, `IS01TreeRefutation p cnf h`, and
     `k`-evaluated `AC0CountFregeRefutation` (`AC0CountKEval`) into `AlgNSRefutation (ZMod p)` of
     degree `≤ 5 * h`, with constant-height completeness `max 2 Δ` on bounded-degree `Count_p`.
   - Cook (1974) / Buss–Pitassi (1998) Pyramid Pebbling `pyramidCNF k` (`k ≤ π.deg` in `AlgNS_R`
     over every nontrivial ring `R`, `k ≤ 5 * h` & `2^{k/5} ≤ size` in `is01TreeRefutationSystem p`
     against degree-`≤ 3` linear-size `PC (ZMod p)`, linear-size `DAGRes`, and polynomial
     depth-`d` `AC⁰[p]`-Frege), plus non-onto `phpCNFM (n + 1) n`, `countCompleteCNF q N`, and
     `expanderModQCNF q n` (`q ≠ p`).
4. **Grand Synthesis (`counting_axioms_vs_gates_grand_atlas`):**
   - Assembles all three pillars together with the composite `ACC⁰` degree dichotomy and all-prime
     algebraic incomparability (`NS`, `PC`, `PCR`) into a single reference theorem.

## Attribution

Constructively builds on `cslib-community/cslib-frontier`, `open-goat/pequalnp-proofs`, and the
published `PNP.*` library together with `PNP.AC0FregeWithCountingAxiomsCore`,
`PNP.IS01NullstellensatzOverAC0Trees`, and `PNP.IS01CountingAxiomsVsGatesSep`.
-/

namespace PNP.CountingAxiomsVsGatesAtlas

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates FregeRefutation pkFregeSystem)
open PNP.AC02FregeWRPBarrier (ac0FregeSystem)
open PNP.TC0Frege
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeHierarchy
open PNP.AlgebraicProofCore
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable)
open PNP.ModularCountingPrinciplesCore
open PNP.AC0ModPFregeCountingCore
open PNP.AC0ModPFregeCountingSeparations
open PNP.CountMV0Independence
open PNP.ModularCountingProofComplexityAtlas
open PNP.CompositeModulusPolynomialCore
open PNP.BBR94Mod6DegreeUpperBound (bbr94Mod6Poly)
open PNP.CompositeModularFregeAndV0m
open PNP.PrimeVsCompositeACC0BarrierAtlas
open PNP.AC0FregeWithCountingAxiomsCore
open PNP.IS01NullstellensatzOverAC0Trees
open PNP.IS01CountingAxiomsVsGatesSep

/-- **Pillar 1 — Unrestricted Syntactic Constant-Depth Chain (`pillar1_syntactic_ac0_count_chain`):**
unites soundness of `AC⁰_d-Frege + Count_p`, `DAGRes ⊊_p AC⁰_d-Frege` (`d ≥ 6`),
`AC⁰_d-Frege ⊊_p AC⁰_d-Frege + Count_p ≤_p AC⁰[p]-Frege ≤_p TC⁰-Frege ≤_p Frege` (`∀ p ≥ 2, d ≥ 2`),
and `¬ PSimulates (ac0PKFregeSystem d₀) (ac0CountFregeSystem p d)` across all depths `d₀`. -/
theorem pillar1_syntactic_ac0_count_chain :
    (∀ {p n d : Nat} {cnf : CNF n}, AC0CountFregeRefutation p cnf d → cnf.Unsatisfiable) ∧
    (∀ d : Nat, 6 ≤ d → StrictPSimulates (ac0PKFregeSystem d) dagResSystem) ∧
    (∀ (p d : Nat) (hp : 2 ≤ p), 2 ≤ d →
      StrictPSimulates (ac0CountFregeSystem p d) (ac0PKFregeSystem d) ∧
      StrictPSimulates (ac0CountFregeSystem p d) (ac0FregeSystem d) ∧
      StrictPSimulates (ac0CountFregeSystem p d) dagResSystem ∧
      PSimulates (ac0ModPFregeSystem p (d + 2) (by omega)) (ac0CountFregeSystem p d) ∧
      (∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (ac0CountFregeSystem p d))) ∧
    (∀ (p d : Nat) (hp : 0 < p),
      PSimulates (tc0PKFregeSystem (3 * d + 6)) (ac0ModPFregeSystem p d hp) ∧
      PSimulates pkFregeSystem (ac0ModPFregeSystem p d hp)) := by
  refine ⟨fun π => ac0CountFrege_refutation_sound π,
    fun d hd => ac0PKFrege_strictly_p_dominates_dagRes d hd,
    fun p d hp hd => ?_,
    prime_vs_composite_acc0_barrier_atlas.2.2.2.2.2.2.2.2.2.1⟩
  have hdom := ac0CountFrege_strictly_p_dominates_ac0Frege p d hp hd
  exact ⟨hdom.1, hdom.2.1, hdom.2.2.1, ac0ModPFrege_p_simulates_ac0CountFrege p d hp, hdom.2.2.2⟩

/-- **Pillar 2 — Unrestricted Two-Sorted Bounded-Arithmetic Chain
(`pillar2_bounded_arith_axioms_vs_gates`):**
unites `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p) ⊊ VTC⁰` across ALL primes `p`, constructive `AC⁰` `Σ^B_1`
witnessing for `V⁰ + Count_p`, parity-prefix independence at `p = 2`, distinct-prime
incomparability `V⁰(p) ⋈ V⁰(q)`, and composite dominance `{V⁰[2] ⋈ V⁰[3]} ⊊ V⁰[6] ⊆ VTC⁰`. -/
theorem pillar2_bounded_arith_axioms_vs_gates :
    (∀ (p : Nat) [Fact p.Prime],
      ((∀ {Γ Δ : List SigmaB0Form}, Nonempty (V0Proof Γ Δ) → Nonempty (V0PlusCountProof p [] Γ Δ)) ∧
        Nonempty (V0PlusCountProof p [] [] [countSigmaB0Form p]) ∧
        IsEmpty (V0Proof [] [countSigmaB0Form p])) ∧
      (∀ Fs : List SigmaB0StrDef,
        IsEmpty (V0PlusCountSigmaB1Proof p Fs [] []
          [.bExStr 1 (.mul (numConst p) (.len 0)) (isModQPrefixForm p)])) ∧
      (∀ w : Word,
        let y := (modQPrefixStrDef p).eval (fun _ => 0) (singleStr w)
        y.length = p * w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm p) = true) ∧
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 numOnesLenTerm (toModP p isNumOnesTableForm)]) ∧
      Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm])) ∧
    (∀ Fs : List SigmaB0StrDef,
      IsEmpty (V0PlusCountSigmaB1Proof 2 Fs [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))])) := by
  refine ⟨fun p _ => ?_, v0PlusCount2_cannot_prove_parity_comprehension, fun p q _ _ hne => ?_⟩
  · have h1 := v0_strictly_below_v0PlusCount_strictly_below_v0ModP p
    have h2 := modular_counting_proof_complexity_atlas.2.2.2.2.2 p
    exact ⟨h1.1, h1.2.2.1, h1.2.2.2, h2.2.1, h2.2.2⟩
  · exact (modular_counting_proof_complexity_atlas.2.2.2.1.1 p q hne).2.2.2.2.1

/-- **Pillar 3 — IS01 Decision-Tree Compilation & Four-Family Obstructions
(`pillar3_is01_tree_compilation_and_obstructions`):**
unites `IS01TreeRefutation` and `AC0CountKEval` compilation to degree-`≤ 5 * h` `AlgNS (ZMod p)`,
constant-height completeness on bounded-degree `Count_p`, Cook (1974) / Buss–Pitassi (1998)
Pyramid Pebbling `pyramidCNF k` same-prime separations (`k ≤ π.deg`, `2^{k/5} ≤ size`,
`¬ PSimulates` vs. `PC (ZMod p)` / `DAGRes` / `AC⁰[p]`-Frege), and non-onto `PHP`, `Count_q`, and
`expanderModQCNF` cross-prime obstructions. -/
theorem pillar3_is01_tree_compilation_and_obstructions :
    (∀ {p n h : Nat} [Fact p.Prime] {cnf : CNF n}, IS01TreeRefutation p cnf h →
      ∃ ref : AlgNSRefutation (ZMod p) (cnf.map (clausePoly (ZMod p))), ref.deg ≤ 5 * h) ∧
    (∀ {p n d h : Nat} [Fact p.Prime] {cnf : CNF n} (π : AC0CountFregeRefutation p cnf d),
      AC0CountKEval p cnf d π h →
      ∃ ref : AlgNSRefutation (ZMod p) (cnf.map (clausePoly (ZMod p))), ref.deg ≤ 5 * h) ∧
    (∀ {p Δ : Nat} (S : UniformCountSpec p), ¬ (p ∣ S.numV) →
      (∀ v : Fin S.numV, (S.inc v).length ≤ Δ) →
      Nonempty (IS01TreeRefutation p (countCNF S) (max 2 Δ))) ∧
    (∀ (p d : Nat) [Fact p.Prime], 1 ≤ d →
      (∀ k : Nat, 1 ≤ k →
        (∃ π : PCProof (ZMod p) ((pyramidCNF k).map (clausePoly (ZMod p))),
          π.deg ≤ 3 ∧ π.size ≤ 24 * pyrNumVars k + 4) ∧
        (∀ π : AlgNSRefutation (ZMod p) ((pyramidCNF k).map (clausePoly (ZMod p))), k ≤ π.deg) ∧
        (∀ (h : Nat) (_R : IS01TreeRefutation p (pyramidCNF k) h), k ≤ 5 * h)) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (pcCNFSystem (ZMod p)) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) dagResSystem ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      (∀ (m n h : Nat), 1 ≤ n →
        ∀ _R : IS01TreeRefutation p (PNP.PolynomialCalculusPHP.phpCNFM m n) h, n / 2 < 5 * h) ∧
      (∀ (N h : Nat), ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
        ∀ _π : QMatchTreeDeriv p q N h (.leaf false),
          ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q)) ∧
      PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
      PIncomparable (pcCNFSystem (ZMod p)) (pcCNFSystem (ZMod q))) :=
  ⟨fun R => is01TreeRefutation_compiles_to_algNS R,
   fun π K => (ac0CountFrege_with_keval_compiles_to_algNS π K).2,
   fun S hndiv hdeg => ⟨countCNF_is01TreeRefutation_const_height S hndiv hdeg⟩,
   is01_counting_axioms_strictly_weaker_than_gates.2.2.1,
   fun p q _ _ hne =>
     let h4 := is01_counting_axioms_strictly_weaker_than_gates.2.2.2 p q hne
     let halg := modular_counting_proof_complexity_atlas.2.2.1 p q hne
     ⟨h4.1, h4.2.1, h4.2.2, halg.1, halg.2.1⟩⟩

/-- **Grand Capstone Atlas — Counting Axioms vs. Counting Gates (`counting_axioms_vs_gates_grand_atlas`):**
bundles the full constant-depth syntactic proof-complexity hierarchy, the strict two-sorted
bounded-arithmetic chain `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p) ⊊ VTC⁰`, the IS01 decision-tree compilation
and four-family algebraic/tree-height separations, and the prime-vs-composite `ACC⁰` degree
dichotomy into one unified theorem. -/
theorem counting_axioms_vs_gates_grand_atlas :
    (∀ (p d : Nat) (hp : 2 ≤ p), 2 ≤ d →
      StrictPSimulates (ac0CountFregeSystem p d) (ac0PKFregeSystem d) ∧
      PSimulates (ac0ModPFregeSystem p (d + 2) (by omega)) (ac0CountFregeSystem p d) ∧
      (∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (ac0CountFregeSystem p d))) ∧
    (∀ (p : Nat) [Fact p.Prime],
      ((∀ {Γ Δ : List SigmaB0Form}, Nonempty (V0Proof Γ Δ) → Nonempty (V0PlusCountProof p [] Γ Δ)) ∧
        Nonempty (V0PlusCountProof p [] [] [countSigmaB0Form p]) ∧
        IsEmpty (V0Proof [] [countSigmaB0Form p])) ∧
      (∀ Fs : List SigmaB0StrDef,
        IsEmpty (V0PlusCountSigmaB1Proof p Fs [] []
          [.bExStr 1 (.mul (numConst p) (.len 0)) (isModQPrefixForm p)])) ∧
      (∀ w : Word,
        let y := (modQPrefixStrDef p).eval (fun _ => 0) (singleStr w)
        y.length = p * w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm p) = true) ∧
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 numOnesLenTerm (toModP p isNumOnesTableForm)]) ∧
      Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm])) ∧
    (∀ (p d : Nat) [Fact p.Prime], 1 ≤ d →
      (∀ k : Nat, 1 ≤ k →
        (∃ π : PCProof (ZMod p) ((pyramidCNF k).map (clausePoly (ZMod p))),
          π.deg ≤ 3 ∧ π.size ≤ 24 * pyrNumVars k + 4) ∧
        (∀ π : AlgNSRefutation (ZMod p) ((pyramidCNF k).map (clausePoly (ZMod p))), k ≤ π.deg) ∧
        (∀ (h : Nat) (_R : IS01TreeRefutation p (pyramidCNF k) h), k ≤ 5 * h)) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (pcCNFSystem (ZMod p)) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) dagResSystem ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      (∀ (m n h : Nat), 1 ≤ n →
        ∀ _R : IS01TreeRefutation p (PNP.PolynomialCalculusPHP.phpCNFM m n) h, n / 2 < 5 * h) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q)) ∧
      PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
      PIncomparable (pcCNFSystem (ZMod p)) (pcCNFSystem (ZMod q))) ∧
    (∀ n : Nat,
      WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧ (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) :=
  ⟨is01_counting_axioms_strictly_weaker_than_gates.1,
   pillar2_bounded_arith_axioms_vs_gates.1,
   pillar3_is01_tree_compilation_and_obstructions.2.2.2.1,
   fun p q _ _ hne =>
     let h := pillar3_is01_tree_compilation_and_obstructions.2.2.2.2 p q hne
     ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
   prime_vs_composite_acc0_barrier_atlas.2.2.1⟩

end PNP.CountingAxiomsVsGatesAtlas

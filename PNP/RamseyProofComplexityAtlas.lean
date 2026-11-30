/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PropositionalRamseyCore
import PNP.RamseyFregeUpperBounds
import PNP.RamseyResolutionAndFregeBounds
import PNP.RamseyBoundedArithAndTFNP
import PNP.StockmeyerApproxSharpNPAndAtlas

/-!
# Grand Ramsey Proof-Complexity, Bounded-Arithmetic, & `TFNP` Atlas

This module synthesizes the complete propositional proof-complexity, bounded-arithmetic, and
`TFNP` landscape of Ramsey's theorem across `PNP.PropositionalRamseyCore`,
`PNP.RamseyFregeUpperBounds`, `PNP.RamseyResolutionAndFregeBounds`,
`PNP.RamseyBoundedArithAndTFNP`, `PNP.WeakPigeonholeTFNPSubclasses`, and
`PNP.StockmeyerApproxSharpNPAndAtlas`:

1. **Pillar I — Propositional Ramsey Phase Transition & Scaling Dichotomy
   (`ramsey_phase_transition_atlas`):**
   - Contrasts the fixed-parameter polynomial CNF regime (`ramseyCNF_poly_regime_bound`,
     `≤ N ^ s + N ^ t` clauses of constant width) with the logarithmic diagonal quasi-polynomial
     regime (`diagRamseyCNF_quasipoly_regime_bounds`, `2 * 2 ^ (k ^ 2) ≤ |CNF| ≤ 2 * 2 ^ (2 * k ^ 2)`
     at `N = 4 ^ k`).
   - Unites the Erdős–Szekeres (1935) combinatorial unsatisfiability upper bound
     (`erdos_szekeres_ramsey_unsat`, `diagRamseyCNF_unsat_four_pow`), the Erdős (1947) pure
     finite-counting exponential satisfiability lower bound (`erdos_ramsey_sat_below_exp`,
     `erdos_ramsey_sat_two_pow_half`), constructive off-diagonal Turán colorings
     (`turan_off_diagonal_ramsey_sat`), exact `R(3, 3) = 6` (`ramsey_three_three_exact`), and the
     computable exact Ramsey threshold (`ramseyNumber_spec`, `diagRamseyNumber_bounds`).
2. **Pillar II — Lexicographic-Product Blow-Up & Polynomial-Size `TC⁰`-Frege / `Frege` Refutations
   (`ramsey_lexProd_and_frege_upper_bounds_atlas`):**
   - Captures `G₁ ×_lex G₂` preservation of Ramsey-freeness (`lexProd_ramsey_free`,
     `lexProd_diagRamsey_sat`) and strict supermultiplicativity (`ramseyNumber_mul_supermult`,
     `diagRamseyNumber_sq_gt`).
   - Packages Krishnamurthy (1985) / Pudlák (1991) neighborhood-pigeonhole refutations compiling
     into polynomial-in-`|CNF|` depth-`2` `TC⁰`-Frege (`tc0Frege_proves_diagRamsey_poly`) and
     unrestricted `Frege` (`frege_proves_diagRamsey_poly`) refutations of `diagRamseyCNF k N` for
     all `N ≥ 4 ^ k`.
3. **Pillar III — Pudlák (*IPL* 2012) `PHP`/`WPHP` Pullback & Exponential / Super-Polynomial
   `DAGRes` & `AC⁰`-Frege Lower Bounds (`ramsey_pudlak_pullback_and_lower_bounds_atlas`):**
   - Packages bounded-depth `AC⁰`-Frege and `DAGRes` pullbacks from `ramseyCNF` / `diagRamseyCNF`
     to `weakPhpCNF` and `phpCNF` (`ac0Frege_ramsey_to_weakPhp`,
     `lexProd_diagRamsey_weakPhp_pullback`, `ac0Frege_ramsey_to_php`,
     `dagRes_ramsey_to_ac0Frege_php`).
   - Unites doubly-exponential-in-`K` and super-polynomial-in-`|CNF|` lower bounds on general
     `DAGResProof` (`dagRes_diagRamsey_pudlak_lb`, `dagRes_diagRamsey_superpoly_in_cnfSize`) and
     constant-depth `AC⁰`-Frege (`ac0Frege_diagRamsey_exp_lb`,
     `ac0Frege_diagRamsey_superpoly_in_cnfSize`), establishing the unconditional separation from
     depth-`2` `TC⁰`-Frege and `Frege` (`ramsey_resolution_vs_frege_separation`).
4. **Pillar IV — Bounded-Arithmetic Provability, `WPHP ↔ RAMSEY`, & Black-Box `RAMSEY ⊈ PLS`
   (`ramsey_tfnp_and_bounded_arith_atlas`):**
   - Unites succinct-circuit `RAMSEY` and white-box query `RAMSEY` totality
     (`succinctRamsey_total`, `queryRamsey_total`), Krajíček (*JSL* 2005) structured `WPHP`
     pullback collision extraction (`wphp_reduces_to_queryRamsey`,
     `erdos_wphp_collision_via_ramsey`, `wphp_reduces_to_succinctRamsey`,
     `pv1_ramsey_extracts_wphp_collision`), bounded-arithmetic witnessing across `PV1RamseyInstance`,
     `RamseyAvoidanceBridge` (`sWPHP` ↔ `PWPP` ↔ `LossyCode` ≤ `PPP`, ≤ `PPLS`),
     `T¹₂ + WPHP(PV₁)`, `APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))` (`apc2_proves_ramsey`), `T²₂` / `S³₂`,
     relativized `APC₁(α) ⊊ APC₂(α)` (`apc1Alpha_strictly_below_apc2Alpha`), and unconditional
     exponential black-box decision-tree and `PLS` separations (`queryRamsey_decision_tree_exp_lb`,
     `queryRamsey_not_reducible_to_pls`).
5. **Master Synthesis (`ramsey_proof_complexity_and_tfnp_atlas`):**
   - Joins all four pillars into a single unified theorem.

## References

- Paul Erdős and George Szekeres, *A combinatorial problem in geometry*, Compositio Mathematica
  2:463–470, 1935.
- Paul Erdős, *Some remarks on the theory of graphs*, Bull. Amer. Math. Soc. 53:292–294, 1947.
- Balakrishnan Krishnamurthy, *Short proofs for tricky formulas*, Acta Informatica 22:253–275, 1985.
- Pavel Pudlák, *Ramsey's theorem in bounded arithmetic*, in Computer Science Logic (CSL '90),
  LNCS 533, pp. 308–317, Springer, 1991.
- Paul Beame, Stephen Cook, Jeff Edmonds, Russell Impagliazzo, and Toniann Pitassi, *The relative
  complexity of NP search problems*, Journal of Computer and System Sciences 57(1):3–19, 1998.
- Jan Krajíček, *Structured pigeonhole principle, search problems and hard tautologies*, Journal of
  Symbolic Logic 70(2):619–630, 2005.
- Pavel Pudlák, *A lower bound on the size of resolution proofs of the Ramsey theorem*, Information
  Processing Letters 112(14–15):610–611, 2012.
- Samuel R. Buss, Leszek A. Kołodziejczyk, and Neil Thapen, *Fragments of approximate counting*,
  Journal of Symbolic Logic 79(3):725–754, 2014.
- Massimo Lauria, Pavel Pudlák, Vojtěch Rödl, and Neil Thapen, *The complexity of proving that a
  graph is Ramsey*, Combinatorica 37(2):253–268, 2017.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RamseyProofComplexityAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.ParallelKtAndWeakProofBarrier
open PNP.BussFregePHP
open PNP.TC0Frege
open PNP.PropositionalRamseyCore
open PNP.RamseyFregeUpperBounds
open PNP.RamseyResolutionAndFregeBounds
open PNP.RamseyBoundedArithAndTFNP

/-! ## Section 1: Pillar I — Propositional Ramsey Phase Transition & Scaling Regimes -/

/-- **Pillar I Synthesis (`ramsey_phase_transition_atlas`):**
Unites polynomial vs. quasi-polynomial CNF scaling (`ramseyCNF_poly_regime_bound`,
`diagRamseyCNF_quasipoly_regime_bounds`), Erdős–Szekeres unsatisfiability
(`erdos_szekeres_ramsey_unsat`, `diagRamseyCNF_unsat_four_pow`), Erdős pure finite-counting
exponential satisfiability (`erdos_ramsey_sat_below_exp`, `erdos_ramsey_sat_two_pow_half`),
constructive Turán satisfiability (`turan_off_diagonal_ramsey_sat`), exact `R(3, 3) = 6`
(`ramsey_three_three_exact`), and computable `ramseyNumber` / `diagRamseyNumber` bounds. -/
theorem ramsey_phase_transition_atlas :
    (∀ s t N : Nat,
      (ramseyCNF s t N).length ≤ N ^ s + N ^ t ∧
      ∀ c ∈ ramseyCNF s t N, clauseWidth c ≤ max (Nat.choose s 2) (Nat.choose t 2)) ∧
    (∀ k : Nat,
      2 * 2 ^ (k ^ 2) ≤ (diagRamseyCNF k (4 ^ k)).length ∧
      (diagRamseyCNF k (4 ^ k)).length ≤ 2 * 2 ^ (2 * k ^ 2) ∧
      ∀ c ∈ diagRamseyCNF k (4 ^ k), clauseWidth c = Nat.choose k 2) ∧
    (∀ {s t N : Nat}, 2 ≤ s → 2 ≤ t → Nat.choose (s + t - 2) (s - 1) ≤ N →
      (ramseyCNF s t N).Unsatisfiable) ∧
    (∀ k : Nat, (diagRamseyCNF k (4 ^ k)).Unsatisfiable) ∧
    (∀ {k N : Nat}, 3 ≤ k → N ≤ 2 ^ ((k - 1) / 2) →
      2 * Nat.choose N k < 2 ^ (Nat.choose k 2) ∧
      ∃ σ : Assignment (ramseyNumVars N), (diagRamseyCNF k N).eval σ = true) ∧
    (∀ {k N : Nat}, 4 ≤ k → N ≤ 2 ^ (k / 2) →
      ∃ σ : Assignment (ramseyNumVars N), (diagRamseyCNF k N).eval σ = true) ∧
    (∀ {s t : Nat}, 2 ≤ s → 2 ≤ t →
      (ramseyCNF s t ((s - 1) * (t - 1))).eval (turanAssign s t) = true) ∧
    ((diagRamseyCNF 3 5).eval pentagonAssign = true ∧ (diagRamseyCNF 3 6).Unsatisfiable) ∧
    (∀ {k : Nat}, 4 ≤ k →
      2 ^ (k / 2) < diagRamseyNumber k ∧
      diagRamseyNumber k ≤ Nat.choose (2 * k - 2) (k - 1) ∧
      Nat.choose (2 * k - 2) (k - 1) ≤ 4 ^ (k - 1) ∧
      4 ^ (k - 1) ≤ 4 ^ k ∧
      (diagRamseyCNF k (diagRamseyNumber k)).Unsatisfiable ∧
      ∃ σ : Assignment (ramseyNumVars (diagRamseyNumber k - 1)),
        (diagRamseyCNF k (diagRamseyNumber k - 1)).eval σ = true) :=
  ⟨ramseyCNF_poly_regime_bound,
   diagRamseyCNF_quasipoly_regime_bounds,
   fun hs ht hN => erdos_szekeres_ramsey_unsat hs ht hN,
   diagRamseyCNF_unsat_four_pow,
   fun hk hN => erdos_ramsey_sat_below_exp hk hN,
   fun hk hN => erdos_ramsey_sat_two_pow_half hk hN,
   fun hs ht => turan_off_diagonal_ramsey_sat hs ht,
   ramsey_three_three_exact,
   fun hk => diagRamseyNumber_bounds hk⟩

/-! ## Section 2: Pillar II — Lexicographic Blow-Up & Polynomial `TC⁰`-Frege / `Frege` Proofs -/

/-- **Pillar II Synthesis (`ramsey_lexProd_and_frege_upper_bounds_atlas`):**
Unites `G₁ ×_lex G₂` Ramsey-freeness (`lexProd_ramsey_free`, `lexProd_diagRamsey_sat`), strict
supermultiplicativity (`ramseyNumber_mul_supermult`, `diagRamseyNumber_sq_gt`), and
Krishnamurthy–Pudlák polynomial-in-`|CNF|` depth-`2` `TC⁰`-Frege and unrestricted `Frege`
refutations of `diagRamseyCNF k N` (`tc0Frege_proves_diagRamsey_poly`,
`frege_proves_diagRamsey_poly`). -/
theorem ramsey_lexProd_and_frege_upper_bounds_atlas :
    (∀ {k m : Nat} {G : Assignment (ramseyNumVars m)}, 1 ≤ k →
      (diagRamseyCNF k m).eval G = true →
      (diagRamseyCNF (k ^ 2) (m * m)).eval (lexProdAssign G G) = true ∧
      (diagRamseyCNF (k ^ 2) (m ^ 2)).eval (lexSquareAssign G) = true) ∧
    (∀ {s₁ t₁ s₂ t₂ : Nat}, 2 ≤ s₁ → 2 ≤ t₁ → 2 ≤ s₂ → 2 ≤ t₂ →
      (ramseyNumber s₁ t₁ - 1) * (ramseyNumber s₂ t₂ - 1) <
        ramseyNumber ((s₁ - 1) * (s₂ - 1) + 1) ((t₁ - 1) * (t₂ - 1) + 1)) ∧
    (∀ {k : Nat}, 2 ≤ k → (diagRamseyNumber k - 1) ^ 2 < diagRamseyNumber (k ^ 2)) ∧
    (∀ k N : Nat, 4 ^ k ≤ N →
      ∃ π : PKTRefutation (diagRamseyCNF k N) 2,
        π.symbolSize ≤ 5000000 * ((diagRamseyCNF k N).length + 2) ^ 18) ∧
    (∀ k N : Nat, 4 ^ k ≤ N →
      ∃ π : FregeRefutation (diagRamseyCNF k N),
        π.symbolSize ≤ 2 ^ 77 * (2 ^ 23) ^ 34 * (((diagRamseyCNF k N).length + 2) ^ 18) ^ 34) :=
  ⟨fun hk hG => lexProd_diagRamsey_sat hk hG,
   fun hs₁ ht₁ hs₂ ht₂ => ramseyNumber_mul_supermult hs₁ ht₁ hs₂ ht₂,
   fun hk => diagRamseyNumber_sq_gt hk,
   tc0Frege_proves_diagRamsey_poly,
   frege_proves_diagRamsey_poly⟩

/-! ## Section 3: Pillar III — Pudlák (*IPL* 2012) Pullback & `DAGRes` / `AC⁰`-Frege Lower Bounds -/

/-- **Pillar III Synthesis (`ramsey_pudlak_pullback_and_lower_bounds_atlas`):**
Unites Pudlák's (*IPL* 2012) lexicographic-square `WPHP`/`PHP` pullbacks
(`lexProd_diagRamsey_weakPhp_pullback`, `ac0Frege_ramsey_to_php`,
`dagRes_ramsey_to_ac0Frege_php`), doubly-exponential-in-`K` lower bounds on `DAGRes` and
constant-depth `AC⁰`-Frege (`dagRes_diagRamsey_pudlak_lb`, `ac0Frege_diagRamsey_exp_lb`), and the
super-polynomial-in-`|CNF|` separation from depth-`2` `TC⁰`-Frege and `Frege`
(`ramsey_resolution_vs_frege_separation`). -/
theorem ramsey_pudlak_pullback_and_lower_bounds_atlas :
    (∀ {k m N d : Nat} {G : Assignment (ramseyNumVars m)}, 1 ≤ k →
      (diagRamseyCNF k m).eval G = true →
      ∀ π : AC0FregeRefutation (diagRamseyCNF (k ^ 2) N) d,
      ∃ π' : AC0FregeRefutation (weakPhpCNF N (m ^ 2)) (max (d + 3) 4),
        π'.symbolSize ≤ pudlakPullbackFactor (k ^ 2) (k ^ 2) N (m ^ 2) * π.symbolSize) ∧
    (∀ {s t M d : Nat} {H : Assignment (ramseyNumVars M)},
      (ramseyCNF s t M).eval H = true →
      ∀ π : AC0FregeRefutation (ramseyCNF s t (M + 1)) d,
      ∃ π' : AC0FregeRefutation (phpCNF M) (max (d + 3) 4),
        π'.symbolSize ≤ pudlakPullbackFactor s t (M + 1) M * π.symbolSize) ∧
    (let E := 5 ^ 6
     ∀ K : Nat, 8 * E ≤ K →
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
        2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (13 * K ^ 2) * π.size) ∧
    (∀ d : Nat,
      let d' := max (d + 3) 4
      let E := 5 ^ (d' + 2)
      ∀ K : Nat, 8 * E ≤ K →
        (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
        ∀ π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d,
          2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (10 * K ^ 2) * π.symbolSize) ∧
    (∀ C D : Nat, ∃ K : Nat, 4 ≤ K ∧
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
        C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.size) ∧
    (∀ d C D : Nat, ∃ K : Nat, 4 ≤ K ∧
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d,
        C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.symbolSize) :=
  ⟨fun hk hG π => lexProd_diagRamsey_weakPhp_pullback hk hG π,
   fun hH π => ac0Frege_ramsey_to_php hH π,
   dagRes_diagRamsey_pudlak_lb,
   ac0Frege_diagRamsey_exp_lb,
   dagRes_diagRamsey_superpoly_in_cnfSize,
   ac0Frege_diagRamsey_superpoly_in_cnfSize⟩

/-! ## Section 4: Pillar IV — Bounded Arithmetic, `WPHP ↔ RAMSEY`, & Black-Box `RAMSEY ⊈ PLS` -/

section BoundedArithAndTFNPAtlas

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat
open PNP.S12FreeCutElimination
open PNP.BoundedArithHierarchyCore
open PNP.KPTStudentTeacherAndT12PLS
open PNP.TFNPBoundedArithLattice
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.APC1WitnessingAndPPLS
open PNP.APC2HigherApproxCounting
open PNP.ColoredPLSAndT22Core
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedAPC2Core
open PNP.RelativizedAPC1VsAPC2
open PNP.RelativizedAPC1VsAPC2Separation
open PNP.StockmeyerApproxSharpNPAndAtlas

/-- **Pillar IV Synthesis (`ramsey_tfnp_and_bounded_arith_atlas`):**
Unites succinct-circuit `RAMSEY` totality (`succinctRamsey_total`), Krajíček (*JSL* 2005)
structured `WPHP → RAMSEY` collision extraction (`erdos_wphp_collision_via_ramsey`,
`pv1_ramsey_extracts_wphp_collision`), bounded-arithmetic provability across `PV1RamseyInstance`,
`RamseyAvoidanceBridge` (`sWPHP` / `LossyCode` / `dWPHP`), `T¹₂ + WPHP(PV₁)`, `APC₂`
(`apc2_proves_ramsey`), `T²₂` / `S³₂` (`t22_proves_cpls`), relativized `APC₁(α) ⊊ APC₂(α)` via
`wphpForm` (`apc1Alpha_strictly_below_apc2Alpha`), and unconditional black-box decision-tree and
`RAMSEY ⊈ PLS` separations (`queryRamsey_decision_tree_exp_lb`,
`queryRamsey_not_reducible_to_pls`). -/
theorem ramsey_tfnp_and_bounded_arith_atlas :
    (∀ {k : Nat}, 2 ≤ k → ∀ inst : SuccinctRamseyInstance k,
      ∃ w : SuccinctRamseyWitness k, inst.checkWitness w = true) ∧
    (∀ {k N M : Nat}, 4 ≤ k → 4 ^ k ≤ N → M ≤ 2 ^ (k / 2) →
      ∃ H : Assignment (ramseyNumVars M),
        (diagRamseyCNF k M).eval H = true ∧
        ∀ f : Fin N → Fin M,
          (∃ w : QueryRamseyWitness N,
            checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true) ∧
          ∀ w : QueryRamseyWitness N,
            checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true →
            ∃ p : Fin N × Fin N,
              findCollisionInList f w.verts = some p ∧
              p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2) ∧
    ((∀ {ctx : Nat} (I : PV1RamseyInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
      (∀ {ctx : Nat} (B : RamseyAvoidanceBridge ctx) (I : PV1RamseyInstance ctx),
        (∃ π : T12PlusWPHPProof true [] [B.toLossyCode.toSearchProblem.toSigma1b],
          π.maxAxDepth ≤ 2) ∧
        APC2Proof [] [dwphp2Form (.app (.ofPV1 1 succFunc) (fun _ => .ofPV1 B.toDWPHP.domBound))
          (.ofPV1 B.toDWPHP.fRaw)] ∧
        (∀ ρ : Fin ctx → Nat, ∃ w, I.IsSolution ρ w)) ∧
      (∀ {ctx : Nat} (C : PV1CPLSInstance ctx),
        Nonempty (Ti2Proof 2 [] [C.totalityBussForm]) ∧
        Nonempty (Si2Proof 3 [] [C.totalityBussForm])) ∧
      (Nonempty (RelAPC2Proof (ctx := 1) [] [.ofRelBuss wphpForm]) ∧
        ¬ Nonempty (RelAPC1Proof (ctx := 1) [] [wphpForm] []))) ∧
    (∀ {k N : Nat}, 4 ≤ k → 4 ^ k ≤ N →
      ∀ T : EdgeDTree N (QueryRamseyWitness N), 2 * T.depth + k ≤ 2 ^ (k / 2) →
      (∀ σ : Assignment (ramseyNumVars N),
        ∃ w : QueryRamseyWitness N, checkQueryRamseyWitness k k σ w = true) ∧
      (∃ σ : Assignment (ramseyNumVars N),
        checkQueryRamseyWitness k k σ (T.eval σ) = false)) ∧
    (∀ {k N d : Nat} {State : Type}, 4 ≤ k → 4 ^ k ≤ N →
      ∀ R : BlackBoxPLSReduction N State, R.MaxDepth d → 8 * d + k ≤ 2 ^ (k / 2) →
      (∀ σ : Assignment (ramseyNumVars N),
        ∃ w : QueryRamseyWitness N, checkQueryRamseyWitness k k σ w = true) ∧
      (∃ (σ : Assignment (ramseyNumVars N)) (sStar : State),
        R.IsLocalOpt σ sStar ∧
        checkQueryRamseyWitness k k σ ((R.witTree sStar).eval σ) = false)) :=
  ⟨fun hk inst => succinctRamsey_total hk inst,
   fun hk hN hM => erdos_wphp_collision_via_ramsey hk hN hM,
   ⟨fun I ρ => ramsey_total I ρ,
    fun B I => apc2_proves_ramsey B I,
    fun C => ⟨⟨t22_proves_cpls C⟩, ⟨s32_proves_cpls C⟩⟩,
    ⟨apc1Alpha_strictly_below_apc2Alpha.2.1, apc1Alpha_strictly_below_apc2Alpha.2.2⟩⟩,
   fun hk hN T hdepth => queryRamsey_decision_tree_exp_lb hk hN T hdepth,
   fun hk hN R hd hbudget => queryRamsey_not_reducible_to_pls hk hN R hd hbudget⟩

/-! ## Section 5: Master Unified Atlas (`ramsey_proof_complexity_and_tfnp_atlas`) -/

/-- **Grand Ramsey Proof-Complexity, Bounded-Arithmetic, & `TFNP` Atlas
(`ramsey_proof_complexity_and_tfnp_atlas`):**
Master theorem uniting:
1. Exact propositional Ramsey phase transition (Erdős `N ≤ 2 ^ ((k - 1) / 2)` SAT via pure finite
   counting vs. Erdős–Szekeres `N ≥ Nat.choose (s + t - 2) (s - 1)` UNSAT, Turán off-diagonal
   tightness, `R(3, 3) = 6`, and polynomial vs. quasi-polynomial CNF scaling),
2. `G ×_lex G` supermultiplicativity and Krishnamurthy–Pudlák polynomial-in-`|CNF|` depth-`2`
   `TC⁰`-Frege & unrestricted `Frege` neighborhood-pigeonhole refutations,
3. Pudlák (*IPL* 2012) `PHP`/`WPHP` pullbacks and exponential / super-polynomial `DAGRes` &
   constant-depth `AC⁰`-Frege lower bounds on pure `diagRamseyCNF`,
4. Bounded-arithmetic provability & `TFNP` landscape (`SuccinctRamsey`, Krajíček `WPHP → RAMSEY`
   pullback, `PV1RamseyInstance` ↔ `sWPHP` / `APC₂` / `T²₂`, relativized `APC₁(α) ⊊ APC₂(α)`, and
   unconditional black-box `RAMSEY ⊈ PLS`). -/
theorem ramsey_proof_complexity_and_tfnp_atlas :
    ((∀ {s t N : Nat}, 2 ≤ s → 2 ≤ t → Nat.choose (s + t - 2) (s - 1) ≤ N →
        (ramseyCNF s t N).Unsatisfiable) ∧
      (∀ {k N : Nat}, 3 ≤ k → N ≤ 2 ^ ((k - 1) / 2) →
        2 * Nat.choose N k < 2 ^ (Nat.choose k 2) ∧
        ∃ σ : Assignment (ramseyNumVars N), (diagRamseyCNF k N).eval σ = true) ∧
      (∀ {k : Nat}, 4 ≤ k →
        2 ^ (k / 2) < diagRamseyNumber k ∧
        diagRamseyNumber k ≤ 4 ^ (k - 1) ∧
        (diagRamseyCNF k (diagRamseyNumber k)).Unsatisfiable ∧
        ∃ σ : Assignment (ramseyNumVars (diagRamseyNumber k - 1)),
          (diagRamseyCNF k (diagRamseyNumber k - 1)).eval σ = true)) ∧
    ((∀ {k m : Nat} {G : Assignment (ramseyNumVars m)}, 1 ≤ k →
        (diagRamseyCNF k m).eval G = true →
        (diagRamseyCNF (k ^ 2) (m ^ 2)).eval (lexSquareAssign G) = true) ∧
      (∀ k N : Nat, 4 ^ k ≤ N →
        ∃ π : PKTRefutation (diagRamseyCNF k N) 2,
          π.symbolSize ≤ 5000000 * ((diagRamseyCNF k N).length + 2) ^ 18) ∧
      (∀ k N : Nat, 4 ^ k ≤ N →
        ∃ π : FregeRefutation (diagRamseyCNF k N),
          π.symbolSize ≤ 2 ^ 77 * (2 ^ 23) ^ 34 * (((diagRamseyCNF k N).length + 2) ^ 18) ^ 34)) ∧
    ((let E := 5 ^ 6
      ∀ K : Nat, 8 * E ≤ K →
        (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
        ∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
          2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (13 * K ^ 2) * π.size) ∧
      (∀ C D : Nat, ∃ K : Nat, 4 ≤ K ∧
        (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
        ∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
          C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.size) ∧
      (∀ d C D : Nat, ∃ K : Nat, 4 ≤ K ∧
        (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
        ∀ π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d,
          C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.symbolSize)) ∧
    ((∀ {k : Nat}, 2 ≤ k → ∀ inst : SuccinctRamseyInstance k,
        ∃ w : SuccinctRamseyWitness k, inst.checkWitness w = true) ∧
      (∀ {k N M : Nat}, 4 ≤ k → 4 ^ k ≤ N → M ≤ 2 ^ (k / 2) →
        ∃ H : Assignment (ramseyNumVars M),
          (diagRamseyCNF k M).eval H = true ∧
          ∀ f : Fin N → Fin M,
            (∃ w : QueryRamseyWitness N,
              checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true) ∧
            ∀ w : QueryRamseyWitness N,
              checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true →
              ∃ p : Fin N × Fin N,
                findCollisionInList f w.verts = some p ∧
                p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2) ∧
      (∀ {ctx : Nat} (B : RamseyAvoidanceBridge ctx) (I : PV1RamseyInstance ctx),
        (∃ π : T12PlusWPHPProof true [] [B.toLossyCode.toSearchProblem.toSigma1b],
          π.maxAxDepth ≤ 2) ∧
        APC2Proof [] [dwphp2Form (.app (.ofPV1 1 succFunc) (fun _ => .ofPV1 B.toDWPHP.domBound))
          (.ofPV1 B.toDWPHP.fRaw)] ∧
        (∀ ρ : Fin ctx → Nat, ∃ w, I.IsSolution ρ w)) ∧
      (∀ {k N d : Nat} {State : Type}, 4 ≤ k → 4 ^ k ≤ N →
        ∀ R : BlackBoxPLSReduction N State, R.MaxDepth d → 8 * d + k ≤ 2 ^ (k / 2) →
        (∀ σ : Assignment (ramseyNumVars N),
          ∃ w : QueryRamseyWitness N, checkQueryRamseyWitness k k σ w = true) ∧
        (∃ (σ : Assignment (ramseyNumVars N)) (sStar : State),
          R.IsLocalOpt σ sStar ∧
          checkQueryRamseyWitness k k σ ((R.witTree sStar).eval σ) = false))) := by
  refine ⟨⟨fun hs ht hN => erdos_szekeres_ramsey_unsat hs ht hN,
           fun hk hN => erdos_ramsey_sat_below_exp hk hN,
           fun hk => ?_⟩,
          ⟨fun hk hG => (lexProd_diagRamsey_sat hk hG).2,
           tc0Frege_proves_diagRamsey_poly,
           frege_proves_diagRamsey_poly⟩,
          ⟨dagRes_diagRamsey_pudlak_lb,
           dagRes_diagRamsey_superpoly_in_cnfSize,
           ac0Frege_diagRamsey_superpoly_in_cnfSize⟩,
          ⟨fun hk inst => succinctRamsey_total hk inst,
           fun hk hN hM => erdos_wphp_collision_via_ramsey hk hN hM,
           fun B I => apc2_proves_ramsey B I,
           fun hk hN R hd hbudget => queryRamsey_not_reducible_to_pls hk hN R hd hbudget⟩⟩
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := diagRamseyNumber_bounds hk
  exact ⟨h1, Nat.le_trans h2 h3, h5, h6⟩

end BoundedArithAndTFNPAtlas

end PNP.RamseyProofComplexityAtlas

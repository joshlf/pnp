/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the MIT and Apache 2.0 licenses as described in the file LICENSE-MIT and LICENSE-APACHE.
-/
import PNP.BFS09AdviceHierarchyCore
import PNP.BFS09NExpAndMAExpAdviceLBCore
import PNP.BFS09BPExpAndOracleBarrierTheorem
import PNP.WilliamsBinaryInstantiationHierarchy
import PNP.ClockedAlternationHierarchy
import PNP.SanthanamMA1LowerBound
import PNP.KannanTheorem
import PNP.ConstructiveKarpLipton
import PNP.EasyWitnessWilliamsBridge

/-!
# Buhrman–Fortnow–Santhanam (ICALP 2009) Unconditional Advice Lower Bounds Atlas

This atlas module unifies all four pillars of Buhrman, Fortnow, and Santhanam
(*Unconditional Lower Bounds against Advice*, ICALP 2009, LNCS 5555, pp. 195–209) formalized in
`PNP.BFS09AdviceHierarchyCore`, `PNP.BFS09NExpAndMAExpAdviceLBCore`, and
`PNP.BFS09BPExpAndOracleBarrierTheorem`, and bridges them to six published modules in `PNP`:

- `PNP.WilliamsBinaryInstantiationHierarchy` (`bm_ntime_hierarchy`),
- `PNP.ClockedAlternationHierarchy` (`inBM_NP_Advice1_implies_inBM_MA_Advice1`),
- `PNP.SanthanamMA1LowerBound` (`f10_chokepoint2a_santhanam_ma1_synthesis`),
- `PNP.KannanTheorem` (`kannan_sigma2_circuit_lower_bound`),
- `PNP.ConstructiveKarpLipton` (`constructive_karp_lipton_word_packet`), and
- `PNP.EasyWitnessWilliamsBridge` (`williams_nexp_ntime_hierarchy_bridge`).

## Scope Distinction

The atlas preserves an explicit boundary between:
1. **Unconditional concrete theorems (zero collapse hypotheses):**
   - `EXP ⊄ P / n^c` (`bfs09_exp_not_in_p_poly_advice`),
   - Zak's nondeterministic time hierarchy (`zak_ntime_hierarchy`),
   - `CEXP ⊄ CP / n^c` for syntactic measures (`bfs09_cexp_not_in_cp_poly_advice`),
   - `NEXP ⊄ NP / n^c` (`bfs09_nexp_not_in_np_poly_advice`),
   - `NEXP ⊄ P^{NP[n^c]} / n^c` (`bfs09_nexp_not_in_pnp_bounded_queries_poly_advice`),
   - `MAEXP ⊄ NP / n^c` and `MAEXP ⊄ P^{NP[n^c]} / n^c`,
   - `DTIME(2^{(n+2)^{k+3}}) ⊄ BPTIME(c*(n+1)^k) / a(n)` for every sub-polynomial `a(n) = n^{o(1)}`
     (with proved concrete witnesses `Nat.log2` and `(Nat.log2 n) ^ 2`),
   - Unconditional win-win splits for `MAEXP` vs. `MA / n^c` and `BPEXP` vs. `BPP / a(n)`, and
   - Relativized almost-everywhere barrier `∃ A, ∀ L, NEXP^A → i.o.-NP^A`
     (`bfs09_relativized_nexp_in_io_np`, witnessed by computable `bfs09BarrierOracle`).
2. **Collapse-bridged theorems (explicitly parameterized by the win-win collapse premise):**
   - `MAEXP ⊄ MA / n^c` under `ExpToMACollapse c` (`bfs09_maexp_not_in_ma_poly_advice`),
   - `BPEXP ⊄ BPP / a(n)` under `SubPolyAdvice a` and `ExpInstanceCheckerCollapse a`
     (`bfs09_bpexp_not_in_bpp_subpoly_advice`).
-/

namespace PNP.UnconditionalAdviceBoundsBFS09Atlas

open PNP.BFS09AdviceHierarchyCore
open PNP.BFS09NExpAndMAExpAdviceLBCore
open PNP.BFS09BPExpAndOracleBarrierTheorem

/-! ## Section 1: Shared Binary Carrier Coincidence -/

/-- The BFS09 binary word carrier `BFS09AdviceHierarchyCore.Word` is definitionally identical to
`List Bool` and to `ConstructiveKarpLipton.Word` / `OracleCircuit.Word` used across `PNP`. -/
theorem bfs09_word_eq_pnp_word :
    BFS09AdviceHierarchyCore.Word = PNP.ConstructiveKarpLipton.Word :=
  rfl

/-! ## Section 2: Unconditional BFS09 Core and Four-Pillar Win-Win Bundles -/

/-- **Unconditional BFS09 Core Bundle (`bfs09_unconditional_core_bundle`):**
Collects every unconditional separation and the relativized almost-everywhere barrier proved across
Modules 1–3 with zero external collapse hypotheses. -/
theorem bfs09_unconditional_core_bundle :
    (∀ c : Nat, ∃ L : Word → Bool, InEXP L ∧ ¬ InPAdvice (fun n => n ^ c) L) ∧
    (∃ L : Word → Bool,
      InNTIME (fun n => 2 ^ (n + 2) ^ 2) L ∧ ¬ InNTIME (fun n => 2 ^ (n + 2)) L) ∧
    (∀ c : Nat, ∃ L : Word → Bool, InNEXP L ∧ ¬ InNPAdvice (fun n => n ^ c) L) ∧
    (∀ c : Nat, ∃ L : Word → Bool,
      InNEXP L ∧ ¬ InPNPAdvice (fun n => n ^ c) (fun n => n ^ c) L) ∧
    (∀ c : Nat, ∃ L : Word → Bool, InMAEXP L ∧ ¬ InNPAdvice (fun n => n ^ c) L) ∧
    (∀ c : Nat, ∃ L : Word → Bool,
      InMAEXP L ∧ ¬ InPNPAdvice (fun n => n ^ c) (fun n => n ^ c) L) ∧
    (SubPolyAdvice Nat.log2 ∧ SubPolyAdvice (fun n => (Nat.log2 n) ^ 2)) ∧
    (∀ (a : Nat → Nat), SubPolyAdvice a → ∀ c k : Nat, 1 ≤ k →
      ∃ L : Word → Bool,
        InDTIME (fun n => 2 ^ ((n + 2) ^ (k + 3))) L ∧
        ¬ InBPTIMEAdvice (fun n => c * (n + 1) ^ k) a L) ∧
    (∃ A : Word → Bool, ∀ L : Word → Bool, InNEXPOracle A L → InIONPOracle A L) :=
  ⟨bfs09_exp_not_in_p_poly_advice,
   zak_ntime_hierarchy,
   bfs09_nexp_not_in_np_poly_advice,
   bfs09_nexp_not_in_pnp_bounded_queries_poly_advice,
   bfs09_maexp_not_in_np_poly_advice,
   bfs09_maexp_not_in_pnp_poly_advice,
   ⟨subPolyAdvice_log2, subPolyAdvice_log2_sq⟩,
   fun _ ha c k hk => dtime_not_in_bptime_subpoly_advice ha c k hk,
   bfs09_relativized_nexp_in_io_np⟩

/-- **BFS09 Four-Pillar Win-Win Bundle (`bfs09_four_pillar_win_win_bundle`):**
Unites the general syntactic-measure separation `CEXP ⊄ CP / n^c`, the unconditional win-win
disjunctions for `MAEXP` and `BPEXP`, and the collapse-bridged main theorems for `MAEXP ⊄ MA / n^c`
and `BPEXP ⊄ BPP / n^{o(1)}`. -/
theorem bfs09_four_pillar_win_win_bundle :
    (∀ (M : SyntacticMeasure) (c : Nat),
      ¬ ∀ L : Word → Bool, M.InCEXP L → M.InCPAdvice (fun n => n ^ c) L) ∧
    (∀ c : Nat,
      (∃ L : Word → Bool, InMAEXP L ∧ ¬ InMAAdvice (fun n => n ^ c) L) ∨
      (∀ L : Word → Bool, InEXP L → InMAAdvice (fun n => n ^ c) L)) ∧
    (∀ (c : Nat), ExpToMACollapse c →
      ∃ L : Word → Bool, InMAEXP L ∧ ¬ InMAAdvice (fun n => n ^ c) L) ∧
    (∀ a : Nat → Nat,
      (∃ L : Word → Bool, InBPEXP L ∧ ¬ InBPPAdvice a L) ∨
      (∀ L : Word → Bool, InEXP L → InBPPAdvice a L)) ∧
    (∀ (a : Nat → Nat), SubPolyAdvice a → ExpInstanceCheckerCollapse a →
      ∃ L : Word → Bool, InBPEXP L ∧ ¬ InBPPAdvice a L) :=
  ⟨bfs09_cexp_not_in_cp_poly_advice,
   bfs09_maexp_win_win_split,
   bfs09_maexp_not_in_ma_poly_advice,
   bfs09_bpexp_win_win_split,
   bfs09_bpexp_not_in_bpp_subpoly_advice⟩

/-! ## Section 3: Cross-Model Bridges to Published `PNP` Theorems -/

/-- **Nondeterministic Time-Hierarchy Bridge (`bfs09_and_williams_ntime_hierarchy_pair`):**
Pairs BFS09's Zak nondeterministic time hierarchy (`zak_ntime_hierarchy`) with the published
binary-machine nondeterministic time hierarchy (`WilliamsBinaryInstantiation.bm_ntime_hierarchy`)
and the Williams easy-witness NTIME hierarchy bridge
(`EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge`). -/
theorem bfs09_and_williams_ntime_hierarchy_pair :
    (∃ L : Word → Bool,
      InNTIME (fun n => 2 ^ (n + 2) ^ 2) L ∧ ¬ InNTIME (fun n => 2 ^ (n + 2)) L) ∧
    (∀ t : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, t n ≤ 2 ^ (n / 3)) →
      ∃ L : List Bool → Bool,
        PNP.WilliamsBinaryInstantiation.InBM_NTIME (fun n => 2 ^ n) L ∧
        ¬ PNP.WilliamsBinaryInstantiation.InBM_NTIME t L) ∧
    (PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem →
      ∀ (S D_bound T_fast : Nat → Nat),
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.DefectCircuitSpec V D_bound) →
      PNP.EasyWitnessWilliamsBridge.FasterThanBruteForceSAT D_bound T_fast →
      (∃ n₀ : Nat, ∀ n ≥ n₀,
        (S n + T_fast n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) →
      False) :=
  ⟨zak_ntime_hierarchy,
   fun _ ht => PNP.WilliamsBinaryInstantiation.bm_ntime_hierarchy ht,
   fun sys _ _ _ hE hD hS hF =>
     PNP.EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge sys hE hD hS hF⟩

/-- **Merlin–Arthur Advice Bridge (`bfs09_and_santhanam_ma_advice_bridge`):**
Pairs BFS09's `MAEXP` advice lower bounds with the published binary-machine inclusion
`NP/1 ⊆ MA/1` (`ClockedAlternationHierarchy.inBM_NP_Advice1_implies_inBM_MA_Advice1`) and
Santhanam's unconditional `MA/1` fixed-polynomial circuit lower bound
(`SanthanamMA1LowerBound.f10_chokepoint2a_santhanam_ma1_synthesis`). -/
theorem bfs09_and_santhanam_ma_advice_bridge :
    (∀ c : Nat, ∃ L : Word → Bool, InMAEXP L ∧ ¬ InNPAdvice (fun n => n ^ c) L) ∧
    (∀ c : Nat, ExpToMACollapse c →
      ∃ L : Word → Bool, InMAEXP L ∧ ¬ InMAAdvice (fun n => n ^ c) L) ∧
    (∀ L : List Bool → Bool,
      PNP.ClockedAlternationCore.InBM_NP_Advice1 L →
      PNP.ClockedAlternationCore.InBM_MA_Advice1 L) ∧
    (∀ k : Nat, ∃ L : List Bool → Bool,
      PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
      ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) :=
  ⟨bfs09_maexp_not_in_np_poly_advice,
   bfs09_maexp_not_in_ma_poly_advice,
   fun _ h => PNP.ClockedAlternationHierarchy.inBM_NP_Advice1_implies_inBM_MA_Advice1 h,
   PNP.SanthanamMA1LowerBound.f10_chokepoint2a_santhanam_ma1_synthesis.1⟩

/-- **Win-Win Oblivious / Circuit Lower-Bound Bridge (`bfs09_and_kannan_karp_lipton_bridge`):**
Pairs BFS09's `NEXP` advice separations with Kannan's unconditional `Σ₂^P` circuit lower bound
(`KannanTheorem.kannan_sigma2_circuit_lower_bound`) and constructive Karp–Lipton word-packet
collapse (`ConstructiveKarpLipton.constructive_karp_lipton_word_packet`). -/
theorem bfs09_and_kannan_karp_lipton_bridge :
    (∀ c : Nat, ∃ L : Word → Bool, InNEXP L ∧ ¬ InNPAdvice (fun n => n ^ c) L) ∧
    (∀ c k : Nat, ∃ L : List Bool → Bool,
      PNP.KannanTheorem.InPolySigma2 L ∧
      ∀ N₀ : Nat, ∃ n ≥ N₀,
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
    (∀ {n₁ n₂ c k : Nat} (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
      (∀ m ≤ (PNP.SATCertificate.encodeFormula φ).length,
        ∃ C : PNP.OracleCircuit.Circuit,
          (PNP.OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
          PNP.ConstructiveKarpLipton.ComputesSlice C PNP.SATCertificate.satWord m) →
      (PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ pkt : List Bool,
          pkt.length ≤ (2 * c + 3) * ((PNP.SATCertificate.encodeFormula φ).length + 1) ^ (k + 1) ∧
          ∀ (u : List Bool) (hu : u.length = n₁),
            (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => PNP.OracleCircuit.lookup
                (PNP.ConstructiveKarpLipton.circuitSelfReduce
                  (PNP.ConstructiveKarpLipton.packetCircuits pkt)
                  (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) :=
  ⟨bfs09_nexp_not_in_np_poly_advice,
   PNP.KannanTheorem.kannan_sigma2_circuit_lower_bound,
   fun φ hSat => PNP.ConstructiveKarpLipton.constructive_karp_lipton_word_packet φ hSat⟩

/-! ## Section 4: Capstone Atlas Theorem -/

/-- **Capstone Theorem (`unconditional_advice_bounds_bfs09_atlas`):**
Unites all four Buhrman–Fortnow–Santhanam (ICALP 2009) pillars—
1. Unconditional `NEXP ⊄ NP / n^c` and `NEXP ⊄ P^{NP[n^c]} / n^c` (plus `EXP ⊄ P / n^c`,
   Zak `NTIME` hierarchy, and syntactic-measure `CEXP ⊄ CP / n^c`),
2. `MAEXP` advice bounds (unconditional `MAEXP ⊄ NP / n^c`, `MAEXP ⊄ P^{NP[n^c]} / n^c`,
   win-win split, and collapse-bridged `MAEXP ⊄ MA / n^c` via `ExpToMACollapse`),
3. `BPEXP` sub-polynomial advice bounds (unconditional `DTIME ⊄ BPTIME / n^{o(1)}`, concrete
   `log₂` and `log₂²` witnesses, win-win split, and collapse-bridged `BPEXP ⊄ BPP / n^{o(1)}` via
   `ExpInstanceCheckerCollapse`), and
4. Unconditional relativized almost-everywhere barrier `∃ A, NEXP^A ⊆ i.o.-NP^A`—
together with the six published `PNP` hierarchy, alternation, Santhanam `MA/1`, Kannan `Σ₂^P`,
constructive Karp–Lipton, and Williams easy-witness theorems. -/
theorem unconditional_advice_bounds_bfs09_atlas :
    -- Pillar 1: Unconditional `EXP`, Zak `NTIME`, `NEXP ⊄ NP/n^c`, `NEXP ⊄ P^{NP[n^c]}/n^c`
    ((∀ c : Nat, ∃ L : Word → Bool, InEXP L ∧ ¬ InPAdvice (fun n => n ^ c) L) ∧
     (∃ L : Word → Bool,
       InNTIME (fun n => 2 ^ (n + 2) ^ 2) L ∧ ¬ InNTIME (fun n => 2 ^ (n + 2)) L) ∧
     (∀ c : Nat, ∃ L : Word → Bool, InNEXP L ∧ ¬ InNPAdvice (fun n => n ^ c) L) ∧
     (∀ c : Nat, ∃ L : Word → Bool,
       InNEXP L ∧ ¬ InPNPAdvice (fun n => n ^ c) (fun n => n ^ c) L) ∧
     (∀ (M : SyntacticMeasure) (c : Nat),
       ¬ ∀ L : Word → Bool, M.InCEXP L → M.InCPAdvice (fun n => n ^ c) L)) ∧
    -- Pillar 2: `MAEXP` advice lower bounds (unconditional + explicit `ExpToMACollapse` bridge)
    ((∀ c : Nat, ∃ L : Word → Bool, InMAEXP L ∧ ¬ InNPAdvice (fun n => n ^ c) L) ∧
     (∀ c : Nat, ∃ L : Word → Bool,
       InMAEXP L ∧ ¬ InPNPAdvice (fun n => n ^ c) (fun n => n ^ c) L) ∧
     (∀ c : Nat,
       (∃ L : Word → Bool, InMAEXP L ∧ ¬ InMAAdvice (fun n => n ^ c) L) ∨
       (∀ L : Word → Bool, InEXP L → InMAAdvice (fun n => n ^ c) L)) ∧
     (∀ c : Nat, ExpToMACollapse c →
       ∃ L : Word → Bool, InMAEXP L ∧ ¬ InMAAdvice (fun n => n ^ c) L)) ∧
    -- Pillar 3: `BPEXP` sub-polynomial advice bounds (unconditional + `ExpInstanceCheckerCollapse`)
    ((SubPolyAdvice Nat.log2 ∧ SubPolyAdvice (fun n => (Nat.log2 n) ^ 2)) ∧
     (∀ (a : Nat → Nat), SubPolyAdvice a → ∀ c k : Nat, 1 ≤ k →
       ∃ L : Word → Bool,
         InDTIME (fun n => 2 ^ ((n + 2) ^ (k + 3))) L ∧
         ¬ InBPTIMEAdvice (fun n => c * (n + 1) ^ k) a L) ∧
     (∀ a : Nat → Nat,
       (∃ L : Word → Bool, InBPEXP L ∧ ¬ InBPPAdvice a L) ∨
       (∀ L : Word → Bool, InEXP L → InBPPAdvice a L)) ∧
     (∀ (a : Nat → Nat), SubPolyAdvice a → ExpInstanceCheckerCollapse a →
       ∃ L : Word → Bool, InBPEXP L ∧ ¬ InBPPAdvice a L)) ∧
    -- Pillar 4: Unconditional relativized almost-everywhere barrier `∃ A, NEXP^A ⊆ i.o.-NP^A`
    (∃ A : Word → Bool, ∀ L : Word → Bool, InNEXPOracle A L → InIONPOracle A L) ∧
    -- Live published `PNP` cross-model bridges (6 modules)
    ((∀ t : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, t n ≤ 2 ^ (n / 3)) →
       ∃ L : List Bool → Bool,
         PNP.WilliamsBinaryInstantiation.InBM_NTIME (fun n => 2 ^ n) L ∧
         ¬ PNP.WilliamsBinaryInstantiation.InBM_NTIME t L) ∧
     (∀ L : List Bool → Bool,
       PNP.ClockedAlternationCore.InBM_NP_Advice1 L →
       PNP.ClockedAlternationCore.InBM_MA_Advice1 L) ∧
     (∀ k : Nat, ∃ L : List Bool → Bool,
       PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
       ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
     (∀ c k : Nat, ∃ L : List Bool → Bool,
       PNP.KannanTheorem.InPolySigma2 L ∧
       ∀ N₀ : Nat, ∃ n ≥ N₀,
         ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
     (PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem →
       ∀ (S D_bound T_fast : Nat → Nat),
       (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
         PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
       (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
         PNP.EasyWitnessWilliamsBridge.DefectCircuitSpec V D_bound) →
       PNP.EasyWitnessWilliamsBridge.FasterThanBruteForceSAT D_bound T_fast →
       (∃ n₀ : Nat, ∀ n ≥ n₀,
         (S n + T_fast n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) →
       False)) :=
  ⟨⟨bfs09_exp_not_in_p_poly_advice,
    zak_ntime_hierarchy,
    bfs09_nexp_not_in_np_poly_advice,
    bfs09_nexp_not_in_pnp_bounded_queries_poly_advice,
    bfs09_cexp_not_in_cp_poly_advice⟩,
   ⟨bfs09_maexp_not_in_np_poly_advice,
    bfs09_maexp_not_in_pnp_poly_advice,
    bfs09_maexp_win_win_split,
    bfs09_maexp_not_in_ma_poly_advice⟩,
   ⟨⟨subPolyAdvice_log2, subPolyAdvice_log2_sq⟩,
    fun _ ha c k hk => dtime_not_in_bptime_subpoly_advice ha c k hk,
    bfs09_bpexp_win_win_split,
    bfs09_bpexp_not_in_bpp_subpoly_advice⟩,
   bfs09_relativized_nexp_in_io_np,
   ⟨fun _ ht => PNP.WilliamsBinaryInstantiation.bm_ntime_hierarchy ht,
    fun _ h => PNP.ClockedAlternationHierarchy.inBM_NP_Advice1_implies_inBM_MA_Advice1 h,
    PNP.SanthanamMA1LowerBound.f10_chokepoint2a_santhanam_ma1_synthesis.1,
    PNP.KannanTheorem.kannan_sigma2_circuit_lower_bound,
    fun sys _ _ _ hE hD hS hF =>
      PNP.EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge sys hE hD hS hF⟩⟩

end PNP.UnconditionalAdviceBoundsBFS09Atlas

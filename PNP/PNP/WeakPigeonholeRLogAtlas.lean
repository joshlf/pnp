/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekRLogAndWPHPCore
import PNP.KrajicekRLogWPHPUpperBounds
import PNP.KrajicekWPHPBoundedArithAndSeparations
import PNP.WeakPigeonholeResolutionAtlas
import PNP.RelativizedWPHPDNFAtlas
import PNP.SmallRestrictionSwitchingAtlas

/-!
# Weak Pigeonhole Principles in `R(log)`: Unified Synthesis Atlas

This capstone atlas unites the four-module formalization of Jan Krajíček's (*Fundamenta
Mathematicae* 170(1–2):123–140, 2001, `doi:10.4064/fm170-1-8`) weak pigeonhole and `R(log)`
landscape with the library's published weak-pigeonhole resolution, relativized `WPHP`, and
small-restriction switching atlases:

1. **Pillar 1 — `R(log)` Calculus & `WPHP^m_n` Variant Lattice (`PNP.KrajicekRLogAndWPHPCore`):**
   - Variable-relative `R(c · log N)` (`rLogVarSystem c`), `R(c · (log N)^d)`
     (`rPolylogVarSystem c d`), and Krajíček's size-relative `R(c · log S)` (`rLogSizeSystem c`),
     exact soundness, constructive empty-clause padding (`resK_pad_symbolSize`), exact promotion
     `resK_to_rLogSize`, and `p`-simulations from `DAGRes` / `Res(k)` into `R(log)` and into
     depth-`1` `AC⁰`-Frege.
   - Exact semantic satisfiability characterizations for all four structural variants
     (`wphpCNF_sat_iff`, `fwphpCNF_sat_iff`, `ontoWphpCNF_sat_iff`, `bijWphpCNF_sat_iff`),
     constructive assignment thinning (`wphp_equisat_fwphp`), and exact size-preserving variant
     and pigeon-count reductions across `n + 1`, `2n`, `n²`, and `2^{⌊n^{1/r}⌋}`.
2. **Pillar 2 — Quasipolynomial `R(log)` Upper Bounds (`PNP.KrajicekRLogWPHPUpperBounds`):**
   - Balanced tournament halving (`buildTournamentTree`, `tournament_depth_le_ceilLog2`,
     `tournament_compression_bounds`) yielding `Res(⌈log₂ n⌉ + 2)` refutations of `WPHP^{n²}_n`
     of size `≤ 2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2) ≤ n ^ (104 * (⌈log₂ n⌉ + 2))` (`n ^ O(log n)`),
     arbitrary `m ≥ n²` upper bounds, strictly sublinear (in `m`) refutations of
     `WPHP^{2^{⌊n^{1/r}⌋}}_n`, and quasipolynomial `RLogSizeProof 1` / `Res((⌈log₂ n⌉ + 2)²)` /
     depth-`4` `AC⁰`-Frege refutations of `WPHP^{2n}_n`, lifted across all four variants.
3. **Pillar 3 — Unconditional Quasipolynomial Separations & Switching Barriers
   (`PNP.KrajicekWPHPBoundedArithAndSeparations`):**
   - Unconditional strict quasipolynomial separations `DAGRes ⊊_{qp} R(log)` and
     `Res(k) ⊊_{qp} R(log)` (witnessed by `WPHP^{2n}_n`), `TreeRes ⊊_{qp} Res(⌈log₂ N⌉ + 2)`
     (witnessed by `WPHP^{n²}_n`), and `R(log) ⊊_{qp} TC⁰-Frege` (witnessed by `PHP^{n+1}_n`).
   - Unconditional exponential `R(log)` lower bounds on strict `PHP^{n+1}_n` and strict
     relativized `relWPHPCNF (n + 1) r n`, contrasted with growing-`k` exponential `Res(k)` lower
     bounds on `relWPHPCNF (2 * n) r n` and small-restriction `Res(k)` switching lower bounds.
4. **Pillar 4 — Bounded Arithmetic & Scoped Paris–Wilkie Translation Bridge
   (`PNP.KrajicekWPHPBoundedArithAndSeparations`):**
   - Unconditional syntactic `S¹₂(α) ⊬ {PHP(α), WPHP(α)}`, `V⁰ ⊬ PHP` via
     `paris_wilkie_v0_proof_to_ac0_frege`, and the five-level relativized hierarchy
     `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) ⊊ T²₂(α)` with `T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)`.
   - Unconditional unprovability transfers from explicitly scoped Paris–Wilkie translation
     hypotheses (`PWConstResKTranslation`, `PWRLogStrictPHPTranslation`,
     `PWRLogStrictRelWPHPTranslation`, `PWGrowingKRelWPHP2nTranslation`).
5. **Pillar 5 — Surrounding Published Atlases:**
   - Directly integrates `PNP.WeakPigeonholeResolutionAtlas`, `PNP.RelativizedWPHPDNFAtlas`, and
     `PNP.SmallRestrictionSwitchingAtlas`.

## Summary Table & Exact Scope Notes

| Result | Scope / Status |
| --- | --- |
| `WPHP^{n²}_n`, `m ≥ n²`, `WPHP^{2^{⌊n^{1/r}⌋}}_n` in `Res(⌈log₂ n⌉ + 2)` (`n^{O(log n)}`) | Unconditional |
| `WPHP^{2n}_n` in size-relative `RLogSizeProof 1` / `Res((⌈log₂ n⌉ + 2)²)` / depth-`4` `AC⁰`-Frege | Unconditional |
| `DAGRes ⊊_{qp} R(log)` & `Res(k) ⊊_{qp} R(log)` (witnessed by `WPHP^{2n}_n`) | Unconditional |
| `TreeRes ⊊_{qp} Res(⌈log₂ N⌉ + 2)` & `DAGRes` pigeon-width `≥ (n + 2) / 3` on `WPHP^{n²}_n` | Unconditional |
| `R(log) ⊊_{qp} TC⁰-Frege` & `R(log)` exp LB on `PHP^{n+1}_n` / `relWPHPCNF (n + 1) r n` | Unconditional |
| `V⁰ ⊬ PHP`, `S¹₂(α) ⊬ {PHP(α), WPHP(α)}`, 5-level relativized BA hierarchy | Unconditional |
| `DAGRes ⊊_{qp} Res(⌈log₂ N⌉ + 2)` on `WPHP^{n²}_n` & arbitrary-`m` `2^{Ω(n^{1/3})}` | Assumes `RazborovCoreBound c` |
| Paris–Wilkie `T¹₂(α)`/`S²₂(α)`/`T²₂(α)` → `Res(k)`/`R(log)` unprovability | Explicit translation hypotheses |
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WeakPigeonholeRLogAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates treeResSystem)
open PNP.BussPudlakLiarGame (ceilLog2)
open PNP.AC0FregePHPLowerBound (natRoot phpSigmaB0Form)
open PNP.ParisWilkieAC0FregeIndependence (V0Proof AC0FregeRefutation ac0PKFregeSystem pwSequent
  SigmaB0Form AC0FregeDerivation)
open PNP.TC0Frege (tc0PKFregeSystem)
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore (PartialRes)
open PNP.ResKSwitchingAndSeparations (e3OrdXorCNF)
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.RazRazborovWPHPDAGResLB
open PNP.WeakPigeonholeResolutionAtlas
open PNP.RelativizedWPHPResting
open PNP.RelativizedWPHPDNFAtlas
open PNP.SBISmallRestrictionCore
open PNP.SBISmallRestrictionSwitchingLemma
open PNP.SBIKDNFResolutionLowerBounds
open PNP.SmallRestrictionSwitchingAtlas
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedS22AndT22Calculi
open PNP.KrajicekRLogAndWPHPCore
open PNP.KrajicekRLogWPHPUpperBounds
open PNP.KrajicekWPHPBoundedArithAndSeparations

/-! ## Section 1: Five Pillars of the Weak Pigeonhole `R(log)` Atlas -/

/-- **Pillar 1 (`pillar1_rLog_core_and_wphp_variants`):**
Soundness and base `p`-simulations of `R(log)` (`rLogSizeSystem`, `rLogVarSystem`), exact
satisfiability characterizations for all four `WPHP^m_n` variants, equisatisfiability
`wphp_equisat_fwphp`, and size-preserving variant reductions. -/
theorem pillar1_rLog_core_and_wphp_variants :
    (∀ (c N : Nat) (cnf : CNF N), RLogSizeProof c cnf → cnf.Unsatisfiable) ∧
    (∀ c k : Nat, 1 ≤ c →
      PSimulates (rLogSizeSystem c) (resKSystem k) ∧
      PSimulates (rLogVarSystem c) (resKSystem k)) ∧
    (∀ c d : Nat, 1 ≤ d →
      PSimulates (ac0PKFregeSystem d) (rLogSizeSystem c) ∧
      PSimulates (ac0PKFregeSystem d) (rLogVarSystem c)) ∧
    (∀ m n : Nat,
      ((∃ a : Assignment (m * n), (wphpCNF m n).eval a = true) ↔ m ≤ n) ∧
      ((∃ a : Assignment (m * n), (fwphpCNF m n).eval a = true) ↔ m ≤ n) ∧
      ((∃ a : Assignment (m * n), (ontoWphpCNF m n).eval a = true) ↔
        (m = 0 ∧ n = 0) ∨ (1 ≤ m ∧ m ≤ n)) ∧
      ((∃ a : Assignment (m * n), (bijWphpCNF m n).eval a = true) ↔ m = n)) ∧
    (∀ (k m n : Nat) (π : ResKProof k (wphpCNF m n)),
      (∃ ρ₁ : ResKProof k (fwphpCNF m n), ρ₁.symbolSize = π.symbolSize) ∧
      (∃ ρ₂ : ResKProof k (ontoWphpCNF m n), ρ₂.symbolSize = π.symbolSize) ∧
      (∃ ρ₃ : ResKProof k (bijWphpCNF m n), ρ₃.symbolSize = π.symbolSize)) :=
  ⟨fun _ _ _ π => rLogSize_sound π,
   fun c k hc => ⟨rLogSize_p_simulates_resK c k hc, rLogVar_p_simulates_resK c k hc⟩,
   fun c d hd => ⟨ac0Frege_p_simulates_rLogSize c d hd, ac0Frege_p_simulates_rLogVar c d hd⟩,
   fun m n => ⟨wphpCNF_sat_iff m n, fwphpCNF_sat_iff m n, ontoWphpCNF_sat_iff m n,
     bijWphpCNF_sat_iff m n⟩,
   fun _ _ _ π => resK_wphp_variant_diamond π⟩

/-- **Pillar 2 (`pillar2_rLog_wphp_upper_bounds`):**
Tournament-splitting halving compression bounds and quasipolynomial `R(log)` upper bounds for
`WPHP^{n²}_n` (`n^{O(log n)}`), arbitrary `m ≥ n²`, strictly sublinear `WPHP^{2^{⌊n^{1/r}⌋}}_n`,
and `WPHP^{2n}_n` (`RLogSizeProof 1`, `RPolylogVarProof 1 2`, and depth-`4` `AC⁰`-Frege). -/
theorem pillar2_rLog_wphp_upper_bounds :
    (∀ n : Nat, 2 ≤ n →
      (buildTournamentTree n).depth ≤ ceilLog2 n ∧
      (buildTournamentTree n).leafCount = n ∧
      (buildTournamentTree n).nodeCount ≤ 2 * n) ∧
    (∀ n : Nat, 2 ≤ n →
      ∃ π : RLogVarProof 1 (squareWphpCNF n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) ∧
        π.symbolSize ≤ n ^ (104 * (ceilLog2 n + 2))) ∧
    (∀ m n : Nat, 2 ≤ n → n * n ≤ m →
      ∃ π : RLogVarProof 1 (wphpCNF m n), π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∀ r : Nat, 1 ≤ r → ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      n * n ≤ 2 ^ natRoot r n ∧
      ∃ π : RLogVarProof 1 (expRootWphpCNF r n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) ∧
        π.symbolSize < 2 ^ natRoot r n) ∧
    (∀ n : Nat, 2 ≤ n →
      (∃ π : RLogSizeProof 1 (doubleWphpCNF n),
        π.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3)) ∧
      (∃ π : RPolylogVarProof 1 2 (doubleWphpCNF n),
        π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
      (∃ π : AC0FregeRefutation (doubleWphpCNF n) 4,
        π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2))) :=
  ⟨fun n hn => ⟨tournament_depth_le_ceilLog2 n (by omega),
      tournament_leafCount_eq n (by omega), tournament_nodeCount_le n (by omega)⟩,
   krajicek_wphpSq_rLogVar_ub,
   fun m n hn hm => (krajicek_wphp_ge_sq_rLogVar_ub m n hn hm).2.1,
   krajicek_expRootWphp_rLog_sublinear_ub,
   krajicek_wphp2n_rLogSize_ub⟩

/-- **Pillar 3 (`pillar3_rLog_separations_and_switching_barriers`):**
Unconditional strict quasipolynomial separations `DAGRes ⊊_{qp} R(log) ⊊_{qp} TC⁰-Frege`,
`Res(k) ⊊_{qp} R(log)`, and `TreeRes ⊊_{qp} Res(⌈log₂ N⌉ + 2)`, paired with exponential
`R(log)` lower bounds on `PHP^{n+1}_n` and `relWPHPCNF (n + 1) r n` and growing-`k` /
small-restriction `Res(k)` switching barriers. -/
theorem pillar3_rLog_separations_and_switching_barriers :
    (StrictQPSimulates (rLogSizeSystem 1) dagResSystem ∧
      (∀ k : Nat, StrictQPSimulates (rLogSizeSystem 1) (resKSystem k)) ∧
      StrictQPSimulates (rLogVarSystem 1) treeResSystem ∧
      (∀ c d : Nat, 1 ≤ d →
        StrictQPSimulates (tc0PKFregeSystem d) (rLogSizeSystem c) ∧
        StrictQPSimulates (tc0PKFregeSystem d) (rLogVarSystem c))) ∧
    (∀ c n : Nat, (2 ^ 17) ^ 125 ≤ n →
      ∀ π : RLogSizeProof c (strictPhpCNF n), 2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) ∧
    (∀ c n r : Nat, (2 ^ 17) ^ 125 ≤ n → n + 1 ≤ r →
      ∀ π : RLogSizeProof c (relWPHPCNF (n + 1) r n),
        2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize) ∧
    (∀ n r k : Nat, 2 ^ 20 ≤ n → 2 * n ≤ r →
      64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n →
      ∀ π : ResKProof k (relWPHPCNF (2 * n) r n), 2 ^ (natRoot 4 n) < π.symbolSize) ∧
    (∀ k R : Nat, 18 * (sbiLiftConst k + 4 * k ^ 2 + 10) ≤ R →
      ∀ π : ResKProof k (e3OrdXorCNF (R ^ (2 * (k ^ 2 + 1))) (4 * (k ^ 2 + 1) + 4)),
        2 ^ (Nat.sqrt (R ^ (2 * (k ^ 2 + 1))) - 2) < π.symbolSize) :=
  ⟨full_rLog_qp_separation_chain,
   krajicek_width_and_relativization_dichotomy.2.2.2.2.1,
   krajicek_width_and_relativization_dichotomy.2.2.2.2.2.1,
   krajicek_width_and_relativization_dichotomy.2.2.2.1,
   krajicek_width_and_relativization_dichotomy.2.2.2.2.2.2⟩

/-- **Pillar 4 (`pillar4_bounded_arith_and_paris_wilkie_bridge`):**
Unconditional syntactic `S¹₂(α) ⊬ {PHP(α), WPHP(α)}`, `V⁰ ⊬ PHP` via Paris–Wilkie translation,
the five-level relativized bounded-arithmetic hierarchy, and the unconditional unprovability
consequences of scoped Paris–Wilkie `Res(k)` / `R(log)` translation hypotheses. -/
theorem pillar4_bounded_arith_and_paris_wilkie_bridge :
    (¬ Nonempty (S12AlphaProof 1 [] [phpForm]) ∧
      ¬ Nonempty (S12AlphaProof 1 [] [wphpForm])) ∧
    ((∀ {Γ Δ : List SigmaB0Form}, V0Proof Γ Δ →
      ∃ d k : Nat, ∀ n : Nat,
        ∃ D : AC0FregeDerivation ([] : CNF n) d (pwSequent n (fun _ => 0) Γ Δ),
          D.symbolSize ≤ (n + 2) ^ k) ∧
      IsEmpty (V0Proof [] [phpSigmaB0Form])) ∧
    (Nonempty (RelT22AlphaProof 1 [] [relCplsForm]) ∧
      ¬ Nonempty (T12AlphaProof 1 [] [relCplsForm])) ∧
    (∀ P : Prop, PWConstResKTranslation P → ¬ P) ∧
    (∀ P : Prop, PWRLogStrictPHPTranslation P → ¬ P) ∧
    (∀ P : Prop, PWRLogStrictRelWPHPTranslation P → ¬ P) ∧
    (∀ P : Prop, PWGrowingKRelWPHP2nTranslation P → ¬ P) :=
  ⟨ba_unconditional_wphp_and_hierarchy_bridge.1,
   ba_unconditional_wphp_and_hierarchy_bridge.2.1,
   ⟨ba_unconditional_wphp_and_hierarchy_bridge.2.2.2.2.2.1,
    ba_unconditional_wphp_and_hierarchy_bridge.2.2.2.2.2.2⟩,
   fun _ hT => pw_constResK_translation_implies_wphp2n_unprovable hT,
   fun _ hT => pw_rLog_translation_implies_strict_php_unprovable hT,
   fun _ hT => pw_rLog_translation_implies_strict_relWPHP_unprovable hT,
   fun _ hT => pw_growingK_translation_implies_relWPHP2n_unprovable hT⟩

/-- **Pillar 5 (`pillar5_published_atlases_context`):**
Direct bridge to the library's published weak-pigeonhole resolution, relativized `WPHP`, and
small-restriction switching atlases. -/
theorem pillar5_published_atlases_context :
    (∀ m n : Nat, 2 ^ 16 ≤ n → bpPigeons n ≤ m →
      (∃ π : DAGResProof (wphpCNF m n), π.size < 2 ^ n) ∧
      ∀ t : TreeResProof (wphpCNF m n), 2 ^ (24 * bpK n) < t.tree.size) ∧
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
      ∀ π : DAGResProof (wphpCNF m n), 2 ^ natRoot 2 n < 55 * (n + 1) ^ 4 * π.size) ∧
    (∀ m n : Nat, 4 ≤ n → ∀ π : DAGResProof (fwphpCNF m n),
      ∃ C ∈ π.steps.map DAGResStep.clause, (n + 2) / 3 ≤
        PNP.RazborovPseudoWidthWPHP.pigeonWidth C) ∧
    (∀ m r n : Nat, m ≤ r → ((relWPHPCNF m r n).Unsatisfiable ↔ n < m)) ∧
    (∀ (n k num den c : Nat) (ι : Type) [Fintype ι] (R : ι → PartialRes n),
      SBIRegular R k num den → num ^ c * 2 ≤ den ^ c → ∀ φ : ResKDNF n, isKDNF k φ = true →
      ∀ s : Nat, 2 ^ s * cnt (fun i => sbiFail φ (sbiHeight c k s) (R i)) ≤ Fintype.card ι) := by
  obtain ⟨_, _, hTreeDag, hLe2n, _, hPW⟩ := weak_pigeonhole_resolution_atlas
  obtain ⟨hRelUnsat, _⟩ := relativized_wphp_dnf_grand_atlas
  obtain ⟨_, hSBISw, _⟩ := small_restriction_switching_grand_atlas
  exact ⟨hTreeDag, hLe2n, fun m n hn π => (hPW m n hn π).1, hRelUnsat, hSBISw⟩

/-! ## Section 2: Conditional `WPHP^{n²}_n` `DAGRes` Separation & Unified Grand Capstone -/

/-- **Conditional `DAGRes` vs. `Res(⌈log₂ N⌉ + 2)` on `WPHP^{n²}_n` (`RazborovCoreBound c`):**
Assuming Razborov's core bound `RazborovCoreBound c` (`c ≥ 1`, not proved here), `WPHP^{n²}_n`
directly witnesses `DAGRes ⊊_{qp} Res(⌈log₂ N⌉ + 2)` and every `DAGRes` refutation of
`wphpCNF m n` or `fwphpCNF m n` (for arbitrary `m`) requires size `≥ 2 ^ r` whenever
`c * r ^ 3 ≤ n`. -/
theorem weak_pigeonhole_rLog_conditional_wphpSq_separation (c : Nat) (hc : 1 ≤ c)
    (hcore : RazborovCoreBound c) :
    StrictQPSimulates (rLogVarSystem 1) dagResSystem ∧
    (∀ m n r : Nat, c * r ^ 3 ≤ n →
      (∀ π : DAGResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
      (∀ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size)) :=
  ⟨dagRes_strictly_qp_below_rLogVar_of_razborovCore c hc hcore,
   (weak_pigeonhole_resolution_atlas_of_core c hc hcore).1⟩

/-- **Unified Weak Pigeonhole `R(log)` Grand Atlas (`weak_pigeonhole_rLog_grand_atlas`):**
Single-theorem unconditional conjunction uniting all five pillars of the weak pigeonhole `R(log)`
formalization. -/
theorem weak_pigeonhole_rLog_grand_atlas :
    (∀ (c N : Nat) (cnf : CNF N), RLogSizeProof c cnf → cnf.Unsatisfiable) ∧
    (∀ m n : Nat,
      ((∃ a : Assignment (m * n), (wphpCNF m n).eval a = true) ↔ m ≤ n) ∧
      ((∃ a : Assignment (m * n), (fwphpCNF m n).eval a = true) ↔ m ≤ n) ∧
      ((∃ a : Assignment (m * n), (bijWphpCNF m n).eval a = true) ↔ m = n)) ∧
    (∀ n : Nat, 2 ≤ n →
      (∃ π : RLogVarProof 1 (squareWphpCNF n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) ∧
        π.symbolSize ≤ n ^ (104 * (ceilLog2 n + 2))) ∧
      (∃ π : RLogSizeProof 1 (doubleWphpCNF n),
        π.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3))) ∧
    (∀ r : Nat, 1 ≤ r → ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      n * n ≤ 2 ^ natRoot r n ∧
      ∃ π : RLogVarProof 1 (expRootWphpCNF r n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) ∧
        π.symbolSize < 2 ^ natRoot r n) ∧
    (StrictQPSimulates (rLogSizeSystem 1) dagResSystem ∧
      (∀ k : Nat, StrictQPSimulates (rLogSizeSystem 1) (resKSystem k)) ∧
      StrictQPSimulates (rLogVarSystem 1) treeResSystem ∧
      (∀ c d : Nat, 1 ≤ d → StrictQPSimulates (tc0PKFregeSystem d) (rLogSizeSystem c))) ∧
    (∀ c n : Nat, (2 ^ 17) ^ 125 ≤ n →
      ∀ π : RLogSizeProof c (strictPhpCNF n), 2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) ∧
    (¬ Nonempty (S12AlphaProof 1 [] [phpForm]) ∧
      ¬ Nonempty (S12AlphaProof 1 [] [wphpForm]) ∧
      IsEmpty (V0Proof [] [phpSigmaB0Form])) ∧
    (∀ P : Prop, PWConstResKTranslation P → ¬ P) ∧
    (∀ P : Prop, PWRLogStrictPHPTranslation P → ¬ P) :=
  ⟨pillar1_rLog_core_and_wphp_variants.1,
   fun m n => ⟨(pillar1_rLog_core_and_wphp_variants.2.2.2.1 m n).1,
     (pillar1_rLog_core_and_wphp_variants.2.2.2.1 m n).2.1,
     (pillar1_rLog_core_and_wphp_variants.2.2.2.1 m n).2.2.2⟩,
   fun n hn => ⟨pillar2_rLog_wphp_upper_bounds.2.1 n hn,
     (pillar2_rLog_wphp_upper_bounds.2.2.2.2 n hn).1⟩,
   pillar2_rLog_wphp_upper_bounds.2.2.2.1,
   ⟨pillar3_rLog_separations_and_switching_barriers.1.1,
    pillar3_rLog_separations_and_switching_barriers.1.2.1,
    pillar3_rLog_separations_and_switching_barriers.1.2.2.1,
    fun c d hd => (pillar3_rLog_separations_and_switching_barriers.1.2.2.2 c d hd).1⟩,
   pillar3_rLog_separations_and_switching_barriers.2.1,
   ⟨pillar4_bounded_arith_and_paris_wilkie_bridge.1.1,
    pillar4_bounded_arith_and_paris_wilkie_bridge.1.2,
    pillar4_bounded_arith_and_paris_wilkie_bridge.2.1.2⟩,
   pillar4_bounded_arith_and_paris_wilkie_bridge.2.2.2.1,
   pillar4_bounded_arith_and_paris_wilkie_bridge.2.2.2.2.1⟩

end PNP.WeakPigeonholeRLogAtlas

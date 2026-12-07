/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeightedPRGPseudodistCore
import PNP.BCG20CL20WPRGErrorReductionTheorem
import PNP.Hoza21SubSaksZhouAndPyneVadhan
import PNP.Borodin77SpaceDepthEquivTheorem
import PNP.NisanZuckermanRLVsSpacePRG
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.NisanRLInSCTheorem
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Weighted PRGs, Sub-Saks–Zhou Space Derandomization, and `L = BPL` Frontier Atlas

This synthesis atlas imports **zero** Mathlib modules directly; it unites the weighted
pseudorandom generator (`WeightedPRG`), preconditioned matrix Richardson error-reduction,
always-halting `BPSPACE(S)` sub-Saks–Zhou derandomization, and `StatePermROBP` developments with
the repository's live space-complexity, classical PRG, and barrier anchors:

1. **Classical Unweighted PRG Lift & Seed-Overhead Contrast (`Section 1`):**
   - Lifts both Nisan (`1992`) `O((S + d + e) · d)`-seed (`nisanPRG_explicit_param`) and
     Nisan–Zuckerman (`1996`, `doi:10.1006/jcss.1996.0004`, `nzPRG_poly_stretch`) unweighted PRGs
     directly into `WeightedPRG`s (`‖w‖₁ = 1`, `FoolsROBP`) via `foolsROBP_of_robpFools`, paired
     with the Impagliazzo–Nisan–Wigderson (`1994`, `doi:10.1145/195058.195190`) explicit `O(log² n)`
     ROBP PRG (`inw94_fools_robp_explicit`, `inwSeedBits_le_sq`).
   - Contrasts these unweighted PRGs with Braverman–Cohen–Garg (STOC 2018,
     `doi:10.1145/3188745.3188780`; *SIAM Journal on Computing* 2020, `doi:10.1137/18M1197734`) and
     Chattopadhyay–Liao (CCC 2020, `doi:10.4230/LIPIcs.CCC.2020.25`) additive `s₀ + O(log(1/ε))`
     signed Richardson WPRG error reduction (`bcg20_error_reduction_with_poly_weight_guard`,
     `bcg20_cl20_additive_beats_multiplicative_seed`) plus concrete 3-seed separations and the
     unbounded negative-weight precision blowup theorem (`unbounded_neg_weights_precision_blowup`).
2. **Space-Depth & Sub-Saks–Zhou Derandomization Panorama (`Section 2`):**
   - Bridges Allan Borodin (`1977`, `doi:10.1137/0206054`, `borodin77_depth_in_dspace`,
     `borodin77_savitch_from_space_depth`), Nisan (`1994`, `nisan_1994_bpl_and_rl_subset_sc2`,
     `nisan94_vs_savitch_and_nisan92_contrast`), Saks–Zhou (`1999`, `doi:10.1006/jcss.1998.1616`),
     Hoza–Umans (`2022`, `doi:10.1137/17M1145707`), and Hoza (APPROX/RANDOM 2021,
     `doi:10.4230/LIPIcs.APPROX/RANDOM.2021.28`) always-halting
     `BPSPACE(S) ⊆ DSPACE(S^{3/2} / √log S)` (`hoza21_sub_saks_zhou_in_dspace`,
     `hoza21_strictly_beats_saks_zhou`).
3. **Unbounded-Width `StatePermROBP` & Open `L = BPL` Frontier (`Section 3`):**
   - Synthesizes Edward Pyne and Salil Vadhan (CCC 2021, `doi:10.4230/LIPIcs.CCC.2021.33`) width-
     independent `ℓ₂` Richardson error reduction on standard-order state-transition-permutation
     `StatePermROBP`s (`|Accept| = 1`, `pyneVadhan_statePermROBP_l2_richardson`), the unconditional
     unweighted-PRG pigeonhole seed lower bound (`unweighted_prg_statePermROBP_card_lower_bound`),
     the `Õ(log^{3/2} n)` vs `Θ(log² n)` seed separation (`pv21_beats_classical_unweighted_prg_seed`),
     and the explicit openness of `L = BPL` (`l_eq_bpl_explicitly_open`).
4. **Complexity-Barrier Synthesis (`Section 4`):**
   - Presents the **Peano-free unconditional atlas** (`wprg_space_derand_unconditional_atlas`)
     pairing WPRG space derandomization with Razborov–Rudich natural proofs
     (`razborov_rudich_natural_proofs_barrier`) and choice-free constructive separations
     (`unconditional_constructive_separations_choice_free`), followed by the **single isolated**
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` capstone
     (`wprg_space_derand_peano_grand_barrier_capstone`) connecting to
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior Formalization Credits

Related Lean 4 formalizations include `https://github.com/cslib-community/cslib-frontier`
(`SaksZhou/*`, stopping at Saks–Zhou 1999, and `8a04d8d2` `LogSpace/Randomized/ChengHoza.lean` &
`HittingSet.lean`), `https://github.com/facebookresearch/atlas-lean` (`weighted-prgs-*.md`, design
notes with zero `.lean` files), and `https://github.com/google-deepmind/formal-papers`
(`BranchingProgramMatrix.lean`).
-/

set_option autoImplicit false

namespace PNP.WeightedPRGSpaceDerandAtlas

open PNP.NisanZuckermanBlockSourcePRG
open PNP.WeightedPRGPseudodistCore
open PNP.BCG20CL20WPRGErrorReductionTheorem
open PNP.Hoza21SubSaksZhouAndPyneVadhan
open PNP.Borodin77SpaceDepthEquivTheorem
open PNP.NisanZuckermanRLVsSpacePRG
open PNP.INW94ROBPAndNetworkFoolingTheorem
open PNP.NisanRLInSC
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Classical Unweighted PRG Lift & BCG/CL WPRG Error-Reduction Bridge -/

/-- **Nisan (1992) Unweighted PRG Lifted to `WeightedPRG` (`‖w‖₁ = 1`):**
embeds the explicit `O((S + d + e) · d)`-seed Nisan generator of `NisanZuckermanRLVsSpacePRG` into
`WeightedPRG` with exact unit `L₁` weight norm `1` and fooling error `1 / 2^e` against width-`2^S`,
length-`2^d` standard-order `ROBP`s. -/
theorem nisanPRG_as_unit_weight_wprg (S d e : Nat) :
    let k : Nat := 7 * S + 3 * d + 3 * e + 8
    let G : (Fin (nisanSeedLen k d) → Bool) → (Fin (2 ^ d) → Bool) :=
      fun seed => takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
        (nisanPRG k d seed)
    nisanSeedLen k d = (7 * S + 3 * d + 3 * e + 8) * (1 + 3 * d) ∧
    FoolsROBP (WeightedPRG.ofUnweighted G) (2 ^ S) (((1 : ℚ) / (2 : ℚ) ^ e : ℚ) : ℝ) ∧
    wprgWeightL1 (WeightedPRG.ofUnweighted G) = 1 := by
  intro k G
  obtain ⟨hlen, hfool⟩ := nisanPRG_explicit_param S d e
  obtain ⟨hwprg, hl1⟩ := foolsROBP_of_robpFools hfool
  exact ⟨hlen, hwprg, hl1⟩

/-- **Nisan–Zuckerman (1996) `O(S)`-Seed PRG Lifted to `WeightedPRG` (`‖w‖₁ = 1`):**
embeds the polynomial-stretch `O(S)`-seed Nisan–Zuckerman generator into `WeightedPRG` with exact
unit `L₁` weight norm `1`. -/
theorem nzPRG_as_unit_weight_wprg (c : Nat) (hc : 1 ≤ c) :
    ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
      nzPRGSeedLen c S ≤ C * S ∧
      FoolsROBP (WeightedPRG.ofUnweighted (nzPRG c S)) (2 ^ S)
        (((1 : ℚ) / (S : ℚ) ^ c : ℚ) : ℝ) ∧
      wprgWeightL1 (WeightedPRG.ofUnweighted (nzPRG c S)) = 1 := by
  obtain ⟨C, S₀, hC, hS0, hnz⟩ := nzPRG_poly_stretch c hc
  refine ⟨C, S₀, hC, hS0, fun S hS => ?_⟩
  obtain ⟨hsd, hfool⟩ := hnz S hS
  obtain ⟨hwprg, hl1⟩ := foolsROBP_of_robpFools hfool
  exact ⟨hsd, hwprg, hl1⟩

/-- **Unweighted `INW`/`Nisan` vs. Signed `BCG '20`/`CL '20` WPRG Error-Reduction Bridge:**
packages side-by-side:
1. INW (1994) explicit `O(log² n)` unweighted ROBP PRG (`inw94_fools_robp_explicit`,
   `inwSeedBits_le_sq`);
2. BCG (2020) / CL (2020) signed Richardson error reduction with explicit `HasPolyWeightBound`
   (`bcg20_error_reduction_with_poly_weight_guard`);
3. Additive `s₀ + O(log(1/ε))` seed overhead strictly beating classical multiplicative
   `Θ(log L · log(1/ε))` seed bounds (`bcg20_cl20_additive_beats_multiplicative_seed`);
4. Concrete 3-seed unweighted lower bound (`≥ 1/12` on `AND₂`) vs. weighted zero-error witness,
   together with the unbounded negative-weight precision blowup theorem. -/
theorem unweighted_vs_bcg20_cl20_wprg_bridge :
    (∀ (C b k c e : Nat), b ≤ C * (k + 1) → c ≤ C * (k + 1) → e ≤ C * (k + 1) →
      inwSeedBits b k c e ≤ (25 * C + 30) * (k + 1) ^ 2) ∧
    (∀ (s₀ d_exp logL logW : Nat), d_exp + 2 ≤ logL + 1 →
      ∃ r₀ : Nat, ∀ r : Nat, r₀ ≤ r →
        cl20ErrorReducedSeedLen s₀ d_exp r < classicalMultPRGSeedLen logL logW r) ∧
    (∀ g₀ g₁ g₂ : Fin 4,
      (1 : ℚ) / 12 ≤ |ratExpect3 g₀ g₁ g₂ (1 / 3) (1 / 3) (1 / 3) and2ROBP - ratUnif2 and2ROBP|) ∧
    (intWeighted4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 1 2 1 and2ROBP =
      intUnifHits2 and2ROBP) ∧
    (∀ (δ T : ℝ), 0 < δ → 0 < T →
      ∃ (M : ℝ) (D_tilde : WeightedPRG (Fin 3) 1),
        0 ≤ M ∧
        FoolsROBP (blowupWPRG M) 2 0 ∧
        D_tilde.gen = (blowupWPRG M).gen ∧
        (∀ s : Fin 3, |D_tilde.weight s - (blowupWPRG M).weight s| ≤
          δ * |(blowupWPRG M).weight s|) ∧
        ∃ P : ROBP 2 1, T < wprgError D_tilde (robpEval P)) :=
  ⟨inwSeedBits_le_sq,
   bcg20_cl20_additive_beats_multiplicative_seed,
   unweighted_three_seed_and2_error_ge,
   weighted_three_seed_symmetric_zero_error.2.1,
   unbounded_neg_weights_precision_blowup⟩

/-! ## Section 2: Borodin Space–Depth, Nisan `SC²`, and Hoza '21 Sub-Saks–Zhou Bridge -/

/-- **Space-Complexity & Derandomization Hierarchy Bridge (`Borodin '77` × `Nisan '94` × `Hoza '21`):**
unites:
1. Borodin's Theorem 1 (`borodin77_depth_in_dspace`: `DEPTH(D) ⊆ DSPACE(2D + 3)`);
2. Borodin's circuit-theoretic Savitch Theorem (`borodin77_savitch_from_space_depth`:
   `NSPACE(S) ⊆ DSPACE(2(S + 1)² + 3)`);
3. Nisan (1994) `L ⊆ RL ⊆ BPL ⊆ SC²` and `RL ⊆ NL` (`nisan_1994_bpl_and_rl_subset_sc2`,
   `nisan94_vs_savitch_and_nisan92_contrast`);
4. Hoza (2021) + Hoza–Umans (2022) always-halting `BPSPACE(S) ⊆ DSPACE(S^{3/2} / √log S)`
   strictly beating Saks–Zhou (1999) `O(S^{3/2})` (`hoza21_sub_saks_zhou_in_dspace`,
   `hoza21_strictly_beats_saks_zhou`, `hoza21_space_sq_mul_log_le_cube`). -/
theorem space_derand_hierarchy_bridge :
    (∀ {D : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool},
      InDEPTH D f → InDSPACE (fun n => 2 * D n + 3) f) ∧
    (∀ {S : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool},
      InNSPACE S f → InDSPACE (fun n => 2 * (S n + 1) ^ 2 + 3) f) ∧
    ((∀ L : List Bool → Bool, PNP.NisanRLInSC.InBPL L → PNP.NisanRLInSC.InSC2 L) ∧
      (∀ L : List Bool → Bool, PNP.NisanRLInSC.InRL L → PNP.NisanRLInSC.InSC2 L)) ∧
    (∀ {S : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool} {c c₀ C_w : Nat},
      HozaUmansWPRGSchedule S f c c₀ C_w →
      InAlwaysHaltingBPSPACE S f ∧
      InDSPACE (fun n => 2 * hoza21SpaceBound c c₀ C_w (S n) + 3) f) ∧
    (∀ (c c₀ C_w : Nat) (α : ℝ), 0 < α →
      ∃ S₀ : Nat, ∀ S : Nat, S₀ ≤ S →
        (hoza21SpaceBound c c₀ C_w S : ℝ) < α * ((S : ℝ) * Real.sqrt (S : ℝ))) ∧
    (∀ (c c₀ C_w : Nat), ∃ C : Nat, ∀ S : Nat, 2 ≤ S →
      (hoza21SpaceBound c c₀ C_w S) ^ 2 * hozaLogFactor S ≤ C * S ^ 3) :=
  ⟨fun h => borodin77_depth_in_dspace h,
   fun h => borodin77_savitch_from_space_depth h,
   nisan_1994_bpl_and_rl_subset_sc2,
   fun sched => ⟨(hoza21_sub_saks_zhou_in_dspace sched).1,
     (hoza21_sub_saks_zhou_in_dspace sched).2.1⟩,
   hoza21_strictly_beats_saks_zhou,
   hoza21_space_sq_mul_log_le_cube⟩

/-! ## Section 3: Pyne–Vadhan `StatePermROBP` Separation & Open `L = BPL` Frontier -/

/-- **`StatePermROBP` Spectral Contraction, Pyne–Vadhan '21 Separation, and Open `L = BPL` Bridge:**
synthesizes:
1. Every `StatePermROBP W L` has `|Accept| = 1`, doubly stochastic uniform transition matrix, and
   width-independent `ℓ₂` Richardson error reduction (`pyneVadhan_statePermROBP_l2_richardson`);
2. Every unweighted PRG fooling `StatePermROBP (2^k) L` within `ε < 2^{-k}` needs `≥ 2^k` seeds
   (`unweighted_prg_statePermROBP_card_lower_bound`);
3. Pyne–Vadhan's `Õ(log^{3/2} n)` WPRG strictly beats classical unweighted `Θ(log² n)` PRGs
   (`pv21_beats_classical_unweighted_prg_seed`);
4. Both Hoza '21 space and Pyne–Vadhan '21 seed length remain `ω(log n)`, keeping `L = BPL`
   explicitly OPEN (`l_eq_bpl_explicitly_open`). -/
theorem pyne_vadhan_statePermROBP_and_open_l_eq_bpl_bridge :
    (∀ {W L : Nat} (P : StatePermROBP W L),
      (Finset.univ.filter (fun s : Fin W => P.toROBP.acc s = true)).card = 1 ∧
      IsDoublyStochastic (unifMat P.toROBP)) ∧
    (∀ {W L : Nat} (P : StatePermROBP W L) (L_mat T₀ : Matrix (Fin W) (Fin W) ℝ) {ε₀ : ℝ},
      0 ≤ ε₀ → L_mat * unifMat P.toROBP = 1 →
      MatrixL2Bound (richardsonResidual L_mat T₀) ε₀ → ∀ k : Nat,
        |(richardsonApprox L_mat T₀ k) P.start P.acceptState -
          unifMat P.toROBP P.start P.acceptState| ≤ ε₀ ^ k) ∧
    (∀ (C : Nat) (α : ℝ), 0 < α →
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        (pv21SeedLen C n (Nat.log2 (n + 2) + 1) : ℝ) <
          α * ((Nat.log2 (n + 2) + 1 : ℝ)) ^ 2) ∧
    (∀ (c c₀ C_w C : Nat), 1 ≤ c → 1 ≤ C → ∀ K : Nat,
      (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < hoza21SpaceBound c c₀ C_w (Nat.log2 (n + 2) + 1)) ∧
      (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < pv21SeedLen C n (Nat.log2 (n + 2) + 1))) :=
  ⟨fun P => ⟨P.acceptSet_card_eq_one, statePermROBP_unifMat_doublyStochastic P⟩,
   fun P L_mat T₀ _ hε₀ hInv hres k =>
     pyneVadhan_statePermROBP_l2_richardson P L_mat T₀ hε₀ hInv hres k,
   pv21_beats_classical_unweighted_prg_seed,
   fun c c₀ C_w C hc hC K => l_eq_bpl_explicitly_open c c₀ C_w C hc hC K⟩

/-! ## Section 4: Peano-Free Unconditional Atlas & Isolated Peano Grand-Barrier Capstone -/

/-- **Peano-Free Unconditional WPRG & Space-Derandomization Atlas
(`wprg_space_derand_unconditional_atlas`):**
combines without any Peano consistency assumption:
1. Unweighted PRG lifts (`Nisan '92`, `Nisan–Zuckerman '96`, `INW '94`) vs. signed Richardson
   `BCG '20` / `CL '20` additive error reduction & precision guard;
2. Borodin '77 space–depth (`DEPTH ⊆ DSPACE`, Savitch), Nisan '94 `BPL ⊆ SC²`, and Hoza '21
   always-halting sub-Saks–Zhou `BPSPACE(S) ⊆ DSPACE(S^{3/2} / √log S)`;
3. Pyne–Vadhan '21 `StatePermROBP` `Õ(log^{3/2} n)` WPRG beating unweighted `Θ(log² n)` PRGs with
   `L = BPL` explicitly OPEN;
4. Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`);
5. Choice-free constructive SAT active-variable equivalence
   (`unconditional_constructive_separations_choice_free`). -/
theorem wprg_space_derand_unconditional_atlas :
    (∀ (s₀ d_exp logL logW : Nat), d_exp + 2 ≤ logL + 1 →
      ∃ r₀ : Nat, ∀ r : Nat, r₀ ≤ r →
        cl20ErrorReducedSeedLen s₀ d_exp r < classicalMultPRGSeedLen logL logW r) ∧
    (∀ {S : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool},
      InNSPACE S f → InDSPACE (fun n => 2 * (S n + 1) ^ 2 + 3) f) ∧
    (∀ L : List Bool → Bool, PNP.NisanRLInSC.InBPL L → PNP.NisanRLInSC.InSC2 L) ∧
    (∀ (c c₀ C_w : Nat) (α : ℝ), 0 < α →
      ∃ S₀ : Nat, ∀ S : Nat, S₀ ≤ S →
        (hoza21SpaceBound c c₀ C_w S : ℝ) < α * ((S : ℝ) * Real.sqrt (S : ℝ))) ∧
    (∀ (C : Nat) (α : ℝ), 0 < α →
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        (pv21SeedLen C n (Nat.log2 (n + 2) + 1) : ℝ) <
          α * ((Nat.log2 (n + 2) + 1 : ℝ)) ^ 2) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨bcg20_cl20_additive_beats_multiplicative_seed,
   fun h => borodin77_savitch_from_space_depth h,
   nisan_1994_bpl_and_rl_subset_sc2.1,
   hoza21_strictly_beats_saks_zhou,
   pv21_beats_classical_unweighted_prg_seed,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   unconditional_constructive_separations_choice_free.1⟩

/-- **Isolated Peano-Consistency Grand-Barrier Capstone
(`wprg_space_derand_peano_grand_barrier_capstone`):**
the *sole* theorem in this four-module development carrying `[Entailment.Consistent Peano]`,
pairing the unconditional WPRG space-derandomization frontier (`BCG '20`, `CL '20`, `Hoza '21`,
`Pyne–Vadhan '21`, `Hoza–Umans '22`, with `L = BPL` explicitly open) with the repository's
four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem wprg_space_derand_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (c c₀ C_w : Nat) (α : ℝ), 0 < α →
      ∃ S₀ : Nat, ∀ S : Nat, S₀ ≤ S →
        (hoza21SpaceBound c c₀ C_w S : ℝ) < α * ((S : ℝ) * Real.sqrt (S : ℝ))) ∧
    (∀ (C : Nat) (α : ℝ), 0 < α →
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        (pv21SeedLen C n (Nat.log2 (n + 2) + 1) : ℝ) <
          α * ((Nat.log2 (n + 2) + 1 : ℝ)) ^ 2) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := wprg_space_derand_unconditional_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

end PNP.WeightedPRGSpaceDerandAtlas

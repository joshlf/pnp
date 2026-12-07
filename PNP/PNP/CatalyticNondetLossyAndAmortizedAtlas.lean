/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKLS16CatalyticNondetAndHierarchyCore
import PNP.FMST25LossyCatalyticCompressionCore
import PNP.KMPS25CollapsingCatalyticClassesTheorem
import PNP.BCKLS14CatalyticSpaceTheorem
import PNP.TreeEvalCatalyticSpace
import PNP.Raz92SubmodularBarrierTheorem
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Catalytic Nondeterminism, Lossy Compression, Collapse & Amortized Barriers Atlas

This synthesis module unites the catalytic nondeterminism, lossy catalytic compression,
unconditional catalytic class collapse, and amortized branching-program barrier theorems across:
1. `PNP.BKLS16CatalyticNondetAndHierarchyCore` (`BKLS '16/'18`: Harry Buhrman, Michal Koucký,
   Bruno Loff, and Florian Speelman, `doi:10.4230/LIPIcs.STACS.2016.24` and
   `doi:10.1007/s00224-017-9784-7`).
2. `PNP.FMST25LossyCatalyticCompressionCore` (`FMST '25`: Marten Folkertsma, Ian Mertz, Florian
   Speelman, and Quinten Tupker, `doi:10.4230/LIPIcs.ITCS.2025.50`).
3. `PNP.KMPS25CollapsingCatalyticClassesTheorem` (`GJST '19`: Chetan Gupta, Rahul Jain, Vimal Raj
   Sharma, and Raghunath Tewari, `doi:10.4230/LIPIcs.FSTTCS.2019.16`; `KMPS '25`: Michal
   Koucký, Ian Mertz, Edward Pyne, and Sasha Sami, `doi:10.1109/FOCS63196.2025.00025`;
   `Potechin '17`: Aaron Potechin, `doi:10.4230/LIPIcs.CCC.2017.4`; `Cook–Mertz '20`: James
   Cook and Ian Mertz, `doi:10.1145/3357713.3384316`).

It bridges directly to five repository anchor modules:
- `PNP.BCKLS14CatalyticSpaceTheorem` (`BCKLS '14` `CatMachine`, `TC¹ ⊆ CL`, `NL ⊆ TC¹ ⊆ CL`)
- `PNP.TreeEvalCatalyticSpace` (`Cook–Mertz` recursive catalytic `TreeEval` & `AVOID` plasticity)
- `PNP.Raz92SubmodularBarrierTheorem` (`Raz '92` linear `4n`/`2n` submodular barrier)
- `PNP.NaturalProofsBarrier` (Razborov–Rudich natural proofs, non-extensionality, and `Peano`
  incompleteness obstructions)
- `PNP.GrandBarrierSynthesis` (choice-free constructive separations, four-barrier synthesis, and
  seven-way `P vs NP` equivalence)

Complementary Lean 4 definitions for basic catalytic machines live in
`https://github.com/cslib-community/cslib-frontier` (`CatalyticSpace.lean`,
`InPlaceArithmeticCoding.lean`) and are credited without duplication.

## Scope & Open Boundaries

All results packaged here are unconditional theorems, concrete verified negative controls, or
explicitly conditional implications cleanly isolating their hypotheses:
- Deterministic vs catalytic logspace separation/collapse (`InCL L → InL L`, i.e. `L = CL`) and
  `SATCertificate.InP SATCertificate.satWord` remain explicitly open.
- Lossy catalytic compression into `ZPP` (`DSPACE[e log n] ⊆ ZPP`) and hashed `CNL = co-CNL`
  require bounded error / PRG assumptions that `KMPS '25` bypasses unconditionally via `CPrL`.
- Arithmetic consistency `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is
  isolated strictly to the final Peano-dependent barrier capstone.
-/

namespace PNP.CatalyticNondetLossyAndAmortizedAtlas

open PNP.BKLS16CatalyticNondetAndHierarchyCore
open PNP.FMST25LossyCatalyticCompressionCore
open PNP.KMPS25CollapsingCatalyticClassesTheorem

/-! ## Section 1: Catalytic Determinism (`BCKLS14`), Lossy Compression (`FMST25`), & Collapse (`KMPS25`) -/

open Classical in
/-- Lift a `Prop`-halted `PNP.BCKLS14.CatMachine s c Inp` into the `Bool`-halted
`DetCatMachine s c Inp` abstraction while preserving transitions identically. -/
noncomputable def bckls14CatMachineToDet {s c : Nat} {Inp : Type}
    (M : PNP.BCKLS14.CatMachine s c Inp) : DetCatMachine s c Inp where
  step := M.step
  start := M.start
  halted q := decide (M.halted q)
  accept q := decide (M.accept q)

private theorem detRun_bckls14_eq {s c : Nat} {Inp : Type}
    (M : PNP.BCKLS14.CatMachine s c Inp) (x : Inp) (τ : Fin c → Bool) :
    ∀ k : Nat, detRun (bckls14CatMachineToDet M) x k ((bckls14CatMachineToDet M).start, τ) =
      M.run x τ k
  | 0 => rfl
  | k + 1 => by
    rw [detRun_succ_right, detRun_bckls14_eq M x τ k]
    exact (Function.iterate_succ_apply' (M.step x) k (M.start, τ)).symm

open Classical in
/-- Exact semantic preservation for `bckls14CatMachineToDet`: absorbing `BCKLS14.CatMachine`s
deciding `L` satisfy `DecidesLossyOn (bckls14CatMachineToDet M) 0 n L` for all `n`. -/
theorem bckls14CatMachineToDet_decides {s c n : Nat} (M : PNP.BCKLS14.CatMachine s c Word)
    (habs : M.Absorbing) {L : Lang} (hdec : M.Decides L) :
    DecidesLossyOn (bckls14CatMachineToDet M) 0 n L := by
  intro x _
  refine ⟨?_, ?_⟩
  · intro cfg hq
    simp only [bckls14CatMachineToDet, decide_eq_true_eq] at hq
    exact habs x cfg.1 cfg.2 hq
  · intro τ
    obtain ⟨k, hk, hrest, hacc⟩ := hdec x τ
    refine ⟨k, ?_, ?_, ?_⟩
    · rw [detRun_bckls14_eq M x τ k]
      simp [bckls14CatMachineToDet, hk]
    · rw [detRun_bckls14_eq M x τ k, hrest, hammingDist_self]
    · rw [detRun_bckls14_eq M x τ k]
      simp [bckls14CatMachineToDet, hacc]

open Classical in
/-- **Catalytic Space Embedding & `TC¹`/`NL` Synthesis (`BCKLS '14` + `FMST '25` + `KMPS '25`):**
1. Any uniform family of `O(log n)`-clean, `poly(n)`-catalytic `BCKLS14.CatMachine`s sits in
   `InCL`, hence automatically equals `InCUL`, `InCNL`, and `InCPrL`, and lies in `InZPP`;
2. `BCKLS14`'s `TC¹ ⊆ CL` and `NL`-reachability catalytic register machines restore every tape `τ`
   identically over Bertrand primes; and
3. `FMST '25` bidirectional compression bridges exact `CSPACE` and lossy `LCSPACE`, collapsing
   `LCSPACE[s, c, e] ⊆ CL = CUL = CNL = CPrL ⊆ ZPP` whenever `s + e log c = O(log n)` while
   exposing the `e = 1` (`9`), `e = 2` (`37 > 16`), and `e = 3` (`93`) concrete bounds. -/
theorem catalytic_determinism_lossy_and_collapse_bridge :
    -- (1) `BCKLS14.CatMachine` family embeds into the collapsed hierarchy `CL = CUL = CNL = CPrL`:
    (∀ (L : Lang) (K : Nat),
      (∀ n : Nat, ∃ (s c : Nat) (M : PNP.BCKLS14.CatMachine s c Word),
        s ≤ K * Nat.clog 2 (n + 2) ∧ c ≤ (n + 2) ^ K ∧ M.Absorbing ∧ M.Decides L) →
      InCL L ∧ InCUL L ∧ InCNL L ∧ InCPrL L ∧ InZPP L) ∧
    -- (2) `BCKLS '14` `NL`-reachability via `TC¹` catalytic register machine:
    (∀ n : Nat, 1 ≤ n →
      ∃ (p : Nat) (_ : Fact p.Prime), n + 2 < p ∧ p ≤ 2 * (n + 2) ∧
        (∀ (b : Nat → Bool) (τ : PNP.BCKLS14.Reg → ZMod p) (s t : Nat), s < n → t < n →
          (PNP.BCKLS14.catStep (PNP.BCKLS14.compileTC p (PNP.BCKLS14.stconnTC n (Nat.clog 2 n)))
              (2 * Nat.clog 2 n + 1, n * s + t, PNP.BCKLS14.Role.out)
              (fun i => PNP.BCKLS14.encB (b i)))^[
              2 * (PNP.BCKLS14.compileTC p
                (PNP.BCKLS14.stconnTC n (Nat.clog 2 n))).length + 2] ⟨0, 0, τ⟩ =
            ⟨2 * (PNP.BCKLS14.compileTC p
                (PNP.BCKLS14.stconnTC n (Nat.clog 2 n))).length + 2,
              PNP.BCKLS14.encB (decide (PNP.BCKLS14.Reach n
                (fun i j => b (n * i + j) = true) s t)), τ⟩)) ∧
    -- (3) `L ⊆ CL = CUL = CNL = CPrL = co-CPrL = co-CNL ⊆ ZPP`:
    (∀ L : Lang,
      (InL L → InCL L) ∧
      (InCL L ↔ InCUL L) ∧
      (InCUL L ↔ InCNL L) ∧
      (InCNL L ↔ InCPrL L) ∧
      (InCNL L ↔ InCNL (fun x => ¬ L x)) ∧
      (InCPrL L → InZPP L)) ∧
    -- (4) `FMST '25` small-error lossy compression enters collapsed `CL ∩ ZPP`, with `c = 8` spectrum:
    ((∀ {sFn cFn eFn : Nat → Nat} {L : Lang} (K : Nat),
      (∀ n, sFn n + 2 * eFn n * Nat.clog 2 (2 * cFn n + 1) + 4 ≤ K * Nat.clog 2 (n + 2)) →
      (∀ n, cFn n ≤ (n + 2) ^ K) →
      InLCSPACE sFn cFn eFn L →
      InCL L ∧ InCNL L ∧ InZPP L) ∧
      (Nat.clog 2 9 = 4 ∧ Nat.clog 2 37 = 6 ∧ Nat.clog 2 93 = 7)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L K hB
    have hCL : InCL L := by
      refine ⟨K, fun n => ?_⟩
      obtain ⟨s, c, M, hs, hc, habs, hdec⟩ := hB n
      exact ⟨s, c, bckls14CatMachineToDet M, hs, hc, bckls14CatMachineToDet_decides M habs hdec⟩
    have hcol := kmps25_unconditional_catalytic_collapse L
    exact ⟨hCL, hcol.1.mp hCL, hcol.2.1.mp (hcol.1.mp hCL),
      hcol.2.2.2.mp hCL, cul_subset_zpp (hcol.1.mp hCL)⟩
  · intro n hn
    obtain ⟨p, hp, h1, h2, hrun, _, _, _⟩ := PNP.BCKLS14.bckls14_nl_subset_tc1_subset_cl n hn
    exact ⟨p, hp, h1, h2, hrun⟩
  · intro L
    have hcol := kmps25_unconditional_catalytic_collapse L
    exact ⟨l_subset_cl, hcol.1, hcol.2.1, hcol.2.2.1,
      kmps25_unconditional_cnl_eq_cocnl L, cprl_subset_zpp⟩
  · refine ⟨fun {sFn cFn eFn} {L} K hs hc hL => ?_, ?_⟩
    · have ⟨hCNL, hZPP⟩ := fmst25_small_error_lcspace_subset_zpp K hs hc hL
      have hcol := kmps25_unconditional_catalytic_collapse L
      exact ⟨hcol.1.mpr (hcol.2.1.mpr hCNL), hCNL, hZPP⟩
    · exact c8_ball_cardinalities_and_bits.2.2.2.2

/-! ## Section 2: `Cook–Mertz` `TreeEval`, `Raz '92` Linear Ceiling, & `Potechin '17` Amortized Barriers -/

/-- **Dual Barrier & Catalytic Reuse Synthesis (`TreeEval` + `Raz '92` + `Potechin '17`):**
1. **Algebraic Catalytic `TreeEval` Plasticity (`TreeEvalCatalyticSpace`):** Cook–Mertz's `CatProg`
   compiler computes multi-block deterministic simulation trees using strictly fewer total bits
   than naïve clean-register pebbling under the crossover guard, alongside the `AVOID` plasticity
   dichotomy;
2. **Copy-Preserving `2m`-Sink Separation:** any `LayeredCatBP` preserving `2m` distinct copy-tagged
   output sinks enforces layer width `≥ m` everywhere (`≥ 24` nodes at `n = 2, m = 8`), whereas
   Potechin's multi-start `LayeredMultiStartBP` evaluates all `m = 2^(2^n - 1)` copies in
   `≤ 2 * m` total nodes (`14` nodes at `n = 2, m = 8`);
3. **Dual Linear Ceiling (`Raz '92` + `Potechin '17`):** unit-normalized submodular measures
   cannot exceed `4n` (single-function, `2n` symmetric), while multi-start layered BP complexity
   cannot yield amortized lower bounds exceeding `2 ≤ 2n` nodes per copy across `2^(2^n - 1)`
   copies — beating single-copy Shannon counting (`8 * n^2 < 2^n`) for every `n ≥ 10`. -/
theorem treeEval_raz92_and_potechin17_barrier_bridge :
    -- (1) `Cook–Mertz` `TreeEval` beats pebbling + catalytic block simulation (`TreeEvalCatalyticSpace`):
    ((∀ k d b q : Nat,
      PNP.TreeEvalCatalyticSpace.catFrameBits (k * b) (k * b) + 1 ≤ (k - 1) * b →
      b + (k * b) * PNP.RangeAvoidanceAndNktAsymmetry.bitWidth (q - 1) < d + b →
      PNP.TreeEvalCatalyticSpace.catBitDecompTotalBits k d b q <
        PNP.TreeEvalCatalyticSpace.pebbleCleanBits k d b) ∧
      (∀ (p : PNP.BinaryMachine.Program) (S k d L q : Nat) (hk : 1 ≤ k)
        (cs : Fin (k ^ d + 1) → PNP.BinaryMachine.Config),
        (∀ j, (cs j).1 ≤ p.length) →
        (∀ j, PNP.SATTimeSpaceTradeoff.SpaceBounded S (cs j)) →
        ∀ (hq : PNP.TreeEvalCatalyticSpace.IsPrimeModulus q)
        (hDq : k * PNP.TreeEvalCatalyticSpace.blockSummaryBits p.length S < q),
        let b := PNP.TreeEvalCatalyticSpace.blockSummaryBits p.length S
        let Lring := PNP.TreeEvalCatalyticSpace.primeFieldLagrange q (k * b) hq hDq
        let Tbit := PNP.TreeEvalCatalyticSpace.blockCheckBitTree p S k d L hk cs
        let prog := PNP.TreeEvalCatalyticSpace.compileCatRoot Lring
          (PNP.TreeEvalCatalyticSpace.bitTreeCoordToPolyTree Lring.toCatRing Tbit
            ⟨0, by dsimp only [b]; unfold PNP.TreeEvalCatalyticSpace.blockSummaryBits; omega⟩)
        PNP.TreeEvalCatalyticSpace.CatComputesAndRestores Lring.toCatRing prog
          (if (PNP.TreeEvalCatalyticSpace.evalTree
              (PNP.TreeEvalCatalyticSpace.blockCheckTree p S k d L hk cs)).valid
            then Lring.one else Lring.zero))) ∧
    -- (2) `2m`-sink `LayeredCatBP` (`≥ 24` at `n=2, m=8`) vs `14`-node `potechinUniversalBP`:
    ((∀ {n m : Nat} (B : LayeredCatBP n m) {x₀ : Fin n → Bool},
        PreservesCopySink B x₀ →
        (∀ k : Fin (n + 1), m ≤ B.width k) ∧ (n + 1) * m ≤ B.totalNodes) ∧
      (let B := potechinUniversalBP (n := 2) (by omega) 8 potechinN2M8Family
       B.totalNodes = 14 ∧ 14 < 24 ∧ B.totalNodes ≤ 2 * 8)) ∧
    -- (3) `Raz '92` `4n`/`2n` submodular ceiling paired with `Potechin '17` `≤ 2n` amortized cap:
    ((∀ n : Nat,
      (∀ (μ : PNP.Raz92SubmodularMeasureCore.SubmodularMeasure n)
        (f : PNP.Raz92SubmodularMeasureCore.BoolFn n),
        μ.val f ≤ 4 * (n : ℝ) ∧
        (1 ≤ n → μ.val f ≤ 4 * (n : ℝ) - 2)) ∧
      (∀ (μ : PNP.Raz92SubmodularMeasureCore.SymmetricSubmodularMeasure n)
        (f : PNP.Raz92SubmodularMeasureCore.BoolFn n),
        μ.val f ≤ 2 * (n : ℝ))) ∧
      (∀ {n : Nat} (hn : 10 ≤ n)
        (fs : Fin (2 ^ (2 ^ n - 1)) → ((Fin n → Bool) → Bool)),
        let m := 2 ^ (2 ^ n - 1)
        let B := potechinUniversalBP (n := n) (by omega) m fs
        B.totalNodes ≤ 2 * m ∧ B.totalNodes * (4 * n) < 2 ^ n * m)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact PNP.TreeEvalCatalyticSpace.catalytic_beats_pebble_bits
  · intro p S k d L q hk cs hpc hsb hq hDq
    exact (PNP.TreeEvalCatalyticSpace.catalytic_treeEval_block_simulation
      p S k d L q hk cs hpc hsb hq hDq).1
  · intro _ _ B _ hpres
    exact ⟨(catBP_layer_disjointness_lower_bound B hpres).1,
      (catBP_layer_disjointness_lower_bound B hpres).2.1⟩
  · have hw := potechin17_n2_m8_14_node_witness
    exact ⟨hw.2.2.2.2.1, by decide, hw.2.2.2.2.2.1⟩
  · intro n
    have hraz := PNP.Raz92SubmodularBarrierTheorem.raz92_submodular_barrier n
    exact ⟨fun μ f => ⟨(hraz.1 μ f).1, fun hn => ((hraz.1 μ f).2 hn).2⟩,
      fun μ f => (hraz.2 μ f).1⟩
  · intro n hn fs
    have hp := potechin17_amortized_beats_single_copy_shannon hn fs
    exact ⟨hp.1, hp.2.2⟩

/-! ## Section 3: Negative Controls, Choice-Free Core, & `GrandBarrierSynthesis` -/

/-- **Choice-Free Structural & Negative-Control Synthesis (`[propext, Quot.sound]`-safe where noted):**
Bundles the choice-free constructive core of `PNP.GrandBarrierSynthesis` (`Diagonal`, `Kannan`
`Σ₃^p` & `Σ₂^p`, `ActiveVars`), `Razborov–Rudich` natural-proofs barrier (`PNP.NaturalProofsBarrier`),
non-extensionality (`compileTableauWord_non_extensional`), and the three concrete negative controls:
1. `ZMod 5` uninverted-reject corruption (`480 / 625` tapes corrupted);
2. `FMST '25` `c = 8` 4-bit syndrome overflow (`37 > 16`, explicit collision `3` vs `72`); and
3. `Potechin '17` super-constant `O(n)` vs `> 2n` amortized impossibility (`¬(T * m ≤ totalNodes)`). -/
theorem choice_free_grand_barrier_and_catalytic_negative_controls :
    -- (1) `GrandBarrierSynthesis` constructive `[propext, Quot.sound]` core & 7-way `SAT` equivalence:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
    -- (2) Razborov–Rudich natural proofs barrier (`NaturalProofsBarrier`):
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) `BKLS '16` `ZMod 5` `480/625` corruption & `FMST '25` `c = 8` `37 > 16` syndrome collision:
    ((Finset.univ.filter fun τ : ZMod5Tape => zmod5BranchStep τ ≠ τ).card = 480 ∧
      (∀ f : (Fin 8 → Bool) → Fin 16, ∃ σ₁ σ₂ : Fin 8 → Bool,
        hammingDist σ₁ zero8 ≤ 2 ∧ hammingDist σ₂ zero8 ≤ 2 ∧ σ₁ ≠ σ₂ ∧ f σ₁ = f σ₂) ∧
      (let σ₁ := word8OfFin ⟨3, by omega⟩
       let σ₂ := word8OfFin ⟨72, by omega⟩
       σ₁ ≠ σ₂ ∧ extHammingSyndrome8 σ₁ = extHammingSyndrome8 σ₂)) ∧
    -- (4) `Potechin '17` amortized bottleneck cap (`T > 2n` refuted across `2^(2^n - 1)` copies):
    (∀ {n : Nat} (hn : 1 ≤ n) (fs : Fin (2 ^ (2 ^ n - 1)) → ((Fin n → Bool) → Bool)) (T : Nat),
      2 * n < T →
      ¬(T * 2 ^ (2 ^ n - 1) ≤ (potechinUniversalBP hn (2 ^ (2 ^ n - 1)) fs).totalNodes)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have hcol := c8_extHamming_overflow_collision
  refine ⟨⟨hcf.1, hcf.2.1, h7.1⟩,
    PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    ⟨zmod5_uninverted_corrupts_480.1, c8_four_bit_syndrome_overflow, hcol.2.2.1, hcol.2.2.2⟩,
    fun hn fs T hT => (potechin17_amortized_bottleneck_cap hn fs T hT).2⟩

section PeanoPanorama

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Full Catalytic, Lossy, Amortized & Grand-Barrier Synthesis (`[Entailment.Consistent Peano]`):**
Isolates arithmetic consistency strictly to this final synthesis theorem combining:
1. Unconditional catalytic collapse `CL = CUL = CNL = CPrL` and unconditional `CNL = co-CNL`;
2. `FMST '25` bidirectional compression & small-error `ZPP` collapse with `DSPACE(e log n)` guard;
3. `Potechin '17` amortized `14`-node witness & `Raz '92` linear submodular ceiling; and
4. `GrandBarrierSynthesis` full panorama, four-barrier evasion suite, and `Peano` incompleteness
   obstructions (`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`) — while keeping
   `L = CL`, `ZPP = CPrL`, and `P vs NP` honestly open. -/
theorem catalytic_nondet_lossy_and_amortized_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Full catalytic class collapse (`L ⊆ CL = CUL = CNL = CPrL = co-CNL ⊆ ZPP`):
    (∀ L : Lang,
      (InL L → InCL L) ∧
      (InCL L ↔ InCUL L) ∧
      (InCUL L ↔ InCNL L) ∧
      (InCNL L ↔ InCPrL L) ∧
      (InCNL L ↔ InCNL (fun x => ¬ L x)) ∧
      (InCPrL L → InZPP L)) ∧
    -- (2) `TreeEval` vs `Raz '92` vs `Potechin '17` dual barrier summary:
    (∀ {n : Nat} (hn : 10 ≤ n)
      (fs : Fin (2 ^ (2 ^ n - 1)) → ((Fin n → Bool) → Bool)),
      (potechinUniversalBP (n := n) (by omega) (2 ^ (2 ^ n - 1)) fs).totalNodes * (4 * n) <
        2 ^ n * 2 ^ (2 ^ n - 1)) ∧
    -- (3) `NaturalProofsBarrier` switched table hardness & Gödel incompleteness:
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence)) ∧
    -- (4) `GrandBarrierSynthesis` full four-barrier synthesis & `BinaryMachine` hierarchy bounds:
    (¬(∃ (p : PNP.BinaryMachine.Program) (c : Nat),
        ∀ x : PNP.GrandBarrierSynthesis.Word,
          PNP.BinaryMachine.evaluate p x (c * (x.length + 1) * Nat.log2 (x.length + 2)) =
            some (PNP.SATCertificate.satWord x)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length)) := by
  have h1 := catalytic_determinism_lossy_and_collapse_bridge.2.2.1
  have hnat := PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat
  have hpa := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨h1, fun hn fs => (treeEval_raz92_and_potechin17_barrier_bridge.2.2.2 hn fs).2,
    ⟨hnat.2.2, hpa.2.1⟩, ⟨hpan.2.1.2.2, fun p x m T => (hfour.2.2.1.1 p x m T).2⟩⟩

end PeanoPanorama

end PNP.CatalyticNondetLossyAndAmortizedAtlas

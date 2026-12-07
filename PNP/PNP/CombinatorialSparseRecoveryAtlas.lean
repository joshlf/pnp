/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGIKSExpanderRIP1Core
import PNP.GLRExplicitEuclideanSectionCore
import PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem
import PNP.GUV09UnbalancedExpanderCore
import PNP.GUV09CondenserAndExtractorTheorem
import PNP.BMRS02BipartiteExpanderStorageCore
import PNP.STV01ReedSolomonListDecodingCore
import PNP.LNW14LinearSketchCollapseCore
import PNP.GPWQueryToCommClassLiftingCore
import PNP.GrandBarrierSynthesis

/-!
# Combinatorial Sparse Recovery, Explicit Sections, & Streaming Communication Atlas

This unifying module synthesizes unbalanced bipartite expander `RIP-1` / `NSP-1`, lossless
condensers and `1`-bitprobe storage, explicit `GLR '10` / `Indyk '07` Kashin Euclidean sections,
non-adaptive vs. adaptive sparse-recovery phase transitions (`DBIPW '10`, `PW '11`, `IPW '11`,
`PW '13`), turnstile linear-sketch collapse (`LNW '14`), communication complexity lower bounds
(`GPW`), and the repository's Peano-free and Peano-gated complexity barriers, without direct
`import Mathlib.*` statements or custom axioms:

1. **Unbalanced Expanders: `RIP-1`, Lossless Condensers (`GUV '09`), & `1`-Bitprobe Storage
   (`BMRS '02`) (`Section 1`):**
   - Bridges `GUV '09` Parvaresh–Vardy unbalanced expanders and lossless condensers with `BGIKS '08`
     `RIP-1`, signed `ℓ₁`-`NSP` (enforcing strict `ε < 1 / 6`), and `ℓ₁` basis-pursuit recovery.
   - Bridges `BMRS '02` `(2 * n, ε)`-vertex expanders (`ε < 1 / 6`) to simultaneous two-sided
     `1`-bitprobe membership schemes and `(2 * n)`-`RIP-1` / `n`-`NSP` sparse recovery, alongside
     explicit `𝔽₁₉` (`f19_quad_expander_witness`) and `ε = 1 / 6` boundary counterexamples.
2. **Coherence, `0–1` `ℓ₂`-`RIP` `Ω(k²)` Obstruction, Reed–Solomon Agreement (`STV '01`), &
   `GLR '10` / `Indyk '07` Kashin Sections (`Section 2`):**
   - Connects polynomial root-agreement (`DeVore '07` and `STV01ReedSolomonListDecodingCore`),
     Welch coherence (`welch74_coherence_lower_bound`), `0–1` `ℓ₂`-`RIP` `Ω(k²)` under the
     `n * dMin B ≥ k * m` density guard (and `identity_escapes_zeroOne_l2_rip_guard`), `BDFKK '11`
     flat signed `RIP-2`, `GLR '10` expander-kernel Kashin sections (`grid3x3Expander_kashin_witness`),
     `Indyk '07` Hadamard uncertainty, and open explicit derandomization gaps
     (`ExplicitOptimalL2RIPOpen` and `ExplicitLinearDimNearIsometricSectionOpen`).
3. **Non-Adaptive vs. Adaptive Streaming / Sketching & Choice-Free Circuit Barriers (`Section 3`):**
   - Lifts bounded-entry integer sparse-recovery matrices to exact `ℤ`-linear sketches
     (`TurnstileFourierSubgroupCore.LinearSketch`) matching `LNW '14` transition-semigroup collapse
     and modular factoring, contrasting insertion-only `seenPosAlgo` (`insertionOnly_vs_turnstile_gap`)
     and `GPW` `BPP` `DISJ` lower bounds against `DBIPW '10` / `PW '11` non-adaptive bounds
     and `IPW '11` / `PW '13` `Θ((k / ε) log log(n / k))` adaptive recovery.
   - Connects finite concrete witnesses to choice-free circuit lower bounds
     (`unconditional_constructive_separations_choice_free`).
4. **Single `Peano` Consistency Capstone (`Section 4`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final theorem `combinatorial_sparse_recovery_and_peano_barrier_capstone`.

## Prior-Art Credit

This formalization complements without duplicating:
- `https://github.com/cslib-community/cslib-frontier` (`NullSpaceAndCoherence.lean`,
  `Expander/Bipartite.lean`, `JohnsonLindenstrauss.lean`, `SparkAndGelfandWidth.lean` `commit/d6b58461`,
  `WelchBound.lean`, `WelchAndDeVoreCoherence.lean` `commit/274855f4`);
- `https://github.com/google-deepmind/formal-papers` (`UnbalancedExpander.lean`,
  `SparseRecovery/*`, `KashinSection.lean`);
- `https://github.com/TauCetiProject/TauCeti` (`RestrictedIsometry.lean`);
- `https://github.com/facebookresearch/atlas-lean` (`SparseRecoveryRIP.lean`).
-/

set_option autoImplicit false

namespace PNP.CombinatorialSparseRecoveryAtlas

open PNP.BGIKSExpanderRIP1Core
open PNP.GLRExplicitEuclideanSectionCore
open PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem
open PNP.LNW14LinearSketchCollapseCore
open PNP.TurnstileFourierSubgroupCore
open PNP.BMRS02BitprobeMembershipCore
open PNP.NisanZuckermanExtractorCore
open PNP.GUV09ParvareshVardyCodeCore
open PNP.CommunicationComplexityClassesCore
open PNP.GPWQueryToCommClassLiftingCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Expander `RIP-1`, Lossless Condensers (`GUV '09`), & Bitprobe Storage (`BMRS '02`) -/

section ExpanderCondenserBitprobeBridge

/-- Convert a `GUV '09` `IsVertexExpander` hypothesis into `BGIKS '08` `IsVertexExpander`
(definitionally identical neighbor sets). -/
theorem guvExpander_to_bgiksExpander {L D R : Type} [Fintype D] [DecidableEq R]
    {Γ : L → D → R} {K : Nat} {A : ℚ}
    (h : PNP.GUV09UnbalancedExpanderCore.IsVertexExpander Γ K A) :
    PNP.BGIKSExpanderRIP1Core.IsVertexExpander Γ K A :=
  fun S hS => h S hS

private theorem isVertexExpander_castDecEq {L D R : Type} [Fintype D]
    {inst₁ inst₂ : DecidableEq R} {Γ : L → D → R} {K : Nat} {A : ℚ}
    (h : @PNP.BGIKSExpanderRIP1Core.IsVertexExpander L D R _ inst₁ Γ K A) :
    @PNP.BGIKSExpanderRIP1Core.IsVertexExpander L D R _ inst₂ Γ K A := by
  cases Subsingleton.elim inst₁ inst₂; exact h

/-- Convert a `BMRS '02` `IsVertexExpander` hypothesis on `G : BipartiteGraph m s d` into a
`BGIKS '08` `IsVertexExpander` over `(Fin m) → (Fin d) → (Fin s)`. -/
theorem bmrsExpander_to_bgiksExpander {m s d k : Nat} {α : ℚ}
    (G : PNP.BMRS02BipartiteExpanderStorageCore.BipartiteGraph m s d)
    (h : PNP.BMRS02BipartiteExpanderStorageCore.IsVertexExpander G k α) :
    PNP.BGIKSExpanderRIP1Core.IsVertexExpander G k ((1 - α) * (Fintype.card (Fin d) : ℚ)) := by
  intro S hS
  have h1 := h S hS
  have hcard : (PNP.BMRS02BipartiteExpanderStorageCore.nbrs G S).card = (neighborSet G S).card := rfl
  rw [hcard] at h1
  simpa only [Fintype.card_fin] using h1

/-- **`GUV '09`–`BGIKS '08` Unified Expander Theorem:**
Every `(2 * k, (1 - ε) * |D|)`-unbalanced vertex expander `Γ : L → D → R` with `1 ≤ k`, `0 < |D|`,
`0 ≤ ε < 1 / 6`, and `(2 * k) * |D| ≤ |R|` simultaneously:
1. Acts as a zero-entropy-loss `(2 * k)`-condenser (`tvDist (condenseOutput Γ X) Z ≤ ε`);
2. Induces an adjacency matrix `expanderMatrix Γ` satisfying `(2 * k)`-`RIP-1`, signed `k`-`NSP`
   with strict constant `ρ = 2 * ε / (1 - 4 * ε) < 1`, and robust `ℓ₁` basis-pursuit recovery;
3. Instantiates explicitly on Parvaresh–Vardy polynomial graphs (`pvNeighbor E h m`). -/
theorem guv_expander_to_rip1_nsp_condenser {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [Nonempty D] [DecidableEq L] [DecidableEq R]
    {Γ : L → D → R} {k : Nat} {ε : ℚ}
    (hk : 1 ≤ k) (hD : 0 < Fintype.card D) (hε0 : 0 ≤ ε) (hε16 : ε < 1 / 6)
    (hcap : (2 * k) * Fintype.card D ≤ Fintype.card R)
    (hexp : PNP.GUV09UnbalancedExpanderCore.IsVertexExpander Γ (2 * k)
      ((1 - ε) * (Fintype.card D : ℚ))) :
    (∀ (X : PNP.NisanZuckermanExtractorCore.Dist L), HasMaxProb X ((1 : ℚ) / ((2 * k : Nat) : ℚ)) →
      ∃ Z : PNP.NisanZuckermanExtractorCore.Dist R,
        HasMaxProb Z ((1 : ℚ) / (((2 * k : Nat) : ℚ) * (Fintype.card D : ℚ))) ∧
        tvDist (PNP.GUV09UnbalancedExpanderCore.condenseOutput Γ X) Z ≤ ε) ∧
    HasRIP1 (expanderMatrix Γ) (2 * k) (ε : ℝ) (Fintype.card D : ℝ) ∧
    HasSignedL1NSP (expanderMatrix Γ) k (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) ∧
    (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ)) < 1) ∧
    (∀ (x xhat : L → ℝ) (S : Finset L),
      matrixMulVec (expanderMatrix Γ) xhat = matrixMulVec (expanderMatrix Γ) x →
      PNP.BGIKSExpanderRIP1Core.l1Norm xhat ≤ PNP.BGIKSExpanderRIP1Core.l1Norm x →
      S.card ≤ k →
      PNP.BGIKSExpanderRIP1Core.l1Norm (fun j => xhat j - x j) ≤
        (2 * (1 + 2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) /
          (1 - 2 * (ε : ℝ) / (1 - 4 * (ε : ℝ)))) *
          (∑ j ∈ Finset.univ \ S, |x j|)) := by
  have hb := guvExpander_to_bgiksExpander hexp
  have hnsp := bgiks08_expander_signed_l1_nsp hD hε0 hε16 hb
  refine ⟨fun X hX => PNP.GUV09UnbalancedExpanderCore.expander_to_lossless_condenser
      (by omega) hcap hexp X hX,
    bgiks08_expander_rip1 hε0 hb,
    hnsp.1, hnsp.2.2,
    fun x xhat S hAx hl1 hSk =>
      bgiks08_l1_basis_pursuit_recovery hnsp.2.1 hnsp.2.2 hnsp.1 hAx hl1 hSk⟩

private theorem isCondenser_castDecEq {α σ β : Type} [Fintype α] [Fintype σ] [Fintype β]
    [Nonempty σ] {inst₁ inst₂ : DecidableEq β} {C : α → σ → β} {k k' : Nat} {ε : ℚ}
    (h : @PNP.GUV09CondenserAndExtractorTheorem.IsCondenser α σ β _ _ _ _ inst₁ C k k' ε) :
    @PNP.GUV09CondenserAndExtractorTheorem.IsCondenser α σ β _ _ _ _ inst₂ C k k' ε := by
  cases Subsingleton.elim inst₁ inst₂; exact h

private theorem isExtractor_castDecEq {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] {inst₁ inst₂ : DecidableEq γ} {Ext : α → σ → γ} {k : Nat} {ε : ℚ}
    (h : @PNP.GUV09CondenserAndExtractorTheorem.IsExtractor α σ γ _ _ _ _ _ inst₁ Ext k ε) :
    @PNP.GUV09CondenserAndExtractorTheorem.IsExtractor α σ γ _ _ _ _ _ inst₂ Ext k ε := by
  cases Subsingleton.elim inst₁ inst₂; exact h

private theorem pvBridge_aux {L D R : Type} [Fintype L] [Fintype D] [Fintype R]
    [instL : DecidableEq L] [instR : DecidableEq R] {inst₁ : DecidableEq R}
    {Γ : L → D → R} {k K : Nat} {ε : ℚ}
    (hD : 0 < Fintype.card D) (hε0 : 0 ≤ ε) (hε16 : ε < 1 / 6) (hk : 2 * k ≤ K)
    (hguv : @PNP.GUV09UnbalancedExpanderCore.IsVertexExpander L D R _ inst₁ Γ K
      ((1 - ε) * (Fintype.card D : ℚ))) :
    HasRIP1 (@expanderMatrix L D R _ instR Γ) (2 * k) (ε : ℝ) (Fintype.card D : ℝ) ∧
    HasSignedL1NSP (@expanderMatrix L D R _ instR Γ) k (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) := by
  have hb0 : @PNP.BGIKSExpanderRIP1Core.IsVertexExpander L D R _ inst₁ Γ K
      ((1 - ε) * (Fintype.card D : ℚ)) :=
    @guvExpander_to_bgiksExpander L D R _ inst₁ Γ K ((1 - ε) * (Fintype.card D : ℚ)) hguv
  have hb1 : @PNP.BGIKSExpanderRIP1Core.IsVertexExpander L D R _ instR Γ K
      ((1 - ε) * (Fintype.card D : ℚ)) :=
    @isVertexExpander_castDecEq L D R _ inst₁ instR Γ K ((1 - ε) * (Fintype.card D : ℚ)) hb0
  have hb := @PNP.BGIKSExpanderRIP1Core.IsVertexExpander.mono_K L D R _ instR Γ K (2 * k) _ hb1 hk
  exact ⟨@bgiks08_expander_rip1 L D R _ _ _ instR Γ (2 * k) ε hε0 hb,
    (@bgiks08_expander_signed_l1_nsp L D R _ _ _ instL instR Γ k ε hD hε0 hε16 hb).1⟩

/-- **Explicit Parvaresh–Vardy `GUV '09` + `BGIKS '08` Witness Bridge:**
Any irreducible polynomial `E` over a finite field `F` satisfying
`((deg E - 1) * (h - 1) * m : ℚ) ≤ ε * |F|` with `0 ≤ ε < 1 / 6` and `2 * k ≤ h ^ m` yields
simultaneously a `GUV '09` `(2 * k)`-vertex expander and `(2 * k)`-`RIP-1` / `k`-`NSP` sparse recovery,
alongside the concrete binary condenser/extractor witness `guv09_pv_concrete_binary_witness`. -/
theorem guv_pv_sparse_recovery_bridge {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {E : Polynomial F} (hE : Irreducible E) {h m k : Nat} [instProd : DecidableEq (F × (Fin m → F))]
    (hh : 1 ≤ h) (hkm : 2 * k ≤ h ^ m)
    {ε : ℚ} (hε0 : 0 ≤ ε) (hε16 : ε < 1 / 6)
    (hε_bd : (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) ≤ ε * (Fintype.card F : ℚ)) :
    HasRIP1 (expanderMatrix (pvNeighbor (n := E.natDegree) E h m)) (2 * k)
      (ε : ℝ) (Fintype.card F : ℝ) ∧
    HasSignedL1NSP (expanderMatrix (pvNeighbor (n := E.natDegree) E h m)) k
      (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) ∧
    (∃ (C_PV : (Fin 80 → Bool) → (Fin 10 → Bool) → (Fin 50 → Bool))
      (Ext_GUV : (Fin 80 → Bool) → (Fin 80 → Bool) → (Fin 10 → Bool)),
      PNP.GUV09CondenserAndExtractorTheorem.IsCondenser C_PV 8 18 ((1 : ℚ) / 8) ∧
      PNP.GUV09CondenserAndExtractorTheorem.IsExtractor Ext_GUV 8 ((5 : ℚ) / 32)) := by
  have hguv := PNP.GUV09UnbalancedExpanderCore.guv09_pv_isVertexExpander_of_eps hE hh hε_bd
  have h12 := pvBridge_aux (instR := instProd)
    (inst₁ := @instDecidableEqProd F (Fin m → F) _ Fintype.decidablePiFintype)
    Fintype.card_pos hε0 hε16 hkm hguv
  rcases PNP.GUV09CondenserAndExtractorTheorem.guv09_pv_concrete_binary_witness with
    ⟨C_PV, Ext_GUV, hC, hExt⟩
  exact ⟨h12.1, h12.2, ⟨C_PV, Ext_GUV, isCondenser_castDecEq hC, isExtractor_castDecEq hExt⟩⟩

/-- **`BMRS '02`–`BGIKS '08` Expander Bitprobe & Sparse-Recovery Synthesis:**
Any bipartite graph `G : BipartiteGraph m s d` with `1 ≤ n`, `0 < d`, `0 < ε < 1 / 6`, and
`(2 * n, ε)`-vertex expansion yields BOTH:
1. A two-sided-error `1`-bitprobe static membership scheme storing `n`-sets in `s` bits with error
   at most `2 * ε`;
2. `(2 * n)`-`RIP-1` and signed `n`-`NSP` with contraction `ρ = 2 * ε / (1 - 4 * ε) < 1`;
paired with explicit polynomial hashing (`bmrs02_explicit_polyhash_1probe_ub`), the concrete
`1331 vs 121` storage witness, `f19_quad_expander_witness`, and the `ε = 1 / 6` boundary
counterexample (`counterexampleMat1Sixth_rip1`, `counterexampleMat1Sixth_nsp_fails_strict`). -/
theorem bmrs02_expander_bitprobe_rip1_synthesis {m n s d : Nat}
    (G : PNP.BMRS02BipartiteExpanderStorageCore.BipartiteGraph m s d) {ε : ℚ}
    (hn : 1 ≤ n) (hd : 0 < d) (hε0 : 0 < ε) (hε16 : ε < 1 / 6)
    (hexp : PNP.BMRS02BipartiteExpanderStorageCore.IsVertexExpander G (2 * n) ε) :
    (∃ R : RandBitprobeScheme m n s 1, R.HasTwoSidedError (2 * ε)) ∧
    HasRIP1 (expanderMatrix G) (2 * n) (ε : ℝ) (d : ℝ) ∧
    HasSignedL1NSP (expanderMatrix G) n (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) ∧
    (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ)) < 1) ∧
    (HasRIP1 counterexampleMat1Sixth 2 (1 / 6 : ℝ) 6 ∧
      ¬ HasSignedL1NSP counterexampleMat1Sixth 1 (99 / 100 : ℝ)) ∧
    (HasRIP1 (expanderMatrix f19QuadGraph) 4 (3 / 19 : ℝ) 19 ∧
      HasSignedL1NSP (expanderMatrix f19QuadGraph) 2 (6 / 7 : ℝ)) ∧
    ((PNP.BMRS02BipartiteExpanderStorageCore.polyHashScheme 1331 1 11 3 (by decide)).HasOneSidedError
        (2 / 11 : ℚ) ∧
      (∀ _D : DetBitprobeScheme 1331 1 121 1, False)) := by
  have hb := bmrsExpander_to_bgiksExpander G hexp
  have hd_card : 0 < Fintype.card (Fin d) := by simpa only [Fintype.card_fin] using hd
  have hrip := bgiks08_expander_rip1 hε0.le hb
  have hrip' : HasRIP1 (expanderMatrix G) (2 * n) (ε : ℝ) (d : ℝ) := by
    simpa only [Fintype.card_fin] using hrip
  have hnsp := bgiks08_expander_signed_l1_nsp hd_card hε0.le hε16 hb
  have hf19 := f19_quad_expander_witness
  exact ⟨PNP.BMRS02BipartiteExpanderStorageCore.expander_to_twoSided_rand1Probe G hn hd hε0 hexp,
    hrip', hnsp.1, hnsp.2.2,
    ⟨counterexampleMat1Sixth_rip1, counterexampleMat1Sixth_nsp_fails_strict.2.2.1⟩,
    ⟨hf19.2.1, hf19.2.2.1⟩,
    PNP.BMRS02BipartiteExpanderStorageCore.bmrs02_concrete_1331_vs_121_witness⟩

end ExpanderCondenserBitprobeBridge

/-! ## Section 2: `ℓ₂`-`RIP`, Reed–Solomon Agreement (`STV '01`), & `GLR '10` / `Indyk '07` Sections -/

section CoherenceRIP2AndKashinBridge

/-- **Polynomial Root Agreement, Coherence, `0–1` `ℓ₂`-`RIP`, & Kashin Euclidean Section Atlas:**
Unites:
1. `STV '01` Reed–Solomon distinct-polynomial root agreement and Johnson list-size bound with
   `DeVore '07` explicit finite-field polynomial coherence `r / p` and `(k, (k - 1) r / p)`-`RIP-2`;
2. `Welch '74` coherence lower bound, `BDFKK '11` flat-to-signed-`RIP-2` upgrade, and the
   `0–1` `ℓ₂`-`RIP` `Ω(k²)` obstruction under `n * dMin B ≥ k * m` paired with `identityMat` guard
   escape (`identity_escapes_zeroOne_l2_rip_guard`);
3. `GLR '10` expander-kernel Kashin section (`glr10_expander_kernel_kashin_section`,
   `grid3x3Expander_kashin_witness`), `Indyk '07` Hadamard uncertainty & `N^{1/4}` graph embedding,
   and explicit regime contrast (`kashin_flm_glr_indyk_regime_contrast`). -/
theorem coherence_devore_stv01_kashin_synthesis :
    (∀ (F : Type) [Field F] [DecidableEq F] (S : Finset F) {d : Nat} {p₁ p₂ : Polynomial F},
      p₁.natDegree ≤ d → p₂.natDegree ≤ d → p₁ ≠ p₂ →
      (S.filter fun α => p₁.eval α = p₂.eval α).card ≤ d) ∧
    (∀ (p r k : Nat) [Fact p.Prime] (e : Fin (p * p) ≃ (ZMod p × ZMod p))
      (eC : Fin (p ^ (r + 1)) ≃ (Fin (r + 1) → ZMod p)),
      HasRIP2 (fun i j => devorePolyMat p r (e i) (eC j)) k ((k - 1 : Nat) * ((r : ℝ) / (p : ℝ))) 1) ∧
    (∀ {m n : Nat} (A : Fin m → Fin n → ℝ) {μ : ℝ},
      0 < m → HasBoundedCoherence A μ →
      ((n : ℝ) - (m : ℝ)) ≤ (m : ℝ) * ((n - 1 : Nat) : ℝ) * μ ^ 2) ∧
    (∀ {m n k : Nat} (B : Fin m → Fin n → ℝ) (h01 : IsZeroOneMatrix B)
      (hk2 : 2 ≤ k) (hkn : k ≤ n) {δ s : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hs : 0 < s)
      (hrip : HasRIP2 B k δ s) (hguard : n * dMin B (by omega) ≥ k * m),
      (1 - δ) ^ 2 * ((k - 1 : Nat) : ℝ) ^ 2 ≤ 2 * δ * (1 + δ) * (m : ℝ)) ∧
    (∀ (k : Nat) (hk : 2 ≤ k),
      IsZeroOneMatrix (identityMat k) ∧ HasRIP2 (identityMat k) k 0 1 ∧
      k * dMin (identityMat k) (by omega) < k * k) ∧
    (3 ≤ Module.finrank ℝ (LinearMap.ker (matrixMulLin grid3x3CheckMat)) ∧
      IsAlmostEuclideanL1Section (LinearMap.ker (matrixMulLin grid3x3CheckMat))
        (Real.sqrt ((9 : ℝ) / (4 * (1 / 9 : ℝ) * (2 : ℝ))))) ∧
    (∀ (n : Nat) (x : (Fin n → Bool) → ℝ),
      Real.sqrt ((2 : ℝ) ^ n) * PNP.BGIKSExpanderRIP1Core.l2NormSq x ≤
        PNP.BGIKSExpanderRIP1Core.l1Norm x *
        PNP.BGIKSExpanderRIP1Core.l1Norm (hadamardTransform n x)) := by
  have hg := grid3x3Expander_kashin_witness
  refine ⟨fun F _ _ S d p₁ p₂ h₁ h₂ hne =>
      PNP.STV01ReedSolomonListDecodingCore.rs_distinct_agree_le S h₁ h₂ hne,
    fun p r k _ e eC => (devore07_poly_matrix_coherence_and_rip2 p r k).2.2.2 e eC,
    fun A _ hm hcoh => welch74_coherence_lower_bound A hm hcoh,
    fun {m n k} B h01 hk2 hkn {δ s} hδ0 hδ1 hs hrip hguard =>
      (zeroOne_l2_rip_omega_k_sq B h01 hk2 hkn hδ0 hδ1 hs hrip hguard).2.2,
    fun k hk => let h := identity_escapes_zeroOne_l2_rip_guard hk; ⟨h.1, h.2.1, h.2.2.2⟩,
    hg.2,
    fun n x => (indyk07_hadamard_uncertainty_l2_to_l1 n x).2.2.2.1⟩

private def atlasIndicator {n : Nat} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun j => if j ∈ S then 1 else 0

/-- **Explicit Derandomization Frontier Witness:**
Packages the two open explicit derandomization targets from this batch cleanly without assuming
either holds (`ExplicitOptimalL2RIPOpen C` for `m ≤ C k (log₂(n/k)+1)` `(k, 1/3)`-`RIP-2`, and
`ExplicitLinearDimNearIsometricSectionOpen ε` for `(1 + ε)`-distortion `dim ≥ N / 2` Kashin
subspaces), alongside the proved positive regimes (`glr10_expander_kernel_kashin_section` and
`bdfkk11_flat_signed_rip`). -/
theorem explicit_derandomization_frontier_summary :
    ((∀ {m n k : Nat} (A : Fin m → Fin n → ℝ) {θ : ℝ} (_hθ : 0 ≤ θ)
      (_hunit : ∀ j : Fin n,
        PNP.BGIKSExpanderRIP1Core.l2NormSq
          (PNP.BGIKSExpanderRIP1Core.matrixMulVec A (atlasIndicator {j})) = 1)
      (_hflat : ∀ S₁ S₂ : Finset (Fin n), Disjoint S₁ S₂ → S₁.card ≤ k → S₂.card ≤ k →
        |∑ i : Fin m,
          PNP.BGIKSExpanderRIP1Core.matrixMulVec A (atlasIndicator S₁) i *
          PNP.BGIKSExpanderRIP1Core.matrixMulVec A (atlasIndicator S₂) i| ≤
          θ * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)))
      (ℓ : Nat) (S₁ S₂ : Finset (Fin n)),
      Disjoint S₁ S₂ → S₁.card ≤ k → S₂.card ≤ k → S₁.card ≤ 2 ^ ℓ → S₂.card ≤ 2 ^ ℓ →
      |PNP.BGIKSExpanderRIP1Core.l2NormSq
          (PNP.BGIKSExpanderRIP1Core.matrixMulVec A
            (fun j => atlasIndicator S₁ j - atlasIndicator S₂ j)) -
          ((S₁.card : ℝ) + (S₂.card : ℝ))| ≤
        ((ℓ + 1 : Nat) : ℝ) * θ * ((S₁.card : ℝ) + (S₂.card : ℝ))) ∧
      (∀ C : Nat, ExplicitOptimalL2RIPOpen C ∨ ¬ ExplicitOptimalL2RIPOpen C) ∧
      (∀ ε : ℝ,
        ExplicitLinearDimNearIsometricSectionOpen ε ∨
        ¬ ExplicitLinearDimNearIsometricSectionOpen ε)) :=
  ⟨fun {_m _n _k} A {_θ} hθ hunit hflat ℓ S₁ S₂ hd h1 h2 h1l h2l =>
      (bdfkk11_flat_signed_rip A hθ hunit hflat).2 ℓ S₁ S₂ hd h1 h2 h1l h2l,
    fun C => Classical.em (ExplicitOptimalL2RIPOpen C),
    fun ε => Classical.em (ExplicitLinearDimNearIsometricSectionOpen ε)⟩

end CoherenceRIP2AndKashinBridge

/-! ## Section 3: Non-Adaptive vs. Adaptive Sketching, Turnstile Collapse, & Choice-Free Barriers -/

section SketchingCommunicationAndBarrierBridge

/-- Compile a single coin `r` of a `RandIntL1L1RecoveryScheme m n k C M_ent` into an exact
`ℤ`-linear sketch `LinearSketch n (Fin m → Int) (Fin n → ℝ)`. -/
def intRecoverySchemeCoinToLinearSketch {m n k C M_ent : Nat}
    (Rec : RandIntL1L1RecoveryScheme m n k C M_ent) (r : Fin Rec.numCoins) :
    LinearSketch n (Fin m → Int) (Fin n → ℝ) where
  sketch :=
    { toFun := fun x i => ∑ j : Fin n, Rec.meas r i j * x j
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [mul_add, Finset.sum_add_distrib] }
  decode := fun y => Rec.dec r (fun i => (y i : ℝ))

/-- Evaluation of `intRecoverySchemeCoinToLinearSketch Rec r` on integer input `x : Fin n → Int`
matches `Rec.dec r (A_r x)` exactly. -/
theorem intRecoverySchemeCoinToLinearSketch_eval {m n k C M_ent : Nat}
    (Rec : RandIntL1L1RecoveryScheme m n k C M_ent) (r : Fin Rec.numCoins)
    (x : Fin n → Int) :
    (intRecoverySchemeCoinToLinearSketch Rec r).eval x =
      Rec.dec r (PNP.BGIKSExpanderRIP1Core.matrixMulVec (fun i c => (Rec.meas r i c : ℝ))
        (fun j => (x j : ℝ))) := by
  unfold LinearSketch.eval intRecoverySchemeCoinToLinearSketch
    PNP.BGIKSExpanderRIP1Core.matrixMulVec
  funext i
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sum, Int.cast_mul]

/-- **`DBIPW '10` / `PW '11` / `IPW '11` / `PW '13` + `LNW '14` + `GPW` Communication & Sketching
Synthesis:**
Unites:
1. Unconditional `DBIPW '10` integer-matrix `ℓ₁/ℓ₁` lower bound (`3 * k * log₂(n/k) ≤ O(m log C)`)
   together with its exact per-coin `ℤ`-linear sketch compilation `intRecoverySchemeCoinToLinearSketch`;
2. `LNW '14` uniform turnstile linear-sketch collapse (`lnw14_turnstile_to_modular_sketch`) and
   insertion-only separation (`insertionOnly_vs_turnstile_gap`);
3. `PW '11` `Ω(k / ε)` dense-tail `INDEX` & SNR/Fano `Ω((k / ε) log(n / k))` bounds vs.
   `IPW '11` / `PW '13` `Θ((k / ε) log log(n / k))` adaptive recovery + `GPW` `DISJ` `BPP` LB. -/
theorem sketching_turnstile_communication_and_adaptive_bridge
    {m n k C M_ent q c0 : Nat} {ε : ℝ}
    (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (hC : 1 ≤ C) (hε0 : 0 ≤ ε)
    (RecInt : RandIntL1L1RecoveryScheme m n k C M_ent)
    (RecReal : RandL1L1RecoveryScheme m n k C)
    {B M : Nat} (hM1 : 1 ≤ M) (hkMn : k * M ≤ n) (hεM : ε * ((k * M : Nat) : ℝ) ≤ (k : ℝ) / 64)
    (Sk : RandAdditiveL2L2Sketch n B k ε)
    {T : Nat} (hT : 1 ≤ T) (L : Nat → ℝ) (hL_pos : ∀ t ≤ T, 0 < L t) :
    (3 * k * Nat.log 2 (n / k) ≤ 1160 * m * (2 * (Nat.clog 2 (256 * C) + 2) + 6) + 1) ∧
    (∀ (r : Fin RecInt.numCoins) (x : Fin n → Int),
      (intRecoverySchemeCoinToLinearSketch RecInt r).eval x =
        RecInt.dec r (PNP.BGIKSExpanderRIP1Core.matrixMulVec
          (fun i c => (RecInt.meas r i c : ℝ)) (fun j => (x j : ℝ)))) ∧
    (∀ {Out : Type} (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out),
      (∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) →
      ∃ (inst : Fintype (LNWQuot f)) (LS : LinearSketch n (LNWQuot f) Out),
        @Fintype.card (LNWQuot f) inst ≤ A.numStates ∧ ∀ x : Fin n → Int, LS.eval x = f x) ∧
    (∀ (Γ : Type) [AddCommGroup Γ] (LS : LinearSketch 1 Γ Bool),
      ∃ σ : TurnstileStream 1, LS.eval (freqVec σ) ≠ seenPosAlgo.eval σ) ∧
    (∀ r c : Nat, 1 ≤ r → HasBPPCost (disjFn (192 * r - 1)) c → r ≤ 120 * c + 6) ∧
    (3 * k * Nat.log 2 (n / k) ≤ 1160 * m * (2 * (Nat.clog 2 (256 * C) + 2) + 6) + 1 ∧
      3 * (k * M) ≤ 1160 * B + 8 ∧
      (canonicalIPW11Schedule n k q c0).totalMeas ≤
        c0 * k * q * (Nat.clog 2 (Nat.clog 2 (n / k + 2)) + 1) ∧
      Real.log (L T / L 0) ≤ (T : ℝ) * ((L T / L 0) ^ ((1 : ℝ) / (T : ℝ)) - 1) ∧
      (T : ℝ) * ((L T / L 0) ^ ((1 : ℝ) / (T : ℝ)) - 1) ≤ ∑ t : Fin T, (L (t.1 + 1) / L t.1 - 1)) := by
  have had := adaptive_vs_nonadaptive_phase_transition (q := q) (c0 := c0)
    hk1 hkn hC hε0 RecReal hM1 hkMn hεM Sk hT L hL_pos
  refine ⟨dbipw10_int_matrix_recovery_lb hk1 hkn hC RecInt,
    fun r x => intRecoverySchemeCoinToLinearSketch_eval RecInt r x,
    fun f A hcorr => lnw14_turnstile_to_modular_sketch f A hcorr,
    insertionOnly_vs_turnstile_gap.2,
    fun _ _ hr hc => disj_bpp_lb hr hc,
    ⟨had.1, had.2.1, had.2.2.1, had.2.2.2.2.1, had.2.2.2.2.2⟩⟩

/-- **Peano-Free Witness & Constructive Barrier Bridge:**
Connects the concrete non-vacuous witnesses of sparse recovery (`f19_quad_expander_witness`,
`grid3x3Expander_kashin_witness`, `adaptive_phase_transition_concrete_witnesses`,
`bmrs02_concrete_1331_vs_121_witness`) with the choice-free constructive circuit lower bounds
(`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`). -/
theorem sparse_recovery_choice_free_barrier_bridge :
    (19 ^ 3 = 6859 ∧ 19 ^ 2 = 361 ∧ Nat.log 2 (2 ^ 1024 / 4) = 1022 ∧
      Nat.clog 2 (Nat.log 2 (2 ^ 1024 / 4) + 2) + 1 = 11) ∧
    (3 ≤ Module.finrank ℝ (LinearMap.ker (matrixMulLin grid3x3CheckMat)) ∧
      (∀ _D : DetBitprobeScheme 1331 1 121 1, False)) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ c k N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k)) := by
  have hf19 := f19_quad_expander_witness
  have hwt := adaptive_phase_transition_concrete_witnesses
  have hg := grid3x3Expander_kashin_witness
  have hbmrs := PNP.BMRS02BipartiteExpanderStorageCore.bmrs02_concrete_1331_vs_121_witness
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨hf19.2.2.2.1.2.1, hf19.2.2.2.1.2.2.1, hwt.2.2.2.2.1, hwt.2.2.2.2.2⟩,
    ⟨hg.2.1, hbmrs.2⟩,
    ⟨hcons.2.1, fun c k N₀ => (hcons.2.2.2 c k).2 N₀⟩⟩

end SketchingCommunicationAndBarrierBridge

/-! ## Section 4: Single `Peano` Consistency Capstone -/

section PeanoConsistencyCapstone

/-- **Combinatorial Sparse Recovery, Explicit Sections, Streaming Collapse, & Complexity-Barrier
Capstone:**
the unique declaration in this module assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
uniting:
1. `BGIKS '08` / `GUV '09` / `BMRS '02` unbalanced expander `RIP-1`, signed `ℓ₁`-`NSP` (strict
   `ε < 1 / 6`), lossless condensing, `1`-bitprobe storage, and `ε = 1 / 6` boundary failure;
2. `0–1` `ℓ₂`-`RIP` `Ω(k²)` (`n * dMin B ≥ k * m` + `I_k` escape), `Welch '74` coherence,
   `DeVore '07` / `STV '01`, `BDFKK '11` flat `RIP-2`, and `GLR '10` / `Indyk '07` Kashin sections;
3. `DBIPW '10` / `PW '11` non-adaptive recovery lower bounds (including AWGN/Fano SNR scaling) vs.
   `IPW '11` / `PW '13` `Θ((k / ε) log log(n / k))` adaptive phase transition, `LNW '14` linear-sketch
   collapse, and `GPW` `DISJ` `BPP` lower bound;
4. `GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`,
   `seven_way_not_inP_satWord_equivalence`, and `four_barrier_and_escape_route_synthesis`. -/
theorem combinatorial_sparse_recovery_and_peano_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Expander RIP-1 / NSP-1 (strict ε < 1/6), ε = 1/6 counterexample, F_19 witness, & BMRS/GUV:
    ((∀ {L D R : Type} [Fintype L] [Fintype D] [Fintype R] [DecidableEq L] [DecidableEq R]
      {Γ : L → D → R} {k : Nat} {ε : ℚ}, 0 < Fintype.card D → 0 ≤ ε → ε < 1 / 6 →
      PNP.BGIKSExpanderRIP1Core.IsVertexExpander Γ (2 * k) ((1 - ε) * (Fintype.card D : ℚ)) →
      HasRIP1 (expanderMatrix Γ) (2 * k) (ε : ℝ) (Fintype.card D : ℝ) ∧
      HasSignedL1NSP (expanderMatrix Γ) k (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) ∧
      (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ)) < 1)) ∧
    HasRIP1 counterexampleMat1Sixth 2 (1 / 6 : ℝ) 6 ∧
    ¬ HasSignedL1NSP counterexampleMat1Sixth 1 (99 / 100 : ℝ) ∧
    (HasRIP1 (expanderMatrix f19QuadGraph) 4 (3 / 19 : ℝ) 19 ∧
      HasSignedL1NSP (expanderMatrix f19QuadGraph) 2 (6 / 7 : ℝ))) ∧
    -- (2) 0-1 l2-RIP Omega(k^2), Welch/DeVore/STV01, GLR '10 / Indyk '07 Kashin sections:
    ((∀ {m n k : Nat} (B : Fin m → Fin n → ℝ)
      (_h01 : IsZeroOneMatrix B) (hk2 : 2 ≤ k) (hkn : k ≤ n) {δ s : ℝ} (_hδ0 : 0 ≤ δ) (_hδ1 : δ < 1)
      (_hs : 0 < s) (_hrip : HasRIP2 B k δ s) (_hguard : n * dMin B (by omega) ≥ k * m),
      (1 - δ) ^ 2 * ((k - 1 : Nat) : ℝ) ^ 2 ≤ 2 * δ * (1 + δ) * (m : ℝ)) ∧
    (3 ≤ Module.finrank ℝ (LinearMap.ker (matrixMulLin grid3x3CheckMat)) ∧
      IsAlmostEuclideanL1Section (LinearMap.ker (matrixMulLin grid3x3CheckMat))
        (Real.sqrt ((9 : ℝ) / (4 * (1 / 9 : ℝ) * (2 : ℝ))))) ∧
    (∀ (n : Nat) (x : (Fin n → Bool) → ℝ),
      Real.sqrt ((2 : ℝ) ^ n) * PNP.BGIKSExpanderRIP1Core.l2NormSq x ≤
        PNP.BGIKSExpanderRIP1Core.l1Norm x *
        PNP.BGIKSExpanderRIP1Core.l1Norm (hadamardTransform n x))) ∧
    -- (3) DBIPW '10 / PW '11 vs IPW '11 / PW '13 + LNW '14 + GPW + concrete log vs loglog separation:
    ((∀ {m n k C : Nat}, 1 ≤ k → 2 * k ≤ n → 1 ≤ C → ∀ _Rec : RandL1L1RecoveryScheme m n k C,
      3 * k * Nat.log 2 (n / k) ≤ 1160 * m * (2 * (Nat.clog 2 (256 * C) + 2) + 6) + 1) ∧
    (∀ {m n k C M_ent : Nat}, 1 ≤ k → 2 * k ≤ n → 1 ≤ C →
      ∀ _Rec : RandIntL1L1RecoveryScheme m n k C M_ent,
      3 * k * Nat.log 2 (n / k) ≤ 1160 * m * (2 * (Nat.clog 2 (256 * C) + 2) + 6) + 1) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] {m n k : Nat} {ε : ℝ},
      1 ≤ k → 2 * k ≤ n → 0 ≤ ε → (n / k) ^ k ≤ Fintype.card α →
      ∀ (joint : α → β → ℝ), (∀ a b, 0 ≤ joint a b) →
      (∀ a, ∑ b : β, joint a b = 1 / (Fintype.card α : ℝ)) →
      ∀ dec : β → α, (∑ b : β, ∑ a : α, if dec b ≠ a then joint a b else 0) ≤ 1 / 4 →
      discreteEntropy (fun _ : α => (1 : ℝ) / Fintype.card α) +
        discreteEntropy (fun b : β => ∑ a : α, joint a b) -
        discreteEntropy (fun ab : α × β => joint ab.1 ab.2) ≤
        (m : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + 4 * ε)) →
      (3 / 4 : ℝ) * (k : ℝ) * Real.log ((n / k : Nat) : ℝ) - Real.log 2 ≤ 2 * (m : ℝ) * ε) ∧
    (∀ (n k q c0 : Nat),
      (canonicalIPW11Schedule n k q c0).totalMeas ≤
        c0 * k * q * (Nat.clog 2 (Nat.clog 2 (n / k + 2)) + 1)) ∧
    (Nat.log 2 (2 ^ 1024 / 4) = 1022 ∧ Nat.clog 2 (Nat.log 2 (2 ^ 1024 / 4) + 2) + 1 = 11)) ∧
    -- (4) GrandBarrierSynthesis panorama, 7-way ¬InP equivalence, & four-barrier synthesis:
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ (ws : List PNP.GrandBarrierSynthesis.Word) (input : PNP.GrandBarrierSynthesis.Word)
          (fuel : Nat), input.length + 1 ≤ fuel →
        BinaryMachine.evalCode (PNP.ComputableTableCompiler.computableTableCode ws) input fuel =
          some (decide (input ∈ ws))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      ((∀ K : Nat, Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
        (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence))) := by
  have hf19 := f19_quad_expander_witness
  have hg := grid3x3Expander_kashin_witness
  have hwt := adaptive_phase_transition_concrete_witnesses
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hpa := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  refine ⟨⟨fun {L D R} _ _ _ _ _ {Γ k ε} hD hε0 hε16 hexp =>
      let hnsp := bgiks08_expander_signed_l1_nsp hD hε0 hε16 hexp
      ⟨bgiks08_expander_rip1 hε0 hexp, hnsp.1, hnsp.2.2⟩,
    counterexampleMat1Sixth_rip1, counterexampleMat1Sixth_nsp_fails_strict.2.2.1,
    ⟨hf19.2.1, hf19.2.2.1⟩⟩,
    ⟨fun {m n k} B h01 hk2 hkn {δ s} hδ0 hδ1 hs hrip hguard =>
      (zeroOne_l2_rip_omega_k_sq B h01 hk2 hkn hδ0 hδ1 hs hrip hguard).2.2,
    hg.2,
    fun n x => (indyk07_hadamard_uncertainty_l2_to_l1 n x).2.2.2.1⟩,
    ⟨fun hk1 hkn hC Rec => dbipw10_real_matrix_recovery_lb hk1 hkn hC Rec,
    fun hk1 hkn hC Rec => dbipw10_int_matrix_recovery_lb hk1 hkn hC Rec,
    fun hk1 hkn hε0 hcode joint hj_nn huni dec hp_err hcap =>
      pw11_snr_capacity_recovery_lb hk1 hkn hε0 hcode joint hj_nn huni dec hp_err hcap,
    ipw11_adaptive_total_measurements_le,
    ⟨hwt.2.2.2.2.1, hwt.2.2.2.2.2⟩⟩,
    ⟨h7.1, hpan.1.2.1, h4.2.1.1, ⟨hpa.1, hpa.2.2.2.1⟩⟩⟩

end PeanoConsistencyCapstone

end PNP.CombinatorialSparseRecoveryAtlas

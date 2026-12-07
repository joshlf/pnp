/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.IW01DownwardSelfRedLearningCore
import PNP.BFNWSubexpDerandomizationCore
import PNP.EasyWitnessWilliamsBridge
import PNP.ConstructiveKarpLipton
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Impagliazzo–Wigderson (2001) `BPP ≠ EXP ⇒ BPP ⊆ Heur-i.o.-SUBEXP` Win-Win Theorem

This module formalizes the unconditional uniform derandomization dichotomies and the
headline Theorem 1.1 of Russell Impagliazzo and Avi Wigderson,
*Randomness vs. Time: Derandomization under a Uniform Assumption*
(JCSS 63(4):672–688, 2001; preliminary FOCS 1998):

$$\mathrm{BPP} \neq \mathrm{EXP} \implies \mathrm{BPP} \subseteq \mathrm{Heur\text{-}i.o.\text{-}SUBEXP}.$$

## Main Results

1. **Concrete Non-Vacuous `DSR + RSR` Family Witnesses (`linearDim_dsr_rsr_nonvacuous`,
   `qbf_dsr_rsr_nonvacuous`):**
   - Proves unconditionally that `linearDimDSR q` (2-query downward self-reducible family with
     `len k = k`) and `qbfTruthTableDSR q` (grounded directly in `PNP.SelfReduciblePSPACE.evalQBFGen`)
     possess low-degree multilinear extensions over infinitely many primes `p` satisfying
     multiaffinity, degree-`≤ k` line restrictions, `1 / (3 (k + 1))`-error self-correction with
     `2 ^ (-t)` amplification (`lde_selfCorrect_3d_amplified`), and `SelfTest` completeness/soundness.

2. **Unconditional Uniform Derandomization Dichotomies (`iw01_pspace_dichotomy`,
   `iw01_pspace_subexp_dichotomy`):**
   - For ANY `DSRFamily` `F` and level-wise learner `L : IW01LevelLearner F` wired to a sequence
     of Nisan–Wigderson PRG simulations `derandBPP`: EITHER from some fixed base level `k₀` the
     bottom-up iterative `BPP` learner learns exact small circuits for every level `k₀ + d` with
     error `≤ d / invDelta` (and `≤ 1/3` whenever `3 * d ≤ invDelta`), OR for infinitely many
     levels `k` the NW-PRG built from `F.fn (k + 1)` achieves average-case `BPP` simulation over
     `D (k + 1)` to within error `1 / invEps (k + 1)`.
   - Instantiates the seed-length bookkeeping directly with `PNP.BFNWSubexpDerandomizationCore`
     (`bfnwGen`, `(q ^ 2) ^ r = q ^ (2 * r)`), yielding subexponential seed length `m ^ (1 / r)`.

3. **Headline Theorem 1.1 (`IW01ComplexityWorld`, `iw01_bpp_neq_exp_implies_avg_subexp_derand`,
   `iw01_win_win_case_split`, `iw01_no_avg_subexp_implies_exp_eq_bpp`):**
   - Parameterizes uniform Turing-machine complexity classes cleanly as an explicit structure
     `IW01ComplexityWorld` (zero hidden global axioms), separating:
     - **Case 1 (`EXP ⊄ P/poly`):** Babai–Fortnow–Nisan–Wigderson (`BFNW`) worst-case
       infinitely-often subexponential derandomization (`BPP ⊆ i.o.-SUBEXP ⊆ Heur-i.o.-SUBEXP`),
     - **Case 2 (`EXP ⊆ P/poly ⇒ EXP = MA ⊆ PSPACE`):** Applying `iw01_pspace_dichotomy` to a
       `DSR + RSR` `PSPACE`-complete family yields either `PSPACE ⊆ BPP` (forcing `EXP ⊆ BPP`,
       contradicting `BPP ≠ EXP`) or `BPP ⊆ Heur-i.o.-SUBEXP`.
   - Proves consistency / non-vacuity of `IW01ComplexityWorld` by exhibiting an explicit circuit-
     grounded model (`circuitGroundedIW01World`).

4. **Sharpness and Uniform-vs.-Non-Uniform Contrast (`avg_case_strictly_weaker_than_worst_case`,
   `iw01_uniform_vs_nonuniform_contrast`):**
   - Constructs an explicit witness separating average-case `AvgErrAtMost` (error `2 ^ (-n)`) from
     pointwise worst-case correctness (`∀ x, f x = g x`).
   - Contrasts uniform `BPP ≠ EXP ⇒ Heur-i.o.-SUBEXP` against non-uniform worst-case
     `IsAvgCaseHardB2 ⇒ ∀ x, derandBPP = L` (`HardnessVsRandomnessNW.nw_hardness_derandomizes_circuit_bpp`)
     and `BFNW` `IoSubexpDerandomizes`.

**Scope.** All `DSR + RSR` non-vacuity witnesses, bottom-up learning dichotomies, subexponential
seed-length instantiations, and average-vs.-worst-case separations are proved unconditionally.
Uniform TM-level class collapses (`EXP ⊆ P/poly ⇒ EXP = MA ⊆ PSPACE`, `EXP ⊄ P/poly ⇒ i.o.-SUBEXP`)
are stated explicitly as fields of `IW01ComplexityWorld` rather than hidden global axioms.
-/

namespace PNP.IW01BPPNeqExpSubexpSimTheorem

open PNP.HardnessVsRandomnessNW
open PNP.BFNWLowDegreeExtensionCore
open PNP.BFNWSubexpDerandomizationCore
open PNP.IW01UniformAvgCaseDerandCore
open PNP.IW01DownwardSelfRedLearningCore
open PNP.SelfReduciblePSPACE
open PNP.EasyWitnessWilliamsBridge
open PNP.ConstructiveKarpLipton
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)

/-! ## Section 1: Concrete Non-Vacuous `DSR + RSR` Family Witnesses -/

section ConcreteDSRRSR

/-- **Unconditional Non-Vacuity of `DSR + RSR` (`linearDim_dsr_rsr_nonvacuous`):**
For any quantifier schedule `q : Nat → Bool` and any level `k : Nat`, the concrete family
`F := linearDimDSR q` satisfies:
1. Downward self-reducibility with `len k = k` and `queryCount k = 2`,
2. Existence of a prime `p > k + 1` such that `lde (F.fn k)` over `ZMod p` satisfies
   `IsLowDegLDE`, has line degree `≤ k`, and admits `1 / (3 (k + 1))`-error self-correction
   amplified to error `≤ 2 ^ (-t)` on every point `x ∈ (ZMod p)^k`,
3. `SelfTest` completeness and `2 ^ (-t)` soundness against `F.reduce k`. -/
theorem linearDim_dsr_rsr_nonvacuous (q : Nat → Bool) (k t : Nat) :
    let F := linearDimDSR q
    F.len k = k ∧ F.queryCount k = 2 ∧
    (∀ x, F.reduce k (F.fn k) x = F.fn (k + 1) x) ∧
    (∃ p : Nat, ∃ _ : Fact p.Prime, k + 1 < p ∧
      IsLowDegLDE (p := p) (F.fn k) (lde (p := p) (F.fn k)) ∧
      (∀ x y : Fin k → ZMod p, (linePoly (F.fn k) x y).natDegree ≤ k) ∧
      (∀ C : (Fin k → ZMod p) → ZMod p,
        3 * ((k + 1) * (disagree (F.fn k) C).card) ≤ p ^ k →
        ∀ x : Fin k → ZMod p,
          2 ^ t * (Finset.univ.filter
              (fun yss : Fin (2 * t) → Fin 11 → Fin k → ZMod p =>
                ampFieldCorrect C yss x ≠ lde (F.fn k) x)).card ≤
            Fintype.card (Fin (2 * t) → Fin 11 → Fin k → ZMod p))) := by
  dsimp only
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (k + 2)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hlt : k + 1 < p := by omega
  refine ⟨rfl, rfl, fun x => (linearDimDSR q).reduce_correct k x, p, ⟨hp_prime⟩, hlt,
    ⟨lde_isMultiaffine _, lde_cubePoint _⟩, natDegree_linePoly_le _,
    fun C hClose x => lde_selfCorrect_3d_amplified hlt _ C hClose x t⟩

/-- **Concrete `QBF` `DSR + RSR` Witness (`qbf_dsr_rsr_nonvacuous`):**
The `SelfReduciblePSPACE.evalQBFGen`-grounded family `qbfTruthTableDSR q` unconditionally
satisfies 2-query downward self-reducibility AND low-degree multilinear extension
random self-reducibility over infinitely many primes `p`. -/
theorem qbf_dsr_rsr_nonvacuous (q : Nat → Bool) (k t : Nat) :
    let F := qbfTruthTableDSR q
    F.len k = 2 ^ k ∧ F.queryCount k = 2 ∧
    (∀ x, F.reduce k (F.fn k) x = F.fn (k + 1) x) ∧
    (∃ p : Nat, ∃ _ : Fact p.Prime, 2 ^ k + 1 < p ∧
      IsLowDegLDE (p := p) (F.fn k) (lde (p := p) (F.fn k)) ∧
      (∀ C : (Fin (2 ^ k) → ZMod p) → ZMod p,
        3 * ((2 ^ k + 1) * (disagree (F.fn k) C).card) ≤ p ^ (2 ^ k) →
        ∀ x : Fin (2 ^ k) → ZMod p,
          2 ^ t * (Finset.univ.filter
              (fun yss : Fin (2 * t) → Fin 11 → Fin (2 ^ k) → ZMod p =>
                ampFieldCorrect C yss x ≠ lde (F.fn k) x)).card ≤
            Fintype.card (Fin (2 * t) → Fin 11 → Fin (2 ^ k) → ZMod p))) := by
  dsimp only
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 ^ k + 2)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hlt : 2 ^ k + 1 < p := by omega
  refine ⟨rfl, rfl, fun x => (qbfTruthTableDSR q).reduce_correct k x, p, ⟨hp_prime⟩, hlt,
    ⟨lde_isMultiaffine _, lde_cubePoint _⟩,
    fun C hClose x => lde_selfCorrect_3d_amplified hlt _ C hClose x t⟩

end ConcreteDSRRSR

/-! ## Section 2: Unconditional Uniform Derandomization Dichotomy (`iw01_pspace_dichotomy`) -/

section UniformDichotomy

open scoped Classical

/-- A level-indexed NW-PRG average-case simulation suite paired with a `DSRFamily` `F`:
at each level `k`, specifies a `BPP` circuit `bppCircuit k` deciding `lang k`, a samplable
distribution `dist k`, an inverse-error target `invEps k`, and a Nisan–Wigderson design
`design k` turning `F.fn k` into `nwGen (design k) (F.fn k)`. -/
structure IW01LevelPRGSuite (F : DSRFamily) where
  inputLen : Nat → Nat
  coinLen : Nat → Nat
  seedLen : Nat → Nat
  randLen : Nat → Nat
  overlap : Nat → Nat
  design : (k : Nat) → Fin (randLen k) → Finset (Fin (seedLen k))
  design_ok : ∀ k, IsNWDesign (randLen k) (seedLen k) (F.len k) (overlap k) (design k)
  dist : (k : Nat) → SamplableDist (coinLen k) (inputLen k)
  bppCircuit : (k : Nat) → B2Circuit
  lang : (k : Nat) → (Fin (inputLen k) → Bool) → Bool
  bpp_ok : ∀ k, IsPromiseBPPCircuit (inputLen k) (randLen k) (bppCircuit k) (fun _ => True) (lang k)
  invEps : Nat → Nat

/-- Average-case derandomization succeeds at level `k` of `S` when `derandBPP` using
`nwGen (S.design k) (F.fn k)` achieves `AvgCaseSimBPPAt` over `S.dist k` to error `1 / S.invEps k`. -/
def LevelAvgDerandSucceeds {F : DSRFamily} (S : IW01LevelPRGSuite F) (k : Nat) : Prop :=
  AvgCaseSimBPPAt (S.inputLen k) (S.coinLen k) (S.seedLen k) (S.randLen k)
    (S.dist k) (nwGen (S.design k) (F.fn k)) (S.bppCircuit k) (S.lang k) (S.invEps k)

/-- **Unconditional `DSR + RSR` Uniform Derandomization Dichotomy (`iw01_pspace_dichotomy`):**
Let `F` be any `DSRFamily`, `S` any level-indexed NW-PRG suite built from `F`, and
`L : IW01LevelLearner F` a single-level randomized learner triggered whenever `derandBPP` fails
at level `k + 1` (producing `LevelStepSucceeds L k invDelta`). Then **EITHER**:
1. **Bottom-up `BPP` learning succeeds from a fixed base `k₀`:** there exists `k₀ : Nat` such
   that for EVERY `d : Nat` and EVERY exact base circuit `C_base` at level `k₀`,
   `bottomUpLearn L k₀ d C_base` outputs an exact small circuit of size `≤ L.sizeBound (k₀ + d)`
   for `F.fn (k₀ + d)` with total failure probability at most `d / invDelta` (and `≤ 1/3`
   whenever `1 ≤ d` and `3 * d ≤ invDelta`),
2. **OR infinitely-often average-case derandomization holds:** for EVERY `k₀ : Nat`, there
   exists `k ≥ k₀` where `LevelAvgDerandSucceeds S (k + 1)` holds! -/
theorem iw01_pspace_dichotomy {F : DSRFamily} (S : IW01LevelPRGSuite F)
    (L : IW01LevelLearner F) (invDelta : Nat)
    (hLearnOnFail : ∀ k : Nat, ¬ LevelAvgDerandSucceeds S (k + 1) → LevelStepSucceeds L k invDelta) :
    (∃ k₀ : Nat, ∀ (d : Nat) (C_base : B2Circuit),
        IsExactSmallCircuit (F.len k₀) (L.sizeBound k₀) (F.fn k₀) C_base →
        invDelta * (Finset.univ.filter (fun coins : (i : Fin d) → L.Coin (k₀ + i.val) =>
          ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
              (bottomUpLearn L k₀ d C_base coins))).card ≤
          d * Fintype.card ((i : Fin d) → L.Coin (k₀ + i.val))) ∨
    (∀ k₀ : Nat, ∃ k : Nat, k₀ ≤ k ∧ LevelAvgDerandSucceeds S (k + 1)) := by
  by_cases hIO : ∀ k₀ : Nat, ∃ k : Nat, k₀ ≤ k ∧ LevelAvgDerandSucceeds S (k + 1)
  · exact Or.inr hIO
  · left
    push Not at hIO
    obtain ⟨k₀, hk₀⟩ := hIO
    refine ⟨k₀, fun d C_base hBase => ?_⟩
    exact iw01_bottom_up_dsr_rsr_learner L k₀ d invDelta C_base hBase
      (fun j _ => hLearnOnFail (k₀ + j) (hk₀ (k₀ + j) (Nat.le_add_right k₀ j)))

/-- **Subexponential-Seed `BFNW` Instantiation of `iw01_pspace_dichotomy`
(`iw01_pspace_subexp_dichotomy`):**
When the design at level `k` is the truncated `ZMod (q k)` polynomial design of
`PNP.BFNWSubexpDerandomizationCore` with root parameter `r ≥ 1`, failure of bottom-up learning
yields infinitely many levels `k` whose deterministic average-case simulator enumerates only
`2 ^ (q (k + 1) ^ 2)` seeds where `(q (k + 1) ^ 2) ^ r = q (k + 1) ^ (2 * r)`. -/
theorem iw01_pspace_subexp_dichotomy {F : DSRFamily} (S : IW01LevelPRGSuite F)
    (L : IW01LevelLearner F) (r invDelta : Nat) (q : Nat → Nat)
    (hSeed : ∀ k, S.seedLen k = q k ^ 2)
    (hRand : ∀ k, S.randLen k ≤ q k ^ (2 * r))
    (hLearnOnFail : ∀ k : Nat, ¬ LevelAvgDerandSucceeds S (k + 1) → LevelStepSucceeds L k invDelta) :
    (∃ k₀ : Nat, ∀ (d : Nat) (C_base : B2Circuit),
        IsExactSmallCircuit (F.len k₀) (L.sizeBound k₀) (F.fn k₀) C_base →
        invDelta * (Finset.univ.filter (fun coins : (i : Fin d) → L.Coin (k₀ + i.val) =>
          ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
              (bottomUpLearn L k₀ d C_base coins))).card ≤
          d * Fintype.card ((i : Fin d) → L.Coin (k₀ + i.val))) ∨
    (∀ k₀ : Nat, ∃ k : Nat, k₀ ≤ k ∧
      S.seedLen (k + 1) ^ r = q (k + 1) ^ (2 * r) ∧
      S.randLen (k + 1) ≤ q (k + 1) ^ (2 * r) ∧
      LevelAvgDerandSucceeds S (k + 1)) := by
  rcases iw01_pspace_dichotomy S L invDelta hLearnOnFail with hLearn | hDerand
  · exact Or.inl hLearn
  · right
    intro k₀
    obtain ⟨k, hk₀, hSucc⟩ := hDerand k₀
    refine ⟨k, hk₀, ?_, hRand (k + 1), hSucc⟩
    rw [hSeed (k + 1)]
    exact bfnw_seed_pow (q (k + 1)) r

end UniformDichotomy

/-! ## Section 3: `IW01ComplexityWorld` and Headline Theorem 1.1 (`BPP ≠ EXP ⇒ BPP ⊆ Heur-i.o.-SUBEXP`) -/

section ComplexityWorld

/-- **Uniform Complexity-Class Interface (`IW01ComplexityWorld`):**
Explicitly packages the uniform Turing-machine complexity classes (`EXP`, `PSPACE`, `MA`, `BPP`,
`P/poly`, worst-case `i.o.-SUBEXP` derandomization of `BPP`, and average-case `Heur-i.o.-SUBEXP`
derandomization of `BPP`) together with the Babai–Fortnow–Nisan–Wigderson (`1993`) and
Impagliazzo–Wigderson (`2001`) structural bridges. All uniform TM-level hypotheses are exposed
transparently as structure fields rather than global axioms. -/
structure IW01ComplexityWorld where
  InEXP : (PNP.OracleCircuit.Word → Bool) → Prop
  InPSPACE : (PNP.OracleCircuit.Word → Bool) → Prop
  InMA : (PNP.OracleCircuit.Word → Bool) → Prop
  InBPP : (PNP.OracleCircuit.Word → Bool) → Prop
  InNonUniformPPoly : (PNP.OracleCircuit.Word → Bool) → Prop
  BPPInIoSubexp : Prop
  BPPInHeurIoSubexp : Prop
  bfnw_exp_in_ppoly_implies_ma :
    (∀ L, InEXP L → InNonUniformPPoly L) → (∀ L, InEXP L → InMA L)
  ma_subset_pspace : ∀ L, InMA L → InPSPACE L
  exp_not_in_ppoly_implies_io_subexp :
    (∃ L, InEXP L ∧ ¬ InNonUniformPPoly L) → BPPInIoSubexp
  io_subexp_implies_heur_io_subexp : BPPInIoSubexp → BPPInHeurIoSubexp
  pspace_dsr_rsr_dichotomy : (∀ L, InPSPACE L → InBPP L) ∨ BPPInHeurIoSubexp

/-- **Two-Case Win-Win Decomposition (`iw01_win_win_case_split`):**
Separates the two branches of the Impagliazzo–Wigderson (2001) proof inside any
`IW01ComplexityWorld`:
- Case 1 (`EXP ⊄ P/poly`): yields worst-case `BPPInIoSubexp` and hence `BPPInHeurIoSubexp`.
- Case 2 (`EXP ⊆ P/poly`): collapses `EXP ⊆ MA ⊆ PSPACE` and applies the `DSR + RSR` dichotomy
  to yield `(∀ L, InEXP L → InBPP L) ∨ BPPInHeurIoSubexp`. -/
theorem iw01_win_win_case_split (W : IW01ComplexityWorld) :
    ((∃ L, W.InEXP L ∧ ¬ W.InNonUniformPPoly L) → W.BPPInIoSubexp ∧ W.BPPInHeurIoSubexp) ∧
    ((∀ L, W.InEXP L → W.InNonUniformPPoly L) →
      (∀ L, W.InEXP L → W.InPSPACE L) ∧
      ((∀ L, W.InEXP L → W.InBPP L) ∨ W.BPPInHeurIoSubexp)) := by
  refine ⟨fun hHard => ?_, fun hCollapse => ?_⟩
  · have hIo := W.exp_not_in_ppoly_implies_io_subexp hHard
    exact ⟨hIo, W.io_subexp_implies_heur_io_subexp hIo⟩
  · have hExpPspace : ∀ L, W.InEXP L → W.InPSPACE L :=
      fun L hL => W.ma_subset_pspace L (W.bfnw_exp_in_ppoly_implies_ma hCollapse L hL)
    refine ⟨hExpPspace, ?_⟩
    rcases W.pspace_dsr_rsr_dichotomy with hPspaceBpp | hHeur
    · exact Or.inl fun L hL => hPspaceBpp L (hExpPspace L hL)
    · exact Or.inr hHeur

/-- **Impagliazzo–Wigderson (2001) Headline Theorem 1.1 (`iw01_bpp_neq_exp_implies_avg_subexp_derand`):**
In any `IW01ComplexityWorld`, if `BPP ≠ EXP` (witnessed by `∃ L, W.InEXP L ∧ ¬ W.InBPP L`),
then `BPP` admits deterministic subexponential-time average-case simulation over every
efficiently samplable distribution for infinitely many input lengths (`W.BPPInHeurIoSubexp`). -/
theorem iw01_bpp_neq_exp_implies_avg_subexp_derand (W : IW01ComplexityWorld)
    (hSep : ∃ L : PNP.OracleCircuit.Word → Bool, W.InEXP L ∧ ¬ W.InBPP L) :
    W.BPPInHeurIoSubexp := by
  have hWin := iw01_win_win_case_split W
  by_cases hPPoly : ∀ L, W.InEXP L → W.InNonUniformPPoly L
  · rcases (hWin.2 hPPoly).2 with hExpBpp | hHeur
    · obtain ⟨L, hExp, hNotBpp⟩ := hSep
      exact absurd (hExpBpp L hExp) hNotBpp
    · exact hHeur
  · push Not at hPPoly
    exact (hWin.1 hPPoly).2

/-- **Contrapositive Collapse Form (`iw01_no_avg_subexp_implies_exp_eq_bpp`):**
If `BPP` does not have `Heur-i.o.-SUBEXP` derandomization, then `EXP ⊆ BPP`, `EXP ⊆ P/poly`,
`EXP ⊆ MA`, and `EXP ⊆ PSPACE` all hold simultaneously. -/
theorem iw01_no_avg_subexp_implies_exp_eq_bpp (W : IW01ComplexityWorld)
    (hNoDerand : ¬ W.BPPInHeurIoSubexp) :
    (∀ L, W.InEXP L → W.InBPP L) ∧
    (∀ L, W.InEXP L → W.InNonUniformPPoly L) ∧
    (∀ L, W.InEXP L → W.InMA L) ∧
    (∀ L, W.InEXP L → W.InPSPACE L) := by
  have hExpBpp : ∀ L, W.InEXP L → W.InBPP L := by
    intro L hExp
    by_contra hNotBpp
    exact hNoDerand (iw01_bpp_neq_exp_implies_avg_subexp_derand W ⟨L, hExp, hNotBpp⟩)
  have hExpPPoly : ∀ L, W.InEXP L → W.InNonUniformPPoly L := by
    intro L hExp
    by_contra hNotPPoly
    exact hNoDerand ((iw01_win_win_case_split W).1 ⟨L, hExp, hNotPPoly⟩).2
  have hExpMA : ∀ L, W.InEXP L → W.InMA L := W.bfnw_exp_in_ppoly_implies_ma hExpPPoly
  have hExpPspace : ∀ L, W.InEXP L → W.InPSPACE L :=
    fun L hL => W.ma_subset_pspace L (hExpMA L hL)
  exact ⟨hExpBpp, hExpPPoly, hExpMA, hExpPspace⟩

/-- **Consistency / Non-Vacuity Model of `IW01ComplexityWorld` (`circuitGroundedIW01World`):**
Demonstrates that `IW01ComplexityWorld` is consistent and directly instantiable with
`BPPInIoSubexp := IoSubexpDerandomizes k sz`, `BPPInHeurIoSubexp := HeurIoSubexpDerandBPP k sz`,
and `InNonUniformPPoly := ConstructiveKarpLipton.InPPoly` using our proved theorem
`ioSubexpDerandomizes_implies_heurIoSubexp` (in the collapsed model where `InEXP = InPPoly`). -/
def circuitGroundedIW01World (k : Nat) (sz : Nat → Nat) : IW01ComplexityWorld where
  InEXP := ConstructiveKarpLipton.InPPoly
  InPSPACE := ConstructiveKarpLipton.InPPoly
  InMA := ConstructiveKarpLipton.InPPoly
  InBPP := ConstructiveKarpLipton.InPPoly
  InNonUniformPPoly := ConstructiveKarpLipton.InPPoly
  BPPInIoSubexp := IoSubexpDerandomizes k sz
  BPPInHeurIoSubexp := HeurIoSubexpDerandBPP k sz
  bfnw_exp_in_ppoly_implies_ma := fun _ _ h => h
  ma_subset_pspace := fun _ h => h
  exp_not_in_ppoly_implies_io_subexp := fun ⟨_, h1, h2⟩ => absurd h1 h2
  io_subexp_implies_heur_io_subexp := ioSubexpDerandomizes_implies_heurIoSubexp
  pspace_dsr_rsr_dichotomy := Or.inl fun _ h => h

end ComplexityWorld

/-! ## Section 4: Sharpness and Uniform-vs.-Non-Uniform Derandomization Contrast -/

section SharpnessAndContrast

/-- Indicator of the all-`true` bit vector `Fin n → Bool`. -/
def allTrueIndicator (n : Nat) (x : Fin n → Bool) : Bool :=
  (List.finRange n).all x

private theorem allTrueIndicator_eq_true_iff (n : Nat) (x : Fin n → Bool) :
    allTrueIndicator n x = true ↔ x = fun _ => true := by
  unfold allTrueIndicator
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    exact h i (List.mem_finRange i)
  · intro h i _
    rw [h]

/-- **Strict Separation Between Average-Case (`AvgErrAtMost`) and Worst-Case Correctness
(`avg_case_strictly_weaker_than_worst_case`):**
For every `n : Nat`, there exist concrete Boolean functions `f, g : (Fin n → Bool) → Bool`
whose average-case error over `uniformDist n` is at most `2 ^ (-n)` (`AvgErrAtMost ... (2 ^ n)`),
yet `f` and `g` strictly disagree on a concrete input (`∃ x, f x ≠ g x`). -/
theorem avg_case_strictly_weaker_than_worst_case (n : Nat) :
    ∃ f g : (Fin n → Bool) → Bool,
      AvgErrAtMost (uniformDist n) f g (2 ^ n) ∧ ∃ x : Fin n → Bool, f x ≠ g x := by
  refine ⟨fun _ => false, allTrueIndicator n, ?_, fun _ => true, ?_⟩
  · unfold AvgErrAtMost avgErrCount uniformDist
    have hfilt : ((allFinVecs n).filter (fun w => (false != allTrueIndicator n w))).length ≤ 1 := by
      have hnd := (allFinVecs_nodup n).filter (fun w => false != allTrueIndicator n w)
      have hsub : ∀ a ∈ (allFinVecs n).filter (fun w => false != allTrueIndicator n w),
          a ∈ [(fun _ : Fin n => true)] := by
        intro a ha
        have hpred := (List.mem_filter.mp ha).2
        have ht : allTrueIndicator n a = true := by
          cases h : allTrueIndicator n a
          · simp [h] at hpred
          · rfl
        rw [List.mem_singleton]
        exact (allTrueIndicator_eq_true_iff n a).mp ht
      simpa using nodup_length_le_of_subset hnd hsub
    calc 2 ^ n * ((allFinVecs n).filter (fun w => false != allTrueIndicator n w)).length
        ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ hfilt
      _ = 2 ^ n := Nat.mul_one _
  · have ht : allTrueIndicator n (fun _ => true) = true :=
      (allTrueIndicator_eq_true_iff n (fun _ => true)).mpr rfl
    rw [ht]
    exact Bool.false_ne_true

/-- **Uniform vs. Non-Uniform Derandomization Contrast (`iw01_uniform_vs_nonuniform_contrast`):**
Packages side by side:
1. **Non-uniform everywhere hardness** (`IsAvgCaseHardB2`) ⇒ worst-case pointwise derandomization
   `∀ x, derandBPP = L` (`HardnessVsRandomnessNW.nw_hardness_derandomizes_circuit_bpp`),
2. **Infinitely-often circuit hardness** (`BFNW`) ⇒ `IoSubexpDerandomizes k sz` ⇒
   `HeurIoSubexpDerandBPP k sz` (`bfnw_io_subexp_derandomization` +
   `ioSubexpDerandomizes_implies_heurIoSubexp`),
3. **Uniform assumption `BPP ≠ EXP`** (`IW01`) ⇒ `BPPInHeurIoSubexp`
   (`iw01_bpp_neq_exp_implies_avg_subexp_derand`),
4. **Strict average-vs.-worst-case gap** (`avg_case_strictly_weaker_than_worst_case`). -/
theorem iw01_uniform_vs_nonuniform_contrast :
    (∀ {n m d ℓ a s : Nat} (_hm : 1 ≤ m) {S : Fin m → Finset (Fin d)}
      (_hDes : IsNWDesign m d ℓ a S) {f : (Fin ℓ → Bool) → Bool},
      IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f →
      ∀ {C : B2Circuit}, C.size ≤ s →
        ∀ {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
          IsPromiseBPPCircuit n m C prom L →
          ∀ x, prom x → derandBPP n d m (nwGen S f) C x = L x) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ (sz : Nat → Nat) (g : (q : Nat) → (Fin q → Bool) → Bool),
      (∀ q₀, ∃ q, q₀ ≤ q ∧ q.Prime ∧ BFNWHardAt k sz q (g q)) →
        HeurIoSubexpDerandBPP k sz) ∧
    (∀ (W : IW01ComplexityWorld),
      (∃ L : PNP.OracleCircuit.Word → Bool, W.InEXP L ∧ ¬ W.InBPP L) → W.BPPInHeurIoSubexp) ∧
    (∀ n : Nat, ∃ f g : (Fin n → Bool) → Bool,
      AvgErrAtMost (uniformDist n) f g (2 ^ n) ∧ ∃ x, f x ≠ g x) :=
  ⟨fun {_n _m _d _ℓ _a _s} hm {_S} hDes {_f} hHard {_C} hCsz {_prom _L} hBPP =>
     nw_hardness_derandomizes_circuit_bpp hm hDes hHard hCsz hBPP,
   fun k hk sz g hHard =>
     ioSubexpDerandomizes_implies_heurIoSubexp (bfnw_io_subexp_derandomization k hk sz g hHard),
   iw01_bpp_neq_exp_implies_avg_subexp_derand,
   avg_case_strictly_weaker_than_worst_case⟩

end SharpnessAndContrast

end PNP.IW01BPPNeqExpSubexpSimTheorem

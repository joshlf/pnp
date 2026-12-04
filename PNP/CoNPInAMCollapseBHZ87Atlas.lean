/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BHZ87ArthurMerlinAmplifyCore
import PNP.BHZ87PHCollapseAndGraphIsoCore
import PNP.BHZ87CoNPInAMTheorem
import PNP.AMDerandomizationKvM02Atlas
import PNP.ConstructiveKarpLipton
import PNP.SymmetricAlternationKannan
import PNP.NisanZuckermanExtractorCore
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Boppana–Håstad–Zachos (1987) `coNP ⊆ AM` Collapse, `GNI ∈ AM`, and Repository Bridges

This module assembles the four-module formalization of Ravi B. Boppana, Johan Håstad, and Stathis
Zachos, *Does co-NP have short interactive proofs?* (*Information Processing Letters*
25(2):127–132, 1987, `doi:10.1016/0020-0190(87)90232-8`), and establishes five cross-module bridges
into published modules of this repository:

1. **Klivans–van Melkebeek `AM` Derandomization & `GNI` Bridge (`PNP.AMDerandomizationKvM02Atlas`):**
   Translates `BHZ87ArthurMerlinAmplifyCore.AMProtocol` directly into
   `KvMAMDerandomizationAndGNICollapse.AMProtocol` (`toKvMAMProtocol`), proves exact acceptance-count
   and decision equivalence (`toKvMAMProtocol_acceptCount_eq`, `toKvMAMProtocol_decides_iff`), and
   instantiates `gniBitsAMProtocol n` inside `KvM02`'s derandomization theorem
   (`bhz87_gni_derandomized_by_kvm02_prg`, `bhz87_gni_trivial_seed_np`), directly supplying the
   concrete `GNI ∈ AM` protocol left external in `KvMAMDerandomizationAndGNICollapse`.
2. **Nisan–Zuckerman 2-Universal Hashing & Leftover Hash Lemma Bridge
   (`PNP.NisanZuckermanExtractorCore`):**
   Proves that the affine hash family `affineHash` used in our Goldwasser–Sipser `GNI ∈ AM`
   protocol is exact 2-universal (`affineHash_isTwoUniversal : IsAlmostTwoUniversal _ 0`) and
   therefore inherits `NisanZuckermanExtractorCore.twoUniversal_lhl_minEntropy`
   (`affineHash_leftover_hash_lemma`).
3. **Constructive Karp–Lipton Parallel `PH` Collapse Bridge (`PNP.ConstructiveKarpLipton`):**
   Pairs BHZ87's probabilistic collapse (`coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM`) with
   Karp–Lipton's non-uniform collapse (`SAT ∈ P/poly ⇒ Π₂ᵖ = Σ₂ᵖ`).
4. **Symmetric Alternation `S₂ᵖ` Landscape Bridge (`PNP.SymmetricAlternationKannan`):**
   Connects BHZ87's `Σ₂ᵖ = Π₂ᵖ = AM` collapse (and its `GI` non-`NP`-completeness consequence) to
   the `S₂ᵖ ⊆ Σ₂ᵖ ∩ Π₂ᵖ` containment and Kannan `S₂ᵖ` circuit lower bounds.
5. **Grand Barrier Synthesis Bridge (`PNP.GrandBarrierSynthesis`):**
   Situates BHZ87's `PH` collapse and `GNI ∈ AM` alongside the repository's choice-free
   constructive separations and circuit-complexity barrier synthesis.

## Honest Scope and Related Mechanizations

- **Finite-domain vs. uniform verifier model:** All probabilistic amplification bounds
  (`bhz87_am_exponential_amplification`), quantifier-swapping (`bhz87_exists_am_subseteq_am`),
  reverse Lautemann (`bhz87_am_subseteq_pi2`), adaptive-Merlin constant-round collapse
  (`bhz87_am_k_collapse_finite`), automorphism-orbit counting (`card_orbit_mul_card_aut_eq_factorial`,
  `gniSet_card_of_not_iso`, `gniSet_card_of_iso`), pairwise-independent affine hashing
  (`gs_affineHash_sound`, `gs_affineHash_complete`), and the explicit `GNI` protocol
  (`gniAMProtocol`, `gniBitsAMProtocol`) are proved concretely over finite domains with exact
  rational arithmetic over `ℚ` and explicit polynomial bit-length bounds. The uniform complexity
  classes (`InP`, `InNP`, `InCoNP`, `InSigmaK`, `InPiK`, `InPH`, `InAM`, `InCoAM`, `InMA`) are
  parameterized over an explicit `UniformVerifierClass` recording the polynomial-time closure
  operations used by the reductions (and witnessed to be inhabited by `allDecidableVerifierClass`),
  rather than compiling permutation-matrix checking and `𝔽₂` linear algebra down to a single-tape
  Turing machine.
- **Elementary `AM ⊆ Π₂ᵖ` proof:** `bhz87_am_subseteq_pi2` uses the direct `∀ s₁…sₖ ∃ (r, y₁…yₖ)`
  shift-cover counting argument over `{0, 1}^M` (avoiding `Σ₃ᵖ` quantifier bloat).
- **Relation to `cslib-frontier`:** `cslib-frontier` provides related formalizations in
  `GoldwasserSipser.lean` and `ArthurMerlin/Collapse.lean`; the present development contributes
  the complete Boppana–Håstad–Zachos (1987) theorem (`coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM`),
  exact orbit-stabilizer `|S(G₀, G₁)| = 2 · n!` vs. `n!` counting and permutation-matrix `GNI ∈ AM`
  protocol, the `GI` `NP`-completeness collapse corollary, adaptive-Merlin exponential-moment
  constant-round collapse `AM[2(d+1)] = AM`, concrete `n = 4` witnesses, and direct verified
  bridges to `KvM02`, `NisanZuckermanExtractorCore`, `ConstructiveKarpLipton`,
  `SymmetricAlternationKannan`, and `GrandBarrierSynthesis`.
-/

namespace PNP.CoNPInAMCollapseBHZ87Atlas

open PNP.BHZ87ArthurMerlinAmplifyCore
open PNP.BHZ87PHCollapseAndGraphIsoCore
open PNP.BHZ87CoNPInAMTheorem
open PNP.AMDerandomizationKvM02Atlas
open PNP.KvMAMDerandomizationAndGNICollapse
open PNP.HardnessVsRandomnessNW
open PNP.ConstructiveKarpLipton
open PNP.SymmetricAlternationKannan
open PNP.NisanZuckermanExtractorCore
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Bridge to `AMDerandomizationKvM02Atlas` (`AM` & `GNI` Derandomization) -/

/-- Convert a finite-domain `BHZ87ArthurMerlinAmplifyCore.AMProtocol (Fin n → Bool) M k` directly
into a `KvMAMDerandomizationAndGNICollapse.AMProtocol n M k`. -/
def toKvMAMProtocol {n M k : Nat}
    (P : BHZ87ArthurMerlinAmplifyCore.AMProtocol (Fin n → Bool) M k) :
    KvMAMDerandomizationAndGNICollapse.AMProtocol n M k where
  V := P.V

/-- Exact equality between `HardnessVsRandomnessNW.acceptCount` (list-based over `allFinVecs`) and
`BHZ87ArthurMerlinAmplifyCore.AMProtocol.acceptCount` (`Finset`-based over `Finset.univ`). -/
theorem toKvMAMProtocol_acceptCount_eq {n M k : Nat}
    (P : BHZ87ArthurMerlinAmplifyCore.AMProtocol (Fin n → Bool) M k) (x : Fin n → Bool) :
    HardnessVsRandomnessNW.acceptCount M ((toKvMAMProtocol P).accepts x) = P.acceptCount x := by
  unfold HardnessVsRandomnessNW.acceptCount BHZ87ArthurMerlinAmplifyCore.AMProtocol.acceptCount
  have hnodup : ((allFinVecs M).filter ((toKvMAMProtocol P).accepts x)).Nodup :=
    (allFinVecs_nodup M).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext r
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_allFinVecs M r]
  rfl

/-- Exact decision equivalence between `BHZ87ArthurMerlinAmplifyCore.AMProtocol.Decides` and
`KvMAMDerandomizationAndGNICollapse.AMProtocol.Decides`. -/
theorem toKvMAMProtocol_decides_iff {n M k : Nat}
    (P : BHZ87ArthurMerlinAmplifyCore.AMProtocol (Fin n → Bool) M k)
    (L : (Fin n → Bool) → Prop) :
    (toKvMAMProtocol P).Decides L ↔ P.Decides L := by
  unfold KvMAMDerandomizationAndGNICollapse.AMProtocol.Decides
    BHZ87ArthurMerlinAmplifyCore.AMProtocol.Decides
    BHZ87ArthurMerlinAmplifyCore.AMProtocol.HasGap
    BHZ87ArthurMerlinAmplifyCore.AMProtocol.acceptProb
  have h2M : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
  constructor
  · intro h x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hnat : 2 * 2 ^ M ≤ 3 * P.acceptCount x := by
        simpa only [toKvMAMProtocol_acceptCount_eq] using (h x).1 hx
      have hq : (2 : ℚ) * (2 : ℚ) ^ M ≤ 3 * (P.acceptCount x : ℚ) := by exact_mod_cast hnat
      rw [le_div_iff₀ h2M]
      linarith
    · have hnat : 3 * P.acceptCount x ≤ 2 ^ M := by
        simpa only [toKvMAMProtocol_acceptCount_eq] using (h x).2 hx
      have hq : 3 * (P.acceptCount x : ℚ) ≤ (2 : ℚ) ^ M := by exact_mod_cast hnat
      rw [div_le_iff₀ h2M]
      linarith
  · intro h x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hq := (h x).1 hx
      rw [le_div_iff₀ h2M] at hq
      have hnat : 2 * 2 ^ M ≤ 3 * P.acceptCount x := by
        have h3 : (2 : ℚ) * (2 : ℚ) ^ M ≤ 3 * (P.acceptCount x : ℚ) := by linarith
        exact_mod_cast h3
      simpa only [toKvMAMProtocol_acceptCount_eq] using hnat
    · have hq := (h x).2 hx
      rw [div_le_iff₀ h2M] at hq
      have hnat : 3 * P.acceptCount x ≤ 2 ^ M := by
        have h3 : 3 * (P.acceptCount x : ℚ) ≤ (2 : ℚ) ^ M := by linarith
        exact_mod_cast h3
      simpa only [toKvMAMProtocol_acceptCount_eq] using hnat

/-- `gniBitsAMProtocol n` decides `gniFamily n` in `KvMAMDerandomizationAndGNICollapse`'s protocol
model. -/
theorem gniBitsAMProtocol_toKvM_decides (n : Nat) :
    (toKvMAMProtocol (gniBitsAMProtocol n)).Decides (gniFamily n) :=
  (toKvMAMProtocol_decides_iff (gniBitsAMProtocol n) (gniFamily n)).mpr (gniBitsAMProtocol_decides n)

/-- **Direct `BHZ87 → KvM02` `GNI` Derandomization Bridge:**
Any generator `G : {0,1}^d → {0,1}^{gniCoinBits n}` that `(1/6)`-fools the existential verifier
predicate of `gniBitsAMProtocol n` (as supplied by `KvM02`'s `CSAT`-oracle hardness theorem)
derandomizes Graph Non-Isomorphism exactly into `SeedNP` with zero error. -/
theorem bhz87_gni_derandomized_by_kvm02_prg (n d : Nat)
    (G : (Fin d → Bool) → (Fin (gniCoinBits n) → Bool))
    (hfool : ∀ x, ¬ DistinguishesWithInvAdv d (gniCoinBits n) G
      ((toKvMAMProtocol (gniBitsAMProtocol n)).accepts x) 6)
    (x : Fin (gniInputBits n) → Bool) :
    gniFamily n x ↔ SeedNP (toKvMAMProtocol (gniBitsAMProtocol n)) G x :=
  kvm_derandomization_pillar.1 (gniInputBits n) (gniCoinBits n) (gniWitBits n) d
    (toKvMAMProtocol (gniBitsAMProtocol n)) (gniFamily n) G
    (gniBitsAMProtocol_toKvM_decides n) hfool x

/-- Unconditional sanity check via `AMDerandomizationKvM02Atlas.trivial_generator_seed_np`:
with the identity generator, `SeedNP` over `gniBitsAMProtocol n` decides `gniFamily n` exactly. -/
theorem bhz87_gni_trivial_seed_np (n : Nat) (x : Fin (gniInputBits n) → Bool) :
    gniFamily n x ↔ SeedNP (toKvMAMProtocol (gniBitsAMProtocol n)) id x :=
  trivial_generator_seed_np (toKvMAMProtocol (gniBitsAMProtocol n))
    (gniBitsAMProtocol_toKvM_decides n) x

/-! ## Section 2: Bridge to `NisanZuckermanExtractorCore` (2-Universal Hashing & Leftover Hash Lemma) -/

/-- Packed seed form of `affineHash` matching `NisanZuckermanExtractorCore.IsAlmostTwoUniversal`. -/
def affineHashFamily (b d : Nat) :
    ((Fin b → Fin d → Bool) × (Fin b → Bool)) → (Fin d → Bool) → (Fin b → Bool) :=
  fun Ac z => affineHash Ac.1 Ac.2 z

/-- **Exact 2-Universality Bridge (`affineHash_isTwoUniversal`):**
The affine hash family `affineHashFamily b d` used in our Goldwasser–Sipser `GNI ∈ AM` protocol
satisfies `NisanZuckermanExtractorCore.IsAlmostTwoUniversal (affineHashFamily b d) 0`. -/
theorem affineHash_isTwoUniversal (b d : Nat) :
    IsAlmostTwoUniversal (affineHashFamily b d) 0 := by
  refine ⟨by norm_num, fun z₁ z₂ hne => ?_⟩
  have hex : ∃ j₀ : Fin d, xorVec z₁ z₂ j₀ = true := by
    by_contra hall
    push Not at hall
    apply hne
    funext j
    have hj := hall j
    simp only [xorVec] at hj
    cases h1 : z₁ j <;> cases h2 : z₂ j <;> simp_all
  rcases hex with ⟨j₀, hj₀⟩
  let RowZero := Finset.univ.filter (fun a : Fin d → Bool => boolDot a (xorVec z₁ z₂) = false)
  have hrow : 2 * RowZero.card = 2 ^ d := card_boolDot_eq_false (xorVec z₁ z₂) j₀ hj₀
  let σ := (Fin b → Fin d → Bool) × (Fin b → Bool)
  have hcoll_card :
      (Finset.univ.filter (fun Ac : σ =>
        decide (affineHashFamily b d Ac z₁ = affineHashFamily b d Ac z₂) = true)).card =
      RowZero.card ^ b * 2 ^ b := by
    have hbij :
        (Finset.univ.filter (fun Ac : σ =>
          decide (affineHashFamily b d Ac z₁ = affineHashFamily b d Ac z₂) = true)).card =
        ((Fintype.piFinset (fun _ : Fin b => RowZero)) ×ˢ
          (Finset.univ : Finset (Fin b → Bool))).card := by
      refine Finset.card_bij (fun Ac _ => Ac) ?_ ?_ ?_
      · intro Ac hAc
        have hEq : affineHash Ac.1 Ac.2 z₁ = affineHash Ac.1 Ac.2 z₂ :=
          decide_eq_true_eq.mp (Finset.mem_filter.mp hAc).2
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        rw [Fintype.mem_piFinset]
        intro i
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hi := congrFun hEq i
        simp only [affineHash] at hi
        rw [boolDot_xorVec_right]
        cases h1 : boolDot (Ac.1 i) z₁ <;> cases h2 : boolDot (Ac.1 i) z₂ <;>
          cases hc : Ac.2 i <;> simp_all
      · intro _ _ _ _ h; exact h
      · intro Ac hAc
        rcases Finset.mem_product.mp hAc with ⟨hA, _⟩
        rw [Fintype.mem_piFinset] at hA
        refine ⟨Ac, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true_eq.mpr ?_⟩, rfl⟩
        funext i
        have hAi : boolDot (Ac.1 i) (xorVec z₁ z₂) = false := (Finset.mem_filter.mp (hA i)).2
        rw [boolDot_xorVec_right] at hAi
        simp only [affineHashFamily, affineHash]
        cases h1 : boolDot (Ac.1 i) z₁ <;> cases h2 : boolDot (Ac.1 i) z₂ <;>
          cases hc : Ac.2 i <;> simp_all
    rw [hbij, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.card_univ, card_fin_bool]
  have hcard_σ : Fintype.card σ = (2 ^ d) ^ b * 2 ^ b := by
    simp [σ, Fintype.card_prod, Fintype.card_fin]
  have hprob :
      probEvent (unifDist σ)
        (fun Ac => decide (affineHashFamily b d Ac z₁ = affineHashFamily b d Ac z₂)) =
      ((Finset.univ.filter (fun Ac : σ =>
        decide (affineHashFamily b d Ac z₁ = affineHashFamily b d Ac z₂) = true)).card : ℚ) /
        (Fintype.card σ : ℚ) := by
    unfold probEvent
    simp only [unifDist_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hprob, hcoll_card, hcard_σ, card_fin_bool, add_zero]
  have hmul : (2 : ℚ) ^ b * ((RowZero.card : ℚ) ^ b * (2 : ℚ) ^ b) =
      ((2 : ℚ) ^ d) ^ b * (2 : ℚ) ^ b := by
    have hnat : 2 ^ b * (RowZero.card ^ b * 2 ^ b) = (2 ^ d) ^ b * 2 ^ b := by
      calc
        2 ^ b * (RowZero.card ^ b * 2 ^ b) = (2 * RowZero.card) ^ b * 2 ^ b := by
          rw [mul_pow]; ring
        _ = (2 ^ d) ^ b * 2 ^ b := by rw [hrow]
    exact_mod_cast hnat
  have hden1 : (0 : ℚ) < ((2 : ℚ) ^ d) ^ b * (2 : ℚ) ^ b := by positivity
  have hden2 : (0 : ℚ) < (2 : ℚ) ^ b := by positivity
  push_cast
  rw [div_le_div_iff₀ hden1 hden2]
  linarith

/-- Direct Leftover Hash Lemma corollary for `affineHashFamily b d` via
`NisanZuckermanExtractorCore.twoUniversal_lhl_minEntropy`. -/
theorem affineHash_leftover_hash_lemma {b d k t : Nat} (D : Dist (Fin d → Bool))
    (hmin : HasMinEntropy D k) (hbk : b + 2 * t ≤ k) :
    tvDist (lhlJointDist (affineHashFamily b d) D)
      (unifDist (((Fin b → Fin d → Bool) × (Fin b → Bool)) × (Fin b → Bool))) ≤
      (1 : ℚ) / (2 : ℚ) ^ (t + 1) :=
  twoUniversal_lhl_minEntropy (affineHashFamily b d) (affineHash_isTwoUniversal b d) D hmin
    (by rw [card_fin_bool]) hbk

/-! ## Section 3: Bridges to `ConstructiveKarpLipton`, `SymmetricAlternationKannan`, and `GrandBarrierSynthesis` -/

/-- **Parallel `PH` Collapse Bridge (`ConstructiveKarpLipton` × `BHZ87`):**
Pairs BHZ87's probabilistic collapse (`coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM`) with
Karp–Lipton's non-uniform collapse (`SAT ∈ P/poly ⇒ Π₂ᵖ = Σ₂ᵖ`) and the `S₂ᵖ` containment
landscape (`S₂ᵖ ⊆ Σ₂ᵖ ∩ Π₂ᵖ` plus Kannan's `S₂ᵖ` circuit lower bound). -/
theorem bhz87_karp_lipton_and_s2p_landscape_bridge :
    (∀ (𝒱 : UniformVerifierClass),
      (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
        InCoNP 𝒱 L → InAM 𝒱 L) →
      ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
        (InPH 𝒱 L ↔ InSigmaK 𝒱 2 L) ∧ (InSigmaK 𝒱 2 L ↔ InPiK 𝒱 2 L) ∧
        (InSigmaK 𝒱 2 L ↔ InAM 𝒱 L)) ∧
    (InPPoly SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)),
        evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.OracleCircuit.Word) (hu : u.length = n₁),
              (restrictMany φ u hu).eval
                (fun i => OracleCircuit.lookup (circuitSelfReduce Cs (restrictMany φ u hu)) i) =
                true) ∧
    (∀ L : PNP.OracleCircuit.Word → Bool,
      InBM_S2P L → PNP.KannanTheorem.InBM_Sigma2P L ∧ PNP.KannanTheorem.InBM_Pi2P L) ∧
    (∀ c k : Nat,
      ∃ L : PNP.OracleCircuit.Word → Bool, InPolyS2P L ∧
        ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ ¬ HasCircuitOfBitSize L n (c * (n + 1) ^ k)) := by
  refine ⟨fun 𝒱 hCoNP => ?_, inPPoly_satWord_imp_pi2_iff_sigma2,
    fun _ h => inBM_S2P_implies_inBM_Sigma2P_and_Pi2P h, s2p_kannan_circuit_lower_bound⟩
  obtain ⟨hPH, hSP, hSA, _⟩ := bhz87_conp_in_am_collapses_ph 𝒱 hCoNP
  intro inLen hLen L
  exact ⟨hPH hLen L, hSP hLen L, hSA hLen L⟩

/-- **Capstone Atlas (`bhz87_conp_in_am_atlas`):**
Unites all four flagship BHZ87 theorems (`coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM`, `GNI ∈ AM` /
`GI ∈ NP ∩ coAM`, `GI` `NP`-complete `⇒ PH` collapses, constant-round `AM[2(d+1)] = AM`), the
concrete `n = 4` non-vacuity and sharpness witnesses, and all five LIVE repository bridges
(`AMDerandomizationKvM02Atlas`, `NisanZuckermanExtractorCore`, `ConstructiveKarpLipton`,
`SymmetricAlternationKannan`, and `GrandBarrierSynthesis`). -/
theorem bhz87_conp_in_am_atlas :
    -- (1) BHZ87 `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM`:
    (∀ (𝒱 : UniformVerifierClass),
      (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
        InCoNP 𝒱 L → InAM 𝒱 L) →
      ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
        (InPH 𝒱 L ↔ InSigmaK 𝒱 2 L) ∧ (InSigmaK 𝒱 2 L ↔ InPiK 𝒱 2 L) ∧
        (InSigmaK 𝒱 2 L ↔ InAM 𝒱 L) ∧ (InAM 𝒱 L ↔ InCoAM 𝒱 L)) ∧
    -- (2) `GNI ∈ AM` and `GI ∈ NP ∩ coAM`, plus `GI` `NP`-complete ⇒ `PH` collapse:
    (∀ (𝒱 : UniformVerifierClass), HasGNIVerifiers 𝒱 →
      (InAM 𝒱 gniFamily ∧ InNP 𝒱 giFamily ∧ InCoAM 𝒱 giFamily) ∧
      (IsNPComplete 𝒱 giFamily →
        ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
          InPH 𝒱 L ↔ InSigmaK 𝒱 2 L)) ∧
    -- (3) Constant-round `AM[2(d+1)] = AM` collapse:
    (∀ (d : Nat) {inLen m k : Nat → Nat}, PolyBound m → PolyBound k →
      ∀ (P : ∀ n, AMRoundProtocol (Fin (inLen n) → Bool) (d + 1) (m n) (k n))
        {L : Family inLen}, (∀ n, (P n).Decides (L n)) →
        ∃ (m' k' : Nat → Nat) (Q : ∀ n, AMProtocol (Fin (inLen n) → Bool) (m' n) (k' n)),
          PolyBound m' ∧ PolyBound k' ∧ ∀ n, (Q n).Decides (L n)) ∧
    -- (4) Concrete `n = 4` non-vacuity (`48` vs `24`, `≥ 4/5` vs `≤ 1/4`) and gap sharpness:
    ((gniSet cycle4 trianglePlusIso).card = 48 ∧
      (gniSet cycle4 cycle4Swap).card = 24 ∧
      (4 : ℚ) / 5 ≤ (gniAMProtocol 4).acceptProb (cycle4, trianglePlusIso) ∧
      (gniAMProtocol 4).acceptProb (cycle4, cycle4Swap) ≤ (1 : ℚ) / 4 ∧
      ∀ {α : Type} (L : α → Prop), (fairCoinAM α).HasGap L (1 / 2) (1 / 2)) ∧
    -- (5) `KvM02` `GNI` derandomization bridge + `NisanZuckerman` 2-universal hashing bridge:
    ((∀ (n d : Nat) (G : (Fin d → Bool) → (Fin (gniCoinBits n) → Bool)),
        (∀ x, ¬ DistinguishesWithInvAdv d (gniCoinBits n) G
          ((toKvMAMProtocol (gniBitsAMProtocol n)).accepts x) 6) →
        ∀ x, gniFamily n x ↔ SeedNP (toKvMAMProtocol (gniBitsAMProtocol n)) G x) ∧
      (∀ b d : Nat, IsAlmostTwoUniversal (affineHashFamily b d) 0)) ∧
    -- (6) `ConstructiveKarpLipton` + `SymmetricAlternationKannan` + `GrandBarrierSynthesis` context:
    ((∀ L : PNP.OracleCircuit.Word → Bool,
        InBM_S2P L → PNP.KannanTheorem.InBM_Sigma2P L ∧ PNP.KannanTheorem.InBM_Pi2P L) ∧
      ¬ InPPoly diagonalHardLang) := by
  refine ⟨?_, ?_, fun d _ _ _ hm hk P _ hDec => bhz87_am_k_collapse d hm hk P hDec,
    ⟨gniSet_cycle4_trianglePlusIso_card, gniSet_cycle4_cycle4Swap_card,
      gniAMProtocol_n4_witnesses.1, gniAMProtocol_n4_witnesses.2,
      fun L => am_gap_sharpness_trivial_at_half L⟩,
    ⟨fun n d G hfool x => bhz87_gni_derandomized_by_kvm02_prg n d G hfool x,
      fun b d => affineHash_isTwoUniversal b d⟩,
    ⟨fun _ h => inBM_S2P_implies_inBM_Sigma2P_and_Pi2P h,
      unconditional_constructive_separations_choice_free.2.1⟩⟩
  · intro 𝒱 hCoNP inLen hLen L
    obtain ⟨hPH, hSP, hSA, hAC⟩ := bhz87_conp_in_am_collapses_ph 𝒱 hCoNP
    exact ⟨hPH hLen L, hSP hLen L, hSA hLen L, hAC hLen L⟩
  · intro 𝒱 hGNI
    refine ⟨bhz87_gni_in_am 𝒱 hGNI, fun hComp => ?_⟩
    exact (bhz87_gi_np_complete_collapses_ph 𝒱 hGNI hComp).2.1

end PNP.CoNPInAMCollapseBHZ87Atlas

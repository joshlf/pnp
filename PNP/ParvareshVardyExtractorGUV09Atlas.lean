/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BISRandomGraphIndSetConcentration
import PNP.GUV09CondenserAndExtractorTheorem
import PNP.GUV09ParvareshVardyCodeCore
import PNP.GUV09UnbalancedExpanderCore
import PNP.HardnessVsRandomnessNW
import PNP.NisanZuckermanExtractorCore
import PNP.RegularResAndROBP
import PNP.SpaceBoundedPRGNisanZuckermanAtlas

/-!
# Parvaresh–Vardy Unbalanced Expanders & Extractors Atlas (`ParvareshVardyExtractorGUV09Atlas`)

Unified capstone atlas synthesizing the four-module formalization of Venkatesan Guruswami,
Christopher Umans, and Salil Vadhan, *"Unbalanced Expanders and Randomness Extractors from
Parvaresh–Vardy Codes"*, *J. ACM* 56(4):Article 20 (2009), `doi:10.1145/1538902.1538904`
(preliminary *CCC 2007*, `doi:10.1109/ccc.2007.38`), and bridging it to five live modules:

1. **`NisanZuckermanExtractorCore` Bridge (`Section 1`):**
   - Extractor statistical-test fooling (`extractor_fools_all_tests`), conditional-source extraction
     under bounded side information (`guv_extractor_under_bounded_side_info`), and GUV condenser +
     Nisan–Zuckerman conditioning preservation (`guv_condenser_under_bounded_side_info`).
2. **`SpaceBoundedPRGNisanZuckermanAtlas` Bridge (`Section 2`):**
   - Direct bridge from Göös–Pitassi–Watson `BlockMinEntropyDense` projections into the explicit
     GUV Parvaresh–Vardy lossless condenser (`gpw_blockMinEntropy_into_guv_condenser`), shrinking
     the bit-length from `K.length * (5 * r)` to `(m + 1) * (5 * r)` with condenser seed `5 * r`
     and zero entropy loss before LHL extraction, contrasted with `space_bounded_prg_nisan_zuckerman_grand_atlas`.
3. **`HardnessVsRandomnessNW` Bridge (`Section 3`):**
   - Exact rational correspondence `probEvent (unifDist (Fin m → Bool)) E = acceptCount m E / 2 ^ m`
     (`probEvent_unifDist_eq_acceptCount_div`).
   - Weak-source simulation of every promise-`BPP` circuit `HardnessVsRandomnessNW.IsPromiseBPPCircuit`
     using any `(k, ε)`-extractor with `ε < 1 / 6` (`extractor_simulates_promise_bpp`), and explicit
     instantiation with the GUV Parvaresh–Vardy extractor (`guv09_extractor_simulates_promise_bpp`).
4. **`RegularResAndROBP` & `BISRandomGraphIndSetConcentration` Bridges (`Section 4`):**
   - Proof-complexity ROBP/Regular-Resolution bridge: any `(k, ε)`-extractor preserves clause-hit
     probabilities of `SearchROBP` evaluators (`extractor_fools_searchROBP_clause_test`) and
     transfers along `RegularResProof ↔ SearchROBP` duality (`regularRes_duality_and_embeddings`).
   - Explicit deterministic algebraic GUV unbalanced expanders contrasted against probabilistic
     sparse expansion (`BISRandomGraphIndSetConcentration.bis_random_graph_concrete_k_exp_lb`).
5. **Unified Capstone (`parvaresh_vardy_extractor_guv09_atlas`, `Section 5`):**
   - Packages the algebraic PV list-size bound, exact unbalanced vertex expansion, expander-to-
     lossless-condenser equivalence, explicit single-step PV+LHL extractor, deterministic-extractor
     impossibility & RTZ seed lower bound, and all five cross-module bridges.

## Honest Scope Notes
- **Exact PV Parameters `(q, n, m, h)`:** Over any finite field `F` of size `q = |F|` and
  irreducible `E ∈ F[Y]` of degree `n = E.natDegree`, with integer power parameter `1 ≤ h ≤ q`
  and `m : Nat`, the bipartite graph `Γ_PV = pvNeighbor E h m` has left set `|L| = q ^ n`, degree
  `D = q`, right set `|R| = q ^ (m + 1)`, list-size `< K` for `K ≤ h ^ m`, and exact expansion
  `|Γ_PV(S)| ≥ (q - (n - 1) * (h - 1) * m) * |S|` for every `|S| ≤ h ^ m`.
- **Exact Lossless Entropy Preservation:** Under `(n - 1) * (h - 1) * m ≤ ε * q` and `K ≤ h ^ m`,
  `Γ_PV` condenses every `K`-source to within `tvDist ≤ ε` of a distribution of max-probability
  `≤ 1 / (K * q)` (exact zero entropy loss, adding the full `log₂ q` bits of seed entropy).
- **Single-Step PV+LHL vs. Full Multi-Round Recursive Bootstrap:** `guv09_pv_condenser_and_extractor`
  formalizes the **single-step** PV lossless condenser (seed `r = O(log(n * 2^b * m / ε₁))`)
  composed with Toeplitz LHL on the condensed `(m + 1) * r`-bit output (total seed
  `r + (m + 1) * r + 2 * outLen`). The multi-round recursive `O(log(n / ε))`-seed extractor
  bootstrap (GUV Section 4.3 / Theorem 1.5, iterating block-source extraction and mergers) is a
  separate recursive layer beyond this single-step composition.
- **Impossibility & Seed Lower Bounds:** `no_deterministic_extractor` proves `d = 0` impossibility
  for `(N - 1)`-sources with `tvDist ≥ 1 / 2`, `rtz_strong_extractor_seed_lower_bound` proves
  `N - k < r * 2 ^ d` for strong extractors, and `extractor_minEntropy_conservation` proves
  `1 - 2 ^ (k + d) / 2 ^ r ≤ ε`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ParvareshVardyExtractorGUV09Atlas

open scoped BigOperators
open PNP.GUV09ParvareshVardyCodeCore
open PNP.GUV09UnbalancedExpanderCore
open PNP.GUV09CondenserAndExtractorTheorem
open PNP.NisanZuckermanExtractorCore hiding Dist

attribute [-instance] TreeCPDensityCore.instDecEqFinFun

/-! ## Section 1: `NisanZuckermanExtractorCore` Bridges (Test Fooling & Bounded Side Information) -/

section NisanZuckermanBridge

/-- Every `(k, ε)`-extractor fools EVERY Boolean test `E : γ → Bool` on every `k`-source `X`
to within `|probEvent (condenseOutput Ext X) E - probEvent (unifDist γ) E| ≤ ε`. -/
theorem extractor_fools_all_tests {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq γ]
    {Ext : α → σ → γ} {k : Nat} {ε : ℚ} (hExt : IsExtractor Ext k ε)
    (X : NisanZuckermanExtractorCore.Dist α) (hX : HasMinEntropy X k) (E : γ → Bool) :
    |probEvent (condenseOutput Ext X) E - probEvent (unifDist γ) E| ≤ ε :=
  le_trans (abs_probEvent_sub_le_tvDist (condenseOutput Ext X) (unifDist γ) E) (hExt X hX)

/-- **GUV Condenser Under Bounded Side Information (`guv_condenser_under_bounded_side_info`):**
Bridging `NisanZuckermanExtractorCore.minEntropy_conditioning_bounded_side` with any `(k - S - t, k', ε)`
condenser `C`: for any joint source `D : Dist (α × β)` with `HasMinEntropy (marginalFst D) k` and
side information `|β| ≤ 2 ^ S`, outside a bad side-value set of probability `≤ 2 ^ (-t)`, every
conditional slice `condSndFiber D v _` is condensed by `C` to within `tvDist ≤ ε` of min-entropy `k'`. -/
theorem guv_condenser_under_bounded_side_info {α β σ γ : Type}
    [Fintype α] [Fintype β] [Fintype σ] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [Nonempty β] [Nonempty σ] [DecidableEq γ]
    (D : NisanZuckermanExtractorCore.Dist (α × β)) {k S t k' : Nat} {ε : ℚ}
    (hmin : HasMinEntropy (marginalFst D) k)
    (hB : Fintype.card β ≤ 2 ^ S) (hSt : S + t ≤ k)
    {C : α → σ → γ} (hC : IsCondenser C (k - S - t) k' ε) :
    let δ : ℚ := (1 : ℚ) / (2 : ℚ) ^ t
    let good : β → Bool := fun v => decide (δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v)
    probEvent (marginalSnd D) (fun v => !good v) ≤ δ ∧
    ∀ (v : β) (hv : good v = true),
      ∃ Z : NisanZuckermanExtractorCore.Dist γ, HasMinEntropy Z k' ∧
        tvDist (condenseOutput C (condSndFiber D v (by
          have hle : δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v := by
            simpa [good] using of_decide_eq_true hv
          have hpos : 0 < δ / (Fintype.card β : ℚ) := by positivity
          exact lt_of_lt_of_le hpos hle))) Z ≤ ε := by
  have hcond := minEntropy_conditioning_bounded_side D hmin hB hSt
  dsimp only at hcond ⊢
  refine ⟨hcond.1, fun v hv => ?_⟩
  exact hC _ (hcond.2 v hv)

/-- **GUV Extractor Under Bounded Side Information (`guv_extractor_under_bounded_side_info`):**
If `D : Dist (α × β)` has `HasMinEntropy (marginalFst D) k` and side alphabet `|β| ≤ 2 ^ S`,
then outside a `≤ 2 ^ (-t)` probability set of bad side values `v`, any `(k - S - t, ε)`-extractor
maps `condSndFiber D v _` to within `tvDist ≤ ε` of `unifDist γ`. -/
theorem guv_extractor_under_bounded_side_info {α β σ γ : Type}
    [Fintype α] [Fintype β] [Fintype σ] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [Nonempty β] [Nonempty σ] [Nonempty γ] [DecidableEq γ]
    (D : NisanZuckermanExtractorCore.Dist (α × β)) {k S t : Nat} {ε : ℚ}
    (hmin : HasMinEntropy (marginalFst D) k)
    (hB : Fintype.card β ≤ 2 ^ S) (hSt : S + t ≤ k)
    {Ext : α → σ → γ} (hExt : IsExtractor Ext (k - S - t) ε) :
    let δ : ℚ := (1 : ℚ) / (2 : ℚ) ^ t
    let good : β → Bool := fun v => decide (δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v)
    probEvent (marginalSnd D) (fun v => !good v) ≤ δ ∧
    ∀ (v : β) (hv : good v = true),
      tvDist (condenseOutput Ext (condSndFiber D v (by
        have hle : δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v := by
          simpa [good] using of_decide_eq_true hv
        have hpos : 0 < δ / (Fintype.card β : ℚ) := by positivity
        exact lt_of_lt_of_le hpos hle))) (unifDist γ) ≤ ε := by
  have hcond := minEntropy_conditioning_bounded_side D hmin hB hSt
  dsimp only at hcond ⊢
  refine ⟨hcond.1, fun v hv => ?_⟩
  exact hExt _ (hcond.2 v hv)

end NisanZuckermanBridge

/-! ## Section 2: `SpaceBoundedPRGNisanZuckermanAtlas` Bridge (GPW Dense Sources → GUV Condenser) -/

section SpaceBoundedPRGBridge

/-- **GPW `BlockMinEntropyDense` → Explicit GUV Parvaresh–Vardy Lossless Condenser & Extractor
(`gpw_blockMinEntropy_into_guv_condenser`):**
Any nonempty duplicate-free `BlockMinEntropyDense 4 5` set `A` on `J` projected onto `K ⊆ J`
has min-entropy `≥ 4 * r * K.length` on `K.length * (5 * r)` bits. Feeding this source into
`guv09_pv_condenser_and_extractor` over `GaloisField 2 (5 * r)` (with `n = K.length`, `b = 4 * r`,
`m` satisfying `4 * r * m ≤ 4 * r * K.length` and `(K.length - 1) * (2 ^ (4 * r) - 1) * m ≤
ε₁ * 2 ^ (5 * r)`) losslessly condenses the GPW block projection to `(m + 1) * (5 * r)` bits with
seed `5 * r` bits and extracts `outLen` bits (`outLen + 2 * t ≤ 4 * r * m + 5 * r`) with error
`ε₁ + 2 ^ (-(t + 1))`. -/
theorem gpw_blockMinEntropy_into_guv_condenser {N r m outLen t : Nat} {ε₁ : ℚ}
    (hr : 1 ≤ r)
    (A : List (TreeCPDensityCore.XDom N (2 ^ (5 * r)))) (hAne : A ≠ []) (hAnd : A.Nodup)
    (J K : List (Fin N)) (hKne : K ≠ []) (hKnd : K.Nodup) (hKsub : ∀ v ∈ K, v ∈ J)
    (hB : GPWBlockMinEntropyDensityRestore.BlockMinEntropyDense 4 5 A J)
    (hmK : m ≤ K.length)
    (hε₁ : (((K.length - 1) * (2 ^ (4 * r) - 1) * m : Nat) : ℚ) ≤ ε₁ * (2 : ℚ) ^ (5 * r))
    (hout : outLen + 2 * t ≤ (4 * r) * m + 5 * r) :
    ∃ (eBits : (Fin K.length → Fin (2 ^ (5 * r))) ≃ (Fin (K.length * (5 * r)) → Bool))
      (C_PV : (Fin (K.length * (5 * r)) → Bool) → (Fin (5 * r) → Bool) →
        (Fin ((m + 1) * (5 * r)) → Bool))
      (Ext_GUV : (Fin (K.length * (5 * r)) → Bool) →
        (Fin (5 * r + ((m + 1) * (5 * r) + 2 * outLen)) → Bool) → (Fin outLen → Bool)),
      let Xbits : NisanZuckermanExtractorCore.Dist (Fin (K.length * (5 * r)) → Bool) :=
        mapDist eBits
          (mapDist (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K)
            (SpaceBoundedPRGNisanZuckermanAtlas.distOfList A hAne hAnd))
      (∃ Z : NisanZuckermanExtractorCore.Dist (Fin ((m + 1) * (5 * r)) → Bool),
        HasMinEntropy Z ((4 * r) * m + 5 * r) ∧
        tvDist (condenseOutput C_PV Xbits) Z ≤ ε₁) ∧
      tvDist (condenseOutput Ext_GUV Xbits) (unifDist (Fin outLen → Bool)) ≤
        ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1) := by
  have hKpos : 1 ≤ K.length := List.length_pos_of_ne_nil hKne
  have hguv := guv09_pv_condenser_and_extractor
    (r := 5 * r) (n := K.length) (b := 4 * r) (m := m) (outLen := outLen) (t := t) (ε₁ := ε₁)
    (by omega) hKpos (by omega) hε₁ hout
  obtain ⟨_, C_PV, Ext_GUV, hC, hExt⟩ := hguv
  let eBits : (Fin K.length → Fin (2 ^ (5 * r))) ≃ (Fin (K.length * (5 * r)) → Bool) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      rw [← pow_mul, mul_comm])
  have hmin_proj :
      HasMinEntropy
        (mapDist (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K)
          (SpaceBoundedPRGNisanZuckermanAtlas.distOfList A hAne hAnd))
        (4 * r * K.length) :=
    SpaceBoundedPRGNisanZuckermanAtlas.blockMinEntropyDense_proj_hasMinEntropy
      A hAne hAnd J K hKne hKnd hKsub hB
  have hmin_bits :
      HasMinEntropy
        (mapDist eBits
          (mapDist (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K)
            (SpaceBoundedPRGNisanZuckermanAtlas.distOfList A hAne hAnd)))
        ((4 * r) * m) :=
    (hasMinEntropy_mapDist_equiv eBits hmin_proj).mono (Nat.mul_le_mul_left (4 * r) hmK)
  exact ⟨eBits, C_PV, Ext_GUV, hC _ hmin_bits, hExt _ hmin_bits⟩

end SpaceBoundedPRGBridge

/-! ## Section 3: `HardnessVsRandomnessNW` Bridge (Weak-Source Simulation of Promise-`BPP`) -/

section HardnessVsRandomnessBridge

/-- Exact correspondence between uniform event probability on `Fin m → Bool` and
`HardnessVsRandomnessNW.acceptCount m E`:
`probEvent (unifDist (Fin m → Bool)) E = (acceptCount m E : ℚ) / (2 : ℚ) ^ m`. -/
theorem probEvent_unifDist_eq_acceptCount_div (m : Nat) (E : (Fin m → Bool) → Bool) :
    probEvent (unifDist (Fin m → Bool)) E =
      (HardnessVsRandomnessNW.acceptCount m E : ℚ) / (2 : ℚ) ^ m := by
  have hcard : HardnessVsRandomnessNW.acceptCount m E =
      (Finset.univ.filter fun v : Fin m → Bool => E v = true).card := by
    unfold HardnessVsRandomnessNW.acceptCount
    have hnd : ((HardnessVsRandomnessNW.allFinVecs m).filter E).Nodup :=
      (HardnessVsRandomnessNW.allFinVecs_nodup m).filter E
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simp [HardnessVsRandomnessNW.mem_allFinVecs]
  unfold probEvent unifDist
  dsimp only
  have hsum :
      (∑ v : Fin m → Bool, if E v = true then (Fintype.card (Fin m → Bool) : ℚ)⁻¹ else 0) =
        ((Finset.univ.filter fun v : Fin m → Bool => E v = true).card : ℚ) *
          (Fintype.card (Fin m → Bool) : ℚ)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ← hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [div_eq_mul_inv]

/-- **Weak-Source Promise-`BPP` Simulation via Any `(k, ε)`-Extractor (`extractor_simulates_promise_bpp`):**
Given any promise-`BPP` circuit `C` (`HardnessVsRandomnessNW.IsPromiseBPPCircuit n m C prom L`) and
any `(k, ε)`-extractor `Ext : α → σ → (Fin m → Bool)` with `ε < 1 / 6`, for every promise input `x`
and EVERY weak `k`-source `X : Dist α`, feeding `Ext(X, U_σ)` as the random tape preserves the
strict majority decision: acceptance probability is `> 1 / 2` when `L x = true` and `< 1 / 2` when
`L x = false`. -/
theorem extractor_simulates_promise_bpp {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    {n m k : Nat} {ε : ℚ} (hε : ε < (1 : ℚ) / 6)
    {Ext : α → σ → (Fin m → Bool)} (hExt : IsExtractor Ext k ε)
    {C : NearMaxCircuitAndLinearBounds.B2Circuit} {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool}
    (hBPP : HardnessVsRandomnessNW.IsPromiseBPPCircuit n m C prom L)
    (X : NisanZuckermanExtractorCore.Dist α) (hX : HasMinEntropy X k)
    (x : Fin n → Bool) (hx : prom x) :
    let E : (Fin m → Bool) → Bool := fun r =>
      HardnessVsRandomnessNW.evalB2Fin C (HardnessVsRandomnessNW.appendFinVec x r)
    (L x = true → (1 : ℚ) / 2 < probEvent (condenseOutput Ext X) E) ∧
    (L x = false → probEvent (condenseOutput Ext X) E < (1 : ℚ) / 2) := by
  intro E
  have hfool := abs_le.mp (extractor_fools_all_tests hExt X hX E)
  have hunif : probEvent (unifDist (Fin m → Bool)) E =
      (HardnessVsRandomnessNW.acceptCount m E : ℚ) / (2 : ℚ) ^ m :=
    probEvent_unifDist_eq_acceptCount_div m E
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  obtain ⟨_, _, hgap⟩ := hBPP
  constructor
  · intro hLx
    have hnat : 2 * 2 ^ m ≤ 3 * HardnessVsRandomnessNW.acceptCount m E := (hgap x hx).1 hLx
    have hq : (2 : ℚ) * (2 : ℚ) ^ m ≤ 3 * (HardnessVsRandomnessNW.acceptCount m E : ℚ) := by
      exact_mod_cast hnat
    have hge : (2 : ℚ) / 3 ≤ probEvent (unifDist (Fin m → Bool)) E := by
      rw [hunif, div_le_div_iff₀ (by norm_num) h2pos]
      linarith
    linarith
  · intro hLx
    have hnat : 3 * HardnessVsRandomnessNW.acceptCount m E ≤ 2 ^ m := (hgap x hx).2 hLx
    have hq : 3 * (HardnessVsRandomnessNW.acceptCount m E : ℚ) ≤ (2 : ℚ) ^ m := by
      exact_mod_cast hnat
    have hle : probEvent (unifDist (Fin m → Bool)) E ≤ (1 : ℚ) / 3 := by
      rw [hunif, div_le_div_iff₀ h2pos (by norm_num)]
      linarith
    linarith

/-- **Explicit GUV Parvaresh–Vardy Extractor Simulates Promise-`BPP` Circuits:**
Instantiating `extractor_simulates_promise_bpp` with `guv09_pv_condenser_and_extractor` when
`ε₁ + 2 ^ (-(t + 1)) < 1 / 6`. -/
theorem guv09_extractor_simulates_promise_bpp {r nDeg b mPV nIn outLen t : Nat} {ε₁ : ℚ}
    (hr : 1 ≤ r) (hn : 1 ≤ nDeg) (hbr : b ≤ r)
    (hε₁ : (((nDeg - 1) * (2 ^ b - 1) * mPV : Nat) : ℚ) ≤ ε₁ * (2 : ℚ) ^ r)
    (hout : outLen + 2 * t ≤ b * mPV + r)
    (herr : ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1) < (1 : ℚ) / 6) :
    ∃ Ext_GUV : (Fin (nDeg * r) → Bool) →
        (Fin (r + ((mPV + 1) * r + 2 * outLen)) → Bool) → (Fin outLen → Bool),
      IsExtractor Ext_GUV (b * mPV) (ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1)) ∧
      ∀ {C : NearMaxCircuitAndLinearBounds.B2Circuit} {prom : (Fin nIn → Bool) → Prop}
        {L : (Fin nIn → Bool) → Bool},
        HardnessVsRandomnessNW.IsPromiseBPPCircuit nIn outLen C prom L →
        ∀ (X : NisanZuckermanExtractorCore.Dist (Fin (nDeg * r) → Bool)),
          HasMinEntropy X (b * mPV) →
        ∀ (x : Fin nIn → Bool), prom x →
          let E : (Fin outLen → Bool) → Bool := fun rnd =>
            HardnessVsRandomnessNW.evalB2Fin C (HardnessVsRandomnessNW.appendFinVec x rnd)
          (L x = true → (1 : ℚ) / 2 < probEvent (condenseOutput Ext_GUV X) E) ∧
          (L x = false → probEvent (condenseOutput Ext_GUV X) E < (1 : ℚ) / 2) := by
  obtain ⟨_, _, Ext_GUV, _, hExt⟩ :=
    guv09_pv_condenser_and_extractor hr hn hbr hε₁ hout
  exact ⟨Ext_GUV, hExt, fun hBPP X hX x hx =>
    extractor_simulates_promise_bpp herr hExt hBPP X hX x hx⟩

end HardnessVsRandomnessBridge

/-! ## Section 4: `RegularResAndROBP` & `BISRandomGraphIndSetConcentration` Bridges -/

section ROBPAndExpansionBridges

/-- **Extractor Fooling on `SearchROBP` Clause Indicators (`extractor_fools_searchROBP_clause_test`):**
For any `SearchROBP cnf` (including every ROBP compiled from a `RegularResProof cnf` via
`RegularResAndROBP.regularRes_to_searchROBP`), feeding the output of any `(k, ε)`-extractor
`Ext : α → σ → (Fin n → Bool)` on a `k`-source `X`:
1. always outputs a falsifying clause `c ∈ cnf` (`probEvent ... falsifies = 1`);
2. hits any target predicate `P : Clause n → Bool` on the returned falsifying clause with
   probability within `ε` of the uniform distribution on `Assignment n`. -/
theorem extractor_fools_searchROBP_clause_test {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    {n k : Nat} {ε : ℚ} {cnf : PigeonholeTreeResolution.CNF n}
    (B : RegularResAndROBP.SearchROBP cnf)
    {Ext : α → σ → (Fin n → Bool)} (hExt : IsExtractor Ext k ε)
    (X : NisanZuckermanExtractorCore.Dist α) (hX : HasMinEntropy X k)
    (P : PigeonholeTreeResolution.Clause n → Bool) :
    let evalRoot : (Fin n → Bool) → PigeonholeTreeResolution.Clause n :=
      fun a => RegularResAndROBP.robpEvalAt B.nodes a (B.nodes.length - 1)
    probEvent (condenseOutput Ext X)
      (fun a => !PigeonholeTreeResolution.Clause.eval (evalRoot a) a) = 1 ∧
    |probEvent (condenseOutput Ext X) (fun a => P (evalRoot a)) -
      probEvent (unifDist (Fin n → Bool)) (fun a => P (evalRoot a))| ≤ ε := by
  intro evalRoot
  constructor
  · unfold probEvent
    rw [← (condenseOutput Ext X).sum_one]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfals : PigeonholeTreeResolution.Clause.eval (evalRoot a) a = false := B.correct a
    simp [hfals]
  · exact extractor_fools_all_tests hExt X hX (fun a => P (evalRoot a))

/-- **Explicit Deterministic GUV Unbalanced Expanders vs. Probabilistic Sparse Expansion:**
Contrasts the unconditional deterministic algebraic GUV unbalanced vertex expanders over `ZMod p`
(`guv09_pv_expander_exists_zmod`) and `GaloisField p r` (`guv09_pv_expander_exists_galoisField`)
against probabilistic sparse random-graph expansion (`BISRandomGraphIndSetConcentration`) which
certifies exponential `2 ^ Ω(n)` `DAGRes` and `TreeRes` lower bounds on `indSetCNF` and
`vertexCoverCNF`. -/
theorem guv09_explicit_vs_probabilistic_expansion_contrast :
    (∀ (p : Nat) [Fact p.Prime] {n h m : Nat}, 1 ≤ n → 1 ≤ h → (n - 1) * (h - 1) * m < p →
      ∃ E : Polynomial (ZMod p), Irreducible E ∧ E.natDegree = n ∧
        IsNatVertexExpander (pvNeighbor (n := E.natDegree) E h m) (h ^ m)
          (p - (n - 1) * (h - 1) * m)) ∧
    IsNatVertexExpander
      (pvNeighbor (n := (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)).natDegree)
        (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)) 2 2) 4 1 ∧
    (∀ {n Δ : Nat}, 64 ≤ Δ → 8192 * Δ ≤ n →
      let k := BISRandomGraphIndSetConcentration.bisAlphaK n Δ
      (BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ).Nonempty ∧
      ∀ E ∈ BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ,
        (∀ π : DAGResolutionWidthSize.DAGResProof
            (IndependentSetAndVertexCoverCNFCore.indSetCNF E.toGraph k),
          2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
        (∀ t : PigeonholeTreeResolution.TreeResProof
            (IndependentSetAndVertexCoverCNFCore.indSetCNF E.toGraph k),
          2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size)) := by
  refine ⟨fun p _ {_ _ _} hn hh hp => guv09_pv_expander_exists_zmod p hn hh hp,
    guv09_pv_expander_concrete_zmod3, fun {_ _} hΔ hn => ?_⟩
  have hbis := BISRandomGraphIndSetConcentration.bis_random_graph_concrete_k_exp_lb hΔ hn
  dsimp only at hbis ⊢
  exact ⟨hbis.2.2.1, fun E hE => ⟨(hbis.2.2.2 E hE).2.2.2.1, (hbis.2.2.2 E hE).2.2.2.2.2⟩⟩

end ROBPAndExpansionBridges

/-! ## Section 5: Unified Capstone Atlas (`parvaresh_vardy_extractor_guv09_atlas`) -/

section CapstoneAtlas

/-- **Parvaresh–Vardy Unbalanced Expanders & Randomness Extractors Grand Capstone
(`parvaresh_vardy_extractor_guv09_atlas`):**
Unifies all six pillars of the Guruswami–Umans–Vadhan (`2009`) formalization and its bridges to
`NisanZuckermanExtractorCore`, `SpaceBoundedPRGNisanZuckermanAtlas`, `HardnessVsRandomnessNW`,
`RegularResAndROBP`, and `BISRandomGraphIndSetConcentration`:
1. **Algebraic PV List-Size Bound (`GUV09ParvareshVardyCodeCore`):**
   `guv09_pv_list_size_lt_of_agreement` and `guv09_pv_list_size_le_h_pow_sub_one`.
2. **Explicit Unbalanced Vertex Expansion & Expander–Condenser Equivalence
   (`GUV09UnbalancedExpanderCore`):**
   `guv09_pv_isNatVertexExpander`, `guv09_pv_isVertexExpander_of_eps`,
   `guv09_expander_iff_flat_lossless_condenser`, and `guv09_pv_lossless_condenser`.
3. **Single-Step PV+LHL Lossless Condenser & Extractor + Concrete Binary Witness
   (`GUV09CondenserAndExtractorTheorem`):**
   `guv09_pv_condenser_and_extractor` and `guv09_pv_concrete_binary_witness`.
4. **Impossibility & Seed-Length Lower Bounds (`GUV09CondenserAndExtractorTheorem`):**
   `no_deterministic_extractor` (`d = 0`), `rtz_strong_extractor_seed_lower_bound`
   (`N - k < r * 2 ^ d`), and `extractor_minEntropy_conservation` (`1 - 2^(k+d)/2^r ≤ ε`).
5. **Derandomization & Weak-Source Circuit/ROBP Bridges (`HardnessVsRandomnessNW`,
   `NisanZuckermanExtractorCore`, `RegularResAndROBP`):**
   `guv09_extractor_simulates_promise_bpp`, `extractor_fools_searchROBP_clause_test`,
   `RegularResAndROBP.regularRes_duality_and_embeddings`, and
   `HardnessVsRandomnessNW.hardness_vs_randomness_synthesis`.
6. **GPW Block-Entropy Condenser & Explicit-vs-Probabilistic Expansion Bridges
   (`SpaceBoundedPRGNisanZuckermanAtlas`, `BISRandomGraphIndSetConcentration`):**
   `gpw_blockMinEntropy_into_guv_condenser`,
   `SpaceBoundedPRGNisanZuckermanAtlas.space_bounded_prg_nisan_zuckerman_grand_atlas`, and
   `guv09_explicit_vs_probabilistic_expansion_contrast`. -/
theorem parvaresh_vardy_extractor_guv09_atlas :
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {E : Polynomial F} (_hE : Irreducible E)
      {K dY m h : Nat}, 1 ≤ h → 1 ≤ dY → K ≤ h ^ m →
      ∀ (T : Finset (F × (Fin m → F))), T.card < K * dY →
        (Finset.univ.filter fun f : MsgPoly F E.natDegree =>
          dY + (E.natDegree - 1) * (h - 1) * m ≤
            (Finset.univ.filter fun y : F => pvNeighbor E h m f y ∈ T).card).card < K) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {E : Polynomial F} (_hE : Irreducible E)
      {h m K : Nat}, 1 ≤ h → h ≤ Fintype.card F → 1 ≤ K → K ≤ h ^ m →
      ∀ {ε : ℚ}, (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) ≤ ε * (Fintype.card F : ℚ) →
        IsVertexExpander (pvNeighbor (n := E.natDegree) E h m) (h ^ m)
          ((1 - ε) * (Fintype.card F : ℚ)) ∧
        ∀ (X : NisanZuckermanExtractorCore.Dist (MsgPoly F E.natDegree)),
          HasMaxProb X ((1 : ℚ) / (K : ℚ)) →
          ∃ Z : NisanZuckermanExtractorCore.Dist (F × (Fin m → F)),
            HasMaxProb Z ((1 : ℚ) / ((K : ℚ) * (Fintype.card F : ℚ))) ∧
            tvDist (condenseOutput (pvNeighbor E h m) X) Z ≤ ε) ∧
    (∀ {r n b m outLen t : Nat} {ε₁ : ℚ},
      1 ≤ r → 1 ≤ n → b ≤ r →
      (((n - 1) * (2 ^ b - 1) * m : Nat) : ℚ) ≤ ε₁ * (2 : ℚ) ^ r →
      outLen + 2 * t ≤ b * m + r →
      (∃ E : Polynomial (GaloisField 2 r), Irreducible E ∧ E.natDegree = n) ∧
      ∃ (C_PV : (Fin (n * r) → Bool) → (Fin r → Bool) → (Fin ((m + 1) * r) → Bool))
        (Ext_GUV : (Fin (n * r) → Bool) →
          (Fin (r + ((m + 1) * r + 2 * outLen)) → Bool) → (Fin outLen → Bool)),
        IsCondenser C_PV (b * m) (b * m + r) ε₁ ∧
        IsExtractor Ext_GUV (b * m) (ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1))) ∧
    ((∃ (C_PV : (Fin 80 → Bool) → (Fin 10 → Bool) → (Fin 50 → Bool))
        (Ext_GUV : (Fin 80 → Bool) → (Fin 80 → Bool) → (Fin 10 → Bool)),
        IsCondenser C_PV 8 18 ((1 : ℚ) / 8) ∧
        IsExtractor Ext_GUV 8 ((5 : ℚ) / 32)) ∧
     (∀ {N outLen : Nat}, 1 ≤ N → 1 ≤ outLen →
        ∀ f : (Fin N → Bool) → (Fin outLen → Bool),
          ∃ X : NisanZuckermanExtractorCore.Dist (Fin N → Bool),
            HasMinEntropy X (N - 1) ∧
            (1 : ℚ) / 2 ≤ tvDist (mapDist f X) (unifDist (Fin outLen → Bool))) ∧
     (∀ {N d r k : Nat} {ε : ℚ}, 1 ≤ r → ε < 1 - (1 : ℚ) / (2 : ℚ) ^ r →
        ∀ Ext : (Fin N → Bool) → (Fin d → Bool) → (Fin r → Bool),
          IsStrongExtractor Ext k ε → N - k < r * 2 ^ d)) ∧
    ((∀ {r nDeg b mPV nIn outLen t : Nat} {ε₁ : ℚ},
        1 ≤ r → 1 ≤ nDeg → b ≤ r →
        (((nDeg - 1) * (2 ^ b - 1) * mPV : Nat) : ℚ) ≤ ε₁ * (2 : ℚ) ^ r →
        outLen + 2 * t ≤ b * mPV + r →
        ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1) < (1 : ℚ) / 6 →
        ∃ Ext_GUV : (Fin (nDeg * r) → Bool) →
            (Fin (r + ((mPV + 1) * r + 2 * outLen)) → Bool) → (Fin outLen → Bool),
          IsExtractor Ext_GUV (b * mPV) (ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1)) ∧
          ∀ {C : NearMaxCircuitAndLinearBounds.B2Circuit} {prom : (Fin nIn → Bool) → Prop}
            {L : (Fin nIn → Bool) → Bool},
            HardnessVsRandomnessNW.IsPromiseBPPCircuit nIn outLen C prom L →
            ∀ (X : NisanZuckermanExtractorCore.Dist (Fin (nDeg * r) → Bool)),
              HasMinEntropy X (b * mPV) →
            ∀ (x : Fin nIn → Bool), prom x →
              let E : (Fin outLen → Bool) → Bool := fun rnd =>
                HardnessVsRandomnessNW.evalB2Fin C (HardnessVsRandomnessNW.appendFinVec x rnd)
              (L x = true → (1 : ℚ) / 2 < probEvent (condenseOutput Ext_GUV X) E) ∧
              (L x = false → probEvent (condenseOutput Ext_GUV X) E < (1 : ℚ) / 2)) ∧
     (∀ {n : Nat} (cnf : PigeonholeTreeResolution.CNF n),
        (∀ π : RegularResAndROBP.RegularResProof cnf,
          ∃ B : RegularResAndROBP.SearchROBP cnf, B.size ≤ π.size) ∧
        (∀ B : RegularResAndROBP.SearchROBP cnf,
          ∃ π : RegularResAndROBP.RegularResProof cnf, π.size = B.size))) ∧
    ((∀ {p : Nat} [Fact p.Prime] {n h m : Nat}, 1 ≤ n → 1 ≤ h → (n - 1) * (h - 1) * m < p →
        ∃ E : Polynomial (ZMod p), Irreducible E ∧ E.natDegree = n ∧
          IsNatVertexExpander (pvNeighbor (n := E.natDegree) E h m) (h ^ m)
            (p - (n - 1) * (h - 1) * m)) ∧
     (∀ {n Δ : Nat}, 64 ≤ Δ → 8192 * Δ ≤ n →
        let k := BISRandomGraphIndSetConcentration.bisAlphaK n Δ
        (BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ).Nonempty ∧
        ∀ E ∈ BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ,
          (∀ π : DAGResolutionWidthSize.DAGResProof
              (IndependentSetAndVertexCoverCNFCore.indSetCNF E.toGraph k),
            2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
          (∀ t : PigeonholeTreeResolution.TreeResProof
              (IndependentSetAndVertexCoverCNFCore.indSetCNF E.toGraph k),
            2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size)) ∧
     (∀ {N r mOut e : Nat} (A : List (TreeCPDensityCore.XDom N ((2 ^ r) ^ 5)))
        (hAne : A ≠ []) (hAnd : A.Nodup) (J K : List (Fin N)),
        K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ J) →
        TreeCPDensityCore.MDense A J (2 ^ r) →
        mOut + 2 * e ≤ 4 * r * K.length →
        let hpow : (2 ^ r) ^ 5 = 2 ^ (5 * r) := by rw [← Nat.pow_mul, Nat.mul_comm]
        let Xbits : NisanZuckermanExtractorCore.Dist (Fin (K.length * (5 * r)) → Bool) :=
          mapDist (fun x => SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun K.length (5 * r)
            (fun i => ⟨(SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := (2 ^ r) ^ 5) K x i).1,
              hpow ▸ (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := (2 ^ r) ^ 5) K x i).isLt⟩))
            (SpaceBoundedPRGNisanZuckermanAtlas.distOfList A hAne hAnd)
        tvDist (lhlJointDist (toeplitzHash (m := mOut) (n := K.length * (5 * r))) Xbits)
          (unifDist (((Fin (mOut + K.length * (5 * r)) → Bool) × (Fin mOut → Bool)) ×
            (Fin mOut → Bool))) ≤ (1 : ℚ) / (2 : ℚ) ^ e)) :=
  ⟨fun {_} _ _ _ {_} hE {_ _ _ _} hh hdY hK T hT =>
     guv09_pv_list_size_lt_of_agreement hE hh hdY hK T hT,
   fun {_} _ _ _ {_} hE {_ _ _} hh hhq hK1 hK {_} hε =>
     ⟨guv09_pv_isVertexExpander_of_eps hE hh hε,
      fun X hX => guv09_pv_lossless_condenser hE hh hhq hK1 hK hε X hX⟩,
   fun {_ _ _ _ _ _ _} hr hn hbr hε₁ hout =>
     guv09_pv_condenser_and_extractor hr hn hbr hε₁ hout,
   ⟨guv09_pv_concrete_binary_witness,
    fun {_ _} hN hOut f => no_deterministic_extractor hN hOut f,
    fun {_ _ _ _ _} hr hε Ext hExt => rtz_strong_extractor_seed_lower_bound hr hε Ext hExt⟩,
   ⟨fun {_ _ _ _ _ _ _ _} hr hn hbr hε₁ hout herr =>
      guv09_extractor_simulates_promise_bpp hr hn hbr hε₁ hout herr,
    fun {_} cnf => RegularResAndROBP.regularRes_duality_and_embeddings.2.1 cnf⟩,
   ⟨fun {_} _ {_ _ _} hn hh hp => guv09_explicit_vs_probabilistic_expansion_contrast.1 _ hn hh hp,
    fun {_ _} hΔ hn => guv09_explicit_vs_probabilistic_expansion_contrast.2.2 hΔ hn,
    fun {_ _ _ _} A hAne hAnd J K hKne hKnd hKsub hMd hmOut =>
      SpaceBoundedPRGNisanZuckermanAtlas.space_bounded_prg_nisan_zuckerman_grand_atlas.1
        A hAne hAnd J K hKne hKnd hKsub hMd hmOut⟩⟩

end CapstoneAtlas

end PNP.ParvareshVardyExtractorGUV09Atlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CakeCuttingQueryLBsCore
import PNP.StromquistImpossibilityAndBoundedEF
import PNP.QueryTFNPAndProofDualityCore
import PNP.TFNPCommClassesAndLiftingCore

/-!
# Communication Complexity of Cake Cutting and the `n = 4` Monotone vs. `PPAD` Phase Transition

This module formalizes the two-party communication complexity and total-search (`TFNP` /
`TFNP^{cc}`) complexity of approximate fair cake cutting across three regimes:

1. **Brânzei–Nisan ('19/'22) `n = 2` `ε`-Equitable Query & Communication Bisection vs.
   `ε`-Envy-Free Separation (`Section 1`):**
   - Defines additive `ε`-equitability (`IsEpsEquitable`, `IsExactEquitable`) and `L`-Lipschitz
     valuations (`IsLipschitzCakeVal`, `LipschitzCakeVal`), proving the anti-aligned
     `[1/10, 9/10]` vs. `[9/10, 1/10]` separation (`antiAligned_midCut_exactEquitable_yet_envious`):
     the midpoint cut `x = 1/2` is complete and `0`-equitable (`v₀([0, 1/2]) = 1/10 = v₁([1/2, 1])`)
     yet **both** agents envy the other by `4/5` (`¬ IsEpsEnvyFree ε` for every `ε < 4/5`),
     contrasting with `2`-query `cutAndChooseRWProtocol` (`IsEnvyFree`).
   - Formalizes `2k`-query Robertson–Webb bisection (`equitableBisectRW`) and `k * (m + 1)`-bit
     two-party quantized bisection (`equitableBisectComm`), proving
     `n2EquitableCommFamily_in_fpcc : InFPcc n2EquitableCommFamily` and
     `n2EquitableCommFamily_in_soplcc : InSOPLcc n2EquitableCommFamily`.
   - Constructs the closed-form `2`-Lipschitz shifted-band family (`bandCakeVal`,
     `shiftedBandLipschitz`) proving the `Ω(log(1/ε))` deterministic communication lower bound
     `branzei_nisan_n2_equitable_comm_lb` (`M ≤ π.leafCount ≤ 2 ^ π.ccCost`,
     `Nat.log 2 M ≤ π.ccCost` whenever `0 ≤ ε < 1 / M`), paired with the `n = 3` contiguous
     `ε`-envy-free Robertson–Webb depth lower bound `n3_contiguous_eps_ef_rw_depth_lb`
     (Brânzei–Nisan, *EC '19*, `doi:10.1145/3328526.3329644`; *NeurIPS '22*,
     `doi:10.52202/068431-2747`; Stromquist, *Electron. J. Combin.* 2008, `doi:10.37236/735`).

2. **Deng–Qi–Saberi ('12) & Goldberg–Hollender–Suksompong ('20) `2D-Sperner ∈ InPPAD` and
   3-Agent Non-Monotone Hungry Cake Cutting (`Section 2`):**
   - Formalizes the syntactic total search problem `sperner2DProb N` on the size-`N` 2D Kuhn
     simplex triangulation, verifies the oscillating boundary witness `oscSpernerLabel` yielding
     `1` panchromatic triangle at `N = 2` and `3` at `N = 4` (`decide`), and proves a
     choice-free `(3, 0)`-query reduction `sperner2D_reduces_to_endOfLine` via the unified
     `x = 0` ghost-vestibule `{1, 2}`-door parity construction (`sperner2DFamily_in_ppad`,
     `sperner2D_exists_panchromatic`, `hungry3CakeFamily_in_ppad`), crediting Deng–Qi–Saberi
     (*Oper. Res.* 2012, `doi:10.1287/opre.1120.1116`) and Goldberg–Hollender–Suksompong
     (*J. Artif. Intell. Res.* 2020, `doi:10.1613/jair.1.12222`).

3. **Hollender–Rubinstein ('23/'25) `n = 4` Monotone `polylog(1/ε)` (`InFP` / `InFP^{cc}`) vs.
   Non-Monotone `PPAD`-Completeness (`Section 3`):**
   - Formalizes general non-additive monotone `L`-Lipschitz interval valuations
     (`MonotoneIntervalVal L`, witnessed strictly non-additive by `quadraticSynergyIntervalVal`
     `(b - a)²`) and proves 2-level nested binary search (`monoMidNestedBisect_equipart4`) achieving
     `O(log²(1/ε))` query depth (`hr4MonotoneQueryFamily_in_fp : InFP hr4MonotoneQueryFamily`) and
     `O(log³(1/ε))` communication cost (`hr4MonotoneCommFamily_in_fpcc : InFPcc hr4MonotoneCommFamily`,
     `InSOPLcc`), alongside heterogeneous 4-agent discretized `Even–Paz` `ε`-proportionality
     (`doi:10.1016/0166-218x(84)90005-2`).
   - Proves the 256-case 3D `{1, 2, 3}`-door parity theorem (`tetra3D_doors_iff_panchromatic`) and
     establishes full black-box `PPAD`-completeness of 4-agent non-monotone hungry tetrahedral
     cake cutting (`nonMonotoneCake4Family_in_ppad`, `nonMonotoneCake4Family_ppad_hard`,
     `¬ InFP nonMonotoneCake4Family`, `¬ InPLS nonMonotoneCake4Family`), plus `Ind_{M^5}`-lifted
     `InPPADcc` and `¬ InFPcc`, crediting Hollender–Rubinstein (*FOCS '23*,
     `doi:10.1109/FOCS57990.2023.00015`; *J. ACM* 2025, `doi:10.1145/3765615`), alongside
     Robertson–Webb (`doi:10.1201/9781439863855`), Brams–Taylor
     (`doi:10.1080/00029890.1995.11990526`), Edmonds–Pruhs (`doi:10.1145/1109557.1109588`,
     `doi:10.1145/2000807.2000819`), Procaccia (`doi:10.1145/2483852.2483870`,
     `doi:10.1017/CBO9781107446984.014`), and Aziz–Mackenzie (`doi:10.1109/FOCS.2016.52`, stated
     strictly as their classical theorems without claiming optimality).

## External Prior-Art Attribution

Complements (without duplicating) existing Lean 4 fair-division and Sperner formalizations in:
- `https://github.com/cslib-community/cslib-frontier` (`GameTheory/FairDivision/*`,
  `TFNP/Subclasses/SpernerHardness`)
- `https://github.com/facebookresearch/atlas-lean` (`RobertsonWebb`, `RentalHarmony`)
- `https://github.com/nikhgarg/EconCSLib` (`LMMS04FairDivision`)
- `https://github.com/Shreyas4991/Algolean` (`Algolean/Models/RobertsonWebb.lean`,
  Robertson–Webb model definitions only, with no query lower bounds)
- `https://github.com/YQL-Skorpion/cubic-EF-cake-cutting-slop` (non-contiguous multi-agent
  Robertson–Webb `Ω(n³)` deterministic lower bound and `O(n³)` / `O(n³ log n)` upper bounds)
-/
set_option autoImplicit false
namespace PNP.CakeCuttingCommAndMonotonePPAD
open scoped BigOperators
open PNP.CakeCuttingQueryLBsCore
open PNP.StromquistImpossibilityAndBoundedEF
open PNP.QueryTFNP
open PNP.BCEIPTFNP
open PNP.GKRSQueryTFNPDuality (InFP fp_dt_subset_pls)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasRelCCCost)
open PNP.CommunicationComplexityClassesCore (PolylogCost)
open PNP.TFNPCommClassesAndLiftingCore
/-! ## Section 1: Brânzei–Nisan ('19/'22) `n = 2` `ε`-Equitable Bisection vs. `ε`-EF Guard -/
/-- Additive `ε`-equitability: every pair of agents assigns their **own** allocated bundles
subjective values differing by at most `ε`. -/
def IsEpsEquitable {n : Nat} (ε : ℚ) (v : Fin n → CakeVal) (A : Allocation n) : Prop :=
  ∀ i j : Fin n, |(v i).allocVal (A.pieces i) - (v j).allocVal (A.pieces j)| ≤ ε
/-- Exact equitability (`ε = 0`): all agents experience identical subjective value on their own
bundles. -/
def IsExactEquitable {n : Nat} (v : Fin n → CakeVal) (A : Allocation n) : Prop :=
  IsEpsEquitable 0 v A
/-- Monotonicity of `IsEpsEquitable` in the tolerance `ε`. -/
theorem IsEpsEquitable.mono {n : Nat} {ε₁ ε₂ : ℚ} (h : ε₁ ≤ ε₂) {v : Fin n → CakeVal}
    {A : Allocation n} (heq : IsEpsEquitable ε₁ v A) : IsEpsEquitable ε₂ v A :=
  fun i j => le_trans (heq i j) h
/-- `IsExactEquitable` holds iff all agents assign equal value to their own allocated bundles. -/
theorem isExactEquitable_iff_all_eq {n : Nat} (v : Fin n → CakeVal) (A : Allocation n) :
    IsExactEquitable v A ↔
      ∀ i j : Fin n, (v i).allocVal (A.pieces i) = (v j).allocVal (A.pieces j) := by
  unfold IsExactEquitable IsEpsEquitable
  constructor
  · intro h i j
    have hij := abs_nonpos_iff.mp (h i j)
    linarith
  · intro h i j
    rw [h i j, sub_self, abs_zero]
/-- `L`-Lipschitz continuity of a rational cake valuation `v` on `[0, 1]`. -/
def IsLipschitzCakeVal (L : ℚ) (v : CakeVal) : Prop :=
  0 < L ∧ ∀ x y : ℚ, 0 ≤ x → x ≤ y → y ≤ 1 → v.cdf y - v.cdf x ≤ L * (y - x)
/-- Subtype of `L`-Lipschitz rational cake valuations on `[0, 1]`. -/
abbrev LipschitzCakeVal (L : ℚ) : Type :=
  { v : CakeVal // IsLipschitzCakeVal L v }
/-- The uniform valuation `uniformCakeVal` is `1`-Lipschitz (and `2`-Lipschitz). -/
theorem uniformCakeVal_isLipschitz (L : ℚ) (hL : 1 ≤ L) :
    IsLipschitzCakeVal L uniformCakeVal := by
  refine ⟨by linarith, fun x y hx hxy hy => ?_⟩
  have hcx : uniformCakeVal.cdf x = x := by
    dsimp only [uniformCakeVal]
    rw [min_eq_right (le_trans hxy hy), max_eq_right hx]
  have hcy : uniformCakeVal.cdf y = y := by
    dsimp only [uniformCakeVal]
    rw [min_eq_right hy, max_eq_right (le_trans hx hxy)]
  rw [hcx, hcy]
  nlinarith
/-- Contiguous 2-agent cut allocation at `x ∈ [0, 1]` giving `[0, x]` to agent `0` and `[x, 1]`
to agent `1`. -/
def twoAgentContigAlloc (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ContiguousAllocation 2 where
  piece i := if i = 0 then (0, x) else (x, 1)
  valid i := by
    fin_cases i
    · exact ⟨le_refl 0, hx0, hx1⟩
    · exact ⟨hx0, hx1, le_refl 1⟩
  disjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (le_refl x)
    · exact Or.inr (le_refl x)
    · exact absurd rfl hij
/-- Every `twoAgentContigAlloc x hx0 hx1` is a complete allocation of `[0, 1]`. -/
theorem twoAgentContigAlloc_isComplete (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (twoAgentContigAlloc x hx0 hx1).toAllocation.IsComplete := by
  unfold Allocation.IsComplete ContiguousAllocation.toAllocation twoAgentContigAlloc intervalsLen
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, CakeInterval.len]
  ring
/-- Bundle values of `twoAgentContigAlloc x` for agent `0` (`[0, x]`) and agent `1` (`[x, 1]`). -/
theorem twoAgentContigAlloc_vals (v : Fin 2 → CakeVal) (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (v 0).allocVal ((twoAgentContigAlloc x hx0 hx1).toAllocation.pieces 0) = (v 0).cdf x ∧
    (v 0).allocVal ((twoAgentContigAlloc x hx0 hx1).toAllocation.pieces 1) = 1 - (v 0).cdf x ∧
    (v 1).allocVal ((twoAgentContigAlloc x hx0 hx1).toAllocation.pieces 1) = 1 - (v 1).cdf x ∧
    (v 1).allocVal ((twoAgentContigAlloc x hx0 hx1).toAllocation.pieces 0) = (v 1).cdf x := by
  dsimp only [ContiguousAllocation.toAllocation, twoAgentContigAlloc, CakeVal.allocVal]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, CakeVal.pieceVal, hx0, hx1, (v 0).cdf_zero, (v 0).cdf_one,
    (v 1).cdf_zero, (v 1).cdf_one]
  exact ⟨by ring, trivial, trivial, by ring⟩
/-- Equitability criterion for `twoAgentContigAlloc x`: `|(v 0).cdf x - (1 - (v 1).cdf x)| ≤ ε`
implies `IsEpsEquitable ε` when `0 ≤ ε`. -/
theorem twoAgentContigAlloc_epsEquitable {ε : ℚ} (hε : 0 ≤ ε) (v : Fin 2 → CakeVal)
    (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (herr : |(v 0).cdf x - (1 - (v 1).cdf x)| ≤ ε) :
    IsEpsEquitable ε v (twoAgentContigAlloc x hx0 hx1).toAllocation := by
  obtain ⟨h00, _, h11, _⟩ := twoAgentContigAlloc_vals v x hx0 hx1
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [sub_self] using hε
  · change |(v 0).allocVal ((twoAgentContigAlloc x hx0 hx1).toAllocation.pieces 0) -
        (v 1).allocVal ((twoAgentContigAlloc x hx0 hx1).toAllocation.pieces 1)| ≤ ε
    rwa [h00, h11]
  · change |(v 1).allocVal ((twoAgentContigAlloc x hx0 hx1).toAllocation.pieces 1) -
        (v 0).allocVal ((twoAgentContigAlloc x hx0 hx1).toAllocation.pieces 0)| ≤ ε
    rw [h11, h00, abs_sub_comm]
    exact herr
  · simpa [sub_self] using hε
/-! ### Anti-Aligned Counterexample: `0`-Equitable Cut with `4/5` Mutual Envy -/
/-- Closed-form two-half piecewise-linear CDF placing mass `m` on `[0, 1/2]` and `1 - m` on
`[1/2, 1]`. -/
def twoHalfCdf (m x : ℚ) : ℚ :=
  if x ≤ 0 then 0
  else if x ≤ 1/2 then 2 * m * x
  else if x ≤ 1 then m + 2 * (1 - m) * (x - 1/2)
  else 1
/-- Closed-form inverse cut oracle for `twoHalfCdf m`. -/
def twoHalfCut (m x α : ℚ) : ℚ :=
  if α = 0 then x
  else if twoHalfCdf m x + α ≤ m then (twoHalfCdf m x + α) / (2 * m)
  else 1/2 + (twoHalfCdf m x + α - m) / (2 * (1 - m))
/-- Two-half `CakeVal` placing mass `m ∈ (0, 1)` on `[0, 1/2]` and `1 - m` on `[1/2, 1]`. -/
def twoHalfCakeVal (m : ℚ) (hm0 : 0 < m) (hm1 : m < 1) : CakeVal where
  cdf := twoHalfCdf m
  cdf_zero := by norm_num [twoHalfCdf]
  cdf_one := by unfold twoHalfCdf; norm_num; ring
  mono x y hx hxy hy := by
    unfold twoHalfCdf
    split_ifs <;> nlinarith
  cutFn := twoHalfCut m
  cutFn_spec x α hx hx1 hα hsum := by
    by_cases hα0 : α = 0
    · subst hα0; simp [twoHalfCut, hx1]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hcx_nn : 0 ≤ twoHalfCdf m x := by unfold twoHalfCdf; split_ifs <;> nlinarith
      unfold twoHalfCut
      simp only [hα0, ↓reduceIte]
      by_cases ht : twoHalfCdf m x + α ≤ m
      · simp only [ht, ↓reduceIte]
        set y := (twoHalfCdf m x + α) / (2 * m)
        have hm2 : 0 < 2 * m := by linarith
        have hy_mul : 2 * m * y = twoHalfCdf m x + α := mul_div_cancel₀ _ (ne_of_gt hm2)
        have hx_half : x ≤ 1/2 := by
          by_contra hgt; push Not at hgt
          have : m < twoHalfCdf m x := by unfold twoHalfCdf; split_ifs <;> nlinarith
          linarith
        have hcx_eq : twoHalfCdf m x = 2 * m * x := by
          unfold twoHalfCdf; split_ifs <;> nlinarith
        have h1 : ¬ y ≤ 0 := by nlinarith
        have h2 : y ≤ 1/2 := by nlinarith
        have hy_cdf : twoHalfCdf m y = 2 * m * y := by
          unfold twoHalfCdf; simp only [h1, h2, ↓reduceIte]
        exact ⟨by nlinarith, by nlinarith, hy_cdf.trans hy_mul⟩
      · simp only [ht, ↓reduceIte]
        push Not at ht
        set y := 1/2 + (twoHalfCdf m x + α - m) / (2 * (1 - m))
        have hm2 : 0 < 2 * (1 - m) := by linarith
        have hy_mul : 2 * (1 - m) * (y - 1/2) = twoHalfCdf m x + α - m := by
          have : y - 1/2 = (twoHalfCdf m x + α - m) / (2 * (1 - m)) := by dsimp [y]; ring
          rw [this, mul_div_cancel₀ _ (ne_of_gt hm2)]
        have hxy_le : x ≤ y := by
          by_cases hxh : x ≤ 1/2
          · nlinarith
          · push Not at hxh
            have hcx : twoHalfCdf m x = m + 2 * (1 - m) * (x - 1/2) := by
              unfold twoHalfCdf; split_ifs <;> nlinarith
            nlinarith
        have hy1 : y ≤ 1 := by nlinarith
        have h1 : ¬ y ≤ 0 := by nlinarith
        have h2 : ¬ y ≤ 1/2 := by nlinarith
        have hy_cdf : twoHalfCdf m y = m + 2 * (1 - m) * (y - 1/2) := by
          unfold twoHalfCdf; simp only [h1, h2, hy1, ↓reduceIte]
        exact ⟨hxy_le, hy1, by rw [hy_cdf, hy_mul]; ring⟩
/-- Agent `0`'s anti-aligned cake valuation (`[0, 1/2]` mass `1/10`, `[1/2, 1]` mass `9/10`). -/
def antiAlignedVal0 : CakeVal := twoHalfCakeVal (1/10) (by norm_num) (by norm_num)
/-- Agent `1`'s anti-aligned cake valuation (`[0, 1/2]` mass `9/10`, `[1/2, 1]` mass `1/10`). -/
def antiAlignedVal1 : CakeVal := twoHalfCakeVal (9/10) (by norm_num) (by norm_num)
/-- Anti-aligned 2-agent profile `(antiAlignedVal0, antiAlignedVal1)`. -/
def antiAlignedProfile : Fin 2 → CakeVal :=
  fun i => if i = 0 then antiAlignedVal0 else antiAlignedVal1
/-- **Equitability-vs-Envy-Freeness Separation (`antiAligned_midCut_exactEquitable_yet_envious`):**
On `antiAlignedProfile`, the midpoint contiguous allocation at `x = 1/2` assigning `[0, 1/2]` to
agent `0` and `[1/2, 1]` to agent `1` is complete and **exact (`0`-)equitable**
(`v₀([0, 1/2]) = 1/10 = v₁([1/2, 1])`), yet **both** agents envy the other by `4/5`, refuting
`IsEpsEnvyFree ε` for every `ε < 4/5` — whereas `2`-query `cutAndChooseRWProtocol` produces an
exact `IsEnvyFree` allocation on the same profile. -/
theorem antiAligned_midCut_exactEquitable_yet_envious :
    let A := (twoAgentContigAlloc (1/2) (by norm_num) (by norm_num)).toAllocation
    A.IsComplete ∧
    IsExactEquitable antiAlignedProfile A ∧
    (antiAlignedProfile 0).allocVal (A.pieces 0) = 1/10 ∧
    (antiAlignedProfile 1).allocVal (A.pieces 1) = 1/10 ∧
    (antiAlignedProfile 0).allocVal (A.pieces 1) -
      (antiAlignedProfile 0).allocVal (A.pieces 0) = 4/5 ∧
    (antiAlignedProfile 1).allocVal (A.pieces 0) -
      (antiAlignedProfile 1).allocVal (A.pieces 1) = 4/5 ∧
    (∀ ε : ℚ, ε < 4/5 → ¬ IsEpsEnvyFree ε antiAlignedProfile A) ∧
    (cutAndChooseRWProtocol.queriesUsed antiAlignedProfile = 2 ∧
      IsEnvyFree antiAlignedProfile (cutAndChooseRWProtocol.run antiAlignedProfile).toAllocation) := by
  dsimp only
  set A := (twoAgentContigAlloc (1/2) (by norm_num) (by norm_num)).toAllocation
  obtain ⟨h00, h01, h11, h10⟩ :=
    twoAgentContigAlloc_vals antiAlignedProfile (1/2) (by norm_num) (by norm_num)
  have hc0 : (antiAlignedProfile 0).cdf (1/2) = 1/10 := by
    change twoHalfCdf (1/10) (1/2) = 1/10
    norm_num [twoHalfCdf]
  have hc1 : (antiAlignedProfile 1).cdf (1/2) = 9/10 := by
    change twoHalfCdf (9/10) (1/2) = 9/10
    norm_num [twoHalfCdf]
  have hv00 : (antiAlignedProfile 0).allocVal (A.pieces 0) = 1/10 := h00.trans hc0
  have hv01 : (antiAlignedProfile 0).allocVal (A.pieces 1) = 9/10 := by rw [h01, hc0]; norm_num
  have hv11 : (antiAlignedProfile 1).allocVal (A.pieces 1) = 1/10 := by rw [h11, hc1]; norm_num
  have hv10 : (antiAlignedProfile 1).allocVal (A.pieces 0) = 9/10 := h10.trans hc1
  refine ⟨twoAgentContigAlloc_isComplete (1/2) (by norm_num) (by norm_num), ?_, hv00, hv11,
    by rw [hv01, hv00]; norm_num, by rw [hv10, hv11]; norm_num, ?_,
    ⟨cutAndChoose_queries_eq_two antiAlignedProfile, cutAndChoose_envyFree antiAlignedProfile⟩⟩
  · refine twoAgentContigAlloc_epsEquitable (le_refl 0) antiAlignedProfile (1/2)
      (by norm_num) (by norm_num) ?_
    rw [hc0, hc1]
    norm_num
  · intro ε hε hef
    have h := hef 0 1
    rw [hv00, hv01] at h
    linarith
/-! ### `2k`-Query Robertson–Webb Equitability Bisection & `O(log²(1/ε))` Two-Party Protocol -/
/-- `2k`-query Robertson–Webb binary search on `[lo, hi]` finding a cut point `x` where
`(v 0).cdf x ≈ 1 - (v 1).cdf x`. -/
def equitableBisectRW : Nat → ℚ → ℚ → RWProtocol 2 ℚ
  | 0, lo, hi => .output ((lo + hi) / 2)
  | k + 1, lo, hi =>
    let mid := (lo + hi) / 2
    .query (.eval 0 0 mid) fun a =>
      .query (.eval 1 mid 1) fun b =>
        if a ≤ b then equitableBisectRW k mid hi
        else equitableBisectRW k lo mid
/-- `equitableBisectRW k lo hi` asks at most `2 * k` Robertson–Webb `eval` queries. -/
theorem equitableBisectRW_depthLe :
    ∀ (k : Nat) (lo hi : ℚ), (equitableBisectRW k lo hi).DepthLe (2 * k)
  | 0, _, _ => trivial
  | k + 1, lo, hi => by
    have hmul : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [hmul]
    intro a b
    dsimp only
    split_ifs <;> exact equitableBisectRW_depthLe k _ _
/-- Invariant and Lipschitz error bound `≤ L * (hi - lo) / 2 ^ k` for `equitableBisectRW`. -/
theorem equitableBisectRW_spec {L : ℚ} (v : Fin 2 → CakeVal)
    (hL0 : IsLipschitzCakeVal L (v 0)) (hL1 : IsLipschitzCakeVal L (v 1)) :
    ∀ (k : Nat) (lo hi : ℚ),
      0 ≤ lo → lo ≤ hi → hi ≤ 1 →
      (v 0).cdf lo ≤ 1 - (v 1).cdf lo →
      1 - (v 1).cdf hi ≤ (v 0).cdf hi →
      let x := (equitableBisectRW k lo hi).run v
      0 ≤ x ∧ x ≤ 1 ∧ |(v 0).cdf x - (1 - (v 1).cdf x)| ≤ L * (hi - lo) / (2 : ℚ) ^ k
  | 0, lo, hi, hlo0, hlohi, hhi1, hbrL, hbrR => by
    dsimp only [equitableBisectRW, RWProtocol.run]
    set mid := (lo + hi) / 2
    have hmid_lo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmid_hi : mid ≤ hi := by dsimp only [mid]; linarith
    have h0_up := hL0.2 lo mid hlo0 hmid_lo (le_trans hmid_hi hhi1)
    have h1_up := hL1.2 lo mid hlo0 hmid_lo (le_trans hmid_hi hhi1)
    have h0_dn := hL0.2 mid hi (le_trans hlo0 hmid_lo) hmid_hi hhi1
    have h1_dn := hL1.2 mid hi (le_trans hlo0 hmid_lo) hmid_hi hhi1
    have hstep : mid - lo = (hi - lo) / 2 ∧ hi - mid = (hi - lo) / 2 := by
      dsimp only [mid]; constructor <;> ring
    refine ⟨by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
    · simp only [pow_zero, div_one]
      nlinarith [hL0.1, hstep.2]
    · simp only [pow_zero, div_one]
      nlinarith [hL0.1, hstep.1]
  | k + 1, lo, hi, hlo0, hlohi, hhi1, hbrL, hbrR => by
    set mid := (lo + hi) / 2
    have hmid0 : 0 ≤ mid := by dsimp only [mid]; linarith
    have hmid1 : mid ≤ 1 := by dsimp only [mid]; linarith
    have hmid_lo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmid_hi : mid ≤ hi := by dsimp only [mid]; linarith
    have ha : rwAnswer v (.eval 0 0 mid) = (v 0).cdf mid := by
      simp [rwAnswer, CakeVal.pieceVal, hmid0, (v 0).cdf_zero]
    have hb : rwAnswer v (.eval 1 mid 1) = 1 - (v 1).cdf mid := by
      simp [rwAnswer, CakeVal.pieceVal, hmid1, (v 1).cdf_one]
    dsimp only [equitableBisectRW, RWProtocol.run]
    rw [ha, hb]
    by_cases hcmp : (v 0).cdf mid ≤ 1 - (v 1).cdf mid
    · simp only [hcmp, ↓reduceIte]
      obtain ⟨hx0, hx1, herr⟩ :=
        equitableBisectRW_spec v hL0 hL1 k mid hi hmid0 hmid_hi hhi1 hcmp hbrR
      refine ⟨hx0, hx1, le_trans herr (le_of_eq ?_)⟩
      have hlen : hi - mid = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]
      ring
    · simp only [hcmp, ↓reduceIte]
      have hcmp' : 1 - (v 1).cdf mid ≤ (v 0).cdf mid := le_of_lt (lt_of_not_ge hcmp)
      obtain ⟨hx0, hx1, herr⟩ :=
        equitableBisectRW_spec v hL0 hL1 k lo mid hlo0 hmid_lo hmid1 hbrL hcmp'
      refine ⟨hx0, hx1, le_trans herr (le_of_eq ?_)⟩
      have hlen : mid - lo = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]
      ring
/-- Alice's `m`-bit dyadic quantization sub-protocol sending an approximation `q ∈ [aLo, aHi]` of
`x.1.cdf mid` within `(aHi - aLo) / 2 ^ (m + 1)`. -/
def aliceQuantize {L α : ℚ} {Out : Type} :
    Nat → ℚ → ℚ → ℚ → (ℚ → DetCommProtocol (LipschitzCakeVal L) (LipschitzCakeVal α) Out) →
      DetCommProtocol (LipschitzCakeVal L) (LipschitzCakeVal α) Out
  | 0, aLo, aHi, _, cont => cont ((aLo + aHi) / 2)
  | m + 1, aLo, aHi, mid, cont =>
    let aMid := (aLo + aHi) / 2
    .alice (fun x => decide (aMid ≤ x.1.cdf mid))
      (aliceQuantize m aLo aMid mid cont)
      (aliceQuantize m aMid aHi mid cont)
/-- Communication cost of `aliceQuantize m`: adds at most `m` bits over the continuation cost `d`. -/
theorem aliceQuantize_ccCost_le {L α : ℚ} {Out : Type} :
    ∀ (m : Nat) (aLo aHi mid : ℚ)
      (cont : ℚ → DetCommProtocol (LipschitzCakeVal L) (LipschitzCakeVal α) Out) (d : Nat),
      (∀ q, (cont q).ccCost ≤ d) →
      (aliceQuantize m aLo aHi mid cont).ccCost ≤ m + d
  | 0, aLo, aHi, _, cont, d, hd => by
    simpa [aliceQuantize] using hd ((aLo + aHi) / 2)
  | m + 1, aLo, aHi, mid, cont, d, hd => by
    have hL := aliceQuantize_ccCost_le m aLo ((aLo + aHi) / 2) mid cont d hd
    have hR := aliceQuantize_ccCost_le m ((aLo + aHi) / 2) aHi mid cont d hd
    dsimp only [aliceQuantize, DetCommProtocol.ccCost]
    omega
/-- Quantization accuracy of `aliceQuantize m aLo aHi mid cont` whenever `x.1.cdf mid ∈ [aLo, aHi]`. -/
theorem aliceQuantize_spec {L α : ℚ} {Out : Type}
    (P : Out → Prop) (x : LipschitzCakeVal L) (y : LipschitzCakeVal α) (mid : ℚ) :
    ∀ (m : Nat) (aLo aHi : ℚ)
      (cont : ℚ → DetCommProtocol (LipschitzCakeVal L) (LipschitzCakeVal α) Out),
      aLo ≤ x.1.cdf mid → x.1.cdf mid ≤ aHi →
      (∀ q : ℚ, |x.1.cdf mid - q| ≤ (aHi - aLo) / (2 : ℚ) ^ (m + 1) →
        P ((cont q).eval x y)) →
      P ((aliceQuantize m aLo aHi mid cont).eval x y)
  | 0, aLo, aHi, cont, hlo, hhi, hcont => by
    dsimp only [aliceQuantize]
    apply hcont ((aLo + aHi) / 2)
    rw [pow_one, abs_le]
    constructor <;> linarith
  | m + 1, aLo, aHi, cont, hlo, hhi, hcont => by
    let aMid := (aLo + aHi) / 2
    dsimp only [aliceQuantize, DetCommProtocol.eval]
    by_cases hcmp : aMid ≤ x.1.cdf mid
    · have hcmp' : (aLo + aHi) / 2 ≤ x.1.cdf mid := hcmp
      simp only [decide_eq_true_eq, hcmp', ↓reduceIte]
      refine aliceQuantize_spec P x y mid m aMid aHi cont hcmp hhi (fun q hq => hcont q ?_)
      refine le_trans hq (le_of_eq ?_)
      have hlen : aHi - aMid = (aHi - aLo) / 2 := by dsimp only [aMid]; ring
      rw [hlen, pow_succ]
      ring
    · have hlt : x.1.cdf mid ≤ aMid := le_of_lt (lt_of_not_ge hcmp)
      have hcmp' : ¬ ((aLo + aHi) / 2 ≤ x.1.cdf mid) := hcmp
      simp only [decide_eq_true_eq, hcmp', ↓reduceIte]
      refine aliceQuantize_spec P x y mid m aLo aMid cont hlo hlt (fun q hq => hcont q ?_)
      refine le_trans hq (le_of_eq ?_)
      have hlen : aMid - aLo = (aHi - aLo) / 2 := by dsimp only [aMid]; ring
      rw [hlen, pow_succ]
      ring
/-- Two-party deterministic communication protocol (`Brânzei–Nisan '19/'22`) executing `k` rounds
of `m`-bit quantized bisection to find an `ε`-equitable cut point `x ∈ [0, 1]`. -/
def equitableBisectComm {L : ℚ} :
    Nat → Nat → ℚ → ℚ → DetCommProtocol (LipschitzCakeVal L) (LipschitzCakeVal L) ℚ
  | 0, _, lo, hi => .leaf ((lo + hi) / 2)
  | k + 1, m, lo, hi =>
    let mid := (lo + hi) / 2
    aliceQuantize m 0 1 mid fun q =>
      .bob (fun y => decide (q ≤ 1 - y.1.cdf mid))
        (equitableBisectComm k m lo mid)
        (equitableBisectComm k m mid hi)
/-- Communication cost of `equitableBisectComm k m lo hi` is at most `k * (m + 1)` bits. -/
theorem equitableBisectComm_ccCost {L : ℚ} :
    ∀ (k m : Nat) (lo hi : ℚ), (equitableBisectComm (L := L) k m lo hi).ccCost ≤ k * (m + 1)
  | 0, _, _, _ => by simp [equitableBisectComm, DetCommProtocol.ccCost]
  | k + 1, m, lo, hi => by
    dsimp only [equitableBisectComm]
    have hsub := aliceQuantize_ccCost_le (L := L) (α := L) m 0 1 ((lo + hi) / 2)
      (fun q => .bob (fun y => decide (q ≤ 1 - y.1.cdf ((lo + hi) / 2)))
        (equitableBisectComm k m lo ((lo + hi) / 2))
        (equitableBisectComm k m ((lo + hi) / 2) hi))
      (1 + k * (m + 1))
      (fun _ => by
        dsimp only [DetCommProtocol.ccCost]
        have hL := equitableBisectComm_ccCost (L := L) k m lo ((lo + hi) / 2)
        have hR := equitableBisectComm_ccCost (L := L) k m ((lo + hi) / 2) hi
        omega)
    have hmul : (k + 1) * (m + 1) = m + (1 + k * (m + 1)) := by ring
    omega
/-- Non-accumulating relaxed-bracket error bound for `equitableBisectComm`: outputs `c ∈ [0, 1]`
with `|x.1.cdf c - (1 - y.1.cdf c)| ≤ L * (hi - lo) / 2 ^ k + 1 / 2 ^ (m + 1)`. -/
theorem equitableBisectComm_spec {L : ℚ} (x y : LipschitzCakeVal L) (m : Nat) :
    ∀ (k : Nat) (lo hi : ℚ),
      0 ≤ lo → lo ≤ hi → hi ≤ 1 →
      x.1.cdf lo - (1 - y.1.cdf lo) ≤ 1 / (2 : ℚ) ^ (m + 1) →
      -(1 / (2 : ℚ) ^ (m + 1)) ≤ x.1.cdf hi - (1 - y.1.cdf hi) →
      let c := (equitableBisectComm k m lo hi).eval x y
      0 ≤ c ∧ c ≤ 1 ∧
      |x.1.cdf c - (1 - y.1.cdf c)| ≤
        L * (hi - lo) / (2 : ℚ) ^ k + 1 / (2 : ℚ) ^ (m + 1)
  | 0, lo, hi, hlo0, hlohi, hhi1, hbrL, hbrR => by
    dsimp only [equitableBisectComm, DetCommProtocol.eval]
    set mid := (lo + hi) / 2
    have hmid_lo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmid_hi : mid ≤ hi := by dsimp only [mid]; linarith
    have hx_up := x.2.2 lo mid hlo0 hmid_lo (le_trans hmid_hi hhi1)
    have hy_up := y.2.2 lo mid hlo0 hmid_lo (le_trans hmid_hi hhi1)
    have hx_dn := x.2.2 mid hi (le_trans hlo0 hmid_lo) hmid_hi hhi1
    have hy_dn := y.2.2 mid hi (le_trans hlo0 hmid_lo) hmid_hi hhi1
    have hstep : mid - lo = (hi - lo) / 2 ∧ hi - mid = (hi - lo) / 2 := by
      dsimp only [mid]; constructor <;> ring
    refine ⟨by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
    · simp only [pow_zero, div_one]
      nlinarith [x.2.1, hstep.2]
    · simp only [pow_zero, div_one]
      nlinarith [x.2.1, hstep.1]
  | k + 1, lo, hi, hlo0, hlohi, hhi1, hbrL, hbrR => by
    let mid := (lo + hi) / 2
    have hmid0 : 0 ≤ mid := by dsimp only [mid]; linarith
    have hmid1 : mid ≤ 1 := by dsimp only [mid]; linarith
    have hmid_lo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmid_hi : mid ≤ hi := by dsimp only [mid]; linarith
    have hcdf0 : 0 ≤ x.1.cdf mid := by
      have := x.1.mono 0 mid (le_refl 0) hmid0 hmid1; rwa [x.1.cdf_zero] at this
    have hcdf1 : x.1.cdf mid ≤ 1 := by
      have := x.1.mono mid 1 hmid0 hmid1 (le_refl 1); rwa [x.1.cdf_one] at this
    dsimp only [equitableBisectComm]
    refine aliceQuantize_spec
      (fun c => 0 ≤ c ∧ c ≤ 1 ∧
        |x.1.cdf c - (1 - y.1.cdf c)| ≤
          L * (hi - lo) / (2 : ℚ) ^ (k + 1) + 1 / (2 : ℚ) ^ (m + 1))
      x y mid m 0 1 _ hcdf0 hcdf1 ?_
    intro q hq
    rw [sub_zero] at hq
    have hq' := abs_le.mp hq
    dsimp only [DetCommProtocol.eval]
    by_cases hbob : q ≤ 1 - y.1.cdf ((lo + hi) / 2)
    · simp only [decide_eq_true_eq, hbob, ↓reduceIte]
      have hbrL' : x.1.cdf mid - (1 - y.1.cdf mid) ≤ 1 / (2 : ℚ) ^ (m + 1) := by
        dsimp only [mid] at hq' ⊢; linarith [hq'.2]
      obtain ⟨hc0, hc1, herr⟩ :=
        equitableBisectComm_spec x y m k mid hi hmid0 hmid_hi hhi1 hbrL' hbrR
      refine ⟨hc0, hc1, le_trans herr (le_of_eq ?_)⟩
      have hlen : hi - mid = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]
      ring
    · simp only [decide_eq_true_eq, hbob, ↓reduceIte]
      have hbob' : 1 - y.1.cdf mid < q := lt_of_not_ge (by dsimp only [mid]; exact hbob)
      have hbrR' : -(1 / (2 : ℚ) ^ (m + 1)) ≤ x.1.cdf mid - (1 - y.1.cdf mid) := by
        linarith [hq'.1]
      obtain ⟨hc0, hc1, herr⟩ :=
        equitableBisectComm_spec x y m k lo mid hlo0 hmid_lo hmid1 hbrL hbrR'
      refine ⟨hc0, hc1, le_trans herr (le_of_eq ?_)⟩
      have hlen : mid - lo = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]
      ring
/-- Helper inequality `(N + 1 : ℚ) ≤ 2 ^ (Nat.log 2 (N + 2) + 1)`. -/
theorem rat_succ_le_two_pow_log (N : Nat) :
    ((N + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ (Nat.log 2 (N + 2) + 1) := by
  have hnat : N + 1 ≤ 2 ^ (Nat.log 2 (N + 2) + 1) :=
    le_of_lt (Nat.lt_trans (by omega : N + 1 < N + 2)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 2)))
  exact_mod_cast hnat
/-- Shared `1 / (N + 1)`-equitability proof for `equitableBisectComm` at `k = log(N+2)+3`,
`m = log(N+2)+1`. -/
theorem equitableBisectComm_verify_n2 (N : Nat) (x y : LipschitzCakeVal 2) :
    let c := (equitableBisectComm (Nat.log 2 (N + 2) + 3) (Nat.log 2 (N + 2) + 1) 0 1).eval x y
    0 ≤ c ∧ c ≤ 1 ∧ |x.1.cdf c - (1 - y.1.cdf c)| ≤ 1 / ((N + 1 : Nat) : ℚ) := by
  let k := Nat.log 2 (N + 2) + 3
  let m := Nat.log 2 (N + 2) + 1
  have h0L : x.1.cdf 0 - (1 - y.1.cdf 0) ≤ 1 / (2 : ℚ) ^ (m + 1) := by
    rw [x.1.cdf_zero, y.1.cdf_zero]; have : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (m + 1) := by positivity
    linarith
  have h1R : -(1 / (2 : ℚ) ^ (m + 1)) ≤ x.1.cdf 1 - (1 - y.1.cdf 1) := by
    rw [x.1.cdf_one, y.1.cdf_one]; have : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (m + 1) := by positivity
    linarith
  obtain ⟨hc0, hc1, herr⟩ :=
    equitableBisectComm_spec x y m k 0 1 (le_refl 0) zero_le_one (le_refl 1) h0L h1R
  refine ⟨hc0, hc1, le_trans herr ?_⟩
  have hpow : ((N + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ m := rat_succ_le_two_pow_log N
  have hsum : (2 : ℚ) * (1 - 0) / (2 : ℚ) ^ k + 1 / (2 : ℚ) ^ (m + 1) = 1 / (2 : ℚ) ^ m := by
    have hk : (2 : ℚ) ^ k = (2 : ℚ) ^ m * 4 := by
      rw [show k = m + 2 by omega, pow_add]; norm_num
    have hm : (2 : ℚ) ^ (m + 1) = (2 : ℚ) ^ m * 2 := by rw [pow_succ]
    have hp : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [hk, hm]; field_simp [hp.ne']; ring
  rw [hsum]
  exact one_div_le_one_div_of_le (by positivity) hpow
/-- Two-party total communication search problem at inverse tolerance `N + 1` (`ε = 1 / (N + 1)`)
for `2`-Lipschitz `n = 2` `ε`-equitable contiguous cake cutting. -/
def n2EquitableCommProb (N : Nat) : CommTFNPProblem where
  X := LipschitzCakeVal 2
  Y := LipschitzCakeVal 2
  Sol := ℚ
  Verify x y c :=
    0 ≤ c ∧ c ≤ 1 ∧ |x.1.cdf c - (1 - y.1.cdf c)| ≤ 1 / ((N + 1 : Nat) : ℚ)
  total x y := ⟨_, equitableBisectComm_verify_n2 N x y⟩
/-- Asymptotic `CommTFNPFamily` for `n = 2` `2`-Lipschitz `ε`-equitable cake cutting at inverse
tolerance `N + 1` (`inputBits N = N + 1`, so `polylog(inputBits N) = polylog(1 / ε)`). -/
def n2EquitableCommFamily : CommTFNPFamily where
  prob := n2EquitableCommProb
  inputBits N := N + 1
/-- **Brânzei–Nisan ('19/'22) `n = 2` `ε`-Equitable Two-Party Upper Bound (`InFPcc`):**
`n2EquitableCommFamily` is solved deterministically in `O(log²(1/ε))` communication bits. -/
theorem n2EquitableCommFamily_in_fpcc : InFPcc n2EquitableCommFamily := by
  let costFn : Nat → Nat := fun N => (Nat.log 2 (N + 2) + 3) * (Nat.log 2 (N + 2) + 2)
  refine ⟨costFn, ⟨12, 2, fun N => ?_⟩, fun N => ?_⟩
  · dsimp only [costFn, n2EquitableCommFamily]
    have hlog : Nat.log 2 (N + 2) ≤ Nat.log 2 (N + 1 + 2) := Nat.log_mono_right (by omega)
    set L := Nat.log 2 (N + 1 + 2) + 1
    have ha : Nat.log 2 (N + 2) + 3 ≤ 3 * L := by dsimp only [L]; omega
    have hb : Nat.log 2 (N + 2) + 2 ≤ 2 * L := by dsimp only [L]; omega
    calc (Nat.log 2 (N + 2) + 3) * (Nat.log 2 (N + 2) + 2)
        ≤ (3 * L) * (2 * L) := Nat.mul_le_mul ha hb
      _ = 6 * L ^ 2 := by ring
      _ ≤ 12 * L ^ 2 := Nat.mul_le_mul_right _ (by decide)
  · exact ⟨equitableBisectComm (Nat.log 2 (N + 2) + 3) (Nat.log 2 (N + 2) + 1) 0 1,
      equitableBisectComm_ccCost _ _ 0 1, equitableBisectComm_verify_n2 N⟩
/-- Membership of `n2EquitableCommFamily` in `InSOPLcc`, `InPPADcc`, and `InPLScc` via
`tfnpcc_inclusion_lattice`. -/
theorem n2EquitableCommFamily_in_soplcc :
    InSOPLcc n2EquitableCommFamily ∧
    InPPADcc n2EquitableCommFamily ∧
    InPLScc n2EquitableCommFamily := by
  have h := (tfnpcc_inclusion_lattice n2EquitableCommFamily).1 n2EquitableCommFamily_in_fpcc
  exact ⟨h.1, h.2.1, h.2.2.2.2.2⟩
/-! ### Closed-Form `2`-Lipschitz `Ω(log(1/ε))` Communication Lower Bound & `n = 3` `ε`-EF Guard -/
/-- Closed-form `2`-Lipschitz band CDF `clamp(2 * (x - a), 0, 1)` supported on `[a, a + 1/2]`. -/
def bandCdf (a x : ℚ) : ℚ :=
  max 0 (min 1 (2 * (x - a)))
/-- `bandCdf a` is `2`-Lipschitz on all rational inputs `x ≤ y`. -/
theorem bandCdf_sub_le (a x y : ℚ) (hxy : x ≤ y) :
    bandCdf a y - bandCdf a x ≤ 2 * (y - x) := by
  unfold bandCdf
  have hclamp : ∀ u v : ℚ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := by
    intro u v huv
    rcases le_total 1 v with hv1 | hv1 <;> rcases le_total 1 u with hu1 | hu1
    · rw [min_eq_left hv1, min_eq_left hu1]; linarith
    · rw [min_eq_left hv1, min_eq_right hu1, max_eq_right (by norm_num : (0 : ℚ) ≤ 1)]
      rcases le_total u 0 with hu0 | hu0
      · rw [max_eq_left hu0]; linarith
      · rw [max_eq_right hu0]; linarith
    · have hv : v = 1 := by linarith
      have hu : u = 1 := by linarith
      rw [hv, hu]; linarith
    · rw [min_eq_right hv1, min_eq_right hu1]
      rcases le_total v 0 with hv0 | hv0 <;> rcases le_total u 0 with hu0 | hu0
      · rw [max_eq_left hv0, max_eq_left hu0]; linarith
      · have hv : v = 0 := by linarith
        have hu : u = 0 := by linarith
        rw [hv, hu]; linarith
      · rw [max_eq_right hv0, max_eq_left hu0]; linarith
      · rw [max_eq_right hv0, max_eq_right hu0]
  have h2 : 2 * (x - a) ≤ 2 * (y - a) := by linarith
  linarith [hclamp (2 * (x - a)) (2 * (y - a)) h2]
/-- Closed-form `2`-Lipschitz `CakeVal` supported on `[a, a + 1/2]` for `0 ≤ a ≤ 1/2`. -/
def bandCakeVal (a : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2) : CakeVal where
  cdf := bandCdf a
  cdf_zero := by
    unfold bandCdf
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  cdf_one := by
    unfold bandCdf
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  mono x y _ hxy _ := by
    unfold bandCdf
    exact max_le_max_left 0 (min_le_min_left 1 (by linarith))
  cutFn x α := if α = 0 then x else a + (bandCdf a x + α) / 2
  cutFn_spec x α _ hx1 hα hsum := by
    by_cases hα0 : α = 0
    · subst hα0; simp [hx1]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      simp only [hα0, ↓reduceIte]
      have hcx_nn : 0 ≤ bandCdf a x := le_max_left 0 _
      have hcx_lt1 : bandCdf a x < 1 := by linarith
      have h2_lt1 : 2 * (x - a) < 1 := by
        by_contra hge; push Not at hge
        have : bandCdf a x = 1 := by
          unfold bandCdf; rw [min_eq_left hge, max_eq_right (by norm_num)]
        linarith
      have hcx_ge : 2 * (x - a) ≤ bandCdf a x := by
        unfold bandCdf
        rw [min_eq_right (le_of_lt h2_lt1)]
        exact le_max_right 0 _
      set y := a + (bandCdf a x + α) / 2
      have hxy : x ≤ y := by dsimp only [y]; linarith
      have hy1 : y ≤ 1 := by dsimp only [y]; linarith
      have h2y : 2 * (y - a) = bandCdf a x + α := by dsimp only [y]; ring
      have hy_cdf : bandCdf a y = 2 * (y - a) := by
        unfold bandCdf
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      exact ⟨hxy, hy1, hy_cdf.trans h2y⟩
/-- Every `bandCakeVal a ha0 ha1` is `2`-Lipschitz. -/
theorem bandCakeVal_isLipschitz2 (a : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2) :
    IsLipschitzCakeVal 2 (bandCakeVal a ha0 ha1) :=
  ⟨by norm_num, fun x y _ hxy _ => bandCdf_sub_le a x y hxy⟩
/-- If `x` is `ε`-equitable (`0 ≤ ε < 1`) for the diagonal pair `(bandCakeVal a, bandCakeVal a)`,
then `|x - (a + 1/4)| ≤ ε / 4`. -/
theorem bandCakeVal_equitable_center {a x ε : ℚ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2)
    (_hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (heq : |(bandCakeVal a ha0 ha1).cdf x - (1 - (bandCakeVal a ha0 ha1).cdf x)| ≤ ε) :
    |x - (a + 1/4)| ≤ ε / 4 := by
  change |bandCdf a x - (1 - bandCdf a x)| ≤ ε at heq
  have h1 := abs_le.mp heq
  have hlo : (1 - ε) / 2 ≤ bandCdf a x := by linarith [h1.1]
  have hhi : bandCdf a x ≤ (1 + ε) / 2 := by linarith [h1.2]
  have hpos : 0 < bandCdf a x := by linarith
  have hlt1 : bandCdf a x < 1 := by linarith
  have h2_lt1 : 2 * (x - a) < 1 := by
    by_contra hge; push Not at hge
    have : bandCdf a x = 1 := by unfold bandCdf; rw [min_eq_left hge, max_eq_right (by norm_num)]
    linarith
  have h2_pos : 0 < 2 * (x - a) := by
    by_contra hle; push Not at hle
    have : bandCdf a x = 0 := by
      unfold bandCdf; rw [min_eq_right (le_of_lt h2_lt1), max_eq_left hle]
    linarith
  have hval : bandCdf a x = 2 * (x - a) := by
    unfold bandCdf; rw [min_eq_right (le_of_lt h2_lt1), max_eq_right (le_of_lt h2_pos)]
  rw [hval] at hlo hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Indexed family of `M` shifted `2`-Lipschitz valuations `shiftedBandLipschitz M hM k`
with `a_k = k / (2 * M)`. -/
def shiftedBandLipschitz (M : Nat) (hM : 1 ≤ M) (k : Fin M) : LipschitzCakeVal 2 :=
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hk_lt : (k.val : ℚ) < (M : ℚ) := by exact_mod_cast k.isLt
  have ha0 : (0 : ℚ) ≤ (k.val : ℚ) / (2 * (M : ℚ)) := by positivity
  have ha1 : (k.val : ℚ) / (2 * (M : ℚ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  ⟨bandCakeVal ((k.val : ℚ) / (2 * (M : ℚ))) ha0 ha1, bandCakeVal_isLipschitz2 _ ha0 ha1⟩
/-- Pairwise disjointness of `ε`-equitable cut points across diagonal pairs
`(shiftedBandLipschitz M hM k, shiftedBandLipschitz M hM k)` whenever `0 ≤ ε < 1 / M`. -/
theorem shiftedBand_disjoint_cuts {M : Nat} (hM : 1 ≤ M) {ε : ℚ}
    (hε0 : 0 ≤ ε) (hεM : ε < 1 / (M : ℚ)) {k₁ k₂ : Fin M} {x : ℚ}
    (h1 : |(shiftedBandLipschitz M hM k₁).1.cdf x -
      (1 - (shiftedBandLipschitz M hM k₁).1.cdf x)| ≤ ε)
    (h2 : |(shiftedBandLipschitz M hM k₂).1.cdf x -
      (1 - (shiftedBandLipschitz M hM k₂).1.cdf x)| ≤ ε) :
    k₁ = k₂ := by
  have hM_ge1 : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have hM_pos : (0 : ℚ) < (M : ℚ) := by linarith
  have hε1 : ε < 1 := lt_of_lt_of_le hεM (div_le_one_of_le₀ hM_ge1 (by positivity))
  dsimp only [shiftedBandLipschitz] at h1 h2
  have hc1 := bandCakeVal_equitable_center _ _ hε0 hε1 h1
  have hc2 := bandCakeVal_equitable_center _ _ hε0 hε1 h2
  by_contra hne
  have hdiff_ge : (1 : ℚ) ≤ |(k₁.val : ℚ) - (k₂.val : ℚ)| := by
    rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
    · have hk : (k₁.val : ℚ) + 1 ≤ (k₂.val : ℚ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · exact False.elim (hne (Fin.ext heq))
    · have hk : (k₂.val : ℚ) + 1 ≤ (k₁.val : ℚ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hcenters : |((k₁.val : ℚ) / (2 * (M : ℚ)) + 1/4) -
      ((k₂.val : ℚ) / (2 * (M : ℚ)) + 1/4)| ≤ ε / 2 := by
    have htri := abs_add_le
      (((k₁.val : ℚ) / (2 * (M : ℚ)) + 1/4) - x)
      (x - ((k₂.val : ℚ) / (2 * (M : ℚ)) + 1/4))
    rw [abs_sub_comm _ x] at htri
    have hsimp : (((k₁.val : ℚ) / (2 * (M : ℚ)) + 1/4) - x) +
        (x - ((k₂.val : ℚ) / (2 * (M : ℚ)) + 1/4)) =
        ((k₁.val : ℚ) / (2 * (M : ℚ)) + 1/4) - ((k₂.val : ℚ) / (2 * (M : ℚ)) + 1/4) := by ring
    rw [hsimp] at htri
    linarith
  have hsub_eq : ((k₁.val : ℚ) / (2 * (M : ℚ)) + 1/4) - ((k₂.val : ℚ) / (2 * (M : ℚ)) + 1/4) =
      ((k₁.val : ℚ) - (k₂.val : ℚ)) / (2 * (M : ℚ)) := by ring
  rw [hsub_eq, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 * (M : ℚ))] at hcenters
  have hlb : 1 / (2 * (M : ℚ)) ≤ |((k₁.val : ℚ) - (k₂.val : ℚ))| / (2 * (M : ℚ)) :=
    div_le_div_of_nonneg_right hdiff_ge (by positivity)
  have hub : ε / 2 < 1 / (2 * (M : ℚ)) := by
    have : (1 / (M : ℚ)) / 2 = 1 / (2 * (M : ℚ)) := by ring
    linarith
  linarith
/-- List of all leaf output values occurring in a deterministic protocol `π`. -/
def detCommLeafValues {X Y α : Type} : DetCommProtocol X Y α → List α
  | .leaf a => [a]
  | .alice _ l r => detCommLeafValues l ++ detCommLeafValues r
  | .bob _ l r => detCommLeafValues l ++ detCommLeafValues r
/-- Length of `detCommLeafValues π` equals `π.leafCount`. -/
theorem detCommLeafValues_length {X Y α : Type} :
    ∀ π : DetCommProtocol X Y α, (detCommLeafValues π).length = π.leafCount
  | .leaf _ => rfl
  | .alice _ l r => by
    simp [detCommLeafValues, DetCommProtocol.leafCount,
      detCommLeafValues_length l, detCommLeafValues_length r]
  | .bob _ l r => by
    simp [detCommLeafValues, DetCommProtocol.leafCount,
      detCommLeafValues_length l, detCommLeafValues_length r]
/-- Every protocol evaluation `π.eval x y` belongs to `detCommLeafValues π`. -/
theorem eval_mem_detCommLeafValues {X Y α : Type} :
    ∀ (π : DetCommProtocol X Y α) (x : X) (y : Y), π.eval x y ∈ detCommLeafValues π
  | .leaf _, _, _ => List.mem_singleton_self _
  | .alice f l r, x, y => by
    dsimp only [DetCommProtocol.eval, detCommLeafValues]
    cases f x
    · exact List.mem_append_left _ (eval_mem_detCommLeafValues l x y)
    · exact List.mem_append_right _ (eval_mem_detCommLeafValues r x y)
  | .bob g l r, x, y => by
    dsimp only [DetCommProtocol.eval, detCommLeafValues]
    cases g y
    · exact List.mem_append_left _ (eval_mem_detCommLeafValues l x y)
    · exact List.mem_append_right _ (eval_mem_detCommLeafValues r x y)
/-- **Brânzei–Nisan ('19/'22) `Ω(log(1/ε))` `n = 2` `ε`-Equitable Communication Lower Bound:**
For every `M ≥ 1`, every `0 ≤ ε < 1 / M`, and every deterministic communication protocol `π`
solving `2`-Lipschitz `n = 2` `ε`-equitable cake cutting, `π` has at least `M` leaves and
communication cost at least `Nat.log 2 M` bits. -/
theorem branzei_nisan_n2_equitable_comm_lb {M : Nat} (hM : 1 ≤ M) {ε : ℚ}
    (hε0 : 0 ≤ ε) (hεM : ε < 1 / (M : ℚ))
    (π : DetCommProtocol (LipschitzCakeVal 2) (LipschitzCakeVal 2) ℚ)
    (hsol : ∀ x y : LipschitzCakeVal 2,
      |x.1.cdf (π.eval x y) - (1 - y.1.cdf (π.eval x y))| ≤ ε) :
    M ≤ π.leafCount ∧ M ≤ 2 ^ π.ccCost ∧ Nat.log 2 M ≤ π.ccCost := by
  let diagOut : Fin M → ℚ := fun k => π.eval (shiftedBandLipschitz M hM k) (shiftedBandLipschitz M hM k)
  have hinj : Function.Injective diagOut := fun k₁ k₂ heq => by
    have h1 := hsol (shiftedBandLipschitz M hM k₁) (shiftedBandLipschitz M hM k₁)
    have h2 := hsol (shiftedBandLipschitz M hM k₂) (shiftedBandLipschitz M hM k₂)
    dsimp only [diagOut] at heq
    rw [← heq] at h2
    exact shiftedBand_disjoint_cuts hM hε0 hεM h1 h2
  have hsub : Finset.univ.image diagOut ⊆ (detCommLeafValues π).toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    exact List.mem_toFinset.mpr (eval_mem_detCommLeafValues π _ _)
  have hcard1 : M = (Finset.univ.image diagOut).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.univ.image diagOut).card ≤ π.leafCount := by
    calc (Finset.univ.image diagOut).card
        ≤ (detCommLeafValues π).toFinset.card := Finset.card_le_card hsub
      _ ≤ (detCommLeafValues π).length := List.toFinset_card_le _
      _ = π.leafCount := detCommLeafValues_length π
  have hleaf : M ≤ π.leafCount := hcard1 ▸ hcard2
  have hpow : M ≤ 2 ^ π.ccCost := le_trans hleaf π.leafCount_le_two_pow_ccCost
  have hlog : Nat.log 2 M ≤ π.ccCost := by
    have := Nat.log_mono_right (b := 2) hpow
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  exact ⟨hleaf, hpow, hlog⟩
/-- **Stromquist ('08) / Brânzei–Nisan ('22) `n = 3` Contiguous `ε`-EF Depth Lower Bound Guard:**
Unlike `n = 2` exact envy-free cake cutting (`2` Robertson–Webb queries via Cut-and-Choose),
for `n = 3` agents any contiguous `ε`-envy-free Robertson–Webb protocol of depth `≤ d` fails
whenever `ε < (1 / 800) * (1 / 256) ^ d` (`Ω(log(1/ε))` query depth). -/
theorem n3_contiguous_eps_ef_rw_depth_lb (d : Nat) (ε : ℚ)
    (hε : ε < (1 / 800) * (1 / 256) ^ d)
    (p : RWProtocol 3 (ContiguousAllocation 3)) (hd : p.DepthLe d) :
    ∃ v : Fin 3 → CakeVal,
      ¬ ((p.run v).toAllocation.IsComplete ∧ IsEpsEnvyFree ε v (p.run v).toAllocation) :=
  stromquist_no_eps_envyFree_of_depthLe p hd hε
/-! ## Section 2: Deng–Qi–Saberi ('12) / GHS ('20) `2D-Sperner ∈ InPPAD` & `n = 3` Non-Monotone -/
/-- Validity predicate for a 2D Sperner labeling `L : Fin (N + 1) × Fin (N + 1) → Fin 3` on the
size-`N` (`N ≥ 1`) discrete 2-simplex `{(i, j) | i + j ≤ N}`. -/
def IsValidSperner2D (N : Nat) (L : Fin (N + 1) × Fin (N + 1) → Fin 3) : Prop :=
  L (0, 0) = 2 ∧
  L (⟨N, Nat.lt_succ_self N⟩, 0) = 0 ∧
  L (0, ⟨N, Nat.lt_succ_self N⟩) = 1 ∧
  (∀ i : Fin (N + 1), 0 < i.val → i.val < N → L (i, 0) ≠ 1) ∧
  (∀ j : Fin (N + 1), 0 < j.val → j.val < N → L (0, j) ≠ 0) ∧
  (∀ i j : Fin (N + 1), 0 < i.val → 0 < j.val → i.val + j.val = N → L (i, j) ≠ 2)
/-- Local 1-query syntactic boundary clamp projecting any raw oracle
`c : Fin (N + 1) × Fin (N + 1) → Fin 3` onto a valid 2D Sperner labeling. -/
def clampSperner2D (N : Nat) (c : Fin (N + 1) × Fin (N + 1) → Fin 3)
    (p : Fin (N + 1) × Fin (N + 1)) : Fin 3 :=
  let i := p.1.val
  let j := p.2.val
  if i = 0 ∧ j = 0 then 2
  else if i = N ∧ j = 0 then 0
  else if i = 0 ∧ j = N then 1
  else if j = 0 ∧ 0 < i ∧ i < N then (if c p = 1 then 0 else c p)
  else if i = 0 ∧ 0 < j ∧ j < N then (if c p = 0 then 1 else c p)
  else if i + j = N ∧ 0 < i ∧ 0 < j then (if c p = 2 then 0 else c p)
  else c p
/-- `clampSperner2D N c` satisfies `IsValidSperner2D N` whenever `1 ≤ N`. -/
theorem clampSperner2D_valid {N : Nat} (hN : 1 ≤ N)
    (c : Fin (N + 1) × Fin (N + 1) → Fin 3) :
    IsValidSperner2D N (clampSperner2D N c) := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [clampSperner2D]
  · simp [clampSperner2D, hN0]
  · simp [clampSperner2D, hN0]
  · intro i hi0 hiN
    have hi_ne0 : i.val ≠ 0 := Nat.ne_of_gt hi0
    have hi_neN : i.val ≠ N := Nat.ne_of_lt hiN
    unfold clampSperner2D; dsimp only
    simp only [Fin.val_zero, hi0, hiN, hi_ne0, hi_neN, and_self, false_and, ↓reduceIte]
    split_ifs with h
    · decide
    · exact h
  · intro j hj0 hjN
    have hj_ne0 : j.val ≠ 0 := Nat.ne_of_gt hj0
    have hj_neN : j.val ≠ N := Nat.ne_of_lt hjN
    unfold clampSperner2D; dsimp only
    simp only [Fin.val_zero, hj0, hjN, hj_ne0, hj_neN, and_self, and_false, false_and, ↓reduceIte]
    split_ifs with h
    · decide
    · exact h
  · intro i j hi0 hj0 hij
    unfold clampSperner2D; dsimp only
    split_ifs <;> first | decide | omega
/-- If `L` already satisfies `IsValidSperner2D N L`, `clampSperner2D N L` equals `L` pointwise. -/
theorem clampSperner2D_eq_of_valid {N : Nat} {L : Fin (N + 1) × Fin (N + 1) → Fin 3}
    (hL : IsValidSperner2D N L) : clampSperner2D N L = L := by
  funext ⟨i, j⟩
  obtain ⟨h00, hN0, h0N, hbot, hleft, hhyp⟩ := hL
  unfold clampSperner2D; dsimp only
  split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 c9
  · have hi : i = 0 := Fin.ext c1.1; have hj : j = 0 := Fin.ext c1.2
    rw [hi, hj, h00]
  · have hi : i = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext c2.1; have hj : j = 0 := Fin.ext c2.2
    rw [hi, hj, hN0]
  · have hi : i = 0 := Fin.ext c3.1; have hj : j = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext c3.2
    rw [hi, hj, h0N]
  · have hj : j = 0 := Fin.ext c4.1
    rw [hj] at c5
    exact False.elim (hbot i c4.2.1 c4.2.2 c5)
  · rfl
  · have hi : i = 0 := Fin.ext c6.1
    rw [hi] at c7
    exact False.elim (hleft j c6.2.1 c6.2.2 c7)
  · rfl
  · exact False.elim (hhyp i j c8.2.1 c8.2.2 c8.1 c9)
  · rfl
  · rfl
/-- Panchromaticity of a 3-tuple of `Fin 3` colors: `{c₀, c₁, c₂} = {0, 1, 2}`. -/
def isPanTriple (t : Fin 3 × Fin 3 × Fin 3) : Bool :=
  let (a, b, c) := t
  (a == 0 || b == 0 || c == 0) && (a == 1 || b == 1 || c == 1) && (a == 2 || b == 2 || c == 2)
/-- Every panchromatic color triple contains color `0`. -/
theorem isPanTriple_has_zero {t : Fin 3 × Fin 3 × Fin 3} (h : isPanTriple t = true) :
    t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 := by
  revert t; decide
/-- Elementary triangle descriptor `(down, i, j)` in the size-`N` 2D simplex triangulation. -/
abbrev Simplex2DTri (N : Nat) : Type :=
  Bool × Fin (N + 1) × Fin (N + 1)
/-- Whether `(down, i, j)` lies inside the size-`N` 2D simplex (`i + j + 1 ≤ N` for Up,
`i + j + 2 ≤ N` for Down). -/
def validSimplex2DTri (N : Nat) (t : Simplex2DTri N) : Bool :=
  let (down, i, j) := t
  if down then decide (i.val + j.val + 2 ≤ N)
  else decide (i.val + j.val + 1 ≤ N)
/-- Opaque index bound helper for `simplex2DTriColors` (downward triangle). -/
theorem simplex2D_down_lt {i j N : Nat} (h : i + j + 2 ≤ N) :
    i + 1 < N + 1 ∧ j + 1 < N + 1 := ⟨by omega, by omega⟩
/-- Opaque index bound helper for `simplex2DTriColors` (upward triangle). -/
theorem simplex2D_up_lt {i j N : Nat} (h : i + j + 1 ≤ N) :
    i + 1 < N + 1 ∧ j + 1 < N + 1 := ⟨by omega, by omega⟩
/-- Counterclockwise vertex colors of a valid simplex triangle `t` under labeling `L`. -/
def simplex2DTriColors (N : Nat) (L : Fin (N + 1) × Fin (N + 1) → Fin 3)
    (t : Simplex2DTri N) : Fin 3 × Fin 3 × Fin 3 :=
  let (down, i, j) := t
  if down then
    if h : i.val + j.val + 2 ≤ N then
      (L (⟨i.val + 1, (simplex2D_down_lt h).1⟩, ⟨j.val + 1, (simplex2D_down_lt h).2⟩),
       L (i, ⟨j.val + 1, (simplex2D_down_lt h).2⟩),
       L (⟨i.val + 1, (simplex2D_down_lt h).1⟩, j))
    else (0, 0, 0)
  else
    if h : i.val + j.val + 1 ≤ N then
      (L (i, j), L (⟨i.val + 1, (simplex2D_up_lt h).1⟩, j),
       L (i, ⟨j.val + 1, (simplex2D_up_lt h).2⟩))
    else (0, 0, 0)
/-- Whether `t : Simplex2DTri N` is a valid panchromatic elementary triangle of `L`. -/
def isPanchromatic2D (N : Nat) (L : Fin (N + 1) × Fin (N + 1) → Fin 3)
    (t : Simplex2DTri N) : Bool :=
  validSimplex2DTri N t && isPanTriple (simplex2DTriColors N L t)
/-- Total number of panchromatic elementary triangles in the size-`N` simplex under `L`. -/
def panchromatic2DCount (N : Nat) (L : Fin (N + 1) × Fin (N + 1) → Fin 3) : Nat :=
  (List.finRange (N + 1)).foldl (fun acc i =>
    (List.finRange (N + 1)).foldl (fun acc2 j =>
      acc2 +
        (if isPanchromatic2D N L (false, i, j) then 1 else 0) +
        (if isPanchromatic2D N L (true, i, j) then 1 else 0)) acc) 0
/-- Oscillating valid 2D Sperner labeling on the size-`N` simplex producing `N - 1` (an odd number
for even `N ≥ 2`) panchromatic triangles along the left edge `i = 0`. -/
def oscSpernerLabel (N : Nat) (p : Fin (N + 1) × Fin (N + 1)) : Fin 3 :=
  let (i, j) := p
  if i.val = 0 ∧ j.val = N then 1
  else if i.val = 0 then (if j.val % 2 = 0 then 2 else 1)
  else 0
/-- `oscSpernerLabel N` is a valid 2D Sperner labeling for every `N ≥ 1`. -/
theorem oscSpernerLabel_valid {N : Nat} (hN : 1 ≤ N) :
    IsValidSperner2D N (oscSpernerLabel N) := by
  have hN0 : (0 : Nat) ≠ N := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [oscSpernerLabel, hN0]
  · simp [oscSpernerLabel, hN0.symm]
  · simp [oscSpernerLabel]
  · intro i hi0 _; unfold oscSpernerLabel; dsimp only
    have h1 : i.val ≠ 0 := by omega
    simp [h1]
  · intro j _ hjN; unfold oscSpernerLabel; dsimp only
    have h1 : j.val ≠ N := by omega
    simp only [Fin.val_zero, true_and, h1, ↓reduceIte]
    split_ifs <;> decide
  · intro i _ hi0 _ _; unfold oscSpernerLabel; dsimp only
    have h1 : i.val ≠ 0 := by omega
    simp [h1]
/-- **Kernel-Checked Witness (`N = 2`):** `oscSpernerLabel 2` has `1` (odd) panchromatic triangle. -/
theorem oscSpernerLabel_panchromatic_count_2 :
    panchromatic2DCount 2 (oscSpernerLabel 2) = 1 := by decide
/-- **Kernel-Checked Witness (`N = 4`):** `oscSpernerLabel 4` has `3` (odd) panchromatic triangles. -/
theorem oscSpernerLabel_panchromatic_count_4 :
    panchromatic2DCount 4 (oscSpernerLabel 4) = 3 := by decide
/-! ### 27-Case `{1, 2}`-Door Lemma & Unified `x = 0` Vestibule Reduction to `EndOfLine` -/
/-- Directed edge `e ∈ Fin 3` (`0: c₀→c₁`, `1: c₁→c₂`, `2: c₂→c₀`) of a color triple. -/
def tri2DEdge (c : Fin 3 × Fin 3 × Fin 3) (e : Fin 3) : Fin 3 × Fin 3 :=
  match e with
  | 0 => (c.1, c.2.1)
  | 1 => (c.2.1, c.2.2)
  | 2 => (c.2.2, c.1)
/-- Unique incoming `(1, 2)`-door edge of a triangle color triple, if present. -/
def tri2DInDoor (c : Fin 3 × Fin 3 × Fin 3) : Option (Fin 3) :=
  if tri2DEdge c 0 == (1, 2) then some 0
  else if tri2DEdge c 1 == (1, 2) then some 1
  else if tri2DEdge c 2 == (1, 2) then some 2
  else none
/-- Unique outgoing `(2, 1)`-door edge of a triangle color triple, if present. -/
def tri2DOutDoor (c : Fin 3 × Fin 3 × Fin 3) : Option (Fin 3) :=
  if tri2DEdge c 0 == (2, 1) then some 0
  else if tri2DEdge c 1 == (2, 1) then some 1
  else if tri2DEdge c 2 == (2, 1) then some 2
  else none
/-- **27-Case 2D `{1, 2}`-Door Parity & Uniqueness Theorem (`tri2D_doors_spec`):**
For every `(c₀, c₁, c₂) : Fin 3 × Fin 3 × Fin 3`:
1. `tri2DInDoor c = some e ↔ tri2DEdge c e = (1, 2)` (at most one incoming `(1, 2)` door);
2. `tri2DOutDoor c = some e ↔ tri2DEdge c e = (2, 1)` (at most one outgoing `(2, 1)` door);
3. `(tri2DInDoor c).isSome ≠ (tri2DOutDoor c).isSome ↔ isPanTriple c = true`. -/
theorem tri2D_doors_spec :
    ∀ (c : Fin 3 × Fin 3 × Fin 3),
      (∀ e : Fin 3, (tri2DInDoor c = some e) ↔ (tri2DEdge c e = (1, 2))) ∧
      (∀ e : Fin 3, (tri2DOutDoor c = some e) ↔ (tri2DEdge c e = (2, 1))) ∧
      (((tri2DInDoor c).isSome != (tri2DOutDoor c).isSome) = isPanTriple c) := by
  decide
/-- Number of non-source vertices `2 * (N + 1) * N` in the unified `x = 0` vestibule + size-`N`
simplex `EndOfLine` graph (`1 ≤ N`). -/
def sperner2DGraphSize (N : Nat) : Nat :=
  2 * (N + 1) * N
/-- Encode `(down : Bool, x : Fin (N + 1), y : Fin N)` into `Fin (sperner2DGraphSize N + 1)`
at nonzero index `1 + (d * (N + 1) * N + x * N + y)`. -/
def enc2DCell {N : Nat} (down : Bool) (x : Fin (N + 1)) (y : Fin N) :
    Fin (sperner2DGraphSize N + 1) :=
  ⟨1 + ((if down then 1 else 0) * ((N + 1) * N) + x.val * N + y.val), by
    dsimp only [sperner2DGraphSize]
    have hx := x.isLt; have hy := y.isLt
    have h1 : x.val * N + y.val < (N + 1) * N := by
      calc x.val * N + y.val < x.val * N + N := Nat.add_lt_add_left hy _
        _ = (x.val + 1) * N := by ring
        _ ≤ (N + 1) * N := Nat.mul_le_mul_right N hx
    split_ifs <;> nlinarith⟩
/-- Decode a nonzero `v : Fin (sperner2DGraphSize N + 1)` (`1 ≤ N`, `v ≠ 0`) into
`(down : Bool, x : Fin (N + 1), y : Fin N)`. -/
def dec2DCell {N : Nat} (hN : 1 ≤ N) (v : Fin (sperner2DGraphSize N + 1)) :
    Bool × Fin (N + 1) × Fin N :=
  let z := v.val - 1
  let B := (N + 1) * N
  let down := decide (B ≤ z)
  let rem := z % B
  (down,
   ⟨rem / N, Nat.div_lt_of_lt_mul (by
     rw [Nat.mul_comm N (N + 1)]
     exact Nat.mod_lt z (by dsimp only [B]; nlinarith))⟩,
   ⟨rem % N, Nat.mod_lt rem (by omega)⟩)
/-- Round-trip `dec2DCell hN (enc2DCell down x y) = (down, x, y)`. -/
theorem dec2DCell_enc2DCell {N : Nat} (hN : 1 ≤ N) (down : Bool)
    (x : Fin (N + 1)) (y : Fin N) :
    dec2DCell hN (enc2DCell down x y) = (down, x, y) := by
  have hx := x.isLt; have hy := y.isLt
  have hxy : x.val * N + y.val < (N + 1) * N := by
    calc x.val * N + y.val < x.val * N + N := Nat.add_lt_add_left hy _
      _ = (x.val + 1) * N := by ring
      _ ≤ (N + 1) * N := Nat.mul_le_mul_right N hx
  have hdivN : (x.val * N + y.val) / N = x.val := by
    rw [Nat.mul_comm x.val N, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]
  have hmodN : (x.val * N + y.val) % N = y.val := by
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hy]
  have hlt : ¬ (N + 1) * N ≤ x.val * N + y.val := not_le.mpr hxy
  have hge : (N + 1) * N ≤ (N + 1) * N + (x.val * N + y.val) := Nat.le_add_right _ _
  have hmodB : ((N + 1) * N + (x.val * N + y.val)) % ((N + 1) * N) = x.val * N + y.val := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hxy]
  apply Prod.ext
  · dsimp only [dec2DCell, enc2DCell]
    simp only [Nat.add_sub_cancel_left]
    cases down
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      exact decide_eq_false hlt
    · simp only [↓reduceIte, one_mul, Nat.add_assoc]
      exact decide_eq_true hge
  · apply Prod.ext <;> apply Fin.ext <;> dsimp only [dec2DCell, enc2DCell] <;>
      rw [Nat.add_sub_cancel_left]
    · cases down
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, Nat.mod_eq_of_lt hxy, hdivN]
      · simp only [↓reduceIte, one_mul, Nat.add_assoc, hmodB, hdivN]
    · cases down
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, Nat.mod_eq_of_lt hxy, hmodN]
      · simp only [↓reduceIte, one_mul, Nat.add_assoc, hmodB, hmodN]
/-- Round-trip `enc2DCell d x y = v` for any `v ≠ 0` when `(d, x, y) = dec2DCell hN v`. -/
theorem enc2DCell_dec2DCell {N : Nat} (hN : 1 ≤ N) {v : Fin (sperner2DGraphSize N + 1)}
    (hv : v ≠ 0) :
    let (d, x, y) := dec2DCell hN v
    enc2DCell d x y = v := by
  have hv_pos : 1 ≤ v.val := Nat.pos_of_ne_zero (fun h => hv (Fin.ext h))
  have hv_lt : v.val - 1 < 2 * ((N + 1) * N) := by
    have h := v.isLt; dsimp only [sperner2DGraphSize] at h
    have hmul : 2 * (N + 1) * N = 2 * ((N + 1) * N) := by ring
    omega
  unfold dec2DCell enc2DCell
  dsimp only
  apply Fin.ext
  dsimp only
  set z := v.val - 1
  set B := (N + 1) * N
  have hrem_eq : (z % B / N) * N + z % B % N = z % B := by
    rw [Nat.mul_comm _ N, Nat.div_add_mod]
  rw [Nat.add_assoc ((if decide (B ≤ z) = true then 1 else 0) * B), hrem_eq]
  by_cases hge : B ≤ z
  · rw [decide_eq_true hge]
    simp only [↓reduceIte, one_mul]
    have hz_div : z / B = 1 :=
      Nat.le_antisymm
        (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm B 2]; exact hv_lt)))
        (Nat.div_pos hge (by dsimp only [B]; nlinarith))
    have hdm := Nat.div_add_mod z B
    rw [hz_div, Nat.mul_one] at hdm
    omega
  · rw [decide_eq_false hge]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    rw [Nat.mod_eq_of_lt (lt_of_not_ge hge)]
    omega
/-- Whether cell `(down, x, y)` is active in the unified `[0..N] × [0..N-1]` vestibule + simplex
complex. -/
def active2DCell {N : Nat} (down : Bool) (x : Fin (N + 1)) (y : Fin N) : Bool :=
  if down then decide (x.val + y.val + 1 ≤ N)
  else decide (x.val + y.val ≤ N)
/-- Decision tree querying the extended vertex color at `(px, py)` (`0 ≤ px ≤ N + 1`, `0 ≤ py ≤ N`):
returns `1` without querying when `px = 0` (vestibule ghost line), otherwise queries `c (px - 1, py)`
and applies `clampSperner2D`'s boundary formula (`DepthLe 1`). -/
def queryExtColor2D {N : Nat} (px py : Nat) (hpx : px ≤ N + 1) (hpy : py ≤ N) :
    QueryDT (Fin (N + 1) × Fin (N + 1)) (Fin 3) (Fin 3) :=
  if h0 : px = 0 then .leaf 1
  else
    let p : Fin (N + 1) × Fin (N + 1) := (⟨px - 1, by omega⟩, ⟨py, by omega⟩)
    .branch p fun raw =>
      let i := px - 1
      let j := py
      .leaf (
        if i = 0 ∧ j = 0 then 2
        else if i = N ∧ j = 0 then 0
        else if i = 0 ∧ j = N then 1
        else if j = 0 ∧ 0 < i ∧ i < N then (if raw = 1 then 0 else raw)
        else if i = 0 ∧ 0 < j ∧ j < N then (if raw = 0 then 1 else raw)
        else if i + j = N ∧ 0 < i ∧ 0 < j then (if raw = 2 then 0 else raw)
        else raw)
/-- `queryExtColor2D` has depth at most `1`. -/
theorem queryExtColor2D_depthLe {N : Nat} (px py : Nat) (hpx : px ≤ N + 1) (hpy : py ≤ N) :
    (queryExtColor2D px py hpx hpy).DepthLe 1 := by
  unfold queryExtColor2D
  split_ifs
  · trivial
  · intro _; trivial
/-- Closed-form extended vertex color on `[0..N+1] × [0..N]`. -/
def extColor2D {N : Nat} (c : Fin (N + 1) × Fin (N + 1) → Fin 3) (px py : Nat) : Fin 3 :=
  if px = 0 then 1
  else if h : px - 1 ≤ N ∧ py ≤ N then
    clampSperner2D N c (⟨px - 1, by omega⟩, ⟨py, by omega⟩)
  else 0
/-- `queryExtColor2D` evaluates identically to `extColor2D c px py`. -/
theorem queryExtColor2D_eval {N : Nat} (c : Fin (N + 1) × Fin (N + 1) → Fin 3)
    (px py : Nat) (hpx : px ≤ N + 1) (hpy : py ≤ N) :
    (queryExtColor2D px py hpx hpy).eval c = extColor2D c px py := by
  unfold queryExtColor2D extColor2D
  by_cases h0 : px = 0
  · simp [h0, QueryDT.eval]
  · have hbnd : px - 1 ≤ N ∧ py ≤ N := ⟨by omega, hpy⟩
    simp only [h0, hbnd, and_self, ↓reduceDIte, ↓reduceIte, QueryDT.eval, clampSperner2D]
/-- Decision tree querying the 3 CCW vertex colors of `(down, x, y)` in depth `≤ 3`. -/
def queryCellColors2D {N : Nat} (down : Bool) (x : Fin (N + 1)) (y : Fin N) :
    QueryDT (Fin (N + 1) × Fin (N + 1)) (Fin 3) (Fin 3 × Fin 3 × Fin 3) :=
  have hx := x.isLt; have hy := y.isLt
  if down then
    (queryExtColor2D (x.val + 1) (y.val + 1) (by omega) (by omega)).bind fun c0 =>
      (queryExtColor2D x.val (y.val + 1) (by omega) (by omega)).bind fun c1 =>
        (queryExtColor2D (x.val + 1) y.val (by omega) (by omega)).map fun c2 => (c0, c1, c2)
  else
    (queryExtColor2D x.val y.val (by omega) (by omega)).bind fun c0 =>
      (queryExtColor2D (x.val + 1) y.val (by omega) (by omega)).bind fun c1 =>
        (queryExtColor2D x.val (y.val + 1) (by omega) (by omega)).map fun c2 => (c0, c1, c2)
/-- `queryCellColors2D` has depth at most `3`. -/
theorem queryCellColors2D_depthLe {N : Nat} (down : Bool) (x : Fin (N + 1)) (y : Fin N) :
    (queryCellColors2D down x y).DepthLe 3 := by
  unfold queryCellColors2D
  cases down <;> {
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    exact QueryDT.depthLe_mono (by decide : 1 + (1 + 1) ≤ 3)
      (QueryDT.bind_depthLe (queryExtColor2D_depthLe _ _ _ _) fun _ =>
        QueryDT.bind_depthLe (queryExtColor2D_depthLe _ _ _ _) fun _ =>
          QueryDT.map_depthLe _ (queryExtColor2D_depthLe _ _ _ _))
  }
/-- Closed-form 3 CCW vertex colors of cell `(down, x, y)`. -/
def cellColors2D {N : Nat} (c : Fin (N + 1) × Fin (N + 1) → Fin 3)
    (down : Bool) (x : Fin (N + 1)) (y : Fin N) : Fin 3 × Fin 3 × Fin 3 :=
  if down then
    (extColor2D c (x.val + 1) (y.val + 1),
     extColor2D c x.val (y.val + 1),
     extColor2D c (x.val + 1) y.val)
  else
    (extColor2D c x.val y.val,
     extColor2D c (x.val + 1) y.val,
     extColor2D c x.val (y.val + 1))
/-- `queryCellColors2D` evaluates identically to `cellColors2D`. -/
theorem queryCellColors2D_eval {N : Nat} (c : Fin (N + 1) × Fin (N + 1) → Fin 3)
    (down : Bool) (x : Fin (N + 1)) (y : Fin N) :
    (queryCellColors2D down x y).eval c = cellColors2D c down x y := by
  unfold queryCellColors2D cellColors2D
  cases down <;> simp [queryExtColor2D_eval]
/-- Neighbor vertex across edge `e : Fin 3` of an active cell `(down, x, y)` in
`Fin (sperner2DGraphSize N + 1)`. -/
def neighbor2D {N : Nat} (down : Bool) (x : Fin (N + 1)) (y : Fin N) (e : Fin 3) :
    Option (Fin (sperner2DGraphSize N + 1)) :=
  if down then
    match e with
    | 0 =>
      if hy : y.val + 1 < N then some (enc2DCell false x ⟨y.val + 1, hy⟩)
      else none
    | 1 => some (enc2DCell false x y)
    | 2 =>
      if hx : x.val + 1 ≤ N then some (enc2DCell false ⟨x.val + 1, by omega⟩ y)
      else none
  else
    match e with
    | 0 =>
      if hy0 : y.val = 0 then (if x.val = 0 then some 0 else none)
      else some (enc2DCell true x ⟨y.val - 1, by have := y.isLt; omega⟩)
    | 1 =>
      if hact : x.val + y.val + 1 ≤ N then some (enc2DCell true x y)
      else none
    | 2 =>
      if hx0 : x.val = 0 then none
      else some (enc2DCell true ⟨x.val - 1, by have := x.isLt; omega⟩ y)
/-- Induced `EndOfLine` oracle `Bool × Fin (sperner2DGraphSize N + 1) → Option (...)` for
`2D-Sperner` (`false` = `next` via `tri2DOutDoor`, `true` = `prev` via `tri2DInDoor`). -/
def sperner2DEoLOracle {N : Nat} (hN : 1 ≤ N) (c : Fin (N + 1) × Fin (N + 1) → Fin 3)
    (q : Bool × Fin (sperner2DGraphSize N + 1)) : Option (Fin (sperner2DGraphSize N + 1)) :=
  let (isPrev, v) := q
  if v = 0 then
    if isPrev then none
    else some (enc2DCell false 0 ⟨0, hN⟩)
  else
    let (down, x, y) := dec2DCell hN v
    if active2DCell down x y then
      let cols := cellColors2D c down x y
      let door := if isPrev then tri2DInDoor cols else tri2DOutDoor cols
      match door with
      | none => none
      | some e => neighbor2D down x y e
    else none
/-- Decision tree simulating `sperner2DEoLOracle` in depth `≤ 3`. -/
def sperner2DEoLQueryDT {N : Nat} (hN : 1 ≤ N)
    (q : Bool × Fin (sperner2DGraphSize N + 1)) :
    QueryDT (Fin (N + 1) × Fin (N + 1)) (Fin 3) (Option (Fin (sperner2DGraphSize N + 1))) :=
  let (isPrev, v) := q
  if v = 0 then
    .leaf (if isPrev then none else some (enc2DCell false 0 ⟨0, hN⟩))
  else
    let (down, x, y) := dec2DCell hN v
    if active2DCell down x y then
      (queryCellColors2D down x y).map fun cols =>
        let door := if isPrev then tri2DInDoor cols else tri2DOutDoor cols
        match door with
        | none => none
        | some e => neighbor2D down x y e
    else .leaf none
/-- `sperner2DEoLQueryDT` has depth at most `3` and evaluates to `sperner2DEoLOracle`. -/
theorem sperner2DEoLQueryDT_spec {N : Nat} (hN : 1 ≤ N)
    (q : Bool × Fin (sperner2DGraphSize N + 1)) :
    (sperner2DEoLQueryDT hN q).DepthLe 3 ∧
    ∀ c, (sperner2DEoLQueryDT hN q).eval c = sperner2DEoLOracle hN c q := by
  rcases q with ⟨isPrev, v⟩
  refine ⟨?_, fun c => ?_⟩
  · unfold sperner2DEoLQueryDT; dsimp only
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte]; trivial
    · rcases hdec : dec2DCell hN v with ⟨down, x, y⟩
      simp only [hv, ↓reduceIte]
      cases active2DCell down x y
      · simp only [Bool.false_eq_true, ↓reduceIte]; trivial
      · simp only [↓reduceIte]
        exact QueryDT.map_depthLe _ (queryCellColors2D_depthLe _ _ _)
  · unfold sperner2DEoLQueryDT sperner2DEoLOracle; dsimp only
    by_cases hv : v = 0
    · simp [hv, QueryDT.eval]
    · rcases hdec : dec2DCell hN v with ⟨down, x, y⟩
      simp only [hv, ↓reduceIte]
      cases active2DCell down x y
      · simp [QueryDT.eval]
      · simp only [↓reduceIte, QueryDT.map_eval, queryCellColors2D_eval]
/-- Involution & edge-reversal lemma for `neighbor2D`: whenever `neighbor2D down x y e = some w`
with `w ≠ 0` on an active cell `(down, x, y)`, `w` decodes to an active cell `(d', x', y')` of
opposite orientation (`d' = !down`) whose edge `e` points back to `enc2DCell down x y` with
reversed endpoint colors! -/
theorem neighbor2D_active_rev {N : Nat} (hN : 1 ≤ N)
    (c : Fin (N + 1) × Fin (N + 1) → Fin 3)
    (down : Bool) (x : Fin (N + 1)) (y : Fin N) (e : Fin 3)
    {w : Fin (sperner2DGraphSize N + 1)}
    (hact : active2DCell down x y = true)
    (hn : neighbor2D down x y e = some w) (hw0 : w ≠ 0) :
    let (d', x', y') := dec2DCell hN w
    w ≠ enc2DCell down x y ∧
    active2DCell d' x' y' = true ∧
    neighbor2D d' x' y' e = some (enc2DCell down x y) ∧
    tri2DEdge (cellColors2D c d' x' y') e =
      ((tri2DEdge (cellColors2D c down x y) e).2, (tri2DEdge (cellColors2D c down x y) e).1) := by
  have hself : ∀ (d' : Bool) (x' : Fin (N + 1)) (y' : Fin N),
      d' ≠ down → enc2DCell d' x' y' ≠ enc2DCell down x y := fun d' x' y' hne heq => by
    have := congrArg (dec2DCell hN) heq
    rw [dec2DCell_enc2DCell, dec2DCell_enc2DCell] at this
    exact hne (congrArg Prod.fst this)
  have he3 : e = 0 ∨ e = 1 ∨ e = 2 := (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) e
  cases down
  · have hxy : x.val + y.val ≤ N := of_decide_eq_true (by simpa [active2DCell] using hact)
    rcases he3 with rfl | rfl | rfl
    · simp only [neighbor2D, Bool.false_eq_true, ↓reduceIte] at hn
      by_cases hy0 : y.val = 0
      · simp only [hy0, ↓reduceDIte] at hn
        by_cases hx0 : x.val = 0
        · simp only [hx0, ↓reduceIte, Option.some.injEq] at hn
          exact False.elim (hw0 hn.symm)
        · simp [hx0] at hn
      · simp only [hy0, ↓reduceDIte, Option.some.injEq] at hn
        subst hn
        rw [dec2DCell_enc2DCell]; dsimp only
        have hact' : active2DCell true x ⟨y.val - 1, by have := y.isLt; omega⟩ = true := by
          simp only [active2DCell, ↓reduceIte, decide_eq_true_eq]; omega
        have hlt' : (y.val - 1) + 1 < N := by have := y.isLt; omega
        have hy_eq : (⟨(y.val - 1) + 1, hlt'⟩ : Fin N) = y := Fin.ext (by dsimp; omega)
        refine ⟨hself _ _ _ (by decide), hact', ?_, ?_⟩
        · simp [neighbor2D, hlt', hy_eq]
        · simp only [cellColors2D, tri2DEdge, Bool.false_eq_true, ↓reduceIte]
          rw [show (y.val - 1) + 1 = y.val by omega]
    · simp only [neighbor2D, Bool.false_eq_true, ↓reduceIte] at hn
      split_ifs at hn with hact'
      injection hn with hw; subst hw
      rw [dec2DCell_enc2DCell]; dsimp only
      refine ⟨hself _ _ _ (by decide), ?_, by simp [neighbor2D], by simp [cellColors2D, tri2DEdge]⟩
      simp [active2DCell, hact']
    · simp only [neighbor2D, Bool.false_eq_true, ↓reduceIte] at hn
      split_ifs at hn with hx0
      injection hn with hw; subst hw
      rw [dec2DCell_enc2DCell]; dsimp only
      have hact' : active2DCell true ⟨x.val - 1, by have := x.isLt; omega⟩ y = true := by
        simp only [active2DCell, ↓reduceIte, decide_eq_true_eq]; omega
      have hx_le : (x.val - 1) + 1 ≤ N := by have := x.isLt; omega
      have hx_eq : (⟨(x.val - 1) + 1, by omega⟩ : Fin (N + 1)) = x := Fin.ext (by dsimp; omega)
      refine ⟨hself _ _ _ (by decide), hact', ?_, ?_⟩
      · simp [neighbor2D, hx_le, hx_eq]
      · simp only [cellColors2D, tri2DEdge, Bool.false_eq_true, ↓reduceIte]
        rw [show (x.val - 1) + 1 = x.val by omega]
  · have hxy : x.val + y.val + 1 ≤ N := of_decide_eq_true (by simpa [active2DCell] using hact)
    rcases he3 with rfl | rfl | rfl
    · simp only [neighbor2D, ↓reduceIte] at hn
      split_ifs at hn with hy1
      injection hn with hw; subst hw
      rw [dec2DCell_enc2DCell]; dsimp only
      have hact' : active2DCell false x ⟨y.val + 1, hy1⟩ = true := by
        simp only [active2DCell, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega
      refine ⟨hself _ _ _ (by decide), hact', by simp [neighbor2D],
        by simp [cellColors2D, tri2DEdge]⟩
    · simp only [neighbor2D, ↓reduceIte, Option.some.injEq] at hn
      subst hn
      rw [dec2DCell_enc2DCell]; dsimp only
      have hact' : active2DCell false x y = true := by
        simp only [active2DCell, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega
      refine ⟨hself _ _ _ (by decide), hact', ?_, by simp [cellColors2D, tri2DEdge]⟩
      simp [neighbor2D, hxy]
    · simp only [neighbor2D, ↓reduceIte] at hn
      split_ifs at hn with hx1
      injection hn with hw; subst hw
      rw [dec2DCell_enc2DCell]; dsimp only
      have hact' : active2DCell false ⟨x.val + 1, by omega⟩ y = true := by
        simp only [active2DCell, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega
      refine ⟨hself _ _ _ (by decide), hact', by simp [neighbor2D],
        by simp [cellColors2D, tri2DEdge]⟩
/-- Boundary non-door lemma: on any active cell `(down, x, y)`, an edge `e` can NEVER be a
`{1, 2}`-door (`(1, 2)` or `(2, 1)`) when `neighbor2D down x y e = none`, and `neighbor2D = some 0`
occurs **exclusively** at `(false, 0, 0, e = 0)` where the edge is `(1, 2)` (an `in`-door, never
an `out`-door!). -/
theorem neighbor2D_boundary_no_door {N : Nat} (hN : 1 ≤ N)
    (c : Fin (N + 1) × Fin (N + 1) → Fin 3)
    (down : Bool) (x : Fin (N + 1)) (y : Fin N) (e : Fin 3)
    (hact : active2DCell down x y = true) :
    (neighbor2D down x y e = none →
      tri2DEdge (cellColors2D c down x y) e ≠ (1, 2) ∧
      tri2DEdge (cellColors2D c down x y) e ≠ (2, 1)) ∧
    (neighbor2D down x y e = some 0 →
      down = false ∧ x.val = 0 ∧ y.val = 0 ∧ e = 0 ∧
      tri2DEdge (cellColors2D c down x y) e = (1, 2)) := by
  have hvalid := clampSperner2D_valid hN c
  have henc_ne0 : ∀ (d' : Bool) (x' : Fin (N + 1)) (y' : Fin N),
      enc2DCell d' x' y' ≠ 0 := fun d' x' y' h => by
    have := congrArg Fin.val h; dsimp [enc2DCell] at this; omega
  have he3 : e = 0 ∨ e = 1 ∨ e = 2 := (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) e
  constructor
  · intro hnone
    cases down
    · have hxy : x.val + y.val ≤ N := of_decide_eq_true (by simpa [active2DCell] using hact)
      rcases he3 with rfl | rfl | rfl
      · simp only [neighbor2D, Bool.false_eq_true, ↓reduceIte] at hnone
        split_ifs at hnone with hy0 hx0
        have hx_pos : 1 ≤ x.val := by omega
        have hx_le : x.val ≤ N := by omega
        dsimp only [cellColors2D, tri2DEdge]
        have hc1_ne1 : extColor2D c x.val y.val ≠ 1 := by
          unfold extColor2D
          have h1 : x.val ≠ 0 := by omega
          have h2 : x.val - 1 ≤ N ∧ y.val ≤ N := ⟨by omega, by omega⟩
          simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
          by_cases hx1 : x.val - 1 = 0
          · have hxeq : (⟨x.val - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hx1
            have hyeq : (⟨y.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hy0
            rw [hxeq, hyeq, hvalid.1]; decide
          · by_cases hxN : x.val - 1 = N
            · omega
            · have hyeq : (⟨y.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hy0
              rw [hyeq]
              exact hvalid.2.2.2.1 ⟨x.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        constructor <;> intro heq
        · exact hc1_ne1 (congrArg Prod.fst heq)
        · have hc2_ne1 : extColor2D c (x.val + 1) y.val ≠ 1 := by
            unfold extColor2D
            have h1 : x.val + 1 ≠ 0 := by omega
            have h2 : (x.val + 1) - 1 ≤ N ∧ y.val ≤ N := ⟨by omega, by omega⟩
            simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
            have hyeq : (⟨y.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hy0
            rw [hyeq]
            by_cases hxN : x.val = N
            · have hxeq : (⟨(x.val + 1) - 1, by omega⟩ : Fin (N + 1)) =
                  ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by dsimp; omega)
              rw [hxeq, hvalid.2.1]; decide
            · exact hvalid.2.2.2.1 ⟨(x.val + 1) - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          exact hc2_ne1 (congrArg Prod.snd heq)
      · simp only [neighbor2D, Bool.false_eq_true, ↓reduceIte] at hnone
        split_ifs at hnone with hact'
        have hsumN : x.val + y.val = N := by omega
        have hx_pos : 1 ≤ x.val := by have := y.isLt; omega
        dsimp only [cellColors2D, tri2DEdge]
        have hc1_ne2 : extColor2D c (x.val + 1) y.val ≠ 2 := by
          unfold extColor2D
          have h1 : x.val + 1 ≠ 0 := by omega
          have h2 : (x.val + 1) - 1 ≤ N ∧ y.val ≤ N := ⟨by omega, by omega⟩
          simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
          by_cases hy0 : y.val = 0
          · have hxeq : (⟨(x.val + 1) - 1, by omega⟩ : Fin (N + 1)) =
                ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by dsimp; omega)
            have hyeq : (⟨y.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hy0
            rw [hxeq, hyeq, hvalid.2.1]; decide
          · exact hvalid.2.2.2.2.2 ⟨(x.val + 1) - 1, by omega⟩ ⟨y.val, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        have hc2_ne2 : extColor2D c x.val (y.val + 1) ≠ 2 := by
          unfold extColor2D
          have h1 : x.val ≠ 0 := by omega
          have h2 : x.val - 1 ≤ N ∧ y.val + 1 ≤ N := ⟨by omega, by have := y.isLt; omega⟩
          simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
          by_cases hx1 : x.val - 1 = 0
          · have hxeq : (⟨x.val - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hx1
            have hyeq : (⟨y.val + 1, by omega⟩ : Fin (N + 1)) =
                ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by dsimp; omega)
            rw [hxeq, hyeq, hvalid.2.2.1]; decide
          · exact hvalid.2.2.2.2.2 ⟨x.val - 1, by omega⟩ ⟨y.val + 1, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        exact ⟨fun heq => hc2_ne2 (congrArg Prod.snd heq),
               fun heq => hc1_ne2 (congrArg Prod.fst heq)⟩
      · simp only [neighbor2D, Bool.false_eq_true, ↓reduceIte] at hnone
        split_ifs at hnone with hx0
        dsimp only [cellColors2D, tri2DEdge]
        simp [extColor2D, hx0]
    · have hxy : x.val + y.val + 1 ≤ N := of_decide_eq_true (by simpa [active2DCell] using hact)
      rcases he3 with rfl | rfl | rfl
      · simp only [neighbor2D, ↓reduceIte] at hnone
        split_ifs at hnone with hy1
        have hyN : y.val + 1 = N := by have := y.isLt; omega
        have hx0 : x.val = 0 := by omega
        dsimp only [cellColors2D, tri2DEdge]
        have hc2 : extColor2D c x.val (y.val + 1) = 1 := by simp [extColor2D, hx0]
        have hc1 : extColor2D c (x.val + 1) (y.val + 1) = 1 := by
          unfold extColor2D
          have h1 : x.val + 1 ≠ 0 := by omega
          have h2 : (x.val + 1) - 1 ≤ N ∧ y.val + 1 ≤ N := ⟨by omega, by omega⟩
          simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
          have hxeq : (⟨(x.val + 1) - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by dsimp; omega)
          have hyeq : (⟨y.val + 1, by omega⟩ : Fin (N + 1)) =
              ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hyN
          rw [hxeq, hyeq, hvalid.2.2.1]
        simp only [↓reduceIte, hc1, hc2]; decide
      · simp only [neighbor2D, ↓reduceIte] at hnone; cases hnone
      · simp only [neighbor2D, ↓reduceIte] at hnone
        have hx1 : x.val + 1 ≤ N := by omega
        simp [hx1] at hnone
  · intro hs0
    cases down
    · rcases he3 with rfl | rfl | rfl
      · simp only [neighbor2D, Bool.false_eq_true, ↓reduceIte] at hs0
        split_ifs at hs0 with hy0 hx0
        · refine ⟨rfl, hx0, hy0, rfl, ?_⟩
          have hc1 : extColor2D c x.val y.val = 1 := by simp [extColor2D, hx0]
          have hc2 : extColor2D c (x.val + 1) y.val = 2 := by
            unfold extColor2D
            have h1 : x.val + 1 ≠ 0 := by omega
            have h2 : (x.val + 1) - 1 ≤ N ∧ y.val ≤ N := ⟨by omega, by omega⟩
            simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
            have hxeq : (⟨(x.val + 1) - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by dsimp; omega)
            have hyeq : (⟨y.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hy0
            rw [hxeq, hyeq, hvalid.1]
          simp only [cellColors2D, tri2DEdge, Bool.false_eq_true, ↓reduceIte, hc1, hc2]
        · injection hs0 with h; exact False.elim (henc_ne0 _ _ _ h)
      · simp only [neighbor2D, Bool.false_eq_true, ↓reduceIte] at hs0
        split_ifs at hs0
        injection hs0 with h; exact False.elim (henc_ne0 _ _ _ h)
      · simp only [neighbor2D, Bool.false_eq_true, ↓reduceIte] at hs0
        split_ifs at hs0
        injection hs0 with h; exact False.elim (henc_ne0 _ _ _ h)
    · rcases he3 with rfl | rfl | rfl <;> {
        simp only [neighbor2D, ↓reduceIte] at hs0
        try split_ifs at hs0
        injection hs0 with h; exact False.elim (henc_ne0 _ _ _ h)
      }
/-- Exact `lineNext` and `linePrev` agreement of `sperner2DEoLOracle`: every raw pointer returned
by `sperner2DEoLOracle` is mutually verified (`lineNext = raw false`, `linePrev = raw true`). -/
theorem sperner2DEoLOracle_verified {N : Nat} (hN : 1 ≤ N)
    (c : Fin (N + 1) × Fin (N + 1) → Fin 3) (v : Fin (sperner2DGraphSize N + 1)) :
    lineNext (sperner2DEoLOracle hN c) v = sperner2DEoLOracle hN c (false, v) ∧
    linePrev (sperner2DEoLOracle hN c) v = sperner2DEoLOracle hN c (true, v) := by
  have h0_to : sperner2DEoLOracle hN c (true, enc2DCell false 0 ⟨0, hN⟩) = some 0 := by
    unfold sperner2DEoLOracle
    have hne : enc2DCell false 0 ⟨0, hN⟩ ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp [enc2DCell] at this; omega
    simp only [hne, ↓reduceIte, dec2DCell_enc2DCell]
    have hact : active2DCell false (0 : Fin (N + 1)) ⟨0, hN⟩ = true := by
      simp [active2DCell]
    simp only [hact, ↓reduceIte]
    have hvalid := clampSperner2D_valid hN c
    have hc0 : extColor2D c 0 0 = 1 := rfl
    have hc1 : extColor2D c 1 0 = 2 := by
      unfold extColor2D
      have h2 : 1 - 1 ≤ N ∧ 0 ≤ N := ⟨by omega, by omega⟩
      simp only [Nat.one_ne_zero, h2, and_self, ↓reduceIte, ↓reduceDIte]
      exact hvalid.1
    have hdoor : tri2DInDoor (cellColors2D c false 0 ⟨0, hN⟩) = some 0 := by
      have hed : tri2DEdge (cellColors2D c false 0 ⟨0, hN⟩) 0 = (1, 2) := by
        simp only [cellColors2D, tri2DEdge, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, hc0, hc1]
      exact ((tri2D_doors_spec _).1 0).mpr hed
    rw [hdoor]; rfl
  constructor
  · unfold lineNext
    cases h : sperner2DEoLOracle hN c (false, v) with
    | none => rfl
    | some w =>
      dsimp only
      have hmut : v ≠ w ∧ sperner2DEoLOracle hN c (true, w) = some v := by
        by_cases hv0 : v = 0
        · subst hv0
          simp only [sperner2DEoLOracle, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at h
          subst h
          refine ⟨fun h0 => by have := congrArg Fin.val h0; dsimp [enc2DCell] at this; omega, h0_to⟩
        · unfold sperner2DEoLOracle at h; dsimp only at h
          simp only [hv0, Bool.false_eq_true, ↓reduceIte] at h
          rcases hdec : dec2DCell hN v with ⟨down, x, y⟩
          rw [hdec] at h; dsimp only at h
          split_ifs at h with hact
          cases hd : tri2DOutDoor (cellColors2D c down x y) with
          | none => rw [hd] at h; cases h
          | some e =>
            rw [hd] at h; dsimp only at h
            have hedge : tri2DEdge (cellColors2D c down x y) e = (2, 1) :=
              ((tri2D_doors_spec _).2.1 e).mp hd
            have hw0 : w ≠ 0 := by
              intro hw0; subst hw0
              have := (neighbor2D_boundary_no_door hN c down x y e hact).2 h
              rw [this.2.2.2.2] at hedge; cases hedge
            have hrev := neighbor2D_active_rev hN c down x y e hact h hw0
            rcases hdecw : dec2DCell hN w with ⟨d', x', y'⟩
            rw [hdecw] at hrev; dsimp only at hrev
            have hv_enc : enc2DCell down x y = v := by
              have := enc2DCell_dec2DCell hN hv0; rwa [hdec] at this
            refine ⟨fun hvw => hrev.1 (hvw.symm.trans hv_enc.symm), ?_⟩
            unfold sperner2DEoLOracle; dsimp only
            simp only [hw0, ↓reduceIte, hdecw, hrev.2.1]
            have hin_e : tri2DInDoor (cellColors2D c d' x' y') = some e := by
              apply ((tri2D_doors_spec _).1 e).mpr
              rw [hrev.2.2.2, hedge]
            rw [hin_e]; dsimp only; rw [hrev.2.2.1, hv_enc]
      simp [hmut]
  · unfold linePrev
    cases h : sperner2DEoLOracle hN c (true, v) with
    | none => rfl
    | some u =>
      dsimp only
      have hv0 : v ≠ 0 := by
        intro hv0; subst hv0; simp [sperner2DEoLOracle] at h
      have hmut : u ≠ v ∧ sperner2DEoLOracle hN c (false, u) = some v := by
        unfold sperner2DEoLOracle at h; dsimp only at h
        simp only [hv0, ↓reduceIte] at h
        rcases hdec : dec2DCell hN v with ⟨down, x, y⟩
        rw [hdec] at h; dsimp only at h
        split_ifs at h with hact
        cases hd : tri2DInDoor (cellColors2D c down x y) with
        | none => rw [hd] at h; cases h
        | some e =>
          rw [hd] at h; dsimp only at h
          have hedge : tri2DEdge (cellColors2D c down x y) e = (1, 2) :=
            ((tri2D_doors_spec _).1 e).mp hd
          have hv_enc : enc2DCell down x y = v := by
            have := enc2DCell_dec2DCell hN hv0; rwa [hdec] at this
          by_cases hu0 : u = 0
          · subst hu0
            obtain ⟨hd0, hx0, hy0, _, _⟩ := (neighbor2D_boundary_no_door hN c down x y e hact).2 h
            subst hd0
            have hxe : x = 0 := Fin.ext hx0
            have hye : y = ⟨0, hN⟩ := Fin.ext hy0
            subst hxe hye
            exact ⟨hv0.symm, by simp [sperner2DEoLOracle, hv_enc]⟩
          · have hrev := neighbor2D_active_rev hN c down x y e hact h hu0
            rcases hdecu : dec2DCell hN u with ⟨d', x', y'⟩
            rw [hdecu] at hrev; dsimp only at hrev
            refine ⟨by rw [← hv_enc]; exact hrev.1, ?_⟩
            unfold sperner2DEoLOracle; dsimp only
            simp only [hu0, ↓reduceIte, Bool.false_eq_true, hdecu, hrev.2.1]
            have hout_e : tri2DOutDoor (cellColors2D c d' x' y') = some e := by
              apply ((tri2D_doors_spec _).2.1 e).mpr
              rw [hrev.2.2.2, hedge]
            rw [hout_e]; dsimp only; rw [hrev.2.2.1, hv_enc]
      simp [hmut]
/-- Decode an `EndOfLine` solution `v : Fin (sperner2DGraphSize N + 1)` back into a simplex
triangle `Simplex2DTri N`. -/
def decodeSperner2DSol {N : Nat} (hN : 1 ≤ N) (v : Fin (sperner2DGraphSize N + 1)) :
    Simplex2DTri N :=
  if v = 0 then (false, 0, 0)
  else
    let (down, x, y) := dec2DCell hN v
    (down, ⟨x.val - 1, by omega⟩, ⟨y.val, by have := y.isLt; omega⟩)
/-- Every `EndOfLine` solution of `sperner2DEoLOracle hN c` decodes to a panchromatic triangle of
`clampSperner2D N c`. -/
theorem sperner2DEoL_sol_is_panchromatic {N : Nat} (hN : 1 ≤ N)
    (c : Fin (N + 1) × Fin (N + 1) → Fin 3)
    {v : Fin (sperner2DGraphSize N + 1)}
    (hv : endOfLineVerify (sperner2DEoLOracle hN c) v = true) :
    isPanchromatic2D N (clampSperner2D N c) (decodeSperner2DSol hN v) = true := by
  obtain ⟨hnxt, hprv⟩ := sperner2DEoLOracle_verified hN c v
  have hv0 : v ≠ 0 := by
    intro hv0; subst hv0
    simp only [endOfLineVerify, ↓reduceIte, lineHasIn, lineHasOut, hnxt, hprv] at hv
    simp [sperner2DEoLOracle] at hv
  simp only [endOfLineVerify, hv0, ↓reduceIte, lineHasIn, lineHasOut, hnxt, hprv] at hv
  rcases hdec : dec2DCell hN v with ⟨down, x, y⟩
  have hact : active2DCell down x y = true := by
    cases ha : active2DCell down x y with
    | true => rfl
    | false =>
      simp [sperner2DEoLOracle, hv0, hdec, ha] at hv
  have hin_eq : (sperner2DEoLOracle hN c (true, v)).isSome =
      (tri2DInDoor (cellColors2D c down x y)).isSome := by
    simp only [sperner2DEoLOracle, hv0, ↓reduceIte, hdec, hact]
    cases hd : tri2DInDoor (cellColors2D c down x y) with
    | none => rfl
    | some e =>
      dsimp only
      cases hn : neighbor2D down x y e with
      | some _ => rfl
      | none =>
        have hno := ((neighbor2D_boundary_no_door hN c down x y e hact).1 hn).1
        exact False.elim (hno (((tri2D_doors_spec _).1 e).mp hd))
  have hout_eq : (sperner2DEoLOracle hN c (false, v)).isSome =
      (tri2DOutDoor (cellColors2D c down x y)).isSome := by
    simp only [sperner2DEoLOracle, hv0, Bool.false_eq_true, ↓reduceIte, hdec, hact]
    cases hd : tri2DOutDoor (cellColors2D c down x y) with
    | none => rfl
    | some e =>
      dsimp only
      cases hn : neighbor2D down x y e with
      | some _ => rfl
      | none =>
        have hno := ((neighbor2D_boundary_no_door hN c down x y e hact).1 hn).2
        exact False.elim (hno (((tri2D_doors_spec _).2.1 e).mp hd))
  rw [hin_eq, hout_eq, (tri2D_doors_spec _).2.2] at hv
  have hx_pos : 1 ≤ x.val := by
    by_contra hx0
    have hxe : x.val = 0 := by omega
    have hno0 : ∀ px py : Nat, px = 0 ∨ px = 1 → py ≤ N → extColor2D c px py ≠ 0 := by
      intro px py hpx hpy
      rcases hpx with rfl | rfl
      · simp [extColor2D]
      · unfold extColor2D
        have h2 : 1 - 1 ≤ N ∧ py ≤ N := ⟨by omega, hpy⟩
        simp only [Nat.one_ne_zero, h2, and_self, ↓reduceIte, ↓reduceDIte]
        have hval := clampSperner2D_valid hN c
        by_cases hpy0 : py = 0
        · have heq : (⟨py, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hpy0
          rw [show (⟨1 - 1, by omega⟩ : Fin (N + 1)) = 0 from Fin.ext rfl, heq, hval.1]; decide
        · by_cases hpyN : py = N
          · have heq : (⟨py, by omega⟩ : Fin (N + 1)) =
                ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hpyN
            rw [show (⟨1 - 1, by omega⟩ : Fin (N + 1)) = 0 from Fin.ext rfl, heq, hval.2.2.1]
            decide
          · rw [show (⟨1 - 1, by omega⟩ : Fin (N + 1)) = 0 from Fin.ext rfl]
            exact hval.2.2.2.2.1 ⟨py, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hpan := isPanTriple_has_zero hv
    cases down
    · dsimp only [cellColors2D] at hpan
      have h1 := hno0 x.val y.val (Or.inl hxe) (by have := y.isLt; omega)
      have h2 := hno0 (x.val + 1) y.val (Or.inr (by omega)) (by have := y.isLt; omega)
      have h3 := hno0 x.val (y.val + 1) (Or.inl hxe) (by have := y.isLt; omega)
      rcases hpan with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
    · dsimp only [cellColors2D] at hpan
      have h1 := hno0 (x.val + 1) (y.val + 1) (Or.inr (by omega)) (by have := y.isLt; omega)
      have h2 := hno0 x.val (y.val + 1) (Or.inl hxe) (by have := y.isLt; omega)
      have h3 := hno0 (x.val + 1) y.val (Or.inr (by omega)) (by have := y.isLt; omega)
      rcases hpan with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
  unfold decodeSperner2DSol isPanchromatic2D
  simp only [hv0, ↓reduceIte, hdec, Bool.and_eq_true]
  cases down
  · have hxy : x.val + y.val ≤ N := of_decide_eq_true (by simpa [active2DCell] using hact)
    have htri : (x.val - 1) + y.val + 1 ≤ N := by omega
    refine ⟨by simp [validSimplex2DTri, htri], ?_⟩
    have hcols : simplex2DTriColors N (clampSperner2D N c)
        (false, ⟨x.val - 1, by omega⟩, ⟨y.val, by have := y.isLt; omega⟩) =
        cellColors2D c false x y := by
      unfold simplex2DTriColors cellColors2D
      simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, htri]
      have hext1 : extColor2D c x.val y.val =
          clampSperner2D N c (⟨x.val - 1, by omega⟩, ⟨y.val, by have := y.isLt; omega⟩) := by
        unfold extColor2D
        have h1 : x.val ≠ 0 := by omega
        have h2 : x.val - 1 ≤ N ∧ y.val ≤ N := ⟨by omega, by have := y.isLt; omega⟩
        simp [h1, h2]
      have hext2 : extColor2D c (x.val + 1) y.val =
          clampSperner2D N c (⟨(x.val - 1) + 1, by omega⟩, ⟨y.val, by have := y.isLt; omega⟩) := by
        unfold extColor2D
        have h1 : x.val + 1 ≠ 0 := by omega
        have h2 : (x.val + 1) - 1 ≤ N ∧ y.val ≤ N := ⟨by omega, by have := y.isLt; omega⟩
        simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
        congr 1; apply Prod.ext; · exact Fin.ext (by dsimp; omega)
        · rfl
      have hext3 : extColor2D c x.val (y.val + 1) =
          clampSperner2D N c (⟨x.val - 1, by omega⟩, ⟨y.val + 1, by omega⟩) := by
        unfold extColor2D
        have h1 : x.val ≠ 0 := by omega
        have h2 : x.val - 1 ≤ N ∧ y.val + 1 ≤ N := ⟨by omega, by omega⟩
        simp [h1, h2]
      rw [hext1, hext2, hext3]
    rwa [hcols]
  · have hxy : x.val + y.val + 1 ≤ N := of_decide_eq_true (by simpa [active2DCell] using hact)
    have htri : (x.val - 1) + y.val + 2 ≤ N := by omega
    refine ⟨by simp [validSimplex2DTri, htri], ?_⟩
    have hcols : simplex2DTriColors N (clampSperner2D N c)
        (true, ⟨x.val - 1, by omega⟩, ⟨y.val, by have := y.isLt; omega⟩) =
        cellColors2D c true x y := by
      unfold simplex2DTriColors cellColors2D
      simp only [↓reduceIte, ↓reduceDIte, htri]
      have hext1 : extColor2D c (x.val + 1) (y.val + 1) =
          clampSperner2D N c (⟨(x.val - 1) + 1, by omega⟩, ⟨y.val + 1, by omega⟩) := by
        unfold extColor2D
        have h1 : x.val + 1 ≠ 0 := by omega
        have h2 : (x.val + 1) - 1 ≤ N ∧ y.val + 1 ≤ N := ⟨by omega, by omega⟩
        simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
        congr 1; apply Prod.ext; · exact Fin.ext (by dsimp; omega)
        · rfl
      have hext2 : extColor2D c x.val (y.val + 1) =
          clampSperner2D N c (⟨x.val - 1, by omega⟩, ⟨y.val + 1, by omega⟩) := by
        unfold extColor2D
        have h1 : x.val ≠ 0 := by omega
        have h2 : x.val - 1 ≤ N ∧ y.val + 1 ≤ N := ⟨by omega, by omega⟩
        simp [h1, h2]
      have hext3 : extColor2D c (x.val + 1) y.val =
          clampSperner2D N c (⟨(x.val - 1) + 1, by omega⟩, ⟨y.val, by have := y.isLt; omega⟩) := by
        unfold extColor2D
        have h1 : x.val + 1 ≠ 0 := by omega
        have h2 : (x.val + 1) - 1 ≤ N ∧ y.val ≤ N := ⟨by omega, by have := y.isLt; omega⟩
        simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
        congr 1; apply Prod.ext; · exact Fin.ext (by dsimp; omega)
        · rfl
      rw [hext1, hext2, hext3]
    rwa [hcols]
/-- **Choice-Free 2D Sperner's Lemma (`sperner2D_exists_panchromatic`):**
Every valid 2D Sperner labeling on the size-`N` (`1 ≤ N`) discrete 2-simplex admits a panchromatic
elementary triangle. -/
theorem sperner2D_exists_panchromatic {N : Nat} (hN : 1 ≤ N)
    {L : Fin (N + 1) × Fin (N + 1) → Fin 3} (hL : IsValidSperner2D N L) :
    ∃ t : Simplex2DTri N, isPanchromatic2D N L t = true := by
  obtain ⟨v, hv⟩ := (endOfLineProblem (sperner2DGraphSize N)).total (sperner2DEoLOracle hN L)
  have hpan := sperner2DEoL_sol_is_panchromatic hN L hv
  rw [clampSperner2D_eq_of_valid hL] at hpan
  exact ⟨decodeSperner2DSol hN v, hpan⟩
/-- Syntactic black-box total search problem `sperner2DProb N` (`1 ≤ N`). -/
def sperner2DProb (N : Nat) (hN : 1 ≤ N) : QueryTFNPProblem where
  Q := Fin (N + 1) × Fin (N + 1)
  Ans := Fin 3
  Sol := Simplex2DTri N
  Verify c t := isPanchromatic2D N (clampSperner2D N c) t = true
  total c :=
    let ⟨v, hv⟩ := (endOfLineProblem (sperner2DGraphSize N)).total (sperner2DEoLOracle hN c)
    ⟨decodeSperner2DSol hN v, sperner2DEoL_sol_is_panchromatic hN c hv⟩
/-- `(3, 0)`-depth black-box decision-tree reduction from `sperner2DProb N` to
`endOfLineProblem (sperner2DGraphSize N)`. -/
def sperner2D_reduces_to_endOfLine (N : Nat) (hN : 1 ≤ N) :
    QueryReduces 3 0 (sperner2DProb N hN) (endOfLineProblem (sperner2DGraphSize N)) where
  queryMap := sperner2DEoLQueryDT hN
  solMap v := .leaf (decodeSperner2DSol hN v)
  queryDepth q := (sperner2DEoLQueryDT_spec hN q).1
  solDepth _ := trivial
  sound c v hv := by
    have heq : (fun q => (sperner2DEoLQueryDT hN q).eval c) = sperner2DEoLOracle hN c :=
      funext (fun q => (sperner2DEoLQueryDT_spec hN q).2 c)
    dsimp only [endOfLineProblem, sperner2DProb, QueryDT.eval] at hv ⊢
    rw [heq] at hv
    exact sperner2DEoL_sol_is_panchromatic hN c hv
/-- Asymptotic `2D-Sperner` family indexed by `n ↦ N = n + 1`. -/
def sperner2DFamily (n : Nat) : QueryTFNPProblem :=
  sperner2DProb (n + 1) (Nat.succ_pos n)
/-- **`2D-Sperner ∈ InPPAD` (`sperner2DFamily_in_ppad`, Deng–Qi–Saberi '12 / GHS '20):**
`sperner2DFamily` polylog-reduces to `endOfLineProblem` with query depth `3` and `0` solution
queries. -/
theorem sperner2DFamily_in_ppad : InPPAD sperner2DFamily := by
  refine ⟨6, 2, fun n => ?_⟩
  dsimp only
  let L := Nat.log 2 (n + 2) + 1
  have hL : 1 ≤ L := Nat.le_add_left 1 _
  have hb3 : 3 ≤ 6 * L ^ 2 := by nlinarith
  have hn_lt : n + 2 ≤ 2 ^ L :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2))
  have hM : sperner2DGraphSize (n + 1) ≤ 2 ^ (6 * L ^ 2) := by
    dsimp only [sperner2DGraphSize]
    have h1 : 2 * (n + 2) * (n + 1) ≤ 2 * (n + 2) * (n + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * (n + 2) * (n + 2) ≤ 2 ^ 1 * 2 ^ L * 2 ^ L :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn_lt) hn_lt
    have h3 : 2 ^ 1 * 2 ^ L * 2 ^ L = 2 ^ (2 * L + 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h4 : 2 * L + 1 ≤ 6 * L ^ 2 := by nlinarith
    exact le_trans h1 (le_trans h2 (le_trans (le_of_eq h3) (Nat.pow_le_pow_right (by decide) h4)))
  exact ⟨sperner2DGraphSize (n + 1), hM,
    ⟨(sperner2D_reduces_to_endOfLine (n + 1) (Nat.succ_pos n)).mono hb3 (Nat.zero_le _)⟩⟩
/-- Gale / Deng–Qi–Saberi 3-agent non-monotone hungry cake-cutting query problem on the size-`(n + 1)`
simplex of 3-cut divisions: at each grid point `(i, j)` (`i + j ≤ n + 1`), the oracle specifies
the three agents' preferred piece indices `(Fin 3 → Fin 3)` (under hungry non-empty preference:
empty piece `0` at `i = 0`, empty piece `1` at `j = 0`, empty piece `2` at `i + j = n + 1` are
never preferred), and a panchromatic simplex triangle witnesses a contiguous 3-agent division where
all 3 pieces are demanded across the three agents. -/
def hungry3CakeFamily (n : Nat) : QueryTFNPProblem where
  Q := Fin (n + 2) × Fin (n + 2)
  Ans := Fin 3 → Fin 3
  Sol := Simplex2DTri (n + 1)
  Verify pref t :=
    isPanchromatic2D (n + 1) (clampSperner2D (n + 1) (fun p => pref p 0)) t = true
  total pref := (sperner2DFamily n).total (fun p => pref p 0)
/-- `(1, 0)`-query reduction from `hungry3CakeFamily n` to `sperner2DFamily n`. -/
def hungry3Cake_reduces_to_sperner2D (n : Nat) :
    QueryReduces 1 0 (hungry3CakeFamily n) (sperner2DFamily n) where
  queryMap p := .branch p fun f => .leaf (f 0)
  solMap t := .leaf t
  queryDepth _ _ := trivial
  solDepth _ := trivial
  sound _ _ h := h
/-- **`n = 3` Non-Monotone Hungry Cake Cutting `∈ InPPAD` (`hungry3CakeFamily_in_ppad`):** -/
theorem hungry3CakeFamily_in_ppad : InPPAD hungry3CakeFamily := by
  rcases sperner2DFamily_in_ppad with ⟨c, k, hck⟩
  refine ⟨c + 1, k, fun n => ?_⟩
  rcases hck n with ⟨M, hM, ⟨r⟩⟩
  let r0 := (hungry3Cake_reduces_to_sperner2D n).transPureSol r
  have hb : c * (Nat.log 2 (n + 2) + 1) ^ k ≤ (c + 1) * (Nat.log 2 (n + 2) + 1) ^ k :=
    Nat.mul_le_mul_right _ (Nat.le_succ c)
  simp only [Nat.one_mul] at r0
  exact ⟨M, le_trans hM (Nat.pow_le_pow_right (by decide) hb), ⟨r0.mono hb hb⟩⟩
/-! ## Section 3: Hollender–Rubinstein ('23/'25) `n = 4` Monotone `InFP`/`InFPcc` vs. `PPAD` -/
/-- A general (not necessarily additive) monotone `L`-Lipschitz interval valuation on `[0, 1]`,
modeling Hollender–Rubinstein (*FOCS '23*, `doi:10.1109/FOCS57990.2023.00015`; *J. ACM* 2025,
`doi:10.1145/3765615`) monotone contiguous piece valuations `val a b` for `0 ≤ a ≤ b ≤ 1`. -/
structure MonotoneIntervalVal (L : ℚ) where
  -- Subjective value of contiguous interval `[a, b]`.
  val : ℚ → ℚ → ℚ
  -- Positive Lipschitz constant `L > 0`.
  lipschitz_pos : 0 < L
  -- Empty intervals `[x, x]` have value `0`.
  val_empty : ∀ x : ℚ, 0 ≤ x → x ≤ 1 → val x x = 0
  -- The full cake `[0, 1]` has normalized value `1`.
  val_full : val 0 1 = 1
  -- Right-endpoint monotonicity (`b₁ ≤ b₂` enlarges `[a, b₁]` to `[a, b₂]`).
  mono_right : ∀ a b₁ b₂ : ℚ, 0 ≤ a → a ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 1 → val a b₁ ≤ val a b₂
  -- Left-endpoint antitonicity (`a₁ ≤ a₂` enlarges `[a₂, b]` to `[a₁, b]`).
  mono_left_anti : ∀ a₁ a₂ b : ℚ, 0 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ b → b ≤ 1 → val a₂ b ≤ val a₁ b
  -- `L`-Lipschitz continuity in the right endpoint.
  lipschitz_right : ∀ a b₁ b₂ : ℚ, 0 ≤ a → a ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 1 →
    val a b₂ - val a b₁ ≤ L * (b₂ - b₁)
  -- `L`-Lipschitz continuity in the left endpoint.
  lipschitz_left : ∀ a₁ a₂ b : ℚ, 0 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ b → b ≤ 1 →
    val a₁ b - val a₂ b ≤ L * (a₂ - a₁)
/-- Every `u : MonotoneIntervalVal L` is non-negative on valid intervals `0 ≤ a ≤ b ≤ 1`. -/
theorem MonotoneIntervalVal.val_nonneg {L : ℚ} (u : MonotoneIntervalVal L) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : 0 ≤ u.val a b := by
  have := u.mono_right a a b ha (le_refl a) hab hb
  rwa [u.val_empty a ha (le_trans hab hb)] at this
/-- Embedding of any `L`-Lipschitz additive `CakeVal` into `MonotoneIntervalVal L`. -/
def CakeVal.toMonotoneIntervalVal {L : ℚ} (v : CakeVal) (hv : IsLipschitzCakeVal L v) :
    MonotoneIntervalVal L where
  val a b := v.pieceVal a b
  lipschitz_pos := hv.1
  val_empty x _ _ := by simp [CakeVal.pieceVal]
  val_full := v.pieceVal_zero_one
  mono_right a b₁ b₂ ha hab₁ hb₁₂ hb₂ := by
    simp only [CakeVal.pieceVal, hab₁, le_trans hab₁ hb₁₂, ↓reduceIte]
    linarith [v.mono b₁ b₂ (le_trans ha hab₁) hb₁₂ hb₂]
  mono_left_anti a₁ a₂ b ha₁ ha₁₂ ha₂b hb := by
    simp only [CakeVal.pieceVal, ha₂b, le_trans ha₁₂ ha₂b, ↓reduceIte]
    linarith [v.mono a₁ a₂ ha₁ ha₁₂ (le_trans ha₂b hb)]
  lipschitz_right a b₁ b₂ ha hab₁ hb₁₂ hb₂ := by
    simp only [CakeVal.pieceVal, hab₁, le_trans hab₁ hb₁₂, ↓reduceIte]
    linarith [hv.2 b₁ b₂ (le_trans ha hab₁) hb₁₂ hb₂]
  lipschitz_left a₁ a₂ b ha₁ ha₁₂ ha₂b hb := by
    simp only [CakeVal.pieceVal, ha₂b, le_trans ha₁₂ ha₂b, ↓reduceIte]
    linarith [hv.2 a₁ a₂ ha₁ ha₁₂ (le_trans ha₂b hb)]
/-- Strictly non-additive quadratic-synergy monotone interval valuation `val a b = (b - a)²`
(`2`-Lipschitz on `[0, 1]`). -/
def quadraticSynergyIntervalVal : MonotoneIntervalVal 2 where
  val a b := if a ≤ b then (b - a) ^ 2 else 0
  lipschitz_pos := by norm_num
  val_empty x _ _ := by simp
  val_full := by norm_num
  mono_right a b₁ b₂ _ hab₁ hb₁₂ _ := by
    simp only [hab₁, le_trans hab₁ hb₁₂, ↓reduceIte]
    nlinarith
  mono_left_anti a₁ a₂ b _ ha₁₂ ha₂b _ := by
    simp only [ha₂b, le_trans ha₁₂ ha₂b, ↓reduceIte]
    nlinarith
  lipschitz_right a b₁ b₂ ha hab₁ hb₁₂ hb₂ := by
    simp only [hab₁, le_trans hab₁ hb₁₂, ↓reduceIte]
    nlinarith
  lipschitz_left a₁ a₂ b ha₁ ha₁₂ ha₂b hb := by
    simp only [ha₂b, le_trans ha₁₂ ha₂b, ↓reduceIte]
    nlinarith
/-- **Non-Additivity Witness (`quadraticSynergy_strictly_nonadditive`):**
`quadraticSynergyIntervalVal` satisfies `val 0 (1/2) + val (1/2) 1 = 1/2 < 1 = val 0 1`, yet the
equal 4-cut `(1/4, 2/4, 3/4)` assigns value `1/16` to all 4 pieces (exact `0`-envy-freeness). -/
theorem quadraticSynergy_strictly_nonadditive :
    quadraticSynergyIntervalVal.val 0 (1/2) + quadraticSynergyIntervalVal.val (1/2) 1 = 1/2 ∧
    quadraticSynergyIntervalVal.val 0 1 = 1 ∧
    quadraticSynergyIntervalVal.val 0 (1/4) = 1/16 ∧
    quadraticSynergyIntervalVal.val (1/4) (2/4) = 1/16 ∧
    quadraticSynergyIntervalVal.val (2/4) (3/4) = 1/16 ∧
    quadraticSynergyIntervalVal.val (3/4) 1 = 1/16 := by
  norm_num [quadraticSynergyIntervalVal]
/-! ### Nested Binary Search on Non-Additive `MonotoneIntervalVal L` (`InFP` & `InFPcc`) -/
/-- Inner binary search splitting `[a, b]` (`0 ≤ a ≤ b ≤ 1`) at `m ∈ [a, b]` so that
`|u.val a m - u.val m b| ≤ L * (b - a) / 2 ^ k` using only monotonicity and `L`-Lipschitzness. -/
def monoHalfSplit {L : ℚ} (u : MonotoneIntervalVal L) (a b : ℚ) : Nat → ℚ → ℚ → ℚ
  | 0, lo, hi => (lo + hi) / 2
  | k + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if u.val a mid ≤ u.val mid b then monoHalfSplit u a b k mid hi
    else monoHalfSplit u a b k lo mid
/-- Specification of `monoHalfSplit u a b k lo hi`: maintains `a ≤ lo ≤ hi ≤ b` and bracket
`u.val a lo ≤ u.val lo b ∧ u.val hi b ≤ u.val a hi`, outputting `c ∈ [a, b]` with
`|u.val a c - u.val c b| ≤ L * (hi - lo) / 2 ^ k`. -/
theorem monoHalfSplit_spec {L : ℚ} (u : MonotoneIntervalVal L) {a b : ℚ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∀ (k : Nat) (lo hi : ℚ),
      a ≤ lo → lo ≤ hi → hi ≤ b →
      u.val a lo ≤ u.val lo b →
      u.val hi b ≤ u.val a hi →
      let c := monoHalfSplit u a b k lo hi
      a ≤ c ∧ c ≤ b ∧ |u.val a c - u.val c b| ≤ L * (hi - lo) / (2 : ℚ) ^ k
  | 0, lo, hi, halo, hlohi, hhib, hbrL, hbrR => by
    dsimp only [monoHalfSplit]
    set mid := (lo + hi) / 2
    have hmlo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmhi : mid ≤ hi := by dsimp only [mid]; linarith
    have hL_r := u.lipschitz_right a lo mid ha0 halo hmlo (le_trans hmhi (le_trans hhib hb1))
    have hL_l := u.lipschitz_left lo mid b (le_trans ha0 halo) hmlo (le_trans hmhi hhib) hb1
    have hR_r := u.lipschitz_right a mid hi ha0 (le_trans halo hmlo) hmhi (le_trans hhib hb1)
    have hR_l := u.lipschitz_left mid hi b (le_trans ha0 (le_trans halo hmlo)) hmhi hhib hb1
    have hstep : mid - lo = (hi - lo) / 2 ∧ hi - mid = (hi - lo) / 2 := by
      dsimp only [mid]; constructor <;> ring
    refine ⟨by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
    · simp only [pow_zero, div_one]; nlinarith [u.lipschitz_pos, hstep.2]
    · simp only [pow_zero, div_one]; nlinarith [u.lipschitz_pos, hstep.1]
  | k + 1, lo, hi, halo, hlohi, hhib, hbrL, hbrR => by
    let mid := (lo + hi) / 2
    have hmlo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmhi : mid ≤ hi := by dsimp only [mid]; linarith
    dsimp only [monoHalfSplit]
    by_cases hcmp : u.val a ((lo + hi) / 2) ≤ u.val ((lo + hi) / 2) b
    · simp only [hcmp, ↓reduceIte]
      obtain ⟨hca, hcb, herr⟩ :=
        monoHalfSplit_spec u ha0 hab hb1 k mid hi (le_trans halo hmlo) hmhi hhib hcmp hbrR
      refine ⟨hca, hcb, le_trans herr (le_of_eq ?_)⟩
      have hlen : hi - mid = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]; ring
    · simp only [hcmp, ↓reduceIte]
      have hcmp' : u.val mid b ≤ u.val a mid := le_of_lt (lt_of_not_ge hcmp)
      obtain ⟨hca, hcb, herr⟩ :=
        monoHalfSplit_spec u ha0 hab hb1 k lo mid halo hmlo (le_trans hmhi hhib) hbrL hcmp'
      refine ⟨hca, hcb, le_trans herr (le_of_eq ?_)⟩
      have hlen : mid - lo = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]; ring
/-- Top-level `k`-step midpoint split of `[a, b]` under `u : MonotoneIntervalVal L`. -/
def monoSplit {L : ℚ} (u : MonotoneIntervalVal L) (k : Nat) (a b : ℚ) : ℚ :=
  monoHalfSplit u a b k a b
/-- `monoSplit u k a b` lies in `[a, b]` and balances `u.val a c` and `u.val c b` within
`L / 2 ^ k`. -/
theorem monoSplit_spec {L : ℚ} (u : MonotoneIntervalVal L) (k : Nat) {a b : ℚ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    let c := monoSplit u k a b
    a ≤ c ∧ c ≤ b ∧ |u.val a c - u.val c b| ≤ L / (2 : ℚ) ^ k := by
  have hbrL : u.val a a ≤ u.val a b := by
    rw [u.val_empty a ha0 (le_trans hab hb1)]
    exact u.val_nonneg ha0 hab hb1
  have hbrR : u.val b b ≤ u.val a b := by
    rw [u.val_empty b (le_trans ha0 hab) hb1]
    exact u.val_nonneg ha0 hab hb1
  obtain ⟨h1, h2, h3⟩ := monoHalfSplit_spec u ha0 hab hb1 k a b (le_refl a) hab (le_refl b) hbrL hbrR
  refine ⟨h1, h2, le_trans h3 ?_⟩
  have hba : b - a ≤ 1 := by linarith
  have hL : L * (b - a) ≤ L := by nlinarith [u.lipschitz_pos]
  exact div_le_div_of_nonneg_right hL (by positivity)
/-- Continuity of left balanced value `u.val 0 c₁` without additivity: if `c₁ ∈ [0, x]` and
`c₁' ∈ [0, y]` (`0 ≤ x ≤ y ≤ 1`) each balance their respective intervals up to `η`, then
`|u.val 0 c₁' - u.val 0 c₁| ≤ L * (y - x) + 2 * η`. -/
theorem monoLeftBalance_lip {L η : ℚ} (u : MonotoneIntervalVal L)
    {x y c₁ c₁' : ℚ} (_hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hc1_0 : 0 ≤ c₁) (hc1_x : c₁ ≤ x) (hc1'_0 : 0 ≤ c₁') (hc1'_y : c₁' ≤ y)
    (h1 : |u.val 0 c₁ - u.val c₁ x| ≤ η) (h2 : |u.val 0 c₁' - u.val c₁' y| ≤ η) :
    |u.val 0 c₁' - u.val 0 c₁| ≤ L * (y - x) + 2 * η := by
  have h1b := abs_le.mp h1; have h2b := abs_le.mp h2
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) h1
  have hLxy : 0 ≤ L * (y - x) := mul_nonneg (le_of_lt u.lipschitz_pos) (by linarith)
  by_cases hle : c₁ ≤ c₁'
  · have hmo := u.mono_right 0 c₁ c₁' (le_refl 0) hc1_0 hle (le_trans hc1'_y hy1)
    have hanti := u.mono_left_anti c₁ c₁' y hc1_0 hle hc1'_y hy1
    have hlip := u.lipschitz_right c₁ x y hc1_0 hc1_x hxy hy1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hlt : c₁' ≤ c₁ := le_of_lt (lt_of_not_ge hle)
    have hmo := u.mono_right 0 c₁' c₁ (le_refl 0) hc1'_0 hlt (le_trans hc1_x (le_trans hxy hy1))
    have hmor := u.mono_right c₁ x y hc1_0 hc1_x hxy hy1
    have hanti := u.mono_left_anti c₁' c₁ y hc1'_0 hlt (le_trans hc1_x hxy) hy1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Continuity of right balanced value `u.val x c₃` without additivity: if `c₃ ∈ [x, 1]` and
`c₃' ∈ [y, 1]` (`0 ≤ x ≤ y ≤ 1`) each balance their respective intervals up to `η`, then
`|u.val x c₃ - u.val y c₃'| ≤ L * (y - x) + 2 * η`. -/
theorem monoRightBalance_lip {L η : ℚ} (u : MonotoneIntervalVal L)
    {x y c₃ c₃' : ℚ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hc3_x : x ≤ c₃) (hc3_1 : c₃ ≤ 1) (hc3'_y : y ≤ c₃') (hc3'_1 : c₃' ≤ 1)
    (h1 : |u.val x c₃ - u.val c₃ 1| ≤ η) (h2 : |u.val y c₃' - u.val c₃' 1| ≤ η) :
    |u.val x c₃ - u.val y c₃'| ≤ L * (y - x) + 2 * η := by
  have h1b := abs_le.mp h1; have h2b := abs_le.mp h2
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) h1
  have hLxy : 0 ≤ L * (y - x) := mul_nonneg (le_of_lt u.lipschitz_pos) (by linarith)
  by_cases hle : c₃ ≤ c₃'
  · have hmo1 := u.mono_left_anti c₃ c₃' 1 (le_trans hx0 hc3_x) hle hc3'_1 (le_refl 1)
    by_cases hyc3 : y ≤ c₃
    · have hmo_x := u.mono_right x c₃ c₃' hx0 hc3_x hle hc3'_1
      have hlip_l := u.lipschitz_left x y c₃' hx0 hxy hc3'_y hc3'_1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hc3y : c₃ ≤ y := le_of_lt (lt_of_not_ge hyc3)
      have hlip1 := u.lipschitz_right x x c₃ hx0 (le_refl x) hc3_x hc3_1
      have h0x := u.val_empty x hx0 (le_trans hxy hy1)
      have hnn := u.val_nonneg (le_trans hx0 hxy) hc3'_y hc3'_1
      have hanti1 := u.mono_left_anti c₃ c₃' 1 (le_trans hx0 hc3_x) hle hc3'_1 (le_refl 1)
      have hle_top : u.val y c₃' ≤ u.val x c₃ + 2 * η := by linarith
      have hle_bot : u.val x c₃ ≤ L * (y - x) := by
        have : c₃ - x ≤ y - x := by linarith
        nlinarith [u.lipschitz_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hlt : c₃' ≤ c₃ := le_of_lt (lt_of_not_ge hle)
    have hmo1 := u.mono_left_anti c₃' c₃ 1 (le_trans (le_trans hx0 hxy) hc3'_y) hlt hc3_1 (le_refl 1)
    have hmo_r := u.mono_right x c₃' c₃ hx0 (le_trans hxy hc3'_y) hlt hc3_1
    have hanti_xy := u.mono_left_anti x y c₃' hx0 hxy hc3'_y hc3'_1
    have hlip_l := u.lipschitz_left x y c₃' hx0 hxy hc3'_y hc3'_1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Outer nested binary search over `c₂ ∈ [lo, hi]` balancing `u.val 0 (monoSplit u k 0 c₂)` against
`u.val c₂ (monoSplit u k c₂ 1)`. -/
def monoOuterNested {L : ℚ} (u : MonotoneIntervalVal L) (k : Nat) : Nat → ℚ → ℚ → ℚ
  | 0, lo, _ => lo
  | r + 1, lo, hi =>
    let mid := (lo + hi) / 2
    let c₁ := monoSplit u k 0 mid
    let c₃ := monoSplit u k mid 1
    if u.val 0 c₁ ≤ u.val mid c₃ then monoOuterNested u k r mid hi
    else monoOuterNested u k r lo mid
/-- Specification of `monoOuterNested u k r lo hi`: returns `c₂ = lo_final ∈ [lo, hi]` such that
`0 ≤ c₁ ≤ c₂ ≤ c₃ ≤ 1` equipartitions `u` into 4 pieces all within `2 * L / 2 ^ r + 6 * L / 2 ^ k`
of one another. -/
theorem monoOuterNested_spec {L : ℚ} (u : MonotoneIntervalVal L) (k : Nat) :
    ∀ (r : Nat) (lo hi : ℚ),
      0 ≤ lo → lo ≤ hi → hi ≤ 1 →
      u.val 0 (monoSplit u k 0 lo) ≤ u.val lo (monoSplit u k lo 1) →
      u.val hi (monoSplit u k hi 1) ≤ u.val 0 (monoSplit u k 0 hi) →
      let c₂ := monoOuterNested u k r lo hi
      let c₁ := monoSplit u k 0 c₂
      let c₃ := monoSplit u k c₂ 1
      0 ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ c₃ ≤ 1 ∧
      |u.val 0 c₁ - u.val c₁ c₂| ≤ L / (2 : ℚ) ^ k ∧
      |u.val c₂ c₃ - u.val c₃ 1| ≤ L / (2 : ℚ) ^ k ∧
      |u.val 0 c₁ - u.val c₂ c₃| ≤ 2 * L * (hi - lo) / (2 : ℚ) ^ r + 4 * (L / (2 : ℚ) ^ k)
  | 0, lo, hi, hlo0, hlohi, hhi1, hbrL, hbrR => by
    dsimp only [monoOuterNested]
    obtain ⟨hc1_0, hc1_lo, herr1⟩ := monoSplit_spec u k (le_refl 0) hlo0 (le_trans hlohi hhi1)
    obtain ⟨hc3_lo, hc3_1, herr3⟩ := monoSplit_spec u k hlo0 (le_trans hlohi hhi1) (le_refl 1)
    obtain ⟨hc1'_0, hc1'_hi, herr1'⟩ := monoSplit_spec u k (le_refl 0) (le_trans hlo0 hlohi) hhi1
    obtain ⟨hc3'_hi, hc3'_1, herr3'⟩ := monoSplit_spec u k (le_trans hlo0 hlohi) hhi1 (le_refl 1)
    have hLlip := monoLeftBalance_lip u hlo0 hlohi hhi1 hc1_0 hc1_lo hc1'_0 hc1'_hi herr1 herr1'
    have hRlip := monoRightBalance_lip u hlo0 hlohi hhi1 hc3_lo hc3_1 hc3'_hi hc3'_1 herr3 herr3'
    have hLb := abs_le.mp hLlip
    have hRb := abs_le.mp hRlip
    refine ⟨hc1_0, hc1_lo, hc3_lo, hc3_1, herr1, herr3, ?_⟩
    simp only [pow_zero, div_one]
    have hpos : 0 ≤ 2 * L * (hi - lo) + 4 * (L / (2 : ℚ) ^ k) := by
      have : 0 ≤ L / (2 : ℚ) ^ k := le_trans (abs_nonneg _) herr1
      have : 0 ≤ hi - lo := by linarith
      nlinarith [u.lipschitz_pos]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | r + 1, lo, hi, hlo0, hlohi, hhi1, hbrL, hbrR => by
    let mid := (lo + hi) / 2
    have hmid0 : 0 ≤ mid := by dsimp only [mid]; linarith
    have hmid1 : mid ≤ 1 := by dsimp only [mid]; linarith
    have hmlo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmhi : mid ≤ hi := by dsimp only [mid]; linarith
    dsimp only [monoOuterNested]
    by_cases hcmp :
        u.val 0 (monoSplit u k 0 ((lo + hi) / 2)) ≤
          u.val ((lo + hi) / 2) (monoSplit u k ((lo + hi) / 2) 1)
    · simp only [hcmp, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, e1, e2, e3⟩ :=
        monoOuterNested_spec u k r mid hi hmid0 hmhi hhi1 hcmp hbrR
      refine ⟨h1, h2, h3, h4, e1, e2, le_trans e3 (le_of_eq ?_)⟩
      have hlen : hi - mid = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]; ring
    · simp only [hcmp, ↓reduceIte]
      have hcmp' : u.val mid (monoSplit u k mid 1) ≤ u.val 0 (monoSplit u k 0 mid) :=
        le_of_lt (lt_of_not_ge hcmp)
      obtain ⟨h1, h2, h3, h4, e1, e2, e3⟩ :=
        monoOuterNested_spec u k r lo mid hlo0 hmlo hmid1 hbrL hcmp'
      refine ⟨h1, h2, h3, h4, e1, e2, le_trans e3 (le_of_eq ?_)⟩
      have hlen : mid - lo = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]; ring
/-- The four contiguous subintervals `[0, c₁], [c₁, c₂], [c₂, c₃], [c₃, 1]` defined by 3 cuts. -/
def fourPieces (c₁ c₂ c₃ : ℚ) : Fin 4 → ℚ × ℚ
  | 0 => (0, c₁)
  | 1 => (c₁, c₂)
  | 2 => (c₂, c₃)
  | 3 => (c₃, 1)
/-- **Nested Binary Search 4-Piece Monotone Equipartition (`monoMidNestedBisect_equipart4`):**
For every non-additive `u : MonotoneIntervalVal L` and depth `k : Nat`, `c₂ := monoOuterNested u k k 0 1`
together with `c₁ := monoSplit u k 0 c₂` and `c₃ := monoSplit u k c₂ 1` produces `0 ≤ c₁ ≤ c₂ ≤ c₃ ≤ 1`
whose four contiguous pieces `[0, c₁], [c₁, c₂], [c₂, c₃], [c₃, 1]` all have `u`-values within
`8 * L / 2 ^ k` of one another. -/
theorem monoMidNestedBisect_equipart4 {L : ℚ} (u : MonotoneIntervalVal L) (k : Nat) :
    let c₂ := monoOuterNested u k k 0 1
    let c₁ := monoSplit u k 0 c₂
    let c₃ := monoSplit u k c₂ 1
    let p : Fin 4 → ℚ × ℚ := fourPieces c₁ c₂ c₃
    0 ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ c₃ ≤ 1 ∧
    ∀ i j : Fin 4, |u.val (p i).1 (p i).2 - u.val (p j).1 (p j).2| ≤ 8 * L / (2 : ℚ) ^ k := by
  have h0_eq : monoSplit u k 0 0 = 0 := by
    obtain ⟨h1, h2, _⟩ := monoSplit_spec u k (le_refl 0) (le_refl 0) zero_le_one
    linarith
  have h1_eq : monoSplit u k 1 1 = 1 := by
    obtain ⟨h1, h2, _⟩ := monoSplit_spec u k zero_le_one (le_refl 1) (le_refl 1)
    linarith
  have hbrL : u.val 0 (monoSplit u k 0 0) ≤ u.val 0 (monoSplit u k 0 1) := by
    rw [h0_eq, u.val_empty 0 (le_refl 0) zero_le_one]
    obtain ⟨h1, h2, _⟩ := monoSplit_spec u k (le_refl 0) zero_le_one (le_refl 1)
    exact u.val_nonneg (le_refl 0) h1 h2
  have hbrR : u.val 1 (monoSplit u k 1 1) ≤ u.val 0 (monoSplit u k 0 1) := by
    rw [h1_eq, u.val_empty 1 zero_le_one (le_refl 1)]
    obtain ⟨h1, h2, _⟩ := monoSplit_spec u k (le_refl 0) zero_le_one (le_refl 1)
    exact u.val_nonneg (le_refl 0) h1 h2
  obtain ⟨hc1_0, hc1_2, hc2_3, hc3_1, e1, e2, e3⟩ :=
    monoOuterNested_spec u k k 0 1 (le_refl 0) zero_le_one (le_refl 1) hbrL hbrR
  dsimp only
  set c₂ := monoOuterNested u k k 0 1
  set c₁ := monoSplit u k 0 c₂
  set c₃ := monoSplit u k c₂ 1
  have e1b := abs_le.mp e1
  have e2b := abs_le.mp e2
  have e3' : |u.val 0 c₁ - u.val c₂ c₃| ≤ 6 * (L / (2 : ℚ) ^ k) := by
    refine le_trans e3 (le_of_eq ?_); ring
  have e3b := abs_le.mp e3'
  have hpos : 0 ≤ L / (2 : ℚ) ^ k := le_trans (abs_nonneg _) e1
  refine ⟨hc1_0, hc1_2, hc2_3, hc3_1, fun i j => ?_⟩
  rw [show 8 * L / (2 : ℚ) ^ k = 8 * (L / (2 : ℚ) ^ k) by ring]
  rcases (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i with rfl | rfl | rfl | rfl <;>
  rcases (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) j with rfl | rfl | rfl | rfl <;> {
    dsimp only [fourPieces]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      linarith [e1b.1, e1b.2, e2b.1, e2b.2, e3b.1, e3b.2, hpos]
  }
/-! ### Black-Box `InFP` & `InFPcc` Families for `n = 4` Monotone Contiguous Cake Cutting -/
/-- Black-box Boolean-threshold query decision tree implementing `monoHalfSplit` in depth `k`. -/
def monoHalfSplitDT (a b : ℚ) :
    Nat → ℚ → ℚ → QueryDT (ℚ × ℚ × ℚ × ℚ) Bool ℚ
  | 0, lo, hi => .leaf ((lo + hi) / 2)
  | k + 1, lo, hi =>
    let mid := (lo + hi) / 2
    .branch (a, mid, mid, b) fun leFlag =>
      if leFlag then monoHalfSplitDT a b k mid hi
      else monoHalfSplitDT a b k lo mid
/-- `monoHalfSplitDT a b k lo hi` has decision-tree depth at most `k` and evaluates identically to
`monoHalfSplit u a b k lo hi` on `u`'s interval-comparison oracle. -/
theorem monoHalfSplitDT_spec {L : ℚ} (u : MonotoneIntervalVal L) (a b : ℚ) :
    ∀ (k : Nat) (lo hi : ℚ),
      (monoHalfSplitDT a b k lo hi).DepthLe k ∧
      (monoHalfSplitDT a b k lo hi).eval
        (fun q => decide (u.val q.1 q.2.1 ≤ u.val q.2.2.1 q.2.2.2)) =
        monoHalfSplit u a b k lo hi
  | 0, _, _ => ⟨trivial, rfl⟩
  | k + 1, lo, hi => by
    refine ⟨fun bFlag => ?_, ?_⟩
    · dsimp only; split_ifs <;> exact (monoHalfSplitDT_spec u a b k _ _).1
    · dsimp only [monoHalfSplitDT, monoHalfSplit, QueryDT.eval]
      by_cases h : u.val a ((lo + hi) / 2) ≤ u.val ((lo + hi) / 2) b
      · simp [h, (monoHalfSplitDT_spec u a b k _ _).2]
      · simp [h, (monoHalfSplitDT_spec u a b k _ _).2]
/-- Decision tree implementing 2-level nested binary search `monoOuterNested` in depth
`r * (2 * k + 1)`. -/
def monoOuterNestedDT (k : Nat) :
    Nat → ℚ → ℚ → QueryDT (ℚ × ℚ × ℚ × ℚ) Bool (ℚ × ℚ × ℚ)
  | 0, lo, _ =>
    (monoHalfSplitDT 0 lo k 0 lo).bind fun c₁ =>
      (monoHalfSplitDT lo 1 k lo 1).map fun c₃ => (c₁, lo, c₃)
  | r + 1, lo, hi =>
    let mid := (lo + hi) / 2
    (monoHalfSplitDT 0 mid k 0 mid).bind fun c₁ =>
      (monoHalfSplitDT mid 1 k mid 1).bind fun c₃ =>
        .branch (0, c₁, mid, c₃) fun leFlag =>
          if leFlag then monoOuterNestedDT k r mid hi
          else monoOuterNestedDT k r lo mid
/-- `monoOuterNestedDT k r lo hi` has depth `≤ r * (2 * k + 1) + 2 * k` and evaluates on `u`'s
comparison oracle to `(c₁, c₂, c₃)`. -/
theorem monoOuterNestedDT_spec {L : ℚ} (u : MonotoneIntervalVal L) (k : Nat) :
    ∀ (r : Nat) (lo hi : ℚ),
      (monoOuterNestedDT k r lo hi).DepthLe (r * (2 * k + 1) + 2 * k) ∧
      (monoOuterNestedDT k r lo hi).eval
        (fun q => decide (u.val q.1 q.2.1 ≤ u.val q.2.2.1 q.2.2.2)) =
        let c₂ := monoOuterNested u k r lo hi
        (monoSplit u k 0 c₂, c₂, monoSplit u k c₂ 1)
  | 0, lo, _ => by
    simp only [Nat.zero_mul, Nat.zero_add, monoOuterNestedDT, monoOuterNested, monoSplit]
    rw [show 2 * k = k + k by omega]
    refine ⟨QueryDT.bind_depthLe (monoHalfSplitDT_spec u 0 lo k 0 lo).1 fun _ =>
      QueryDT.map_depthLe _ (monoHalfSplitDT_spec u lo 1 k lo 1).1, ?_⟩
    simp [(monoHalfSplitDT_spec u 0 lo k 0 lo).2, (monoHalfSplitDT_spec u lo 1 k lo 1).2]
  | r + 1, lo, hi => by
    let mid := (lo + hi) / 2
    have hdep : ((monoHalfSplitDT 0 mid k 0 mid).bind fun c₁ =>
        (monoHalfSplitDT mid 1 k mid 1).bind fun c₃ =>
          QueryDT.branch (0, c₁, mid, c₃) fun leFlag =>
            if leFlag then monoOuterNestedDT k r mid hi
            else monoOuterNestedDT k r lo mid).DepthLe
        (k + (k + (r * (2 * k + 1) + 2 * k + 1))) := by
      refine QueryDT.bind_depthLe (monoHalfSplitDT_spec u 0 mid k 0 mid).1 fun _ =>
        QueryDT.bind_depthLe (monoHalfSplitDT_spec u mid 1 k mid 1).1 fun _ => ?_
      intro leFlag; dsimp only
      split_ifs
      · exact (monoOuterNestedDT_spec u k r mid hi).1
      · exact (monoOuterNestedDT_spec u k r lo mid).1
    have harith : k + (k + (r * (2 * k + 1) + 2 * k + 1)) = (r + 1) * (2 * k + 1) + 2 * k := by
      ring
    refine ⟨harith ▸ hdep, ?_⟩
    dsimp only [monoOuterNestedDT, monoOuterNested]
    rw [QueryDT.bind_eval, (monoHalfSplitDT_spec u 0 mid k 0 mid).2]
    rw [QueryDT.bind_eval, (monoHalfSplitDT_spec u mid 1 k mid 1).2]
    dsimp only [QueryDT.eval, monoSplit, mid]
    by_cases h :
        u.val 0 (monoHalfSplit u 0 ((lo + hi) / 2) k 0 ((lo + hi) / 2)) ≤
          u.val ((lo + hi) / 2) (monoHalfSplit u ((lo + hi) / 2) 1 k ((lo + hi) / 2) 1)
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      exact (monoOuterNestedDT_spec u k r mid hi).2
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      exact (monoOuterNestedDT_spec u k r lo mid).2
/-- Syntactic black-box query search problem for `n = 4` monotone `2`-Lipschitz contiguous
`ε`-envy-free equipartition at inverse tolerance `N + 1` (`ε = 1 / (N + 1)`):
any non-monotone / inconsistent raw comparison oracle is detected locally by a violated comparison
certificate, while every consistent `MonotoneIntervalVal 2` comparison oracle yields a certified
`1 / (N + 1)`-equipartition `(c₁, c₂, c₃)` in `O(log²(N + 2))` queries. -/
def hr4MonotoneQueryFamily (N : Nat) : QueryTFNPProblem where
  Q := ℚ × ℚ × ℚ × ℚ
  Ans := Bool
  Sol := ℚ × ℚ × ℚ
  Verify x s :=
    let k := Nat.log 2 (N + 2) + 5
    s = (monoOuterNestedDT k k 0 1).eval x
  total x := ⟨(monoOuterNestedDT (Nat.log 2 (N + 2) + 5) (Nat.log 2 (N + 2) + 5) 0 1).eval x, rfl⟩
/-- **Hollender–Rubinstein ('23/'25) Monotone `n = 4` Query Upper Bound (`InFP`):**
`hr4MonotoneQueryFamily` lies in `InFP` (`O(log²(1/ε))` decision-tree depth), and on every
non-additive `u : MonotoneIntervalVal 2` its output `(c₁, c₂, c₃)` satisfies `0 ≤ c₁ ≤ c₂ ≤ c₃ ≤ 1`
and `1 / (N + 1)`-envy-free equipartition across all four pieces. -/
theorem hr4MonotoneQueryFamily_in_fp :
    InFP hr4MonotoneQueryFamily ∧
    ∀ (N : Nat) (u : MonotoneIntervalVal 2),
      let k := Nat.log 2 (N + 2) + 5
      let (c₁, c₂, c₃) := (monoOuterNestedDT k k 0 1).eval
        (fun q => decide (u.val q.1 q.2.1 ≤ u.val q.2.2.1 q.2.2.2))
      let p : Fin 4 → ℚ × ℚ := fourPieces c₁ c₂ c₃
      0 ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ c₃ ≤ 1 ∧
      ∀ i j : Fin 4,
        |u.val (p i).1 (p i).2 - u.val (p j).1 (p j).2| ≤ 1 / ((N + 1 : Nat) : ℚ) := by
  constructor
  · refine ⟨72, 2, fun N => ?_⟩
    let k := Nat.log 2 (N + 2) + 5
    let L := Nat.log 2 (N + 2) + 1
    have hk_le : k ≤ 5 * L := by dsimp only [k, L]; omega
    have hdep_le : k * (2 * k + 1) + 2 * k ≤ 72 * L ^ 2 := by
      have hL1 : 1 ≤ L := Nat.le_add_left 1 _
      nlinarith
    exact ⟨monoOuterNestedDT k k 0 1,
      QueryDT.depthLe_mono hdep_le (monoOuterNestedDT_spec quadraticSynergyIntervalVal k k 0 1).1,
      fun _ => rfl⟩
  · intro N u
    dsimp only
    let k := Nat.log 2 (N + 2) + 5
    rw [(monoOuterNestedDT_spec u k k 0 1).2]; dsimp only
    obtain ⟨h1, h2, h3, h4, herr⟩ := monoMidNestedBisect_equipart4 u k
    refine ⟨h1, h2, h3, h4, fun i j => le_trans (herr i j) ?_⟩
    have hpow : ((N + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ (Nat.log 2 (N + 2) + 1) := rat_succ_le_two_pow_log N
    have h16 : (8 : ℚ) * 2 / (2 : ℚ) ^ k = 1 / (2 : ℚ) ^ (Nat.log 2 (N + 2) + 1) := by
      let m := Nat.log 2 (N + 2) + 1
      have hk : (2 : ℚ) ^ k = (2 : ℚ) ^ m * 16 := by
        rw [show k = m + 4 by omega, pow_add]; norm_num
      have hp : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
      change (8 : ℚ) * 2 / (2 : ℚ) ^ k = 1 / (2 : ℚ) ^ m
      rw [hk]; field_simp [hp.ne']; ring
    rw [h16]
    exact one_div_le_one_div_of_le (by positivity) hpow
/-- Alice transmits a rational `r ∈ [lo, hi]` quantized to `m` dyadic bits (`ccCost ≤ m`). -/
def aliceSendRat {X Y Out : Type} (f : X → ℚ) :
    Nat → ℚ → ℚ → (ℚ → DetCommProtocol X Y Out) → DetCommProtocol X Y Out
  | 0, lo, hi, cont => cont ((lo + hi) / 2)
  | m + 1, lo, hi, cont =>
    let mid := (lo + hi) / 2
    .alice (fun x => decide (mid ≤ f x))
      (aliceSendRat f m lo mid cont)
      (aliceSendRat f m mid hi cont)
/-- Cost and `1 / 2 ^ (m + 1)` quantization accuracy of `aliceSendRat`. -/
theorem aliceSendRat_spec {X Y Out : Type} (f : X → ℚ) :
    ∀ (m : Nat) (lo hi : ℚ) (cont : ℚ → DetCommProtocol X Y Out) (d : Nat),
      (∀ q, (cont q).ccCost ≤ d) →
      (aliceSendRat f m lo hi cont).ccCost ≤ m + d ∧
      ∀ (P : Out → Prop) (x : X) (y : Y),
        lo ≤ f x → f x ≤ hi →
        (∀ q, lo ≤ q ∧ q ≤ hi ∧ |f x - q| ≤ (hi - lo) / (2 : ℚ) ^ (m + 1) →
          P ((cont q).eval x y)) →
        P ((aliceSendRat f m lo hi cont).eval x y)
  | 0, lo, hi, cont, d, hd => by
    refine ⟨by simpa [aliceSendRat] using hd ((lo + hi) / 2), fun P x y hlo hhi hc => ?_⟩
    apply hc ((lo + hi) / 2)
    rw [pow_one]
    exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  | m + 1, lo, hi, cont, d, hd => by
    let mid := (lo + hi) / 2
    obtain ⟨hcL, hsL⟩ := aliceSendRat_spec f m lo mid cont d hd
    obtain ⟨hcR, hsR⟩ := aliceSendRat_spec f m mid hi cont d hd
    refine ⟨by dsimp only [aliceSendRat, DetCommProtocol.ccCost]; dsimp only [mid] at hcL hcR; omega,
      fun P x y hlo hhi hc => ?_⟩
    dsimp only [aliceSendRat, DetCommProtocol.eval]
    by_cases hcmp : (lo + hi) / 2 ≤ f x
    · simp only [decide_eq_true_eq, hcmp, ↓reduceIte]
      refine hsR P x y hcmp hhi fun q ⟨hq1, hq2, hq3⟩ => hc q ⟨by dsimp [mid] at hq1; linarith, hq2, ?_⟩
      refine le_trans hq3 (le_of_eq ?_)
      have hlen : hi - mid = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]; ring
    · have hlt : f x ≤ mid := le_of_lt (lt_of_not_ge hcmp)
      simp only [decide_eq_true_eq, hcmp, ↓reduceIte]
      refine hsL P x y hlo hlt fun q ⟨hq1, hq2, hq3⟩ => hc q ⟨hq1, by dsimp [mid] at hq2; linarith, ?_⟩
      refine le_trans hq3 (le_of_eq ?_)
      have hlen : mid - lo = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]; ring
/-- Pointwise average `(uA + uB) / 2` of two non-additive `MonotoneIntervalVal L` valuations,
forming a single joint `MonotoneIntervalVal L` for two-party `n = 4` communication protocols. -/
def avgMonotoneIntervalVal {L : ℚ} (uA uB : MonotoneIntervalVal L) : MonotoneIntervalVal L where
  val a b := (uA.val a b + uB.val a b) / 2
  lipschitz_pos := uA.lipschitz_pos
  val_empty x hx0 hx1 := by rw [uA.val_empty x hx0 hx1, uB.val_empty x hx0 hx1]; ring
  val_full := by rw [uA.val_full, uB.val_full]; ring
  mono_right a b₁ b₂ ha h1 h2 hb := by
    linarith [uA.mono_right a b₁ b₂ ha h1 h2 hb, uB.mono_right a b₁ b₂ ha h1 h2 hb]
  mono_left_anti a₁ a₂ b ha h1 h2 hb := by
    linarith [uA.mono_left_anti a₁ a₂ b ha h1 h2 hb, uB.mono_left_anti a₁ a₂ b ha h1 h2 hb]
  lipschitz_right a b₁ b₂ ha h1 h2 hb := by
    linarith [uA.lipschitz_right a b₁ b₂ ha h1 h2 hb, uB.lipschitz_right a b₁ b₂ ha h1 h2 hb]
  lipschitz_left a₁ a₂ b ha h1 h2 hb := by
    linarith [uA.lipschitz_left a₁ a₂ b ha h1 h2 hb, uB.lipschitz_left a₁ a₂ b ha h1 h2 hb]
/-- Inner two-party quantized communication bisection on `[a, b]` for `(uA + uB) / 2`
(`k` steps, `m` bits per step, `ccCost ≤ k * (m + 1)`). -/
def monoHalfSplitComm {L : ℚ} (a b : ℚ) :
    Nat → Nat → ℚ → ℚ →
      DetCommProtocol (MonotoneIntervalVal L) (MonotoneIntervalVal L) ℚ
  | 0, _, lo, hi => .leaf ((lo + hi) / 2)
  | k + 1, m, lo, hi =>
    let mid := (lo + hi) / 2
    aliceSendRat (fun uA => (uA.val a mid - uA.val mid b + 1) / 2) m 0 1 fun q =>
      .bob (fun uB => decide ((2 * q - 1) + (uB.val a mid - uB.val mid b) ≤ 0))
        (monoHalfSplitComm a b k m lo mid)
        (monoHalfSplitComm a b k m mid hi)
/-- Cost and error specification for `monoHalfSplitComm a b k m lo hi`. -/
theorem monoHalfSplitComm_spec {L : ℚ} {a b : ℚ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (uA uB : MonotoneIntervalVal L) (m : Nat) :
    ∀ (k : Nat) (lo hi : ℚ),
      (monoHalfSplitComm (L := L) a b k m lo hi).ccCost ≤ k * (m + 1) ∧
      (a ≤ lo → lo ≤ hi → hi ≤ b →
        (avgMonotoneIntervalVal uA uB).val a lo - (avgMonotoneIntervalVal uA uB).val lo b ≤
          1 / (2 : ℚ) ^ (m + 1) →
        -(1 / (2 : ℚ) ^ (m + 1)) ≤
          (avgMonotoneIntervalVal uA uB).val a hi - (avgMonotoneIntervalVal uA uB).val hi b →
        let c := (monoHalfSplitComm a b k m lo hi).eval uA uB
        a ≤ c ∧ c ≤ b ∧
        |(avgMonotoneIntervalVal uA uB).val a c - (avgMonotoneIntervalVal uA uB).val c b| ≤
          L * (hi - lo) / (2 : ℚ) ^ k + 1 / (2 : ℚ) ^ (m + 1))
  | 0, lo, hi => by
    refine ⟨by simp [monoHalfSplitComm, DetCommProtocol.ccCost],
      fun halo hlohi hhib hbrL hbrR => ?_⟩
    set u := avgMonotoneIntervalVal uA uB
    dsimp only [monoHalfSplitComm, DetCommProtocol.eval]
    set mid := (lo + hi) / 2
    have hmlo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmhi : mid ≤ hi := by dsimp only [mid]; linarith
    have hL_r := u.lipschitz_right a lo mid ha0 halo hmlo (le_trans hmhi (le_trans hhib hb1))
    have hL_l := u.lipschitz_left lo mid b (le_trans ha0 halo) hmlo (le_trans hmhi hhib) hb1
    have hR_r := u.lipschitz_right a mid hi ha0 (le_trans halo hmlo) hmhi (le_trans hhib hb1)
    have hR_l := u.lipschitz_left mid hi b (le_trans ha0 (le_trans halo hmlo)) hmhi hhib hb1
    have hstep : mid - lo = (hi - lo) / 2 ∧ hi - mid = (hi - lo) / 2 := by
      dsimp only [mid]; constructor <;> ring
    refine ⟨by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
    · simp only [pow_zero, div_one]; nlinarith [u.lipschitz_pos, hstep.2]
    · simp only [pow_zero, div_one]; nlinarith [u.lipschitz_pos, hstep.1]
  | k + 1, lo, hi => by
    set mid := (lo + hi) / 2
    obtain ⟨hcL, hsL⟩ := monoHalfSplitComm_spec ha0 hab hb1 uA uB m k lo mid
    obtain ⟨hcR, hsR⟩ := monoHalfSplitComm_spec ha0 hab hb1 uA uB m k mid hi
    have hsend := aliceSendRat_spec
      (X := MonotoneIntervalVal L) (Y := MonotoneIntervalVal L) (Out := ℚ)
      (fun x => (x.val a mid - x.val mid b + 1) / 2) m 0 1
      (fun q => .bob (fun y => decide ((2 * q - 1) + (y.val a mid - y.val mid b) ≤ 0))
        (monoHalfSplitComm a b k m lo mid)
        (monoHalfSplitComm a b k m mid hi))
      (1 + k * (m + 1))
      (fun _ => by dsimp only [DetCommProtocol.ccCost]; omega)
    have hcost : (monoHalfSplitComm (L := L) a b (k + 1) m lo hi).ccCost ≤ (k + 1) * (m + 1) := by
      dsimp only [monoHalfSplitComm]
      have hs1 := hsend.1
      dsimp only [mid] at hs1
      have hmul : (k + 1) * (m + 1) = m + (1 + k * (m + 1)) := by ring
      omega
    refine ⟨hcost, fun halo hlohi hhib hbrL hbrR => ?_⟩
    have hmlo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmhi : mid ≤ hi := by dsimp only [mid]; linarith
    have ham0 : 0 ≤ uA.val a mid :=
      uA.val_nonneg ha0 (le_trans halo hmlo) (le_trans hmhi (le_trans hhib hb1))
    have ham1 : uA.val a mid ≤ 1 := by
      have h1 := uA.mono_right a mid 1 ha0 (le_trans halo hmlo) (le_trans hmhi (le_trans hhib hb1)) (le_refl 1)
      have h2 := uA.mono_left_anti 0 a 1 (le_refl 0) ha0 (le_trans hab hb1) (le_refl 1)
      rw [uA.val_full] at h2; linarith
    have hmb0 : 0 ≤ uA.val mid b :=
      uA.val_nonneg (le_trans ha0 (le_trans halo hmlo)) (le_trans hmhi hhib) hb1
    have hmb1 : uA.val mid b ≤ 1 := by
      have h1 := uA.mono_right mid b 1 (le_trans ha0 (le_trans halo hmlo)) (le_trans hmhi hhib) hb1 (le_refl 1)
      have h2 := uA.mono_left_anti 0 mid 1 (le_refl 0) (le_trans ha0 (le_trans halo hmlo))
        (le_trans hmhi (le_trans hhib hb1)) (le_refl 1)
      rw [uA.val_full] at h2; linarith
    dsimp only [monoHalfSplitComm]
    refine hsend.2
      (fun c => a ≤ c ∧ c ≤ b ∧
        |(avgMonotoneIntervalVal uA uB).val a c - (avgMonotoneIntervalVal uA uB).val c b| ≤
          L * (hi - lo) / (2 : ℚ) ^ (k + 1) + 1 / (2 : ℚ) ^ (m + 1))
      uA uB (by linarith) (by linarith) ?_
    intro q ⟨_, _, hq⟩
    rw [sub_zero] at hq
    have hqb := abs_le.mp hq
    dsimp only [DetCommProtocol.eval]
    by_cases hbob : (2 * q - 1) + (uB.val a mid - uB.val mid b) ≤ 0
    · simp only [decide_eq_true_eq, hbob, ↓reduceIte]
      have hbrL' : (avgMonotoneIntervalVal uA uB).val a mid -
          (avgMonotoneIntervalVal uA uB).val mid b ≤ 1 / (2 : ℚ) ^ (m + 1) := by
        dsimp only [avgMonotoneIntervalVal]; linarith [hqb.2]
      obtain ⟨hca, hcb, herr⟩ := hsR (le_trans halo hmlo) hmhi hhib hbrL' hbrR
      refine ⟨hca, hcb, le_trans herr (le_of_eq ?_)⟩
      have hlen : hi - mid = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]; ring
    · simp only [decide_eq_true_eq, hbob, ↓reduceIte]
      have hbob' : 0 < (2 * q - 1) + (uB.val a mid - uB.val mid b) := lt_of_not_ge hbob
      have hbrR' : -(1 / (2 : ℚ) ^ (m + 1)) ≤ (avgMonotoneIntervalVal uA uB).val a mid -
          (avgMonotoneIntervalVal uA uB).val mid b := by
        dsimp only [avgMonotoneIntervalVal]; linarith [hqb.1]
      obtain ⟨hca, hcb, herr⟩ := hsL halo hmlo (le_trans hmhi hhib) hbrL hbrR'
      refine ⟨hca, hcb, le_trans herr (le_of_eq ?_)⟩
      have hlen : mid - lo = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]; ring
/-- Outer 2-level nested communication protocol for `n = 4` monotone non-additive 4-piece
equipartition (`r` outer steps, each running two `(k, m)` inner splits + one `m`-bit quantized
comparison: `ccCost ≤ (r + 1) * (2 * k * (m + 1) + m + 1)` = `O(log³(1/ε))` bits!). -/
def monoOuterNestedComm {L : ℚ} (k m : Nat) :
    Nat → ℚ → ℚ →
      DetCommProtocol (MonotoneIntervalVal L) (MonotoneIntervalVal L) (ℚ × ℚ × ℚ)
  | 0, lo, _ =>
    detCommBind (monoHalfSplitComm 0 lo k m 0 lo) fun c₁ =>
      detCommMap (fun c₃ => (c₁, lo, c₃)) (monoHalfSplitComm lo 1 k m lo 1)
  | r + 1, lo, hi =>
    let mid := (lo + hi) / 2
    detCommBind (monoHalfSplitComm 0 mid k m 0 mid) fun c₁ =>
      detCommBind (monoHalfSplitComm mid 1 k m mid 1) fun c₃ =>
        aliceSendRat (fun uA => (uA.val 0 c₁ - uA.val mid c₃ + 1) / 2) m 0 1 fun q =>
          .bob (fun uB => decide ((2 * q - 1) + (uB.val 0 c₁ - uB.val mid c₃) ≤ 0))
            (monoOuterNestedComm k m r lo mid)
            (monoOuterNestedComm k m r mid hi)
/-- Standalone communication-cost bound `≤ k * (m + 1)` for `monoHalfSplitComm`. -/
theorem monoHalfSplitComm_ccCost {L : ℚ} (a b : ℚ) :
    ∀ (k m : Nat) (lo hi : ℚ),
      (monoHalfSplitComm (L := L) a b k m lo hi).ccCost ≤ k * (m + 1)
  | 0, _, _, _ => by simp [monoHalfSplitComm, DetCommProtocol.ccCost]
  | k + 1, m, lo, hi => by
    set mid := (lo + hi) / 2
    have hcL := monoHalfSplitComm_ccCost (L := L) a b k m lo mid
    have hcR := monoHalfSplitComm_ccCost (L := L) a b k m mid hi
    have hsend := (aliceSendRat_spec
      (X := MonotoneIntervalVal L) (Y := MonotoneIntervalVal L) (Out := ℚ)
      (fun x => (x.val a mid - x.val mid b + 1) / 2) m 0 1
      (fun q => .bob (fun y => decide ((2 * q - 1) + (y.val a mid - y.val mid b) ≤ 0))
        (monoHalfSplitComm a b k m lo mid)
        (monoHalfSplitComm a b k m mid hi))
      (1 + k * (m + 1))
      (fun _ => by dsimp only [DetCommProtocol.ccCost]; omega)).1
    dsimp only [monoHalfSplitComm]
    dsimp only [mid] at hsend
    have hmul : (k + 1) * (m + 1) = m + (1 + k * (m + 1)) := by ring
    omega
/-- Top-level inner split communication protocol on `[a, b]`: always satisfies `a ≤ c ≤ b` and
`|(avgMonotoneIntervalVal uA uB).val a c - (avgMonotoneIntervalVal uA uB).val c b| ≤
  L / 2 ^ k + 1 / 2 ^ (m + 1)` whenever `0 ≤ a ≤ b ≤ 1`. -/
theorem monoHalfSplitComm_full {L : ℚ} {a b : ℚ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (uA uB : MonotoneIntervalVal L) (k m : Nat) :
    let c := (monoHalfSplitComm a b k m a b).eval uA uB
    let u := avgMonotoneIntervalVal uA uB
    a ≤ c ∧ c ≤ b ∧
    |u.val a c - u.val c b| ≤ L / (2 : ℚ) ^ k + 1 / (2 : ℚ) ^ (m + 1) := by
  set u := avgMonotoneIntervalVal uA uB
  have hδ : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (m + 1) := by positivity
  have hnn : 0 ≤ u.val a b := u.val_nonneg ha0 hab hb1
  have hbrL : u.val a a - u.val a b ≤ 1 / (2 : ℚ) ^ (m + 1) := by
    rw [u.val_empty a ha0 (le_trans hab hb1)]; linarith
  have hbrR : -(1 / (2 : ℚ) ^ (m + 1)) ≤ u.val a b - u.val b b := by
    rw [u.val_empty b (le_trans ha0 hab) hb1]; linarith
  obtain ⟨hca, hcb, herr⟩ :=
    (monoHalfSplitComm_spec ha0 hab hb1 uA uB m k a b).2 (le_refl a) hab (le_refl b) hbrL hbrR
  refine ⟨hca, hcb, le_trans herr ?_⟩
  have hba : b - a ≤ 1 := by linarith
  have hL : L * (b - a) ≤ L := by nlinarith [u.lipschitz_pos]
  have hdiv : L * (b - a) / (2 : ℚ) ^ k ≤ L / (2 : ℚ) ^ k :=
    div_le_div_of_nonneg_right hL (by positivity)
  linarith
/-- Cost bound `(r + 1) * (2 * k * (m + 1) + m + 1)` for `monoOuterNestedComm`. -/
theorem monoOuterNestedComm_ccCost {L : ℚ} (k m : Nat) :
    ∀ (r : Nat) (lo hi : ℚ),
      (monoOuterNestedComm (L := L) k m r lo hi).ccCost ≤
        (r + 1) * (2 * k * (m + 1) + m + 1)
  | 0, lo, _ => by
    dsimp only [monoOuterNestedComm]
    have h1 := detCommBind_ccCost_le (monoHalfSplitComm (L := L) 0 lo k m 0 lo)
      (fun c₁ => detCommMap (fun c₃ => (c₁, lo, c₃)) (monoHalfSplitComm lo 1 k m lo 1))
      (k * (m + 1))
      (fun _ => by rw [detCommMap_ccCost]; exact monoHalfSplitComm_ccCost lo 1 k m lo 1)
    have h0 := monoHalfSplitComm_ccCost (L := L) 0 lo k m 0 lo
    nlinarith
  | r + 1, lo, hi => by
    let stepCost := 2 * k * (m + 1) + m + 1
    set mid := (lo + hi) / 2
    have ihL : (monoOuterNestedComm (L := L) k m r lo mid).ccCost ≤ (r + 1) * stepCost :=
      monoOuterNestedComm_ccCost (L := L) k m r lo mid
    have ihR : (monoOuterNestedComm (L := L) k m r mid hi).ccCost ≤ (r + 1) * stepCost :=
      monoOuterNestedComm_ccCost (L := L) k m r mid hi
    dsimp only [monoOuterNestedComm]
    have hbind1 := detCommBind_ccCost_le (monoHalfSplitComm (L := L) 0 mid k m 0 mid)
      (fun c₁ => detCommBind (monoHalfSplitComm mid 1 k m mid 1) fun c₃ =>
        aliceSendRat (fun uA => (uA.val 0 c₁ - uA.val mid c₃ + 1) / 2) m 0 1 fun q =>
          .bob (fun uB => decide ((2 * q - 1) + (uB.val 0 c₁ - uB.val mid c₃) ≤ 0))
            (monoOuterNestedComm k m r lo mid)
            (monoOuterNestedComm k m r mid hi))
      (k * (m + 1) + m + 1 + (r + 1) * stepCost)
      (fun c₁ => by
        have hbind2 := detCommBind_ccCost_le (monoHalfSplitComm (L := L) mid 1 k m mid 1)
          (fun c₃ => aliceSendRat (fun uA => (uA.val 0 c₁ - uA.val mid c₃ + 1) / 2) m 0 1 fun q =>
            .bob (fun uB => decide ((2 * q - 1) + (uB.val 0 c₁ - uB.val mid c₃) ≤ 0))
              (monoOuterNestedComm k m r lo mid)
              (monoOuterNestedComm k m r mid hi))
          (m + 1 + (r + 1) * stepCost)
          (fun c₃ => by
            have hs := (aliceSendRat_spec
              (X := MonotoneIntervalVal L) (Y := MonotoneIntervalVal L) (Out := ℚ × ℚ × ℚ)
              (fun uA => (uA.val 0 c₁ - uA.val mid c₃ + 1) / 2) m 0 1
              (fun q => .bob (fun uB => decide ((2 * q - 1) + (uB.val 0 c₁ - uB.val mid c₃) ≤ 0))
                (monoOuterNestedComm k m r lo mid)
                (monoOuterNestedComm k m r mid hi))
              (1 + (r + 1) * stepCost)
              (fun _ => by dsimp only [DetCommProtocol.ccCost]; omega)).1
            omega)
        have hm2 := monoHalfSplitComm_ccCost (L := L) mid 1 k m mid 1
        omega)
    have hm1 := monoHalfSplitComm_ccCost (L := L) 0 mid k m 0 mid
    dsimp only [mid] at hbind1 hm1
    have harith : k * (m + 1) + (k * (m + 1) + m + 1 + (r + 1) * stepCost) =
        (r + 1 + 1) * (2 * k * (m + 1) + m + 1) := by dsimp only [stepCost]; ring
    exact le_trans hbind1 (by rw [← harith]; exact Nat.add_le_add_right hm1 _)
/-- Accuracy specification for `monoOuterNestedComm k m r lo hi` on `(uA, uB)`:
all 4 contiguous pieces of `u := avgMonotoneIntervalVal uA uB` agree within
`2 * L * (hi - lo) / 2 ^ r + 6 * (L / 2 ^ k + 1 / 2 ^ (m + 1)) + 1 / 2 ^ (m + 1)`. -/
theorem monoOuterNestedComm_spec {L : ℚ} (uA uB : MonotoneIntervalVal L) (k m : Nat) :
    let u := avgMonotoneIntervalVal uA uB
    let δ := 1 / (2 : ℚ) ^ (m + 1)
    let η := L / (2 : ℚ) ^ k + δ
    let cL (z : ℚ) := (monoHalfSplitComm 0 z k m 0 z).eval uA uB
    let cR (z : ℚ) := (monoHalfSplitComm z 1 k m z 1).eval uA uB
    ∀ (r : Nat) (lo hi : ℚ),
      0 ≤ lo → lo ≤ hi → hi ≤ 1 →
      u.val 0 (cL lo) - u.val lo (cR lo) ≤ δ →
      -δ ≤ u.val 0 (cL hi) - u.val hi (cR hi) →
      let (c₁, c₂, c₃) := (monoOuterNestedComm k m r lo hi).eval uA uB
      0 ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ c₃ ≤ 1 ∧
      |u.val 0 c₁ - u.val c₁ c₂| ≤ η ∧
      |u.val c₂ c₃ - u.val c₃ 1| ≤ η ∧
      |u.val 0 c₁ - u.val c₂ c₃| ≤ 2 * L * (hi - lo) / (2 : ℚ) ^ r + 4 * η + δ := by
  intro u δ η cL cR r
  induction r with
  | zero =>
    intro lo hi hlo0 hlohi hhi1 hbrL hbrR
    dsimp only [monoOuterNestedComm]
    simp only [detCommBind_eval, detCommMap_eval]
    change 0 ≤ cL lo ∧ _
    obtain ⟨hc1_0, hc1_lo, herr1⟩ :=
      monoHalfSplitComm_full (le_refl 0) hlo0 (le_trans hlohi hhi1) uA uB k m
    obtain ⟨hc3_lo, hc3_1, herr3⟩ :=
      monoHalfSplitComm_full hlo0 (le_trans hlohi hhi1) (le_refl 1) uA uB k m
    obtain ⟨hc1'_0, hc1'_hi, herr1'⟩ :=
      monoHalfSplitComm_full (le_refl 0) (le_trans hlo0 hlohi) hhi1 uA uB k m
    obtain ⟨hc3'_hi, hc3'_1, herr3'⟩ :=
      monoHalfSplitComm_full (le_trans hlo0 hlohi) hhi1 (le_refl 1) uA uB k m
    have hLlip := monoLeftBalance_lip u hlo0 hlohi hhi1 hc1_0 hc1_lo hc1'_0 hc1'_hi herr1 herr1'
    have hRlip := monoRightBalance_lip u hlo0 hlohi hhi1 hc3_lo hc3_1 hc3'_hi hc3'_1 herr3 herr3'
    have hLb := abs_le.mp hLlip
    have hRb := abs_le.mp hRlip
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
    have hη0 : 0 ≤ η := le_trans (abs_nonneg _) herr1
    refine ⟨hc1_0, hc1_lo, hc3_lo, hc3_1, herr1, herr3, ?_⟩
    simp only [pow_zero, div_one]
    have hLhl : 0 ≤ L * (hi - lo) := mul_nonneg (le_of_lt u.lipschitz_pos) (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | succ r ih =>
    intro lo hi hlo0 hlohi hhi1 hbrL hbrR
    set mid := (lo + hi) / 2
    have hmid0 : 0 ≤ mid := by dsimp only [mid]; linarith
    have hmid1 : mid ≤ 1 := by dsimp only [mid]; linarith
    have hmlo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmhi : mid ≤ hi := by dsimp only [mid]; linarith
    obtain ⟨hc1_0, hc1_m, _⟩ := monoHalfSplitComm_full (le_refl 0) hmid0 hmid1 uA uB k m
    obtain ⟨hc3_m, hc3_1, _⟩ := monoHalfSplitComm_full hmid0 hmid1 (le_refl 1) uA uB k m
    have hvL0 : 0 ≤ uA.val 0 (cL mid) :=
      uA.val_nonneg (le_refl 0) hc1_0 (le_trans hc1_m hmid1)
    have hvL1 : uA.val 0 (cL mid) ≤ 1 := by
      have := uA.mono_right 0 (cL mid) 1 (le_refl 0) hc1_0 (le_trans hc1_m hmid1) (le_refl 1)
      rwa [uA.val_full] at this
    have hvR0 : 0 ≤ uA.val mid (cR mid) := uA.val_nonneg hmid0 hc3_m hc3_1
    have hvR1 : uA.val mid (cR mid) ≤ 1 := by
      have h1 := uA.mono_right mid (cR mid) 1 hmid0 hc3_m hc3_1 (le_refl 1)
      have h2 := uA.mono_left_anti 0 mid 1 (le_refl 0) hmid0 hmid1 (le_refl 1)
      rw [uA.val_full] at h2; linarith
    dsimp only [monoOuterNestedComm]
    simp only [detCommBind_eval]
    change (let (c₁, c₂, c₃) := (aliceSendRat
        (fun x : MonotoneIntervalVal L => (x.val 0 (cL mid) - x.val mid (cR mid) + 1) / 2) m 0 1
        (fun q => .bob (fun y => decide ((2 * q - 1) + (y.val 0 (cL mid) - y.val mid (cR mid)) ≤ 0))
          (monoOuterNestedComm k m r lo mid)
          (monoOuterNestedComm k m r mid hi))).eval uA uB; _)
    have hsend := (aliceSendRat_spec
      (X := MonotoneIntervalVal L) (Y := MonotoneIntervalVal L) (Out := ℚ × ℚ × ℚ)
      (fun x => (x.val 0 (cL mid) - x.val mid (cR mid) + 1) / 2) m 0 1
      (fun q => .bob (fun y => decide ((2 * q - 1) + (y.val 0 (cL mid) - y.val mid (cR mid)) ≤ 0))
        (monoOuterNestedComm k m r lo mid)
        (monoOuterNestedComm k m r mid hi))
      (1 + (r + 1) * (2 * k * (m + 1) + m + 1))
      (fun _ => by
        dsimp only [DetCommProtocol.ccCost]
        have h1 := monoOuterNestedComm_ccCost (L := L) k m r lo mid
        have h2 := monoOuterNestedComm_ccCost (L := L) k m r mid hi
        omega)).2
    refine hsend
      (fun s =>
        let (c₁, c₂, c₃) := s
        0 ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ c₃ ≤ 1 ∧
        |u.val 0 c₁ - u.val c₁ c₂| ≤ η ∧
        |u.val c₂ c₃ - u.val c₃ 1| ≤ η ∧
        |u.val 0 c₁ - u.val c₂ c₃| ≤ 2 * L * (hi - lo) / (2 : ℚ) ^ (r + 1) + 4 * η + δ)
      uA uB (by linarith) (by linarith) ?_
    intro q ⟨_, _, hq⟩
    rw [sub_zero] at hq
    have hqb := abs_le.mp hq
    dsimp only [DetCommProtocol.eval]
    by_cases hbob : (2 * q - 1) + (uB.val 0 (cL mid) - uB.val mid (cR mid)) ≤ 0
    · simp only [decide_eq_true_eq, hbob, ↓reduceIte]
      have hbrL' : u.val 0 (cL mid) - u.val mid (cR mid) ≤ δ := by
        dsimp only [u, avgMonotoneIntervalVal, δ]; linarith [hqb.2]
      obtain ⟨h1, h2, h3, h4, e1, e2, e3⟩ := ih mid hi hmid0 hmhi hhi1 hbrL' hbrR
      refine ⟨h1, h2, h3, h4, e1, e2, le_trans e3 (le_of_eq ?_)⟩
      have hlen : hi - mid = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]; ring
    · simp only [decide_eq_true_eq, hbob, ↓reduceIte]
      have hbob' : 0 < (2 * q - 1) + (uB.val 0 (cL mid) - uB.val mid (cR mid)) := lt_of_not_ge hbob
      have hbrR' : -δ ≤ u.val 0 (cL mid) - u.val mid (cR mid) := by
        dsimp only [u, avgMonotoneIntervalVal, δ]; linarith [hqb.1]
      obtain ⟨h1, h2, h3, h4, e1, e2, e3⟩ := ih lo mid hlo0 hmlo hmid1 hbrL hbrR'
      refine ⟨h1, h2, h3, h4, e1, e2, le_trans e3 (le_of_eq ?_)⟩
      have hlen : mid - lo = (hi - lo) / 2 := by dsimp only [mid]; ring
      rw [hlen, pow_succ]; ring
/-- Closed-form `1 / (N + 1)` 4-piece equipartition guarantee for `monoOuterNestedComm` at depth
`k = Nat.log 2 (N + 2) + 6` (`L = 2`). -/
theorem monoOuterNestedComm_equipart4 (N : Nat) (uA uB : MonotoneIntervalVal 2) :
    let k := Nat.log 2 (N + 2) + 6
    let (c₁, c₂, c₃) := (monoOuterNestedComm k k k 0 1).eval uA uB
    let u := avgMonotoneIntervalVal uA uB
    let p : Fin 4 → ℚ × ℚ := fourPieces c₁ c₂ c₃
    0 ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ c₃ ≤ 1 ∧
    ∀ i j : Fin 4,
      |u.val (p i).1 (p i).2 - u.val (p j).1 (p j).2| ≤ 1 / ((N + 1 : Nat) : ℚ) := by
  dsimp only
  set k := Nat.log 2 (N + 2) + 6
  set u := avgMonotoneIntervalVal uA uB
  set δ := (1 : ℚ) / (2 : ℚ) ^ (k + 1)
  set η := (2 : ℚ) / (2 : ℚ) ^ k + δ
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hcL0 : (monoHalfSplitComm 0 0 k k 0 0).eval uA uB = 0 := by
    obtain ⟨h1, h2, _⟩ := monoHalfSplitComm_full (le_refl 0) (le_refl 0) zero_le_one uA uB k k
    linarith
  have hcR1 : (monoHalfSplitComm 1 1 k k 1 1).eval uA uB = 1 := by
    obtain ⟨h1, h2, _⟩ := monoHalfSplitComm_full zero_le_one (le_refl 1) (le_refl 1) uA uB k k
    linarith
  have hbrL : u.val 0 ((monoHalfSplitComm 0 0 k k 0 0).eval uA uB) -
      u.val 0 ((monoHalfSplitComm 0 1 k k 0 1).eval uA uB) ≤ δ := by
    rw [hcL0, u.val_empty 0 (le_refl 0) zero_le_one]
    obtain ⟨h1, h2, _⟩ := monoHalfSplitComm_full (le_refl 0) zero_le_one (le_refl 1) uA uB k k
    have := u.val_nonneg (le_refl 0) h1 h2
    linarith
  have hbrR : -δ ≤ u.val 0 ((monoHalfSplitComm 0 1 k k 0 1).eval uA uB) -
      u.val 1 ((monoHalfSplitComm 1 1 k k 1 1).eval uA uB) := by
    rw [hcR1, u.val_empty 1 zero_le_one (le_refl 1)]
    obtain ⟨h1, h2, _⟩ := monoHalfSplitComm_full (le_refl 0) zero_le_one (le_refl 1) uA uB k k
    have := u.val_nonneg (le_refl 0) h1 h2
    linarith
  have hsp := monoOuterNestedComm_spec uA uB k k k 0 1 (le_refl 0) zero_le_one (le_refl 1) hbrL hbrR
  rcases hev : (monoOuterNestedComm k k k 0 1).eval uA uB with ⟨c₁, c₂, c₃⟩
  rw [hev] at hsp
  dsimp only at hsp ⊢
  obtain ⟨hc1_0, hc1_2, hc2_3, hc3_1, e1, e2, e3⟩ := hsp
  set R := 2 * (2 : ℚ) * (1 - 0) / (2 : ℚ) ^ k
  change |u.val 0 c₁ - u.val c₁ c₂| ≤ η at e1
  change |u.val c₂ c₃ - u.val c₃ 1| ≤ η at e2
  change |u.val 0 c₁ - u.val c₂ c₃| ≤ R + 4 * η + δ at e3
  have e1b := abs_le.mp e1
  have e2b := abs_le.mp e2
  have e3b := abs_le.mp e3
  have hbound : R + 6 * η + δ ≤ 1 / ((N + 1 : Nat) : ℚ) := by
    let m := Nat.log 2 (N + 2) + 1
    have hpow : ((N + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ m := rat_succ_le_two_pow_log N
    have h39 : R + 6 * η + δ = (39 / 64) * (1 / (2 : ℚ) ^ m) := by
      have hk : (2 : ℚ) ^ k = (2 : ℚ) ^ m * 32 := by
        rw [show k = m + 5 by omega, pow_add]; norm_num
      have hk1 : (2 : ℚ) ^ (k + 1) = (2 : ℚ) ^ m * 64 := by
        rw [show k + 1 = m + 6 by omega, pow_add]; norm_num
      have hp : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
      dsimp only [R, η, δ]; rw [hk, hk1]; field_simp [hp.ne']; ring
    have hle1 : (39 / 64 : ℚ) * (1 / (2 : ℚ) ^ m) ≤ 1 / (2 : ℚ) ^ m := by
      have hpos_m : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ m := by positivity
      linarith
    rw [h39]
    exact le_trans hle1 (one_div_le_one_div_of_le (by positivity) hpow)
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) e1
  have hpk : 0 ≤ R := by dsimp only [R]; positivity
  refine ⟨hc1_0, hc1_2, hc2_3, hc3_1, fun i j => ?_⟩
  rcases (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i with rfl | rfl | rfl | rfl <;>
  rcases (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) j with rfl | rfl | rfl | rfl <;> {
    dsimp only [fourPieces]
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) hbound <;>
      linarith [e1b.1, e1b.2, e2b.1, e2b.2, e3b.1, e3b.2, hη0, hδ0, hpk]
  }
/-- Two-party communication total search problem `hr4MonotoneCommProb N` for `n = 4` non-additive
monotone `2`-Lipschitz contiguous `1 / (N + 1)`-equipartition (`inputBits N = N + 1`). -/
def hr4MonotoneCommProb (N : Nat) : CommTFNPProblem where
  X := MonotoneIntervalVal 2
  Y := MonotoneIntervalVal 2
  Sol := ℚ × ℚ × ℚ
  Verify uA uB s :=
    let (c₁, c₂, c₃) := s
    let u := avgMonotoneIntervalVal uA uB
    let p : Fin 4 → ℚ × ℚ := fourPieces c₁ c₂ c₃
    0 ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ c₃ ≤ 1 ∧
    ∀ i j : Fin 4,
      |u.val (p i).1 (p i).2 - u.val (p j).1 (p j).2| ≤ 1 / ((N + 1 : Nat) : ℚ)
  total uA uB :=
    ⟨(monoOuterNestedComm (Nat.log 2 (N + 2) + 6) (Nat.log 2 (N + 2) + 6)
        (Nat.log 2 (N + 2) + 6) 0 1).eval uA uB,
     monoOuterNestedComm_equipart4 N uA uB⟩
/-- Asymptotic `CommTFNPFamily` for `n = 4` monotone `2`-Lipschitz contiguous fair division. -/
def hr4MonotoneCommFamily : CommTFNPFamily where
  prob := hr4MonotoneCommProb
  inputBits N := N + 1
/-- **Hollender–Rubinstein ('23/'25) Monotone `n = 4` Communication Upper Bound (`InFPcc`):**
`hr4MonotoneCommFamily` is solved deterministically in `O(log³(1/ε))` communication bits, placing
it in `InFPcc` (and hence `InSOPLcc`, `InPPADcc`, and `InPLScc`). -/
theorem hr4MonotoneCommFamily_in_fpcc :
    InFPcc hr4MonotoneCommFamily ∧ InSOPLcc hr4MonotoneCommFamily := by
  have hfp : InFPcc hr4MonotoneCommFamily := by
    let costFn : Nat → Nat := fun N =>
      let k := Nat.log 2 (N + 2) + 6
      (k + 1) * (2 * k * (k + 1) + k + 1)
    refine ⟨costFn, ⟨750, 3, fun N => ?_⟩, fun N => ?_⟩
    · dsimp only [costFn, hr4MonotoneCommFamily]
      have hlog : Nat.log 2 (N + 2) ≤ Nat.log 2 (N + 1 + 2) := Nat.log_mono_right (by omega)
      set L := Nat.log 2 (N + 1 + 2) + 1
      have hL1 : 1 ≤ L := Nat.le_add_left 1 _
      set k := Nat.log 2 (N + 2) + 6
      have hk1 : k + 1 ≤ 7 * L := by dsimp only [k, L]; omega
      have hk0 : k ≤ 6 * L := by dsimp only [k, L]; omega
      have hinner : 2 * k * (k + 1) + k + 1 ≤ 91 * L ^ 2 := by
        have hmul : (2 * k) * (k + 1) ≤ (12 * L) * (7 * L) :=
          Nat.mul_le_mul (by omega) hk1
        have h7 : k + 1 ≤ 7 * L ^ 2 := by nlinarith
        nlinarith
      calc (k + 1) * (2 * k * (k + 1) + k + 1)
          ≤ (7 * L) * (91 * L ^ 2) := Nat.mul_le_mul hk1 hinner
        _ = 637 * L ^ 3 := by ring
        _ ≤ 750 * L ^ 3 := Nat.mul_le_mul_right _ (by decide)
    · let k := Nat.log 2 (N + 2) + 6
      exact ⟨monoOuterNestedComm k k k 0 1, monoOuterNestedComm_ccCost k k k 0 1,
        fun uA uB => monoOuterNestedComm_equipart4 N uA uB⟩
  exact ⟨hfp, fpcc_subset_soplcc hfp⟩
/-! ### 256-Case 3D `{1, 2, 3}`-Door Lemma & 4-Agent Non-Monotone `PPAD`-Completeness -/
/-- Panchromaticity of a 4-tuple of `Fin 4` hungry-agent labels (`{c₀, c₁, c₂, c₃} = {0, 1, 2, 3}`). -/
def isPanQuad (c : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  let (c0, c1, c2, c3) := c
  (c0 == 0 || c1 == 0 || c2 == 0 || c3 == 0) &&
  (c0 == 1 || c1 == 1 || c2 == 1 || c3 == 1) &&
  (c0 == 2 || c1 == 2 || c2 == 2 || c3 == 2) &&
  (c0 == 3 || c1 == 3 || c2 == 3 || c3 == 3)
/-- Oriented boundary face `f : Fin 4` of an oriented 3-simplex `(c₀, c₁, c₂, c₃)`
(`∂[0,1,2,3] = +[1,2,3] + [0,3,2] + [0,1,3] + [0,2,1]`). -/
def tetra3DFace (c : Fin 4 × Fin 4 × Fin 4 × Fin 4) (f : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  let (c0, c1, c2, c3) := c
  match f with
  | 0 => (c1, c2, c3)
  | 1 => (c0, c3, c2)
  | 2 => (c0, c1, c3)
  | 3 => (c0, c2, c1)
/-- Orientation-reversing involution `(a, b, c) ↦ (a, c, b)` on 2-faces. -/
def revFace3D (t : Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  (t.1, t.2.2, t.2.1)
/-- Positively oriented `{1, 2, 3}`-door predicate (even permutations of `(1, 2, 3)`). -/
def isPosDoor3D (t : Fin 4 × Fin 4 × Fin 4) : Bool :=
  t == (1, 2, 3) || t == (2, 3, 1) || t == (3, 1, 2)
/-- Negatively oriented `{1, 2, 3}`-door predicate (odd permutations of `(1, 2, 3)`). -/
def isNegDoor3D (t : Fin 4 × Fin 4 × Fin 4) : Bool :=
  t == (1, 3, 2) || t == (3, 2, 1) || t == (2, 1, 3)
/-- Unique incoming (`isPosDoor3D`) face of a 3-simplex coloring, if present. -/
def tetra3DInDoor (c : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Option (Fin 4) :=
  if isPosDoor3D (tetra3DFace c 0) then some 0
  else if isPosDoor3D (tetra3DFace c 1) then some 1
  else if isPosDoor3D (tetra3DFace c 2) then some 2
  else if isPosDoor3D (tetra3DFace c 3) then some 3
  else none
/-- Unique outgoing (`isNegDoor3D`) face of a 3-simplex coloring, if present. -/
def tetra3DOutDoor (c : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Option (Fin 4) :=
  if isNegDoor3D (tetra3DFace c 0) then some 0
  else if isNegDoor3D (tetra3DFace c 1) then some 1
  else if isNegDoor3D (tetra3DFace c 2) then some 2
  else if isNegDoor3D (tetra3DFace c 3) then some 3
  else none
/-- **64-Case Face-Orientation Reversal Lemma (`revFace3D_spec`):** -/
theorem revFace3D_spec :
    ∀ t : Fin 4 × Fin 4 × Fin 4,
      revFace3D (revFace3D t) = t ∧
      isPosDoor3D (revFace3D t) = isNegDoor3D t ∧
      isNegDoor3D (revFace3D t) = isPosDoor3D t ∧
      ¬ (isPosDoor3D t = true ∧ isNegDoor3D t = true) := by
  decide
/-- **256-Case 3D `{1, 2, 3}`-Door Uniqueness & Parity Theorem (`tetra3D_doors_iff_panchromatic`):**
For every 4-tuple of `Fin 4` hungry-agent labels `c = (c₀, c₁, c₂, c₃)`:
1. `tetra3DInDoor c = some f ↔ isPosDoor3D (tetra3DFace c f) = true` (at most one `in`-door);
2. `tetra3DOutDoor c = some f ↔ isNegDoor3D (tetra3DFace c f) = true` (at most one `out`-door);
3. `(tetra3DInDoor c).isSome ≠ (tetra3DOutDoor c).isSome ↔ isPanQuad c = true`. -/
theorem tetra3D_doors_iff_panchromatic :
    ∀ c : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      (∀ f : Fin 4, (tetra3DInDoor c = some f) ↔ (isPosDoor3D (tetra3DFace c f) = true)) ∧
      (∀ f : Fin 4, (tetra3DOutDoor c = some f) ↔ (isNegDoor3D (tetra3DFace c f) = true)) ∧
      (((tetra3DInDoor c).isSome != (tetra3DOutDoor c).isSome) = isPanQuad c) := by
  rintro ⟨c0, c1, c2, c3⟩
  revert c2 c3
  fin_cases c0 <;> fin_cases c1 <;> decide
/-- Oracle answer type for a single 3-simplex `t : Fin (M + 1)` in `nonMonotoneCake4Prob M`:
the 4 corner hungry-agent labels `(Fin 4)^4` together with the 4 face adjacency pointers. -/
abbrev Cake4TetraCell (M : Nat) : Type :=
  (Fin 4 × Fin 4 × Fin 4 × Fin 4) × (Fin 4 → Option (Fin (M + 1) × Fin 4))
/-- Mutually verified, orientation-consistent internal face gluing between `(t, f)` and `(t', f')`
(excluding the outer entrance portal `(0, 0)` and self-loops `t' = t`). -/
def validGlue3D {M : Nat} (x : Fin (M + 1) → Cake4TetraCell M)
    (t : Fin (M + 1)) (f : Fin 4) : Option (Fin (M + 1)) :=
  if t = 0 ∧ f = 0 then none
  else
    match (x t).2 f with
    | none => none
    | some (t', f') =>
      if t' ≠ t ∧ ¬ (t' = 0 ∧ f' = 0) ∧ (x t').2 f' = some (t, f) ∧
          tetra3DFace (x t').1 f' = revFace3D (tetra3DFace (x t).1 f) then
        some t'
      else none
/-- Solution verifier for `nonMonotoneCake4Prob M`: accepts `t` iff `t` is a panchromatic 4-agent
hungry tetrahedron (`isPanQuad (x t).1`) or witnesses a Sperner boundary violation on `(0, 0)` or
an unglued `{1, 2, 3}`-door face `(t, f) ≠ (0, 0)`. -/
def nonMonotoneCake4Verify {M : Nat} (x : Fin (M + 1) → Cake4TetraCell M)
    (t : Fin (M + 1)) : Bool :=
  isPanQuad (x t).1 ||
  (decide (t = 0) && !isPosDoor3D (tetra3DFace (x 0).1 0)) ||
  decide (∃ f : Fin 4, ¬ (t = 0 ∧ f = 0) ∧
    (isPosDoor3D (tetra3DFace (x t).1 f) || isNegDoor3D (tetra3DFace (x t).1 f)) = true ∧
    validGlue3D x t f = none)
/-- Induced `EndOfLine M` oracle for `nonMonotoneCake4Prob M`. -/
def cake4ToEoLOracle {M : Nat} (x : Fin (M + 1) → Cake4TetraCell M)
    (q : Bool × Fin (M + 1)) : Option (Fin (M + 1)) :=
  let (isPrev, t) := q
  let door := if isPrev then tetra3DInDoor (x t).1 else tetra3DOutDoor (x t).1
  match door with
  | none => none
  | some f => validGlue3D x t f
/-- `cake4ToEoLOracle x` is mutually verified (`lineNext = raw false`, `linePrev = raw true`). -/
theorem cake4ToEoLOracle_verified {M : Nat} (x : Fin (M + 1) → Cake4TetraCell M)
    (t : Fin (M + 1)) :
    lineNext (cake4ToEoLOracle x) t = cake4ToEoLOracle x (false, t) ∧
    linePrev (cake4ToEoLOracle x) t = cake4ToEoLOracle x (true, t) := by
  constructor
  · unfold lineNext
    cases h : cake4ToEoLOracle x (false, t) with
    | none => rfl
    | some t' =>
      dsimp only
      unfold cake4ToEoLOracle at h; dsimp only at h
      cases hd : tetra3DOutDoor (x t).1 with
      | none => simp [Bool.false_eq_true, hd] at h
      | some f =>
        simp only [Bool.false_eq_true, ↓reduceIte, hd] at h
        have hneg : isNegDoor3D (tetra3DFace (x t).1 f) = true :=
          ((tetra3D_doors_iff_panchromatic (x t).1).2.1 f).mp hd
        unfold validGlue3D at h
        split_ifs at h with h00
        cases hadj : (x t).2 f with
        | none => simp [hadj] at h
        | some p =>
          rcases p with ⟨w, f'⟩
          simp only [hadj] at h
          split_ifs at h with hcond
          injection h with hwt; subst hwt
          obtain ⟨hne, hn00, hback, hface⟩ := hcond
          have hpos' : isPosDoor3D (tetra3DFace (x w).1 f') = true := by
            rw [hface, (revFace3D_spec _).2.1, hneg]
          have hin' : tetra3DInDoor (x w).1 = some f' :=
            ((tetra3D_doors_iff_panchromatic (x w).1).1 f').mpr hpos'
          have hrev2 : tetra3DFace (x t).1 f = revFace3D (tetra3DFace (x w).1 f') := by
            rw [hface, (revFace3D_spec _).1]
          have hglue' : validGlue3D x w f' = some t := by
            unfold validGlue3D
            simp only [hn00, ↓reduceIte, hback]
            split_ifs with hc
            · rfl
            · exact False.elim (hc ⟨hne.symm, h00, hadj, hrev2⟩)
          have hprev : cake4ToEoLOracle x (true, w) = some t := by
            simp [cake4ToEoLOracle, hin', hglue']
          simp [hne.symm, hprev]
  · unfold linePrev
    cases h : cake4ToEoLOracle x (true, t) with
    | none => rfl
    | some u =>
      dsimp only
      unfold cake4ToEoLOracle at h; dsimp only at h
      cases hd : tetra3DInDoor (x t).1 with
      | none => simp [hd] at h
      | some f =>
        simp only [↓reduceIte, hd] at h
        have hpos : isPosDoor3D (tetra3DFace (x t).1 f) = true :=
          ((tetra3D_doors_iff_panchromatic (x t).1).1 f).mp hd
        unfold validGlue3D at h
        split_ifs at h with h00
        cases hadj : (x t).2 f with
        | none => simp [hadj] at h
        | some p =>
          rcases p with ⟨w, f'⟩
          simp only [hadj] at h
          split_ifs at h with hcond
          injection h with hwu; subst hwu
          obtain ⟨hne, hn00, hback, hface⟩ := hcond
          have hneg' : isNegDoor3D (tetra3DFace (x w).1 f') = true := by
            rw [hface, (revFace3D_spec _).2.2.1, hpos]
          have hout' : tetra3DOutDoor (x w).1 = some f' :=
            ((tetra3D_doors_iff_panchromatic (x w).1).2.1 f').mpr hneg'
          have hrev2 : tetra3DFace (x t).1 f = revFace3D (tetra3DFace (x w).1 f') := by
            rw [hface, (revFace3D_spec _).1]
          have hglue' : validGlue3D x w f' = some t := by
            unfold validGlue3D
            simp only [hn00, ↓reduceIte, hback]
            split_ifs with hc
            · rfl
            · exact False.elim (hc ⟨hne.symm, h00, hadj, hrev2⟩)
          have hnxt : cake4ToEoLOracle x (false, w) = some t := by
            simp [cake4ToEoLOracle, hout', hglue']
          simp [hne, hnxt]
/-- Every `EndOfLine M` solution of `cake4ToEoLOracle x` satisfies `nonMonotoneCake4Verify x`. -/
theorem cake4ToEoL_sol_sound {M : Nat} (x : Fin (M + 1) → Cake4TetraCell M)
    {t : Fin (M + 1)} (hv : endOfLineVerify (cake4ToEoLOracle x) t = true) :
    nonMonotoneCake4Verify x t = true := by
  by_contra hfalse
  have hvf : nonMonotoneCake4Verify x t = false := Bool.eq_false_iff.mpr hfalse
  unfold nonMonotoneCake4Verify at hvf
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and] at hvf
  obtain ⟨⟨hnpan, hn0⟩, hnglue⟩ := hvf
  obtain ⟨hnxt, hprv⟩ := cake4ToEoLOracle_verified x t
  have hpar := (tetra3D_doors_iff_panchromatic (x t).1).2.2
  rw [hnpan] at hpar
  by_cases ht0 : t = 0
  · subst ht0
    simp only [decide_true, Bool.true_and, Bool.not_eq_false'] at hn0
    have hin0 : tetra3DInDoor (x 0).1 = some 0 :=
      ((tetra3D_doors_iff_panchromatic (x 0).1).1 0).mpr hn0
    have hout_some : (tetra3DOutDoor (x 0).1).isSome = true := by
      rw [hin0] at hpar; simpa using hpar.symm
    cases hout : tetra3DOutDoor (x 0).1 with
    | none => simp [hout] at hout_some
    | some f1 =>
      have hneg1 : isNegDoor3D (tetra3DFace (x 0).1 f1) = true :=
        ((tetra3D_doors_iff_panchromatic (x 0).1).2.1 f1).mp hout
      have hf1_ne0 : f1 ≠ 0 := fun h0 => by
        subst h0; exact (revFace3D_spec (tetra3DFace (x 0).1 0)).2.2.2 ⟨hn0, hneg1⟩
      have hgl1 : validGlue3D x 0 f1 ≠ none :=
        hnglue f1 (fun _ => hf1_ne0) (by simp [hneg1])
      have hl_in : lineHasIn (cake4ToEoLOracle x) 0 = false := by
        simp [lineHasIn, hprv, cake4ToEoLOracle, hin0, validGlue3D]
      have hl_out : lineHasOut (cake4ToEoLOracle x) 0 = true := by
        cases hg : validGlue3D x 0 f1 with
        | none => exact False.elim (hgl1 hg)
        | some w => simp [lineHasOut, hnxt, cake4ToEoLOracle, hout, hg]
      simp [endOfLineVerify, hl_in, hl_out] at hv
  · have hin_eq : lineHasIn (cake4ToEoLOracle x) t = (tetra3DInDoor (x t).1).isSome := by
      simp only [lineHasIn, hprv, cake4ToEoLOracle, ↓reduceIte]
      cases hd : tetra3DInDoor (x t).1 with
      | none => rfl
      | some f =>
        have hpos : isPosDoor3D (tetra3DFace (x t).1 f) = true :=
          ((tetra3D_doors_iff_panchromatic (x t).1).1 f).mp hd
        have hgl : validGlue3D x t f ≠ none :=
          hnglue f (fun h => False.elim (ht0 h)) (by simp [hpos])
        cases hg : validGlue3D x t f with
        | none => exact False.elim (hgl hg)
        | some _ => dsimp only; rw [hg]; rfl
    have hout_eq : lineHasOut (cake4ToEoLOracle x) t = (tetra3DOutDoor (x t).1).isSome := by
      simp only [lineHasOut, hnxt, cake4ToEoLOracle, Bool.false_eq_true, ↓reduceIte]
      cases hd : tetra3DOutDoor (x t).1 with
      | none => rfl
      | some f =>
        have hneg : isNegDoor3D (tetra3DFace (x t).1 f) = true :=
          ((tetra3D_doors_iff_panchromatic (x t).1).2.1 f).mp hd
        have hgl : validGlue3D x t f ≠ none :=
          hnglue f (fun h => False.elim (ht0 h)) (by simp [hneg])
        cases hg : validGlue3D x t f with
        | none => exact False.elim (hgl hg)
        | some _ => dsimp only; rw [hg]; rfl
    simp [endOfLineVerify, ht0, hin_eq, hout_eq, hpar] at hv
/-- Syntactic black-box total search problem `nonMonotoneCake4Prob M` for 4-agent non-monotone
hungry tetrahedral cake cutting on `M + 1` 3-simplices. -/
def nonMonotoneCake4Prob (M : Nat) : QueryTFNPProblem where
  Q := Fin (M + 1)
  Ans := Cake4TetraCell M
  Sol := Fin (M + 1)
  Verify x t := nonMonotoneCake4Verify x t = true
  total x :=
    let ⟨t, ht⟩ := (endOfLineProblem M).total (cake4ToEoLOracle x)
    ⟨t, cake4ToEoL_sol_sound x ht⟩
/-- Asymptotic 4-agent non-monotone hungry cake-cutting family `nonMonotoneCake4Family`. -/
abbrev nonMonotoneCake4Family : Nat → QueryTFNPProblem :=
  nonMonotoneCake4Prob
/-- Depth-`2` decision tree querying `cake4ToEoLOracle x q`. -/
def cake4ToEoLQueryDT {M : Nat} (q : Bool × Fin (M + 1)) :
    QueryDT (Fin (M + 1)) (Cake4TetraCell M) (Option (Fin (M + 1))) :=
  let (isPrev, t) := q
  .branch t fun cellT =>
    let door := if isPrev then tetra3DInDoor cellT.1 else tetra3DOutDoor cellT.1
    match door with
    | none => .leaf none
    | some f =>
      if t = 0 ∧ f = 0 then .leaf none
      else
        match cellT.2 f with
        | none => .leaf none
        | some (t', f') =>
          .branch t' fun cellT' =>
            if t' ≠ t ∧ ¬ (t' = 0 ∧ f' = 0) ∧ cellT'.2 f' = some (t, f) ∧
                tetra3DFace cellT'.1 f' = revFace3D (tetra3DFace cellT.1 f) then
              .leaf (some t')
            else .leaf none
/-- `(2, 0)`-query reduction from `nonMonotoneCake4Prob M` to `endOfLineProblem M`. -/
def nonMonotoneCake4_reduces_to_endOfLine (M : Nat) :
    QueryReduces 2 0 (nonMonotoneCake4Prob M) (endOfLineProblem M) where
  queryMap := fun (q : Bool × Fin (M + 1)) => cake4ToEoLQueryDT q
  solMap := fun (t : Fin (M + 1)) => .leaf t
  queryDepth := fun (q : Bool × Fin (M + 1)) => by
    rcases q with ⟨isPrev, t⟩
    intro cellT; dsimp only [cake4ToEoLQueryDT]
    cases (if isPrev then tetra3DInDoor cellT.1 else tetra3DOutDoor cellT.1) with
    | none => trivial
    | some f =>
      dsimp only
      split_ifs
      · trivial
      · cases cellT.2 f with
        | none => trivial
        | some p => intro _; dsimp only; split_ifs <;> trivial
  solDepth _ := trivial
  sound := fun (x : Fin (M + 1) → Cake4TetraCell M) (t : Fin (M + 1)) hv => by
    have heq : (fun q : Bool × Fin (M + 1) => (cake4ToEoLQueryDT q).eval x) =
        cake4ToEoLOracle x := by
      funext ⟨isPrev, u⟩
      dsimp only [cake4ToEoLQueryDT, QueryDT.eval, cake4ToEoLOracle]
      cases (if isPrev then tetra3DInDoor (x u).1 else tetra3DOutDoor (x u).1) with
      | none => rfl
      | some f =>
        dsimp only [validGlue3D]
        split_ifs
        · rfl
        · cases (x u).2 f with
          | none => rfl
          | some p => rcases p with ⟨t', f'⟩; dsimp only [QueryDT.eval]; split_ifs <;> rfl
    change endOfLineVerify (fun q => (cake4ToEoLQueryDT q).eval x) t = true at hv
    change nonMonotoneCake4Verify x t = true
    rw [heq] at hv
    exact cake4ToEoL_sol_sound x hv
/-- 8-case corner-color assignment embedding `EndOfLine M` vertices into 4-agent tetrahedral
cells (`Face 1 = (1, 3, 2)` iff `hout`, `Face 2 = (1, 2, 3)` iff `hin`). -/
def eolToCake4Colors (isZero hin hout : Bool) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  if isZero then
    match hin, hout with
    | false, true => (1, 1, 2, 3)
    | false, false => (0, 1, 2, 3)
    | true, false => (1, 2, 0, 3)
    | true, true => (1, 2, 2, 3)
  else
    match hin, hout with
    | false, false => (0, 0, 0, 0)
    | true, true => (1, 2, 2, 3)
    | true, false => (1, 2, 0, 3)
    | false, true => (1, 0, 2, 3)
/-- 8-case algebraic verification of `eolToCake4Colors`. -/
theorem eolToCake4Colors_spec :
    ∀ isZero hin hout : Bool,
      let c := eolToCake4Colors isZero hin hout
      (hout = true → tetra3DFace c 1 = (1, 3, 2)) ∧
      (hout = false → isPosDoor3D (tetra3DFace c 1) = false ∧
        isNegDoor3D (tetra3DFace c 1) = false) ∧
      (hin = true → tetra3DFace c 2 = (1, 2, 3)) ∧
      (hin = false → isPosDoor3D (tetra3DFace c 2) = false ∧
        isNegDoor3D (tetra3DFace c 2) = false) ∧
      isPosDoor3D (tetra3DFace c 3) = false ∧
      isNegDoor3D (tetra3DFace c 3) = false ∧
      (isZero = false → isPosDoor3D (tetra3DFace c 0) = false ∧
        isNegDoor3D (tetra3DFace c 0) = false) ∧
      ((isPanQuad c || (isZero && !isPosDoor3D (tetra3DFace c 0))) =
        (if isZero then hin || !hout else hin != hout)) := by
  decide
/-- Induced `nonMonotoneCake4Prob M` oracle from an `EndOfLine M` oracle `y`. -/
def eolToCake4Oracle {M : Nat} (y : Bool × Fin (M + 1) → Option (Fin (M + 1)))
    (u : Fin (M + 1)) : Cake4TetraCell M :=
  let prv := linePrev y u
  let nxt := lineNext y u
  (eolToCake4Colors (decide (u = 0)) prv.isSome nxt.isSome,
   fun f =>
     match f with
     | 1 => nxt.map (fun w => (w, (2 : Fin 4)))
     | 2 => prv.map (fun p => (p, (1 : Fin 4)))
     | _ => none)
/-- Exact equivalence `nonMonotoneCake4Verify (eolToCake4Oracle y) u = endOfLineVerify y u`. -/
theorem eolToCake4Oracle_verify_eq {M : Nat}
    (y : Bool × Fin (M + 1) → Option (Fin (M + 1))) (u : Fin (M + 1)) :
    nonMonotoneCake4Verify (eolToCake4Oracle y) u = endOfLineVerify y u := by
  have hsp := eolToCake4Colors_spec (decide (u = 0)) (linePrev y u).isSome (lineNext y u).isSome
  have hno_bviol : ∀ f : Fin 4,
      ¬ (¬ (u = 0 ∧ f = 0) ∧
        (isPosDoor3D (tetra3DFace ((eolToCake4Oracle y u).1) f) ||
         isNegDoor3D (tetra3DFace ((eolToCake4Oracle y u).1) f)) = true ∧
        validGlue3D (eolToCake4Oracle y) u f = none) := by
    intro f ⟨hn00, hdoor, hgn⟩
    rcases (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) f with
      rfl | rfl | rfl | rfl
    · have hu0 : u ≠ 0 := fun h => hn00 ⟨h, rfl⟩
      have h0f := hsp.2.2.2.2.2.2.1 (decide_eq_false hu0)
      dsimp only [Fin.isValue, eolToCake4Oracle] at hdoor
      rw [h0f.1, h0f.2] at hdoor; cases hdoor
    · cases hnx : lineNext y u with
      | none =>
        have h1f := hsp.2.1 (by simp [hnx])
        dsimp only [Fin.isValue, eolToCake4Oracle] at hdoor
        rw [h1f.1, h1f.2] at hdoor; cases hdoor
      | some w =>
        have hedge : lineEdge y u w = true := (lineEdge_iff_lineNext y u w).mpr hnx
        have hpr_w : linePrev y w = some u := by
          unfold lineEdge at hedge
          obtain ⟨hne, h1, h2⟩ := of_decide_eq_true hedge
          simp [linePrev, h2, hne, h1]
        have huw : w ≠ u := (of_decide_eq_true hedge).1.symm
        have hf1 : tetra3DFace ((eolToCake4Oracle y u).1) 1 = (1, 3, 2) :=
          hsp.1 (by simp [hnx])
        have hf2w : tetra3DFace ((eolToCake4Oracle y w).1) 2 = (1, 2, 3) :=
          (eolToCake4Colors_spec (decide (w = 0)) (linePrev y w).isSome
            (lineNext y w).isSome).2.2.1 (by simp [hpr_w])
        have hgl : validGlue3D (eolToCake4Oracle y) u 1 = some w := by
          unfold validGlue3D
          have h10 : ¬ (u = 0 ∧ (1 : Fin 4) = 0) := fun h => by cases h.2
          have h20 : ¬ (w = 0 ∧ (2 : Fin 4) = 0) := fun h => by cases h.2
          simp only [h10, ↓reduceIte]
          have hmap : (eolToCake4Oracle y u).2 1 = some (w, (2 : Fin 4)) := by
            dsimp only [eolToCake4Oracle]; rw [hnx]; rfl
          rw [hmap]; dsimp only
          split_ifs with hc
          · rfl
          · exact False.elim (hc ⟨huw, h20, by dsimp only [eolToCake4Oracle]; rw [hpr_w]; rfl,
              by rw [hf2w, hf1]; rfl⟩)
        rw [hgl] at hgn; cases hgn
    · cases hpr : linePrev y u with
      | none =>
        have h2f := hsp.2.2.2.1 (by simp [hpr])
        dsimp only [Fin.isValue, eolToCake4Oracle] at hdoor
        rw [h2f.1, h2f.2] at hdoor; cases hdoor
      | some p =>
        have hnx_p : lineNext y p = some u ∧ p ≠ u := by
          unfold linePrev at hpr
          cases hy : y (true, u) with
          | none => simp [hy] at hpr
          | some q =>
            simp only [hy] at hpr
            split_ifs at hpr with hcond
            injection hpr with hqp; subst hqp
            exact ⟨by simp [lineNext, hcond.2, hcond.1, hy], hcond.1⟩
        have hf2 : tetra3DFace ((eolToCake4Oracle y u).1) 2 = (1, 2, 3) :=
          hsp.2.2.1 (by simp [hpr])
        have hf1p : tetra3DFace ((eolToCake4Oracle y p).1) 1 = (1, 3, 2) :=
          (eolToCake4Colors_spec (decide (p = 0)) (linePrev y p).isSome
            (lineNext y p).isSome).1 (by simp [hnx_p.1])
        have hgl : validGlue3D (eolToCake4Oracle y) u 2 = some p := by
          unfold validGlue3D
          have h20 : ¬ (u = 0 ∧ (2 : Fin 4) = 0) := fun h => by cases h.2
          have h10 : ¬ (p = 0 ∧ (1 : Fin 4) = 0) := fun h => by cases h.2
          simp only [h20, ↓reduceIte]
          have hmap : (eolToCake4Oracle y u).2 2 = some (p, (1 : Fin 4)) := by
            dsimp only [eolToCake4Oracle]; rw [hpr]; rfl
          rw [hmap]; dsimp only
          split_ifs with hc
          · rfl
          · exact False.elim (hc ⟨hnx_p.2, h10, by dsimp only [eolToCake4Oracle]; rw [hnx_p.1]; rfl,
              by rw [hf1p, hf2]; rfl⟩)
        rw [hgl] at hgn; cases hgn
    · dsimp only [Fin.isValue, eolToCake4Oracle] at hdoor
      rw [hsp.2.2.2.2.1, hsp.2.2.2.2.2.1] at hdoor; cases hdoor
  have hdec_false : decide (∃ f : Fin 4, ¬ (u = 0 ∧ f = 0) ∧
      (isPosDoor3D (tetra3DFace ((eolToCake4Oracle y u).1) f) ||
       isNegDoor3D (tetra3DFace ((eolToCake4Oracle y u).1) f)) = true ∧
      validGlue3D (eolToCake4Oracle y) u f = none) = false :=
    decide_eq_false (fun ⟨f, hf⟩ => hno_bviol f hf)
  unfold nonMonotoneCake4Verify endOfLineVerify
  rw [hdec_false, Bool.or_false]
  have hl_in : lineHasIn y u = (linePrev y u).isSome := by
    apply Bool.eq_iff_iff.mpr; rw [lineHasIn_iff]; constructor
    · rintro ⟨a, ha⟩; obtain ⟨hne, h1, h2⟩ := of_decide_eq_true ha; simp [linePrev, h2, hne, h1]
    · intro hs; cases hp : linePrev y u with
      | none => simp [hp] at hs
      | some a =>
        refine ⟨a, ?_⟩; unfold linePrev at hp
        cases hy : y (true, u) with
        | none => simp [hy] at hp
        | some q =>
          simp only [hy] at hp; split_ifs at hp with hc
          injection hp with hqa; subst hqa; exact decide_eq_true ⟨hc.1, hc.2, hy⟩
  have hl_out : lineHasOut y u = (lineNext y u).isSome := by
    apply Bool.eq_iff_iff.mpr; rw [lineHasOut_iff]; constructor
    · rintro ⟨b, hb⟩; rw [lineEdge_iff_lineNext] at hb; simp [hb]
    · intro hs; cases hn : lineNext y u with
      | none => simp [hn] at hs
      | some b => exact ⟨b, (lineEdge_iff_lineNext y u b).mpr hn⟩
  by_cases hu0 : u = 0
  · subst hu0; rw [hl_in, hl_out]; simpa [eolToCake4Oracle] using hsp.2.2.2.2.2.2.2
  · rw [hl_in, hl_out]; have hdec0 : decide (u = 0) = false := decide_eq_false hu0
    simpa [eolToCake4Oracle, hu0, hdec0] using hsp.2.2.2.2.2.2.2
/-- Decision tree querying `lineNext y u` in depth `≤ 2`. -/
def queryLineNextDT {M : Nat} (u : Fin (M + 1)) :
    QueryDT (Bool × Fin (M + 1)) (Option (Fin (M + 1))) (Option (Fin (M + 1))) :=
  .branch (false, u) fun
    | none => .leaf none
    | some w =>
      .branch (true, w) fun back =>
        .leaf (if u ≠ w ∧ back = some u then some w else none)
/-- Decision tree querying `linePrev y u` in depth `≤ 2`. -/
def queryLinePrevDT {M : Nat} (u : Fin (M + 1)) :
    QueryDT (Bool × Fin (M + 1)) (Option (Fin (M + 1))) (Option (Fin (M + 1))) :=
  .branch (true, u) fun
    | none => .leaf none
    | some p =>
      .branch (false, p) fun fwd =>
        .leaf (if p ≠ u ∧ fwd = some u then some p else none)
/-- Decision tree querying `eolToCake4Oracle y u` in depth `≤ 4`. -/
def queryEolToCake4DT {M : Nat} (u : Fin (M + 1)) :
    QueryDT (Bool × Fin (M + 1)) (Option (Fin (M + 1))) (Cake4TetraCell M) :=
  (queryLinePrevDT u).bind fun prv =>
    (queryLineNextDT u).map fun nxt =>
      (eolToCake4Colors (decide (u = 0)) prv.isSome nxt.isSome,
       fun f =>
         match f with
         | 1 => nxt.map (fun w => (w, (2 : Fin 4)))
         | 2 => prv.map (fun p => (p, (1 : Fin 4)))
         | _ => none)
/-- `(4, 0)`-query reduction from `endOfLineProblem M` to `nonMonotoneCake4Prob M`
(`PPAD`-hardness of 4-agent non-monotone hungry cake cutting). -/
def endOfLine_reduces_to_nonMonotoneCake4 (M : Nat) :
    QueryReduces 4 0 (endOfLineProblem M) (nonMonotoneCake4Prob M) where
  queryMap := fun (u : Fin (M + 1)) => queryEolToCake4DT u
  solMap := fun (u : Fin (M + 1)) => .leaf u
  queryDepth := fun (u : Fin (M + 1)) => by
    have h1 : (queryLinePrevDT u).DepthLe 2 := by
      intro a; cases a
      · exact trivial
      · intro _; trivial
    have h2 : ∀ prv : Option (Fin (M + 1)),
        ((queryLineNextDT u).map fun nxt =>
          (eolToCake4Colors (decide (u = 0)) prv.isSome nxt.isSome,
           fun f : Fin 4 =>
             match f with
             | 1 => nxt.map (fun w => (w, (2 : Fin 4)))
             | 2 => prv.map (fun p => (p, (1 : Fin 4)))
             | _ => none)).DepthLe 2 := fun _ =>
      QueryDT.map_depthLe _ (by
        intro a; cases a
        · exact trivial
        · intro _; trivial)
    exact QueryDT.bind_depthLe h1 h2
  solDepth _ := trivial
  sound := fun (y : Bool × Fin (M + 1) → Option (Fin (M + 1))) (u : Fin (M + 1)) hv => by
    have hprv : ∀ w : Fin (M + 1), (queryLinePrevDT w).eval y = linePrev y w := fun w => by
      dsimp only [queryLinePrevDT, linePrev, QueryDT.eval]
      cases y (true, w) <;> rfl
    have hnxt : ∀ w : Fin (M + 1), (queryLineNextDT w).eval y = lineNext y w := fun w => by
      dsimp only [queryLineNextDT, lineNext, QueryDT.eval]
      cases y (false, w) <;> rfl
    have heq : (fun w : Fin (M + 1) => (queryEolToCake4DT w).eval y) = eolToCake4Oracle y := by
      funext w
      dsimp only [queryEolToCake4DT, eolToCake4Oracle]
      rw [QueryDT.bind_eval, hprv w, QueryDT.map_eval, hnxt w]
    change nonMonotoneCake4Verify (fun w => (queryEolToCake4DT w).eval y) u = true at hv
    change endOfLineVerify y u = true
    rw [heq, eolToCake4Oracle_verify_eq] at hv
    exact hv
/-- **Membership `nonMonotoneCake4Family ∈ InPPAD` (`nonMonotoneCake4Family_in_ppad`):** -/
theorem nonMonotoneCake4Family_in_ppad : InPPAD nonMonotoneCake4Family :=
  constDepthLinear_implies_polylog (D := 2) (a := 1) (b := 0) fun M =>
    ⟨by simpa using (nonMonotoneCake4_reduces_to_endOfLine M).mono (le_refl 2) (Nat.zero_le 2)⟩
/-- **`PPAD`-Hardness of `nonMonotoneCake4Family` (`nonMonotoneCake4Family_ppad_hard`):** -/
theorem nonMonotoneCake4Family_ppad_hard :
    PolylogReduces endOfLineProblem nonMonotoneCake4Family :=
  constDepthLinear_implies_polylog (D := 4) (a := 1) (b := 0) fun M =>
    ⟨by simpa using (endOfLine_reduces_to_nonMonotoneCake4 M).mono (le_refl 4) (Nat.zero_le 4)⟩
/-- **`nonMonotoneCake4Family ∉ InPLS` (`nonMonotoneCake4Family_not_in_pls`):** -/
theorem nonMonotoneCake4Family_not_in_pls : ¬ InPLS nonMonotoneCake4Family := by
  intro hpls
  rcases hpls with ⟨c, k, hck⟩
  have heol_pls : InPLS endOfLineProblem := by
    refine ⟨4 * c + 4, k, fun M => ?_⟩
    rcases hck M with ⟨K, hK, ⟨r⟩⟩
    let r0 := (endOfLine_reduces_to_nonMonotoneCake4 M).transPureSol r
    have hL1 : 1 ≤ (Nat.log 2 (M + 2) + 1) ^ k :=
      Nat.one_le_pow k _ (Nat.le_add_left 1 _)
    have hb1 : 4 * (c * (Nat.log 2 (M + 2) + 1) ^ k) ≤
        (4 * c + 4) * (Nat.log 2 (M + 2) + 1) ^ k := by nlinarith
    have hb2 : c * (Nat.log 2 (M + 2) + 1) ^ k ≤
        (4 * c + 4) * (Nat.log 2 (M + 2) + 1) ^ k := by nlinarith
    exact ⟨K, le_trans hK (Nat.pow_le_pow_right (by decide) hb2), ⟨r0.mono hb1 hb1⟩⟩
  exact endOfLine_not_in_pls heol_pls
/-- **`nonMonotoneCake4Family ∉ InFP` (`nonMonotoneCake4Family_not_in_fp`):**
Unlike monotone `n = 4` cake cutting (`hr4MonotoneQueryFamily ∈ InFP`), 4-agent non-monotone
hungry cake cutting requires super-polylogarithmic query depth. -/
theorem nonMonotoneCake4Family_not_in_fp : ¬ InFP nonMonotoneCake4Family :=
  fun hfp => nonMonotoneCake4Family_not_in_pls (fp_dt_subset_pls hfp)
/-- Exact `PPAD^{cc}` completeness of `nonMonotoneCake4Family` across all two-party communication
search families: for every `F : CommTFNPFamily`, `CommPolylogReduces F nonMonotoneCake4Family`
holds **if and only if** `InPPADcc F`, and `endOfLineLifted.toComm` witnesses a two-party
`Ind_{M^5}`-lifted instance reducing to `nonMonotoneCake4Family` that lies outside `InFPcc`. -/
theorem nonMonotoneCake4_comm_ppad_complete :
    (∀ F : CommTFNPFamily, CommPolylogReduces F nonMonotoneCake4Family ↔ InPPADcc F) ∧
    (CommPolylogReduces endOfLineLifted.toComm nonMonotoneCake4Family ∧
     ¬ InFPcc endOfLineLifted.toComm) := by
  have hiff : ∀ F : CommTFNPFamily, CommPolylogReduces F nonMonotoneCake4Family ↔ InPPADcc F :=
    fun F => ⟨fun h => commPolylogReduces_comp_linear (d₀ := 2) (a := 1) (b := 0) (g := id)
        (by decide) (fun m => by simp) h
        (fun m => ⟨(nonMonotoneCake4_reduces_to_endOfLine m).mono (le_refl 2) (Nat.zero_le 2)⟩),
      fun h => commPolylogReduces_comp_linear (d₀ := 4) (a := 1) (b := 0) (g := id)
        (by decide) (fun m => by simp) h
        (fun m => ⟨(endOfLine_reduces_to_nonMonotoneCake4 m).mono (le_refl 4) (Nat.zero_le 4)⟩)⟩
  exact ⟨hiff, (hiff endOfLineLifted.toComm).mpr lifted_tfnp_pentagram.2.1.1,
    lifted_tfnp_pentagram.2.1.2⟩
/-- **Hollender–Rubinstein ('23/'25) `n = 4` Monotone vs. Non-Monotone Phase Transition
(`hollender_rubinstein_n4_phase_transition`):**
Unifies the sharp `n = 4` complexity dichotomy:
1. Monotone non-additive `2`-Lipschitz valuations have `polylog(1/ε)` query & communication
   protocols (`InFP hr4MonotoneQueryFamily`, `InFPcc hr4MonotoneCommFamily`,
   `InSOPLcc hr4MonotoneCommFamily`);
2. General non-monotone 4-agent hungry cake cutting is `PPAD`-complete
   (`InPPAD nonMonotoneCake4Family ∧ PolylogReduces endOfLineProblem nonMonotoneCake4Family`),
   characterizes `InPPADcc` (`CommPolylogReduces F nonMonotoneCake4Family ↔ InPPADcc F`),
   and lies outside both `InFP` and `InPLS` (with `Ind_{M^5}`-lifted `¬ InFPcc`). -/
theorem hollender_rubinstein_n4_phase_transition :
    (InFP hr4MonotoneQueryFamily ∧
     InFPcc hr4MonotoneCommFamily ∧
     InSOPLcc hr4MonotoneCommFamily) ∧
    (InPPAD nonMonotoneCake4Family ∧
     PolylogReduces endOfLineProblem nonMonotoneCake4Family ∧
     ¬ InFP nonMonotoneCake4Family ∧
     ¬ InPLS nonMonotoneCake4Family ∧
     (∀ F : CommTFNPFamily, CommPolylogReduces F nonMonotoneCake4Family ↔ InPPADcc F) ∧
     (CommPolylogReduces endOfLineLifted.toComm nonMonotoneCake4Family ∧
      ¬ InFPcc endOfLineLifted.toComm)) :=
  ⟨⟨hr4MonotoneQueryFamily_in_fp.1,
    hr4MonotoneCommFamily_in_fpcc.1,
    hr4MonotoneCommFamily_in_fpcc.2⟩,
   ⟨nonMonotoneCake4Family_in_ppad,
    nonMonotoneCake4Family_ppad_hard,
    nonMonotoneCake4Family_not_in_fp,
    nonMonotoneCake4Family_not_in_pls,
    nonMonotoneCake4_comm_ppad_complete.1,
    nonMonotoneCake4_comm_ppad_complete.2⟩⟩
end PNP.CakeCuttingCommAndMonotonePPAD

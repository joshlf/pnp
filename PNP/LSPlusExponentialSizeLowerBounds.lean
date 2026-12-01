/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LovaszThetaSDPInterpolation
import PNP.BrokenMosquitoScreenRealLB
import PNP.HrubesPudlakRandomCNFCPLB
import PNP.BussFregePHPPolyProof
import PNP.ExtendedResEquivEF

/-!
# Unconditional `2^{n^{Ω(1)}}` DAG Proof-Size Lower Bounds for `LS₀`, Split-Local `LS₊`, and Separations

This module combines the monotone real-circuit feasible interpolation engines of
`PNP.PudlakDashLSFeasibleInterpolation` and `PNP.DashLSPlusSDPInterpolation` and the semidefinite
Lovász `ϑ` separation of `PNP.LovaszThetaSDPInterpolation` with the monotone real-circuit lower
bounds on `Clique–Coloring`, Broken Mosquito Screen (`BMS_m`), and Hrubeš–Pudlák random
`Θ(log n)`-CNFs:

1. **`Clique–Coloring` Unconditional `2^{n^{Ω(1)}}` DAG Proof-Size Lower Bounds (Standard & Tight):**
   - Proves `cliqueColoringSplitCNF_zNegOnlyInB` (complementing `cliqueColoringSplitCNF_zPosOnlyInA`).
   - Proves `2^{Ω(n^{1/8})}` and tight `2^{Ω((n / log² n)^{1/6})}` DAG proof-size lower bounds
     on `cliqueColoringSplitCNF n (t^2 + 1)` for:
     - **unrestricted `PureLS0DAGProof`** (branching freely on `X`, `Y`, and shared `Z` variables),
     - **split-local `LS0SplitDAGProof`** (`LS₀` + Cutting Planes + block-local Gomory split cuts),
     - **split-local `LSPlusDAGProof`** (semidefinite `LS₊` with block-local lifts and square cuts).

2. **Broken Mosquito Screen (`BMS_m`) `2^{Ω(m^{1/6})}` DAG Proof-Size Lower Bounds:**
   - Proves `2^r ≤ 2 * π.size + 1` (`2^(r - 1) ≤ π.size`) for every unrestricted `PureLS0DAGProof`
     and split-local `LS0SplitDAGProof`, and `2^r ≤ 2 * π.wireSize + 1` (`2^(r - 1) ≤ π.wireSize`)
     for every split-local `LSPlusDAGProof` refuting `(bmsSplitCNF m).toCNF` (`m ≥ 128 r⁶ + 2`).

3. **Hrubeš–Pudlák Random `Θ(log n)`-CNF High-Probability `2^{Ω(n^{1/8})}` DAG Lower Bounds:**
   - Bridges any `AllBinaryMRC` `IsRealUnsatCertificate F.toCNF C` on `HrubesPudlakGoodKCNF n₀ F`
     (`112 ≤ Nat.log2 n₀`) through `hp_unsatCert_subcnf_projection` and `hp_gamma_mrc_exp_lb`.
   - Proves that a `≥ 1 - 2^(-hpParamL n₀)` fraction of random `Θ(log n)`-CNFs are unsatisfiable
     and require DAG size `≥ 2^(hpParamT n₀ - 3)` (`2^Ω(n₀^(1/8))`) in both unrestricted
     `PureLS0DAGProof` and block-local `LS0SplitDAGProof`.

4. **`1`-Round `LS₊` SDP Interpolation, Tight Lovász `ϑ` Separation, & Frege / `EF` Contrast:**
   - Instantiates Dash's polynomial-size `MonotoneSDPCircuit` interpolation on both
     `cliqueColoringSplitCNF` and `bmsSplitCNF` (`lsPlus_round1_clique_coloring_and_bms_msdp`).
   - Pairs the explicit `O(n²)` `lovaszThetaMSDP` circuit with the tight `2^{Ω((n / log² n)^{1/6})}`
     `MonotoneRealCircuit` lower bound (`lsPlus_msdp_vs_monotone_real_tight_separation`).
   - Synthesizes the full lower-bound and separation landscape against polynomial `PHP_n` proofs
     in `PureLS0DAGProof`, `1`-round `LSPlusDAGProof`, and `Frege` plus `EF ≡_p ER`
     (`ls_lsplus_exponential_lb_and_separation_synthesis`).

## Verified Literature Venues

- **László Lovász & Alexander Schrijver (1991):** *Cones of matrices and set-functions and
  0–1 optimization*, *SIAM Journal on Optimization* 1(2):166–190, 1991.
- **Pavel Pudlák (1999):** *On the complexity of the propositional calculus*, in *Sets and Proofs*
  (London Mathematical Society Lecture Note Series 258), Cambridge University Press, 1999,
  pp. 197–218.
- **Sanjeeb Dash (2002 / 2005):** *An exponential lower bound on the length of some classes of
  branch-and-cut proofs*, *IPCO 2002* / *Mathematics of Operations Research* 30(3):678–700, 2005,
  `doi:10.1287/moor.1050.0151`.
- **Sanjeeb Dash (2010):** *Exponential lower bounds for cutting-plane proofs on restricted
  branching rules*, *Operations Research Letters* 38(2):109–114, 2010.
- **Pavel Hrubeš & Pavel Pudlák (2017):** *Random formulas, monotone circuits, and interpolation*,
  *FOCS 2017*, pp. 121–131.
- **Noah Fleming, Denis Pankratov, Toniann Pitassi, & Robert Robere (2017) / Ankit Garg, Mika Göös,
  Pritish Kamath, & Dmitry Sokolov (2018):** *Monotone circuit lower bounds from resolution* /
  *Random CNFs are hard for Cutting Planes*, *STOC 2018*.
- **Samuel R. Buss (1987):** *Polynomial size proofs of the propositional pigeonhole principle*,
  *Journal of Symbolic Logic* 52(4):916–927, 1987.
-/

namespace PNP.LSPlusExponentialSizeLowerBounds

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneUnsatCertificateCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.BitPigeonholeCPLowerBound
open PNP.CuttingPlanesRealInterpolationCore
open PNP.BrokenMosquitoScreenRealLB
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.BussFregePHP
open PNP.ExtendedResAndPR
open PNP.LSAndLSPlusDAGProofCore
open PNP.LSPlusSemidefiniteCore
open PNP.PudlakDashLSFeasibleInterpolation
open PNP.DashLSPlusSDPInterpolation
open PNP.LovaszThetaSDPInterpolation

/-! ## Section 1: `Clique–Coloring` Polarity & `2^{n^{Ω(1)}}` DAG Size Lower Bounds -/

private theorem two_pow_pred_le_of_two_mul_add_one {t s : Nat} (ht : 1 ≤ t)
    (h : 2 ^ t ≤ 2 * s + 1) : 2 ^ (t - 1) ≤ s := by
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  omega

/-- Every shared edge variable `z` appears only negatively in the coloring half `clausesB` of
`cliqueColoringSplitCNF n k`. -/
theorem cliqueColoringSplitCNF_zNegOnlyInB (n k : Nat) :
    SplitCNF.zNegOnlyInB (cliqueColoringSplitCNF n k) := by
  intro c hc l hl hz
  have hz' : k * n + n * (k - 1) ≤ l.var.val := of_decide_eq_true hz
  dsimp only [cliqueColoringSplitCNF] at hc
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp hl
    dsimp only [splitVarY] at hz'
    have := (colorSlotVar n k u col).isLt; omega
  · simp only [ccClausesB2, List.mem_flatMap] at h2
    obtain ⟨u, _, v, _, hmem⟩ := h2
    split_ifs at hmem with huv
    · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · dsimp only [splitVarY] at hz'; have := (colorSlotVar n k u col).isLt; omega
      · dsimp only [splitVarY] at hz'; have := (colorSlotVar n k v col).isLt; omega
      · rfl
    · cases hmem

private theorem separatesMRCCliqueColoring_of_split {n k : Nat}
    {I : MonotoneRealCircuit (n * n)}
    (hsep : SeparatesMRC I
      (fun z => ∃ x : Assignment (k * n), (cliqueColoringSplitCNF n k).evalA x z = true)
      (fun z => ∃ y : Assignment (n * (k - 1)), (cliqueColoringSplitCNF n k).evalB y z = true)) :
    SeparatesMRCCliqueColoring n k I :=
  ⟨fun K hK => hsep.1 (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
   fun col => hsep.2 (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩

/-- **Pudlák (1999) + Dash (2002 / 2005 *MOR*) `Clique–Coloring` `2^{Ω(n^{1/8})}` DAG Lower Bound
for Split-Local `LS₀` + Split Cuts (`ls0SplitDAG_clique_coloring_exp_size_lb`):**
For every `2 ≤ t` and `2048 * t^8 ≤ n`, every split-local `LS0SplitDAGProof` refuting
`(cliqueColoringSplitCNF n (t^2 + 1)).toCNF` has `2^t ≤ 2 * π.size + 1` and `2^(t - 1) ≤ π.size`. -/
theorem ls0SplitDAG_clique_coloring_exp_size_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : LS0SplitDAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)
    (hloc : IsSplitLocalProof (cliqueColoringSplitCNF n (t ^ 2 + 1)) π) :
    2 ^ t ≤ 2 * π.size + 1 ∧ 2 ^ (t - 1) ≤ π.size := by
  have hinterp := ls0Split_extracts_monotone_real_interpolant
    (cliqueColoringSplitCNF n (t ^ 2 + 1))
    (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π hloc
  have hlb := monotone_real_circuit_clique_coloring_exp_lb ht hn
    (strictlySeparatesMRCCliqueColoring_of_separates
      (separatesMRCCliqueColoring_of_split hinterp.2.2))
  have hmax : maxZLiterals (cliqueColoringSplitCNF n (t ^ 2 + 1)).clausesA ≤ 1 :=
    cliqueColoringSplitCNF_maxZLiterals_le_one n (t ^ 2 + 1)
  have hm2 : max 2 (maxZLiterals (cliqueColoringSplitCNF n (t ^ 2 + 1)).clausesA) = 2 := by omega
  have hsz : 2 ^ t ≤ 2 * π.size + 1 := by
    have h1 := hinterp.2.1; rw [hm2] at h1; exact le_trans hlb h1
  exact ⟨hsz, two_pow_pred_le_of_two_mul_add_one (by omega) hsz⟩

/-- **Unconditional `Clique–Coloring` `2^{Ω(n^{1/8})}` DAG Lower Bound for Unrestricted Pure
`LS₀` (`N₀`) Proofs (`pureLS0DAG_clique_coloring_exp_size_lb`):**
Applies to every unrestricted `PureLS0DAGProof` (branching freely on `X`, `Y`, and shared `Z`
variables) with zero split-locality side condition. -/
theorem pureLS0DAG_clique_coloring_exp_size_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : PureLS0DAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ 2 * π.size + 1 ∧ 2 ^ (t - 1) ≤ π.size :=
  ls0SplitDAG_clique_coloring_exp_size_lb ht hn π.toLS0SplitDAGProof
    (pureLS0DAG_isSplitLocal (cliqueColoringSplitCNF n (t ^ 2 + 1)) π)

/-- **Dash (2002 / 2005 *MOR*) `Clique–Coloring` `2^{Ω(n^{1/8})}` DAG Lower Bound for Split-Local
Semidefinite `LS₊` (`lsPlusSplitLocal_clique_coloring_exp_size_lb`):**
For every `2 ≤ t` and `2048 * t^8 ≤ n`, every split-local semidefinite `LSPlusDAGProof` refuting
`(cliqueColoringSplitCNF n (t^2 + 1)).toCNF` has `2^t ≤ 2 * π.wireSize + 1` and
`2^(t - 1) ≤ π.wireSize`. -/
theorem lsPlusSplitLocal_clique_coloring_exp_size_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : LSPlusDAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)
    (hloc : IsSplitLocalLSPlusProof (cliqueColoringSplitCNF n (t ^ 2 + 1)) π) :
    2 ^ t ≤ 2 * π.wireSize + 1 ∧ 2 ^ (t - 1) ≤ π.wireSize := by
  have hinterp := lsPlusSplit_extracts_monotone_real_interpolant
    (cliqueColoringSplitCNF n (t ^ 2 + 1))
    (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π hloc
  have hlb := monotone_real_circuit_clique_coloring_exp_lb ht hn
    (strictlySeparatesMRCCliqueColoring_of_separates
      (separatesMRCCliqueColoring_of_split hinterp.2.2))
  have hmax : maxZLiterals (cliqueColoringSplitCNF n (t ^ 2 + 1)).clausesA ≤ 1 :=
    cliqueColoringSplitCNF_maxZLiterals_le_one n (t ^ 2 + 1)
  have hm2 : max 2 (maxZLiterals (cliqueColoringSplitCNF n (t ^ 2 + 1)).clausesA) = 2 := by omega
  have hsz : 2 ^ t ≤ 2 * π.wireSize + 1 := by
    have h1 := hinterp.2.1; rw [hm2] at h1; exact le_trans hlb h1
  exact ⟨hsz, two_pow_pred_le_of_two_mul_add_one (by omega) hsz⟩

/-- **Tight `2^{Ω((n / log² n)^{1/6})}` `Clique–Coloring` DAG Lower Bound for Split-Local
`LS₀` + Split Cuts (`ls0SplitDAG_clique_coloring_tight_exp_size_lb`).** -/
theorem ls0SplitDAG_clique_coloring_tight_exp_size_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    (π : LS0SplitDAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)
    (hloc : IsSplitLocalProof (cliqueColoringSplitCNF n (t ^ 2 + 1)) π) :
    2 ^ t ≤ 2 * π.size + 1 ∧ 2 ^ (t - 1) ≤ π.size := by
  have hinterp := ls0Split_extracts_monotone_real_interpolant
    (cliqueColoringSplitCNF n (t ^ 2 + 1))
    (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π hloc
  have hlb := monotone_real_circuit_clique_coloring_tight_exp_lb ht hn
    (strictlySeparatesMRCCliqueColoring_of_separates
      (separatesMRCCliqueColoring_of_split hinterp.2.2))
  have hmax : maxZLiterals (cliqueColoringSplitCNF n (t ^ 2 + 1)).clausesA ≤ 1 :=
    cliqueColoringSplitCNF_maxZLiterals_le_one n (t ^ 2 + 1)
  have hm2 : max 2 (maxZLiterals (cliqueColoringSplitCNF n (t ^ 2 + 1)).clausesA) = 2 := by omega
  have hsz : 2 ^ t ≤ 2 * π.size + 1 := by
    have h1 := hinterp.2.1; rw [hm2] at h1; exact le_trans hlb h1
  exact ⟨hsz, two_pow_pred_le_of_two_mul_add_one (by omega) hsz⟩

/-- **Unconditional Tight `2^{Ω((n / log² n)^{1/6})}` `Clique–Coloring` DAG Lower Bound for
Unrestricted Pure `LS₀` (`N₀`) Proofs (`pureLS0DAG_clique_coloring_tight_exp_size_lb`).** -/
theorem pureLS0DAG_clique_coloring_tight_exp_size_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    (π : PureLS0DAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ 2 * π.size + 1 ∧ 2 ^ (t - 1) ≤ π.size :=
  ls0SplitDAG_clique_coloring_tight_exp_size_lb ht hn π.toLS0SplitDAGProof
    (pureLS0DAG_isSplitLocal (cliqueColoringSplitCNF n (t ^ 2 + 1)) π)

/-- **Tight `2^{Ω((n / log² n)^{1/6})}` `Clique–Coloring` DAG Lower Bound for Split-Local
Semidefinite `LS₊` (`lsPlusSplitLocal_clique_coloring_tight_exp_size_lb`).** -/
theorem lsPlusSplitLocal_clique_coloring_tight_exp_size_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    (π : LSPlusDAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)
    (hloc : IsSplitLocalLSPlusProof (cliqueColoringSplitCNF n (t ^ 2 + 1)) π) :
    2 ^ t ≤ 2 * π.wireSize + 1 ∧ 2 ^ (t - 1) ≤ π.wireSize := by
  have hinterp := lsPlusSplit_extracts_monotone_real_interpolant
    (cliqueColoringSplitCNF n (t ^ 2 + 1))
    (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π hloc
  have hlb := monotone_real_circuit_clique_coloring_tight_exp_lb ht hn
    (strictlySeparatesMRCCliqueColoring_of_separates
      (separatesMRCCliqueColoring_of_split hinterp.2.2))
  have hmax : maxZLiterals (cliqueColoringSplitCNF n (t ^ 2 + 1)).clausesA ≤ 1 :=
    cliqueColoringSplitCNF_maxZLiterals_le_one n (t ^ 2 + 1)
  have hm2 : max 2 (maxZLiterals (cliqueColoringSplitCNF n (t ^ 2 + 1)).clausesA) = 2 := by omega
  have hsz : 2 ^ t ≤ 2 * π.wireSize + 1 := by
    have h1 := hinterp.2.1; rw [hm2] at h1; exact le_trans hlb h1
  exact ⟨hsz, two_pow_pred_le_of_two_mul_add_one (by omega) hsz⟩

/-! ## Section 2: Broken Mosquito Screen (`BMS_m`) `2^{Ω(m^{1/6})}` DAG Size Lower Bounds -/

private theorem separatesBMS_of_split {m : Nat}
    {I : MonotoneRealCircuit (bmsVertices m * bmsVertices m)}
    (hwf : I.WellFormed)
    (hsep : SeparatesMRC I
      (fun z => ∃ x : Assignment (bmsVertices m * bmsVertices m), (bmsSplitCNF m).evalA x z = true)
      (fun z => ∃ y : Assignment (bmsVertices m * bmsVertices m), (bmsSplitCNF m).evalB y z = true)) :
    SeparatesBMS m I :=
  ⟨hwf,
   fun p => hsep.1 (graphToAssign (bmsGoodGraph m p)) ⟨encodeBMSPerm m p, bmsSplitCNF_evalA_of_perm m p⟩,
   fun q => hsep.2 (graphToAssign (bmsBadGraph m q)) ⟨encodeBMSPerm m q, bmsSplitCNF_evalB_of_perm m q⟩⟩

/-- **Broken Mosquito Screen (`BMS_m`) `2^{Ω(m^{1/6})}` DAG Size Lower Bound for Split-Local
`LS₀` + Split Cuts (`ls0SplitDAG_bms_exp_size_lb`):**
For every `2 ≤ r` and `128 * r^6 + 2 ≤ m`, every split-local `LS0SplitDAGProof` refuting
`(bmsSplitCNF m).toCNF` has `2^r ≤ 2 * π.size + 1` and `2^(r - 1) ≤ π.size`. -/
theorem ls0SplitDAG_bms_exp_size_lb {m r : Nat}
    (hr : 2 ≤ r) (hm : 128 * r ^ 6 + 2 ≤ m)
    (π : LS0SplitDAGProof (bmsSplitCNF m).toCNF)
    (hloc : IsSplitLocalProof (bmsSplitCNF m) π) :
    2 ^ r ≤ 2 * π.size + 1 ∧ 2 ^ (r - 1) ≤ π.size := by
  have hinterp := ls0Split_extracts_monotone_real_interpolant
    (bmsSplitCNF m) (bmsSplitCNF_zPosOnlyInA m) π hloc
  have hlb := monotone_real_circuit_bms_exp_lb hr hm
    (separatesBMS_of_split hinterp.1 hinterp.2.2)
  have hmax : maxZLiterals (bmsSplitCNF m).clausesA ≤ 1 := (bmsSplitCNF_maxZLiterals_le_one m).1
  have hm2 : max 2 (maxZLiterals (bmsSplitCNF m).clausesA) = 2 := by omega
  have hsz : 2 ^ r ≤ 2 * π.size + 1 := by
    have h1 := hinterp.2.1; rw [hm2] at h1; exact le_trans hlb h1
  exact ⟨hsz, two_pow_pred_le_of_two_mul_add_one (by omega) hsz⟩

/-- **Unconditional Broken Mosquito Screen (`BMS_m`) `2^{Ω(m^{1/6})}` DAG Size Lower Bound for
Unrestricted Pure `LS₀` (`N₀`) Proofs (`pureLS0DAG_bms_exp_size_lb`):**
Applies to every unrestricted `PureLS0DAGProof` with zero split-locality side condition. -/
theorem pureLS0DAG_bms_exp_size_lb {m r : Nat}
    (hr : 2 ≤ r) (hm : 128 * r ^ 6 + 2 ≤ m)
    (π : PureLS0DAGProof (bmsSplitCNF m).toCNF) :
    2 ^ r ≤ 2 * π.size + 1 ∧ 2 ^ (r - 1) ≤ π.size :=
  ls0SplitDAG_bms_exp_size_lb hr hm π.toLS0SplitDAGProof
    (pureLS0DAG_isSplitLocal (bmsSplitCNF m) π)

/-- **Broken Mosquito Screen (`BMS_m`) `2^{Ω(m^{1/6})}` DAG Size Lower Bound for Split-Local
Semidefinite `LS₊` (`lsPlusSplitLocal_bms_exp_size_lb`):**
For every `2 ≤ r` and `128 * r^6 + 2 ≤ m`, every split-local semidefinite `LSPlusDAGProof`
refuting `(bmsSplitCNF m).toCNF` has `2^r ≤ 2 * π.wireSize + 1` and `2^(r - 1) ≤ π.wireSize`. -/
theorem lsPlusSplitLocal_bms_exp_size_lb {m r : Nat}
    (hr : 2 ≤ r) (hm : 128 * r ^ 6 + 2 ≤ m)
    (π : LSPlusDAGProof (bmsSplitCNF m).toCNF)
    (hloc : IsSplitLocalLSPlusProof (bmsSplitCNF m) π) :
    2 ^ r ≤ 2 * π.wireSize + 1 ∧ 2 ^ (r - 1) ≤ π.wireSize := by
  have hinterp := lsPlusSplit_extracts_monotone_real_interpolant
    (bmsSplitCNF m) (bmsSplitCNF_zPosOnlyInA m) π hloc
  have hlb := monotone_real_circuit_bms_exp_lb hr hm
    (separatesBMS_of_split hinterp.1 hinterp.2.2)
  have hmax : maxZLiterals (bmsSplitCNF m).clausesA ≤ 1 := (bmsSplitCNF_maxZLiterals_le_one m).1
  have hm2 : max 2 (maxZLiterals (bmsSplitCNF m).clausesA) = 2 := by omega
  have hsz : 2 ^ r ≤ 2 * π.wireSize + 1 := by
    have h1 := hinterp.2.1; rw [hm2] at h1; exact le_trans hlb h1
  exact ⟨hsz, two_pow_pred_le_of_two_mul_add_one (by omega) hsz⟩

/-! ## Section 3: Hrubeš–Pudlák Random `Θ(log n)`-CNF `2^{Ω(n^{1/8})}` DAG Lower Bounds -/

private def listFilterIdxMapL {α : Type*} (p : α → Bool) :
    (l : List α) → Fin l.length → Option (Fin (l.filter p).length)
  | [], i => Fin.elim0 i
  | a :: as, i =>
      Fin.cases
        (if h : p a = true then some ⟨0, by simp [h]⟩ else none)
        (fun i' =>
          (listFilterIdxMapL p as i').map fun j =>
            if h : p a = true then ⟨j.val + 1, by simp [h]⟩
            else ⟨j.val, by simp [h]⟩)
        i

private theorem listFilterIdxMapL_some {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Fin l.length) (j : Fin (l.filter p).length),
      listFilterIdxMapL p l i = some j →
      let fp := l.filter p
      fp[j.val]'j.isLt = l[i.val]'i.isLt := by
  intro l
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons a as ih =>
      intro i j hj
      induction i using Fin.induction with
      | zero =>
          dsimp only [listFilterIdxMapL, Fin.cases_zero] at hj
          by_cases ha : p a = true
          · simp only [ha, ↓reduceDIte, Option.some.injEq] at hj
            have hv : j.val = 0 := congrArg Fin.val hj.symm
            simp [ha, hv]
          · simp only [ha] at hj; cases hj
      | succ i' _ =>
          dsimp only [listFilterIdxMapL, Fin.cases_succ] at hj
          cases hrec : listFilterIdxMapL p as i' with
          | none => rw [hrec] at hj; simp at hj
          | some j' =>
              rw [hrec] at hj; simp only [Option.map_some, Option.some.injEq] at hj
              by_cases ha : p a = true
              · simp only [ha, ↓reduceDIte] at hj; subst hj; simpa [ha] using ih i' j' hrec
              · simp only [ha] at hj; subst hj; simpa [ha] using ih i' j' hrec

private theorem listFilterIdxMapL_none {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Fin l.length),
      listFilterIdxMapL p l i = none →
      p (l[i.val]'i.isLt) = false := by
  intro l
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons a as ih =>
      intro i hi
      induction i using Fin.induction with
      | zero =>
          dsimp only [listFilterIdxMapL, Fin.cases_zero] at hi
          by_cases ha : p a = true
          · simp only [ha, ↓reduceDIte] at hi; cases hi
          · exact Bool.eq_false_iff.mpr ha
      | succ i' _ =>
          dsimp only [listFilterIdxMapL, Fin.cases_succ] at hi
          cases hrec : listFilterIdxMapL p as i' with
          | none => simpa using ih i' hrec
          | some j' => rw [hrec] at hi; simp only [Option.map_some] at hi; cases hi

/-- **Generic Real Unsatisfiability-Certificate Lower Bound on Good Hrubeš–Pudlák Formulas
(`hp_goodKCNF_real_unsatCert_exp_lb`):**
For any `112 ≤ Nat.log2 n₀` and `F` satisfying `HrubesPudlakGoodKCNF n₀ F`, every `AllBinaryMRC`
`IsRealUnsatCertificate F.toCNF C₀` projects onto `hpGoodCNF F` and enforces
`2 ^ hpParamT n₀ ≤ C₀.size`. -/
theorem hp_goodKCNF_real_unsatCert_exp_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀)
    {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)}
    (hgood : HrubesPudlakGoodKCNF n₀ F)
    {C₀ : MonotoneRealCircuit F.toCNF.length}
    (hbin : AllBinaryMRC C₀) (hcert : IsRealUnsatCertificate F.toCNF C₀) :
    2 ^ hpParamT n₀ ≤ C₀.size := by
  let k := hpParamK n₀; let m := hpParamM n₀
  let pBal : Fin m → Bool := fun j => isBalancedKClause n₀ k (F j)
  let baseList := List.finRange m
  have hlen_full : F.toCNF.length = baseList.length := by
    rw [KCNF.toCNF_length, List.length_finRange]
  let good := hpGoodCNF F
  have hlen_good : (baseList.filter pBal).length = good.length := by
    dsimp only [good, hpGoodCNF, hpGoodIndices, baseList, pBal]; exact (List.length_map _).symm
  let idxMap (i : Fin F.toCNF.length) : Option (Fin good.length) :=
    (listFilterIdxMapL pBal baseList (i.cast hlen_full)).map (Fin.cast hlen_good)
  have hmap_clause : ∀ (i : Fin F.toCNF.length) (j : Fin good.length),
      idxMap i = some j → F.toCNF[i.val]'i.isLt = good[j.val]'j.isLt := by
    intro i j hij
    dsimp only [idxMap] at hij
    cases hrec : listFilterIdxMapL pBal baseList (i.cast hlen_full) with
    | none => rw [hrec] at hij; cases hij
    | some j₀ =>
        rw [hrec] at hij; simp only [Option.map_some, Option.some.injEq] at hij; subst hij
        have hmatch := listFilterIdxMapL_some pBal baseList (i.cast hlen_full) j₀ hrec
        let flt := baseList.filter pBal
        have hLHS : F.toCNF[i.val]'i.isLt =
            (F (baseList[(i.cast hlen_full).val]'(i.cast hlen_full).isLt)).toClause :=
          @List.getElem_map _ _ (fun idx => (F idx).toClause) baseList i.val _
        have hRHS : good[(j₀.cast hlen_good).val]'(j₀.cast hlen_good).isLt =
            (F (flt[j₀.val]'j₀.isLt)).toClause :=
          @List.getElem_map _ _ (fun idx => (F idx).toClause) flt j₀.val _
        exact hLHS.trans (Eq.trans (congrArg (fun x => (F x).toClause) hmatch.symm) hRHS.symm)
  have hdropped : ∀ i : Fin F.toCNF.length, idxMap i = none →
      ∀ α₀ α₁, hpGamma0 F α₀ → hpGamma1 F α₁ →
      (F.toCNF[i.val]'i.isLt).eval (joinAssign α₀ α₁) = true := by
    intro i hnone α₀ α₁ hG0 hG1
    dsimp only [idxMap] at hnone
    cases hrec : listFilterIdxMapL pBal baseList (i.cast hlen_full) with
    | some j₀ => rw [hrec] at hnone; cases hnone
    | none =>
        have hpf := listFilterIdxMapL_none pBal baseList (i.cast hlen_full) hrec
        let j := baseList[(i.cast hlen_full).val]'(i.cast hlen_full).isLt
        have hLHS : F.toCNF[i.val]'i.isLt = (F j).toClause :=
          @List.getElem_map _ _ (fun idx => (F idx).toClause) baseList i.val _
        rw [hLHS, clause_eval_joinAssign]
        have hnotbal : ¬ (hpParamK0 n₀ ≤ (kClauseVars0 (F j)).card ∧
            hpParamK0 n₀ ≤ (kClauseVars1 (F j)).card) := fun hb => by
          have hdec := decide_eq_true hb
          dsimp only [pBal, isBalancedKClause] at hpf; rw [hdec] at hpf; cases hpf
        by_cases h0 : (kClauseVars0 (F j)).card < hpParamK0 n₀
        · rw [hG1 j (decide_eq_true h0), Bool.or_true]
        · rw [hG0 j (decide_eq_true (by omega : (kClauseVars1 (F j)).card < hpParamK0 n₀)),
            Bool.true_or]
  obtain ⟨C', hC'sz, _, hC'cert⟩ :=
    hp_unsatCert_subcnf_projection hbin hcert idxMap hmap_clause hdropped
  exact le_trans (hp_gamma_mrc_exp_lb hln hgood hC'cert) hC'sz

private theorem hpParamT_ge_three {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    3 ≤ hpParamT n₀ := by
  rw [hpParamT_eq]
  have hq : 14 ≤ Nat.log2 n₀ / 8 := by omega
  calc 3 ≤ 2 ^ 14 := by decide
    _ ≤ 2 ^ (Nat.log2 n₀ / 8) := Nat.pow_le_pow_right (by omega) hq

private theorem two_pow_sub_three_le_of_six_mul_add_one {t s : Nat} (ht : 3 ≤ t)
    (h : 2 ^ t ≤ 6 * s + 1) : 2 ^ (t - 3) ≤ s := by
  have hpow : 2 ^ t = 8 * 2 ^ (t - 3) := by
    conv_lhs => rw [show t = (t - 3) + 3 by omega, Nat.pow_add]
    ring
  omega

/-- **High-Probability `2^{Ω(n^{1/8})}` Random `Θ(log n)`-CNF DAG Lower Bound for Block-Local
`LS₀` + Split Cuts (`ls0SplitDAG_random_cnf_exp_size_lb`):**
For every `112 ≤ Nat.log2 n₀`, at least a `1 - 2^(-hpParamL n₀)` fraction of random `m`-clause
`k`-CNFs `F` (`k = Θ(log n₀)`) are unsatisfiable and require `2 ^ hpParamT n₀ ≤ 6 * π.size + 1`
(`2 ^ (hpParamT n₀ - 3) ≤ π.size`) in every `IsNonSplitLocalProof` `LS0SplitDAGProof F.toCNF`. -/
theorem ls0SplitDAG_random_cnf_exp_size_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    let badAndSat := @Finset.filter _
      (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
        ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
      (Classical.decPred _) Finset.univ
    2 ^ hpParamL n₀ * badAndSat.card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
    ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
      F ∉ badAndSat →
      F.toCNF.Unsatisfiable ∧
      ∀ π : LS0SplitDAGProof F.toCNF,
        IsNonSplitLocalProof (n₀ := n₀) (n₁ := n₀) π →
        2 ^ hpParamT n₀ ≤ 6 * π.size + 1 ∧ 2 ^ (hpParamT n₀ - 3) ≤ π.size := by
  intro badAndSat
  obtain ⟨hcard, hfor⟩ := hrubes_pudlak_random_kcnf_cp_exp_lb hln
  refine ⟨hcard, fun F hF => ⟨(hfor F hF).1, fun π hloc => ?_⟩⟩
  have hgood : HrubesPudlakGoodKCNF n₀ F := by
    by_contra hnot
    exact hF ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ F, Or.inl hnot⟩)
  obtain ⟨C, _, hbin, hsz, hcert⟩ := ls0SplitDAG_to_monotone_real_unsatCert F.toCNF π hloc
  have hlow := le_trans (hp_goodKCNF_real_unsatCert_exp_lb hln hgood hbin hcert) hsz
  exact ⟨hlow, two_pow_sub_three_le_of_six_mul_add_one (hpParamT_ge_three hln) hlow⟩

/-- **Unconditional High-Probability `2^{Ω(n^{1/8})}` Random `Θ(log n)`-CNF DAG Lower Bound for
Unrestricted Pure `LS₀` (`N₀`) Proofs (`pureLS0DAG_random_cnf_exp_size_lb`):**
Applies to every unrestricted `PureLS0DAGProof F.toCNF` with zero locality restriction. -/
theorem pureLS0DAG_random_cnf_exp_size_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    let badAndSat := @Finset.filter _
      (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
        ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
      (Classical.decPred _) Finset.univ
    2 ^ hpParamL n₀ * badAndSat.card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
    ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
      F ∉ badAndSat →
      F.toCNF.Unsatisfiable ∧
      ∀ π : PureLS0DAGProof F.toCNF,
        2 ^ hpParamT n₀ ≤ 6 * π.size + 1 ∧ 2 ^ (hpParamT n₀ - 3) ≤ π.size := by
  intro badAndSat
  obtain ⟨hcard, hfor⟩ := ls0SplitDAG_random_cnf_exp_size_lb hln
  refine ⟨hcard, fun F hF => ⟨(hfor F hF).1, fun π =>
    (hfor F hF).2 π.toLS0SplitDAGProof (pureLS0DAG_isNonSplitLocal π)⟩⟩

/-! ## Section 4: `1`-Round `LS₊` SDP Interpolation, Tight Lovász `ϑ`, & Frege / `EF` Separations -/

/-- **Dash (2002 / 2005 *MOR*) `1`-Round Unrestricted `LS₊` `MonotoneSDPCircuit` Interpolation
Instantiated on `Clique–Coloring` and `BMS_m` (`lsPlus_round1_clique_coloring_and_bms_msdp`):**
Any unrestricted `1`-round `LSPlusDAGProof` of `cliqueColoringSplitCNF n k` or `bmsSplitCNF m`
yields an explicit polynomial-size `MonotoneSDPCircuit` separating `Sat(A)` from `Sat(B)`. -/
theorem lsPlus_round1_clique_coloring_and_bms_msdp :
    (∀ (n k : Nat) (π : LSPlusDAGProof (cliqueColoringSplitCNF n k).toCNF), π.rounds ≤ 1 →
      let S := cliqueColoringSplitCNF n k
      let C := extractRound1MSDP S
      C.size = 2 * (k * n + n * n + 1) * (k * n + n * n + 1) + 2 + 2 * (k * n + n * n) +
        (2 * (k * n + n * n) + 1) * (1 + 2 * (k * n + n * n) + S.clausesA.length) + n * n ∧
      SeparatesMSDP C
        (fun z => ∃ x : Assignment (k * n), S.evalA x z = true)
        (fun z => ∃ y : Assignment (n * (k - 1)), S.evalB y z = true)) ∧
    (∀ (m : Nat) (π : LSPlusDAGProof (bmsSplitCNF m).toCNF), π.rounds ≤ 1 →
      let S := bmsSplitCNF m
      let N := bmsVertices m * bmsVertices m
      let C := extractRound1MSDP S
      C.size = 2 * (N + N + 1) * (N + N + 1) + 2 + 2 * (N + N) +
        (2 * (N + N) + 1) * (1 + 2 * (N + N) + S.clausesA.length) + N ∧
      SeparatesMSDP C
        (fun z => ∃ x : Assignment N, S.evalA x z = true)
        (fun z => ∃ y : Assignment N, S.evalB y z = true)) :=
  ⟨fun n k π hr =>
      lsPlusDAG_round1_to_msdp_interpolant (cliqueColoringSplitCNF n k)
        (cliqueColoringSplitCNF_zNegOnlyInB n k) π hr,
   fun m π hr =>
      lsPlusDAG_round1_to_msdp_interpolant (bmsSplitCNF m) (bmsSplitCNF_zNegOnlyInB m) π hr⟩

/-- **Tight Semidefinite Interpolation Horizon Separation
(`lsPlus_msdp_vs_monotone_real_tight_separation`):**
On `Clique–Coloring` (`k = t² + 1`, `2 ≤ t`, `1024 * t⁶ * (Nat.log2 t + 4)² ≤ n`), the explicit
quadratic-size `MonotoneSDPCircuit` `lovaszThetaMSDP n (t² + 1)` (`size ≤ 3n² + 4n + 4`)
separates `(t² + 1)`-cliques from `t²`-colorings, while every `MonotoneRealCircuit` separating
them requires tight exponential size `≥ 2^t` (`2^{Ω((n / log² n)^{1/6})}`). -/
theorem lsPlus_msdp_vs_monotone_real_tight_separation {t n : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n) :
    (lovaszThetaMSDP n (t ^ 2 + 1)).size ≤ 3 * n * n + 4 * n + 4 ∧
    SeparatesMSDP (lovaszThetaMSDP n (t ^ 2 + 1))
      (fun z => ∃ S : Finset (Fin n), S.card = t ^ 2 + 1 ∧ z = cliqueAssign S)
      (fun z => ∃ col : Fin n → Fin (t ^ 2), z = coloringAssign col) ∧
    ∀ C : MonotoneRealCircuit (n * n),
      SeparatesMRCCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size :=
  ⟨lovaszThetaMSDP_size_le n (t ^ 2 + 1),
   lovaszThetaMSDP_separates_clique_coloring (n := n) (k := t ^ 2 + 1) (by omega),
   fun _ hsep => monotone_real_circuit_clique_coloring_tight_exp_lb ht hn
     (strictlySeparatesMRCCliqueColoring_of_separates hsep)⟩

/-- **Master `LS₀` / `LS₊` Exponential DAG Size Lower Bounds & Separation Synthesis
(`ls_lsplus_exponential_lb_and_separation_synthesis`):**
Unites:
1. Unconditional `2^{Ω((n / log² n)^{1/6})}` `Clique–Coloring` DAG lower bounds for unrestricted
   `PureLS0DAGProof`, split-local `LS0SplitDAGProof`, and split-local `LSPlusDAGProof`;
2. Unconditional `2^{Ω(m^{1/6})}` Broken Mosquito Screen (`BMS_m`) DAG lower bounds for
   unrestricted `PureLS0DAGProof`, split-local `LS0SplitDAGProof`, and split-local
   `LSPlusDAGProof`;
3. High-probability (`≥ 1 - 2^(-hpParamL n₀)`) `2^{Ω(n₀^{1/8})}` random `Θ(log n)`-CNF DAG lower
   bounds for unrestricted `PureLS0DAGProof` and block-local `LS0SplitDAGProof`;
4. Tight `O(n²)` Lovász `ϑ` `MonotoneSDPCircuit` vs `2^{Ω((n / log² n)^{1/6})}`
   `MonotoneRealCircuit` separation on `Clique–Coloring`;
5. Polynomial `PHP_n` refutations across `PureLS0DAGProof` (`O(n³)`), `1`-round `LSPlusDAGProof`
   (`O(n³)`), and `FregeRefutation` (`O(n¹⁹)`), together with `EF ≡_p ER`. -/
theorem ls_lsplus_exponential_lb_and_separation_synthesis :
    (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      (∀ π : PureLS0DAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ (t - 1) ≤ π.size) ∧
      (∀ π : LS0SplitDAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        IsSplitLocalProof (cliqueColoringSplitCNF n (t ^ 2 + 1)) π →
        2 ^ (t - 1) ≤ π.size) ∧
      (∀ π : LSPlusDAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        IsSplitLocalLSPlusProof (cliqueColoringSplitCNF n (t ^ 2 + 1)) π →
        2 ^ (t - 1) ≤ π.wireSize)) ∧
    (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      (∀ π : PureLS0DAGProof (bmsSplitCNF m).toCNF, 2 ^ (r - 1) ≤ π.size) ∧
      (∀ π : LS0SplitDAGProof (bmsSplitCNF m).toCNF,
        IsSplitLocalProof (bmsSplitCNF m) π → 2 ^ (r - 1) ≤ π.size) ∧
      (∀ π : LSPlusDAGProof (bmsSplitCNF m).toCNF,
        IsSplitLocalLSPlusProof (bmsSplitCNF m) π → 2 ^ (r - 1) ≤ π.wireSize)) ∧
    (∀ {n₀ : Nat}, 112 ≤ Nat.log2 n₀ →
      let badAndSat := @Finset.filter _
        (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
          ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
        (Classical.decPred _) Finset.univ
      2 ^ hpParamL n₀ * badAndSat.card ≤
        Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
      ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀), F ∉ badAndSat →
        F.toCNF.Unsatisfiable ∧
        (∀ π : PureLS0DAGProof F.toCNF, 2 ^ (hpParamT n₀ - 3) ≤ π.size) ∧
        (∀ π : LS0SplitDAGProof F.toCNF,
          IsNonSplitLocalProof (n₀ := n₀) (n₁ := n₀) π →
          2 ^ (hpParamT n₀ - 3) ≤ π.size)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      (lovaszThetaMSDP n (t ^ 2 + 1)).size ≤ 3 * n * n + 4 * n + 4 ∧
      SeparatesMSDP (lovaszThetaMSDP n (t ^ 2 + 1))
        (fun z => ∃ S : Finset (Fin n), S.card = t ^ 2 + 1 ∧ z = cliqueAssign S)
        (fun z => ∃ col : Fin n → Fin (t ^ 2), z = coloringAssign col) ∧
      ∀ C : MonotoneRealCircuit (n * n),
        SeparatesMRCCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    ((∀ n : Nat,
        (∃ π0 : PureLS0DAGProof (phpCNF n), π0.size ≤ 4 * (n + 1) ^ 3 + 10) ∧
        (∃ πp : LSPlusDAGProof (phpCNF n),
          πp.rounds ≤ 1 ∧ πp.size ≤ 4 * (n + 1) ^ 3 + 10 ∧ πp.wireSize ≤ 6 * (n + 1) ^ 3 + 20) ∧
        (∃ πf : FregeRefutation (phpCNF n), πf.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19)) ∧
      (PSimulates efSymbolSystem erSystem ∧ PSimulates erSystem efSymbolSystem)) := by
  refine ⟨fun ht hn => ⟨fun π => (pureLS0DAG_clique_coloring_tight_exp_size_lb ht hn π).2,
      fun π hl => (ls0SplitDAG_clique_coloring_tight_exp_size_lb ht hn π hl).2,
      fun π hl => (lsPlusSplitLocal_clique_coloring_tight_exp_size_lb ht hn π hl).2⟩,
    fun hr hm => ⟨fun π => (pureLS0DAG_bms_exp_size_lb hr hm π).2,
      fun π hl => (ls0SplitDAG_bms_exp_size_lb hr hm π hl).2,
      fun π hl => (lsPlusSplitLocal_bms_exp_size_lb hr hm π hl).2⟩,
    fun hln => ?_,
    fun ht hn => lsPlus_msdp_vs_monotone_real_tight_separation ht hn,
    ⟨fun n => ⟨php_pureLS0DAG_poly_size n, php_lsPlusDAG_poly_size n, buss_frege_php_poly_proof n⟩,
      er_p_equiv_ef⟩⟩
  obtain ⟨hcard, hfor⟩ := ls0SplitDAG_random_cnf_exp_size_lb hln
  exact ⟨hcard, fun F hF => ⟨(hfor F hF).1,
    fun π => ((hfor F hF).2 π.toLS0SplitDAGProof (pureLS0DAG_isNonSplitLocal π)).2,
    fun π hl => ((hfor F hF).2 π hl).2⟩⟩

end PNP.LSPlusExponentialSizeLowerBounds

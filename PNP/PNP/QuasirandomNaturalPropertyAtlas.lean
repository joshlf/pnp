/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGW89FourCycleQuasirandomCore
import PNP.CGW89BoxNormConstructiveMachine
import PNP.CGW89BoxNormLargenessCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3TC0AndPRFFrontier
import PNP.VTC0AndVNC1KPTStudents
import PNP.NaturalProofsBarrier
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.GrandBarrierSynthesis

/-!
# Quasirandomness Natural-Property Atlas (`P_box`: Constructive, Large, Depth-2 Useful, Depth-3 Blocked)

This atlas synthesizes the Chung–Graham–Wilson four-cycle / box-norm quasirandomness property
`boxProp` (`box(M_T) = tr((M_T M_T^T)^2) ≤ 3 N^{3/2}`, tested via `box(M_T)^2 ≤ 9 N^3`) across
four cross-trunk bridges, with **zero** direct `Mathlib.*` imports:

1. **Unconditional Natural-Property Triple (`Section 1`):**
   - Combines `CGW89BoxNormConstructiveMachine.boxProp_constructive`,
     `CGW89BoxNormLargenessCore.boxProp_largeDensity` (`≥ 87.6%` density via exact first/second
     moments `E[box] = r c (r + c - 1)`, `Var[box] = 4 r (r - 1) c (c - 1)`), and
     `CGW89FourCycleQuasirandomCore` usefulness against `OracleCircuit` bit-size `m + m / 4`,
     depth-2 `MAJ ∘ LTF` threshold circuits (`2^{2n} ≤ 9 · (1 + s (4W + 3))^8`), and 2-party
     monochromatic rectangle partitions (`2^m ≤ 9 · L^8`) into
     `quasirandom_unconditional_natural_property_triple` — the first unconditional positive
     `ConstructiveProperty ∧ LargeDensity ∧ Useful` triple within this repository.
2. **Explicit Razborov–Rudich Depth-3 Barrier Witness (`Section 2`):**
   - Exhibits `ip2TC0Depth3Circuit` (`IP_2`, depth `≤ 3`, linear size `≤ 4n + 2`, unit weight)
     passing `boxProp` at every slice (`box(IP_2) = 2^{3n} = N^{3/2} ≤ 3 N^{3/2}`), proving
     that `boxProp` stops sharply at depth 2 and fails against depth-3 `TC^0`.
   - Instantiates `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` and
     `Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf` on `boxProp`,
     contrasting its `O(N^2)` constructivity and `N^{7/8}` rectangle discrepancy ceiling
     against `highDiscrepancyProp` (`2^{2√N}` brute-force enumeration and `m ≥ 38` threshold
     crossing).
3. **2-Party NOF Discrepancy & BNS Box-Norm Bridge (`Section 3`):**
   - Proves `HasCylDiscBound (tableNOF2 m T) (boxRectBound m)` directly from `rect_pow_four_le`
     and invokes `BPSNOFDiscrepancyAndGIPBounds.nof_comm_lb_of_discrepancy` to derive
     `2 ^ m ≤ 2 ^ π.cost * boxRectBound m` (cost `≥ (m - 12) / 8`, or `m ≤ 8 * π.cost + 12`)
     for every 2-party `NOFProtocol` computing `tableNOF2 m T`, paired with `bns_box_norm_bound`,
     `ip_nof_comm_lb`, and `gip_nof_comm_lb`.
   - **Higher-Moment Scope Remark (`tr((M M^T)^k)`):** Replacing the `k = 2` Schatten-4 box norm
     `box(M) = tr((M M^T)^2)` by the `2k`-th moment `tr((M M^T)^k)` tightens the implied
     normalized rectangle discrepancy from `N^{-1/8}` to `N^{-1/4 + 1/(4k)}` (approaching the
     spectral-norm `N^{-1/4}` Lindsey limit as `k → ∞`) at `O(N^k)` matrix-trace work. Every
     fixed-`k` trace test remains polynomial-time constructive in `N = 2^m`, yet because the
     Walsh–Hadamard matrix `H` of `IP_2` satisfies `H H^T = √N · I`, all `2k`-th moments attain
     the minimum possible `tr((H H^T)^k) = N^{(k + 1)/2}` on `IP_2` and remain useless against
     depth-3 `TC^0`.
4. **Unconditional Peano-Free Synthesis & Strictly Isolated `Peano` Capstone (`Sections 4–5`):**
   - `quasirandom_natural_property_peano_free_synthesis` bundles all unconditional theorems and
     concrete `m = 2, 3, 4, 5, 8` witnesses with zero `Consistent Peano` hypothesis.
   - Only the final isolated section (`PeanoGrandBarrier`) introduces
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to connect with
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior-Art Credits & References

- **Prior-art credits (distinct non-duplicated Lean 4 work):**
  - `cslib-frontier` (`Smolensky/RankProperty` / `Razborov/{Natural,Useful}.lean`,
    `Computability/MCSP/PolynomialBarrier.lean` `isDeg` Reed–Muller test, and
    `Foundations/LinearAlgebra/Matrix/Grothendieck.lean` Grothendieck inequality &
    Alon–Naor cut-norm equivalence) formalizes independent natural-property and cut-norm
    frameworks; our positive `ConstructiveProperty ∧ LargeDensity ∧ Useful` triple is scoped
    strictly as the first unconditional such triple within this repository.
  - `atlas-lean` (`GraphLimits/SidorenkoFourCycle`, `GraphLimits/WeakRegularity`,
    `GrothendieckInequality`) formalizes analytic graphon four-cycle counts and cut-norm
    regularity, distinct from our finite truth-table natural-proof formalization.
- Fan R. K. Chung, Ronald L. Graham, and Richard M. Wilson, *Quasi-random graphs*,
  Combinatorica 9(4):345–362, 1989 (`doi:10.1007/BF02125347`).
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992
  (`doi:10.1016/0022-0000(92)90047-M`).
- Fan R. K. Chung and Prasad Tetali, *Communication complexity and quasi randomness*,
  SIAM J. Discrete Math. 6(1):110–123, 1993 (`doi:10.1137/0406009`).
- András Hajnal, Wolfgang Maass, Pavel Pudlák, Márió Szegedy, and György Turán,
  *Threshold circuits of bounded depth*, J. Comput. System Sci. 46(2):129–154, 1993
  (`doi:10.1016/0022-0000(93)90001-D`).
- Alexander A. Razborov and Steven Rudich, *Natural proofs*, J. Comput. System Sci.
  55(1):24–35, 1997 (`doi:10.1006/jcss.1997.1494`).
- Noga Alon and Assaf Naor, *Approximating the Cut-Norm via Grothendieck's Inequality*,
  SIAM J. Comput. 35(4):787–803, 2006 (`doi:10.1137/S0097539704441629`).
-/

namespace PNP.QuasirandomNaturalPropertyAtlas

open scoped BigOperators
open Finset
open PNP.CGW89FourCycleQuasirandomCore
open PNP.CGW89BoxNormConstructiveMachine
open PNP.CGW89BoxNormLargenessCore
open PNP.NaturalProofsBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.DegreeKThresholdAndCCProofCore (NOFProtocol)

/-! ## Section 1: Unconditional Natural-Property Triple (`Constructive ∧ Large ∧ Useful`) -/

/-- **Bridge 1 — First Unconditional Natural-Property Triple Within This Repository:**
Simultaneously establishes `ConstructiveProperty boxProp`, `LargeDensity boxProp (fun _ => 2)`
(with sharp `≥ 87.6%` density from exact expectation/variance and Chebyshev's inequality),
`UsefulAgainstBitSize boxProp (fun m => m + m / 4)`, exponential depth-2 `MAJ ∘ LTF` usefulness
(`2^{2n} ≤ 9 · (1 + s · (4W + 3))^8`), and 2-party monochromatic rectangle-partition usefulness
(`2^m ≤ 9 · L^8`). -/
theorem quasirandom_unconditional_natural_property_triple :
    ConstructiveProperty boxProp ∧
    LargeDensity boxProp (fun _ => 2) ∧
    (∀ m : Nat, 876 * 2 ^ (2 ^ m) ≤ 1000 * uniformHits boxProp m) ∧
    UsefulAgainstBitSize boxProp (fun m => m + m / 4) ∧
    (∀ n W T (C : Depth2MAJLTFCircuit (2 * n)),
      T.length = 2 ^ (2 * n) → boxProp (2 * n) T = true →
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n,
        ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n,
        C.eval (x ++ y) = ConstructiveKarpLipton.evalTable (2 * n) T (x ++ y)) →
      2 ^ (2 * n) ≤ 9 * (1 + C.gates.length * (4 * W + 3)) ^ 8) ∧
    (∀ m T (rects : List ((Word → Bool) × (Word → Bool) × Bool)),
      T.length = 2 ^ m → boxProp m T = true →
      (∀ x ∈ ConstructiveKarpLipton.wordsOfLen (rowExp m),
        ∀ y ∈ ConstructiveKarpLipton.wordsOfLen (colExp m),
        ∃ r ∈ rects, r.1 x = true ∧ r.2.1 y = true) →
      (∀ r ∈ rects, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen (rowExp m),
        ∀ y ∈ ConstructiveKarpLipton.wordsOfLen (colExp m),
        r.1 x = true → r.2.1 y = true →
        ConstructiveKarpLipton.evalTable m T (x ++ y) = r.2.2) →
      2 ^ m ≤ 9 * rects.length ^ 8) :=
  ⟨boxProp_constructive, boxProp_largeDensity, boxProp_density_876, boxProp_usefulAgainstBitSize,
    fun n W T C hT hP hW hcomp => boxProp_useful_against_depth2_exact n W T hT hP C hW hcomp,
    fun _ _ rects hT hP hc hm => boxProp_useful_against_rect_partition hT hP rects hc hm⟩

/-! ## Section 2: Explicit Razborov–Rudich Depth-3 Barrier Witness & Discrepancy Contrast -/

/-- Because `boxProp` is unconditionally constructive and `1/2`-large, it rules out any
`PRFEnsemble` hosted by circuits of bit-size `≤ m + m / 4`, and cannot be useful against any
circuit class `S` or depth-`d ≥ 3` `TC^0` class hosting a secure PRF. -/
theorem boxProp_rr97_prf_consequences :
    (∀ F : PRFEnsemble (fun m => m + m / 4),
      (∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F boxProp (fun _ => 2) n) ∧
      ¬ PRFSecure F (fun _ => 2)) ∧
    (∀ {S : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F (fun _ => 2) → ¬ UsefulAgainstBitSize boxProp S) ∧
    (∀ {A k : Nat}, TC0Depth3PRF A k (fun _ => 2) →
      ¬ UsefulAgainstDepth3TC0 boxProp A k ∧
      ∀ d : Nat, 3 ≤ d → ¬ UsefulAgainstTC0 boxProp d A k) := by
  refine ⟨fun F => ?_, fun F hSec hUse => ?_, fun F => ?_⟩
  · obtain ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_prf_with_zero_false_positives F
      boxProp_usefulAgainstBitSize boxProp_largeDensity
    exact ⟨⟨n₀, fun n hn => (hn₀ n hn).2.2⟩, fun hSec =>
      razborov_rudich_natural_proofs_barrier F hSec boxProp
        ⟨boxProp_constructive, boxProp_largeDensity, boxProp_usefulAgainstBitSize⟩⟩
  · exact razborov_rudich_natural_proofs_barrier F hSec boxProp
      ⟨boxProp_constructive, boxProp_largeDensity, hUse⟩
  · have h := no_natural_proof_against_depth3_tc0_under_prf F boxProp
    exact ⟨fun hUse => h.1 ⟨boxProp_constructive, boxProp_largeDensity, hUse⟩,
      fun d hd hUse => h.2.1 d hd ⟨boxProp_constructive, boxProp_largeDensity, hUse⟩⟩

/-- **Bridge 2 — Explicit Razborov–Rudich Depth-3 Barrier Witness & Discrepancy Contrast:**
Packages the unconditional depth-3 `IP_2` failure of `boxProp` (`boxProp_fails_at_depth3_TC0`),
the PRF-conditional depth-3 `TC^0` barrier (`boxProp_rr97_prf_consequences`), the asymptotic
`m ≥ 38` threshold crossing separating `boxProp` from `highDiscrepancyProp`, and the
`O(N^2)`-vs-`2^{2√N}` constructivity separation. -/
theorem quasirandom_depth3_rr97_barrier :
    (∀ n : Nat,
      (ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
      (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧
      (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
      boxNorm (ip2Table n) = 2 ^ (3 * n) ∧
      boxProp (2 * n) (ip2Table n) = true) ∧
    (∀ {A k : Nat}, TC0Depth3PRF A k (fun _ => 2) →
      ¬ UsefulAgainstDepth3TC0 boxProp A k ∧
      ∀ d : Nat, 3 ≤ d → ¬ UsefulAgainstTC0 boxProp d A k) ∧
    (∀ F : PRFEnsemble (fun m => m + m / 4), ¬ PRFSecure F (fun _ => 2)) ∧
    (rectThresh 38 ^ 8 < 9 * 2 ^ (7 * 38) ∧
      ∀ m ≥ 41, rectThresh m ^ 8 < 9 * 2 ^ (7 * m)) ∧
    (ConstructiveProperty boxProp ∧
      (∀ m : Nat, numRows m * numRows m * numCols m ≤ (2 ^ m) ^ 2) ∧
      ∀ C d : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀,
        C * (2 ^ (2 * k)) ^ d < highDiscrepancyRectPairs (2 * k)) :=
  ⟨fun n => let h := boxProp_fails_at_depth3_TC0 n
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ip2_boxNorm_eq n, h.2.2.2.2.2⟩,
    fun F => boxProp_rr97_prf_consequences.2.2 F,
    fun F => (boxProp_rr97_prf_consequences.1 F).2,
    ⟨rectThresh_pow_eight_lt_box_at_38, rectThresh_pow_eight_lt_box_ge_41⟩,
    ⟨boxProp_constructive, boxNorm_work_quad, highDiscrepancyRectPairs_superpoly⟩⟩

/-! ## Section 3: 2-Party NOF Communication & BNS Box-Norm Bridge -/

/-- Two-party NOF coordinate space family `Fin (numRows m) × Fin (numCols m)`. -/
abbrev GridDomain2 (m : Nat) : Fin 2 → Type :=
  Fin.cases (Fin (numRows m)) (fun _ => Fin (numCols m))

/-- View a `2 ^ m`-bit truth table `T` as a 2-party NOF Boolean function on `GridDomain2 m`. -/
def tableNOF2 (m : Nat) (T : Word) (z : NOFDomain 2 (GridDomain2 m)) : Bool :=
  entry T (numCols m) (z 0).val (z 1).val

/-- Cardinality of `NOFDomain 2 (GridDomain2 m)` equals `2 ^ m`. -/
theorem card_nofDomain_gridDomain2 (m : Nat) :
    Fintype.card (NOFDomain 2 (GridDomain2 m)) = 2 ^ m := by
  let e : NOFDomain 2 (GridDomain2 m) ≃ Fin (numRows m) × Fin (numCols m) :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p => Fin.cases p.1 (fun _ => p.2)
      left_inv := fun z => funext fun i => by
        refine Fin.cases rfl (fun j => ?_) i
        have hj : j = 0 := Fin.eq_zero j
        subst hj; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    numRows_mul_numCols]

/-- Every `boxProp`-accepted truth table has 2-party NOF cylinder discrepancy `< boxRectBound m`. -/
theorem boxProp_hasCylDiscBound {m : Nat} {T : Word} (hT : T.length = 2 ^ m)
    (hP : boxProp m T = true) :
    HasCylDiscBound (tableNOF2 m T) (boxRectBound m) := by
  intro C
  let mkView1 (x : Fin (numRows m)) : NOFView 2 (GridDomain2 m) 1 :=
    Fin.cases (motive := fun i => i ≠ 1 → GridDomain2 m i) (fun _ => x)
      (fun j hi => by
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        exact absurd rfl hi)
  let mkView0 (y : Fin (numCols m)) : NOFView 2 (GridDomain2 m) 0 :=
    Fin.cases (motive := fun i => i ≠ 0 → GridDomain2 m i)
      (fun hi => absurd rfl hi)
      (fun _ _ => y)
  let A : Finset Nat :=
    (range (numRows m)).filter
      (fun i => if h : i < numRows m then C 1 (mkView1 ⟨i, h⟩) = true else false)
  let B : Finset Nat :=
    (range (numCols m)).filter
      (fun j => if h : j < numCols m then C 0 (mkView0 ⟨j, h⟩) = true else false)
  let e : NOFDomain 2 (GridDomain2 m) ≃ Fin (numRows m) × Fin (numCols m) :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p => Fin.cases p.1 (fun _ => p.2)
      left_inv := fun z => funext fun i => by
        refine Fin.cases rfl (fun j => ?_) i
        have hj : j = 0 := Fin.eq_zero j
        subst hj; rfl
      right_inv := fun _ => rfl }
  have hview0 : ∀ z : NOFDomain 2 (GridDomain2 m), nofViewOf 0 z = mkView0 (z 1) := by
    intro z
    funext i hi
    exact Fin.cases (motive := fun i => ∀ hi : i ≠ 0, nofViewOf 0 z i hi = mkView0 (z 1) i hi)
      (fun hi => absurd rfl hi)
      (fun j _ => by have hj : j = 0 := Fin.eq_zero j; subst hj; rfl) i hi
  have hview1 : ∀ z : NOFDomain 2 (GridDomain2 m), nofViewOf 1 z = mkView1 (z 0) := by
    intro z
    funext i hi
    exact Fin.cases (motive := fun i => ∀ hi : i ≠ 1, nofViewOf 1 z i hi = mkView1 (z 0) i hi)
      (fun _ => rfl)
      (fun j hi => by have hj : j = 0 := Fin.eq_zero j; subst hj; exact absurd rfl hi) i hi
  have hcyl_iff : ∀ z : NOFDomain 2 (GridDomain2 m),
      cylInterEval C z = true ↔ C 1 (mkView1 (z 0)) = true ∧ C 0 (mkView0 (z 1)) = true := by
    intro z
    rw [cylInterEval_eq_true_iff]
    constructor
    · intro h; exact ⟨hview1 z ▸ h 1, hview0 z ▸ h 0⟩
    · rintro ⟨h1, h0⟩ j
      refine Fin.cases (by rw [hview0 z]; exact h0) (fun j' => ?_) j
      have hj' : j' = 0 := Fin.eq_zero j'
      subst hj'
      change C 1 (nofViewOf 1 z) = true
      rw [hview1 z]; exact h1
  have hcorr_eq : cylCorr (tableNOF2 m T) C =
      ∑ i ∈ A, ∑ j ∈ B, signMatrix T (numCols m) i j := by
    rw [cylCorr]
    have hre : (∑ z : NOFDomain 2 (GridDomain2 m),
          if cylInterEval C z = true then sgn (tableNOF2 m T z) else 0) =
        ∑ p : Fin (numRows m) × Fin (numCols m),
          if C 1 (mkView1 p.1) = true ∧ C 0 (mkView0 p.2) = true
          then signMatrix T (numCols m) p.1.val p.2.val else 0 := by
      refine Fintype.sum_equiv e _ _ fun z => ?_
      change (if cylInterEval C z = true then sgn (tableNOF2 m T z) else 0) =
        if C 1 (mkView1 (z 0)) = true ∧ C 0 (mkView0 (z 1)) = true
        then signMatrix T (numCols m) (z 0).val (z 1).val else 0
      by_cases hc : cylInterEval C z = true
      · have h2 := (hcyl_iff z).mp hc
        simp only [hc, h2, and_self, ↓reduceIte]
        rfl
      · have h2 : ¬ (C 1 (mkView1 (z 0)) = true ∧ C 0 (mkView0 (z 1)) = true) :=
          fun h => hc ((hcyl_iff z).mpr h)
        simp only [hc, Bool.false_eq_true, h2, ↓reduceIte]
    rw [hre, Fintype.sum_prod_type]
    have hrow : ∀ x : Fin (numRows m),
        (∑ y : Fin (numCols m),
          if C 1 (mkView1 x) = true ∧ C 0 (mkView0 y) = true
          then signMatrix T (numCols m) x.val y.val else 0) =
        if C 1 (mkView1 x) = true then ∑ j ∈ B, signMatrix T (numCols m) x.val j else 0 := by
      intro x
      by_cases hx : C 1 (mkView1 x) = true
      · simp only [hx, true_and, ↓reduceIte]
        rw [sum_filter, ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun y _ => ?_
        simp only [y.isLt, ↓reduceDIte]
      · simp only [hx, Bool.false_eq_true, false_and, ↓reduceIte, sum_const_zero]
    simp_rw [hrow]
    rw [sum_filter, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun x _ => ?_
    simp only [x.isLt, ↓reduceDIte]
  have h4 := rect_pow_four_le (signMatrix T (numCols m)) (numRows m) (numCols m) A B
    (filter_subset _ _) (filter_subset _ _)
  have hbox_eq : boxSum (signMatrix T (numCols m)) (numRows m) (numCols m) = (boxNorm T : Int) := by
    rw [boxNorm, tableExp_of_length hT, boxNatRC_cast]
  rw [← hcorr_eq, hbox_eq] at h4
  have hAc : A.card ≤ numRows m := by
    calc A.card ≤ (range (numRows m)).card := card_le_card (filter_subset _ _)
      _ = numRows m := card_range _
  have hBc : B.card ≤ numCols m := by
    calc B.card ≤ (range (numCols m)).card := card_le_card (filter_subset _ _)
      _ = numCols m := card_range _
  have hprod : ((A.card : Int) * B.card) ^ 2 ≤ ((2 ^ m : Nat) : Int) ^ 2 := by
    have hmul : A.card * B.card ≤ 2 ^ m := by
      rw [← numRows_mul_numCols m]; exact Nat.mul_le_mul hAc hBc
    have hcast : (A.card : Int) * B.card ≤ ((2 ^ m : Nat) : Int) := by exact_mod_cast hmul
    exact pow_le_pow_left₀ (by positivity) hcast 2
  have hbox : boxNorm T * boxNorm T ≤ 9 * (2 ^ m) ^ 3 := by
    simp only [boxProp, boxDecide, decide_eq_true_eq, hT] at hP; exact hP
  have h4' : (cylCorr (tableNOF2 m T) C) ^ 4 ≤ ((2 ^ m : Nat) : Int) ^ 2 * (boxNorm T : Int) :=
    le_trans h4 (mul_le_mul_of_nonneg_right hprod (Int.natCast_nonneg _))
  have h4nn : (0 : Int) ≤ (cylCorr (tableNOF2 m T) C) ^ 4 := by
    rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
  have hboxI : (boxNorm T : Int) ^ 2 ≤ 9 * ((2 ^ m : Nat) : Int) ^ 3 := by
    rw [sq]; exact_mod_cast hbox
  have h8 : (cylCorr (tableNOF2 m T) C) ^ 8 ≤ ((9 * (2 ^ m) ^ 7 : Nat) : Int) := by
    calc (cylCorr (tableNOF2 m T) C) ^ 8 = ((cylCorr (tableNOF2 m T) C) ^ 4) ^ 2 := by ring
      _ ≤ (((2 ^ m : Nat) : Int) ^ 2 * (boxNorm T : Int)) ^ 2 := pow_le_pow_left₀ h4nn h4' 2
      _ = ((2 ^ m : Nat) : Int) ^ 4 * (boxNorm T : Int) ^ 2 := by ring
      _ ≤ ((2 ^ m : Nat) : Int) ^ 4 * (9 * ((2 ^ m : Nat) : Int) ^ 3) :=
          mul_le_mul_of_nonneg_left hboxI (by positivity)
      _ = ((9 * (2 ^ m) ^ 7 : Nat) : Int) := by push_cast; ring
  have hcast8 : (((cylCorr (tableNOF2 m T) C).natAbs ^ 8 : Nat) : Int) =
      (cylCorr (tableNOF2 m T) C) ^ 8 := by
    rw [Nat.cast_pow, show (8 : Nat) = 2 * 4 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
  rw [← hcast8] at h8
  have h8N : (cylCorr (tableNOF2 m T) C).natAbs ^ 8 ≤ 9 * (2 ^ m) ^ 7 := by exact_mod_cast h8
  have hlt : 9 * (2 ^ m) ^ 7 < boxRectBound m ^ 8 := by
    unfold boxRectBound
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m 7]
    calc 9 * 2 ^ (7 * m) < 16 * 2 ^ (7 * m) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ (7 * m + 4) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ 2 ^ (((7 * m + 3) / 8 + 1) * 8) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.le_of_lt (Nat.lt_of_not_ge fun hge => by
    have := Nat.pow_le_pow_left hge 8; omega)

/-- **2-Party NOF Communication Lower Bound for `boxProp`-Accepted Truth Tables:**
Every 2-party deterministic `NOFProtocol` computing `tableNOF2 m T` for any `boxProp`-accepted
`2^m`-bit truth table `T` satisfies `2 ^ m ≤ 2 ^ π.cost * boxRectBound m`, hence
`m ≤ 8 * π.cost + 11` (cost `Ω(m)`). -/
theorem boxProp_nof2_comm_lb {m : Nat} {T : Word} (hT : T.length = 2 ^ m)
    (hP : boxProp m T = true) (π : NOFProtocol 2 (GridDomain2 m) Bool)
    (hcomp : ∀ z, π.eval z = tableNOF2 m T z) :
    2 ^ m ≤ 2 ^ π.cost * boxRectBound m ∧ m ≤ 8 * π.cost + 11 := by
  have hcomm := nof_comm_lb_of_discrepancy (boxProp_hasCylDiscBound hT hP) π hcomp
  rw [card_nofDomain_gridDomain2] at hcomm
  refine ⟨hcomm, ?_⟩
  have h2 : 2 ^ m ≤ 2 ^ (π.cost + ((7 * m + 3) / 8 + 1)) := by
    rw [Nat.pow_add]; exact hcomm
  have hexp : m ≤ π.cost + ((7 * m + 3) / 8 + 1) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2
  omega

/-- **Bridge 3 — Discrepancy / 2-Party NOF & BNS Box-Norm Synthesis:**
Unites `boxProp_nof2_comm_lb` with `BPSNOFDiscrepancyAndGIPBounds.bns_box_norm_bound`,
`ip_nof_comm_lb`, and `gip_nof_comm_lb`. -/
theorem quasirandom_bns_nof_comm_bridge :
    (∀ m T, T.length = 2 ^ m → boxProp m T = true →
      ∀ π : NOFProtocol 2 (GridDomain2 m) Bool,
        (∀ z, π.eval z = tableNOF2 m T z) →
        2 ^ m ≤ 2 ^ π.cost * boxRectBound m ∧ m ≤ 8 * π.cost + 11) ∧
    (∀ (k : Nat) (X : Fin (k + 1) → Type) [∀ j, Fintype (X j)]
      (f : NOFDomain (k + 1) X → Bool) (C : CylPred (k + 1) X),
      (cylCorr f C).natAbs ^ (2 ^ k) * ((prefixCard k X) ^ 2 * lastCard k X) ≤
        (Fintype.card (NOFDomain (k + 1) X)) ^ (2 ^ k) * bnsHalfCubeSum k X f) ∧
    (∀ n (π : NOFProtocol 2 (fun _ => Fin n → Bool) Bool),
      (∀ x, π.eval x = gip 2 n x) → n ≤ 2 * π.cost) ∧
    (∀ m, 1 ≤ m → ∀ n (π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool),
      (∀ x, π.eval x = gip (m + 1) n x) → n < 4 ^ m * (π.cost + 1)) :=
  ⟨fun _ _ hT hP π hcomp => boxProp_nof2_comm_lb hT hP π hcomp,
    fun k X _ f C => bns_box_norm_bound k X f C,
    fun n π hcomp => ip_nof_comm_lb n π hcomp,
    fun _ hm n π hcomp => gip_nof_comm_lb hm n π hcomp⟩

/-! ## Section 4: Unconditional Peano-Free Core Synthesis -/

/-- **Unconditional Peano-Free Quasirandom Natural-Property Synthesis:**
Combines Bridges 1–3 with exact uniform first/second moments (`E[box] = r c (r + c - 1)`,
`Var[box] = 4 r (r - 1) c (c - 1)`), the exact `m = 4` (`128 / 65,536` failures) and
`m = 2, 3, 5, 8` concrete witnesses, and the white-box / anti-large evasion witnesses from
`NaturalProofsBarrier`, with **zero** `Consistent Peano` assumption. -/
theorem quasirandom_natural_property_peano_free_synthesis :
    (ConstructiveProperty boxProp ∧
      LargeDensity boxProp (fun _ => 2) ∧
      UsefulAgainstBitSize boxProp (fun m => m + m / 4)) ∧
    (∀ (r c N : Nat), 1 ≤ r → 1 ≤ c → r * c = N →
      (∑ g : Fin N → Bool, boxSum (sg c g) r c =
        (2 ^ N : Int) * ((r * c * (r + c - 1) : Nat) : Int)) ∧
      (∑ g : Fin N → Bool, (boxSum (sg c g) r c - ((r * c * (r + c - 1) : Nat) : Int)) ^ 2 =
        (2 ^ N : Int) * ((4 * r * (r - 1) * c * (c - 1) : Nat) : Int))) ∧
    ((failSet 4).card = 128 ∧ uniformHits boxProp 4 = 65408 ∧
      numRows 5 * numCols 5 * (numRows 5 + numCols 5 - 1) = 352 ∧
      (boxNorm ipTable8 = 4096 ∧ boxProp 8 ipTable8 = true) ∧
      (boxNorm andTable8 = 32768 ∧ boxProp 8 andTable8 = false) ∧
      (boxNorm eqTable8 = 38656 ∧ boxProp 8 eqTable8 = false) ∧
      (boxNorm gtTable8 = 22016 ∧ boxProp 8 gtTable8 = false)) ∧
    (∀ n : Nat,
      (ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
      (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      boxProp (2 * n) (ip2Table n) = true) ∧
    (∀ {A k : Nat}, TC0Depth3PRF A k (fun _ => 2) →
      ¬ UsefulAgainstDepth3TC0 boxProp A k) ∧
    (∀ m T, T.length = 2 ^ m → boxProp m T = true →
      ∀ π : NOFProtocol 2 (GridDomain2 m) Bool,
        (∀ z, π.eval z = tableNOF2 m T z) →
        2 ^ m ≤ 2 ^ π.cost * boxRectBound m ∧ m ≤ 8 * π.cost + 11) :=
  ⟨⟨boxProp_constructive, boxProp_largeDensity, boxProp_usefulAgainstBitSize⟩,
    fun _ _ _ hr hc hrc => ⟨sum_boxSum_exact hr hc hrc, sum_boxSum_var_exact hr hc hrc⟩,
    ⟨failSet_four_card, uniformHits_boxProp_four, mean_witness_m5,
      concrete_m8_witnesses.1, concrete_m8_witnesses.2.1,
      concrete_m8_witnesses.2.2.1, concrete_m8_witnesses.2.2.2⟩,
    fun n => let h := boxProp_fails_at_depth3_TC0 n; ⟨h.1, h.2.1, h.2.2.2.2.2⟩,
    fun F => (boxProp_rr97_prf_consequences.2.2 F).1,
    fun _ _ hT hP π hcomp => boxProp_nof2_comm_lb hT hP π hcomp⟩

/-! ## Section 5: Strictly Isolated `Peano` Grand-Barrier Capstone -/

section PeanoGrandBarrier

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated `Peano` Grand-Barrier Bridge:**
Connects the unconditional `boxProp` natural-property triple and depth-3 `IP_2` barrier witness
to the repository-wide four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem quasirandom_natural_property_peano_bridge [Entailment.Consistent Peano] :
    (ConstructiveProperty boxProp ∧
      LargeDensity boxProp (fun _ => 2) ∧
      UsefulAgainstBitSize boxProp (fun m => m + m / 4) ∧
      (∀ n : Nat, boxProp (2 * n) (ip2Table n) = true)) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  let hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨boxProp_constructive, boxProp_largeDensity, boxProp_usefulAgainstBitSize, ip2_satisfies_boxProp⟩,
    ⟨hg.2.1.1, hg.2.1.2, hg.1.1.2.2.2.2.2.2⟩⟩

/-- **Unified Quasirandom Natural-Property Grand Capstone (`[Entailment.Consistent Peano]`):**
Combines the complete Peano-free quasirandomness natural-property synthesis (Bridges 1–3, exact
moments, and concrete witnesses) with the isolated `Peano` four-barrier bridge. -/
theorem quasirandom_natural_property_grand_capstone [Entailment.Consistent Peano] :
    (ConstructiveProperty boxProp ∧
      LargeDensity boxProp (fun _ => 2) ∧
      UsefulAgainstBitSize boxProp (fun m => m + m / 4) ∧
      (∀ m : Nat, 876 * 2 ^ (2 ^ m) ≤ 1000 * uniformHits boxProp m)) ∧
    ((failSet 4).card = 128 ∧ uniformHits boxProp 4 = 65408 ∧
      (boxNorm ipTable8 = 4096 ∧ boxProp 8 ipTable8 = true) ∧
      (boxNorm andTable8 = 32768 ∧ boxProp 8 andTable8 = false) ∧
      (boxNorm eqTable8 = 38656 ∧ boxProp 8 eqTable8 = false) ∧
      (boxNorm gtTable8 = 22016 ∧ boxProp 8 gtTable8 = false)) ∧
    (∀ n : Nat,
      (ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
      (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      boxProp (2 * n) (ip2Table n) = true) ∧
    (∀ {A k : Nat}, TC0Depth3PRF A k (fun _ => 2) →
      ¬ UsefulAgainstDepth3TC0 boxProp A k) ∧
    (∀ m T, T.length = 2 ^ m → boxProp m T = true →
      ∀ π : NOFProtocol 2 (GridDomain2 m) Bool,
        (∀ z, π.eval z = tableNOF2 m T z) →
        2 ^ m ≤ 2 ^ π.cost * boxRectBound m ∧ m ≤ 8 * π.cost + 11) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  let hcore := quasirandom_natural_property_peano_free_synthesis
  let hpa := quasirandom_natural_property_peano_bridge
  ⟨⟨hcore.1.1, hcore.1.2.1, hcore.1.2.2, boxProp_density_876⟩,
    ⟨hcore.2.2.1.1, hcore.2.2.1.2.1, hcore.2.2.1.2.2.2.1, hcore.2.2.1.2.2.2.2.1,
      hcore.2.2.1.2.2.2.2.2.1, hcore.2.2.1.2.2.2.2.2.2⟩,
    hcore.2.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2, hpa.2.2.2⟩

end PeanoGrandBarrier

end PNP.QuasirandomNaturalPropertyAtlas

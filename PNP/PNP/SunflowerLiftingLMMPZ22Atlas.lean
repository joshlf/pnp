/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.LMMPZSunflowerLiftingTheorem
import PNP.AlonBoppanaSunflowerApproxCore
import PNP.RossmanQuasiSunflowersAndBoundedApprox
import PNP.CommunicationLiftingGrandAtlas
import PNP.DeterministicLiftingAndPartitionAtlas

/-!
# Grand Atlas: ALWZ / Rao Spread Lemma, Improved Sunflowers, & LMMPZ Lifting

This module unifies the full sunflower and query-to-communication lifting stack in a single
bundled interface (`SunflowerLiftingLMMPZ22AtlasPackage`) and explicit comparison theorems:

1. **Rao / ALWZ Single-Round Coding & Spread Restriction (`PNP.ALWZSpreadDistributionCore`):**
   Maximal-violating-subset restriction (`spread_reduction_core`), `(p, ε)`-robust sunflower
   equivalence (`isRobustSunflower_iff_complement`), and the finite coding-Markov single-round
   bound (`rao_single_round_encoding_bound_finset`, `rao_single_round_goodW_prob`,
   `rao_single_round_goodW_witness`).
2. **ALWZ / Rao Spread Lemma & Improved Sunflowers (`PNP.RobustSunflowerEncodingLemma`):**
   Full multi-round spread lemma (`alwz_rao_spread_lemma`), improved robust sunflower lemma
   (`alwz_robust_sunflower_bound`), improved classical `(2097152 * r * (log (w + 1) + 1))^w`
   sunflower lemma (`alwz_improved_sunflower_lemma`), and asymptotic strict improvement over
   Erdős–Rado (`alwz_beats_erdos_rado`), contrasted directly against classical Erdős–Rado
   (`ab_erdos_rado_sunflower`, `alon_boppana_clique_monotone_lb`) and Rossman's `(p, γ)`
   quasi-sunflowers (`rossman_quasi_sunflower_lemma`).
3. **LMMPZ Sunflower Lifting & Gadget Compression (`PNP.LMMPZSunflowerLiftingTheorem`):**
   Blockwise min-entropy ↔ `κ`-spreadness (`blockMinEntropy_iff_tupleSpread`,
   `mDense_iff_graphSpread`), pure-ALWZ full-range Index hitting `g^n(A × B) = {0,1}^n` at
   `O(n log n)` / `O(log n)` (`lmmpz_spread_gadget_hitting`, `lmmpz_gadget_beats_gpw`), the
   sharpened linear-in-`r` moment projection (`lmmpz_sharpened_projection_lemma`), generic and
   unconditional lifting (`lmmpz_deterministic_lifting_theorem`, `lmmpz_lifting_quad_gadget`,
   `lmmpz_lifting_cubic_log_gadget`, `lmmpz_lifting_bounded_cost`, `lmmpz_lifting_sharp_of_proj`),
   and lifted `QueryTFNP`, critical block sensitivity, Tseitin, pebbling, and Karchmer–Wigderson
   corollaries.
4. **Published GPW & Communication Lifting Grand Atlases:**
   Direct composition with `GPWDeterministicLiftingAtlasPackage` and
   `CommunicationLiftingGrandAtlasPackage` (`gpw_deterministic_lifting_grand_atlas`,
   `communication_lifting_grand_atlas`).

## References

- Ryan Alweiss, Shachar Lovett, Kewen Wu, and Jiapeng Zhang (2021), *Improved Bounds for the
  Sunflower Lemma*, *Annals of Mathematics* 194(3):795–815.
- Anup Rao (2020), *Coding for Sunflowers*, *Discrete Analysis* 2020:2.
- Shachar Lovett, Raghu Meka, Ian Mertz, Toniann Pitassi, and Jiapeng Zhang (2022),
  *Lifting with Sunflowers*, *ITCS 2022*, LIPIcs 215, Art. 104.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, *FOCS 2015* / *SIAM J. Comput.* 47(6):2435–2459.
-/

set_option autoImplicit false

namespace PNP.SunflowerLiftingLMMPZ22Atlas

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.RossmanThresholdGraphPatternCore (bernoulliProb UndirEdge)
open PNP.ALWZSpreadDistributionCore
open PNP.RobustSunflowerEncodingLemma
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP
open PNP.DeterministicQueryLiftingCore
open PNP.GGKSResolutionLifting (indAssign)
open PNP.GPWBlockMinEntropyDensityRestore (BlockMinEntropyDense)
open PNP.QueryTFNP
open PNP.CriticalBlockSensitivityCore (CbsGe tseitinStar tseitinDipole pebFan)
open PNP.GoosPitassiTseitinAndTreeCPLB
open PNP.MonotoneKWAndRazborovBarrier
open PNP.LMMPZSunflowerLiftingTheorem
open PNP.AlonBoppanaSunflowerApproxCore
open PNP.RossmanQuasiSunflowersAndBoundedApprox
open PNP.CommunicationLiftingGrandAtlas
open PNP.DeterministicLiftingAndPartitionAtlas

/-- **Three-Way Sunflower Hierarchy Theorem (`sunflower_lemma_three_way_hierarchy`):**
Bundles side-by-side (1) the ALWZ improved classical sunflower bound
`(2097152 * r * (log (w + 1) + 1)) ^ w`, (2) the ALWZ/Rao `(p, ε)`-robust sunflower theorem,
(3) asymptotic superiority over Erdős–Rado (`alwz_beats_erdos_rado`), (4) choice-free classical
Erdős–Rado (`ℓ! * (p - 1)^ℓ`), and (5) Rossman's `p⁻¹`-independent `(p, γ)`-quasi-sunflower lemma
over random graphs `G(n, p)`. -/
theorem sunflower_lemma_three_way_hierarchy :
    (∀ {α : Type} [DecidableEq α] (r w : Nat) (_hr : 1 ≤ r) (F : Finset (Finset α)),
      (∀ S ∈ F, S.card ≤ w) →
      ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w < (F.card : ℝ) →
      ∃ S ⊆ F, ∃ core : Finset α, S.card = r ∧ IsSunflower S core) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) (p ε : ℝ) (w : Nat),
      0 < p → p ≤ 1 → 0 < ε → ε ≤ 1 →
      (∀ S ∈ F, S.card ≤ w) →
      (max 1 (262144 * (Real.log (((w + 1 : Nat) : ℝ) / ε) + 1) / p)) ^ w < (F.card : ℝ) →
      ∃ T : Finset ι,
        T.card < w ∧ (F.filter (T ⊆ ·)).Nonempty ∧
        IsRobustSunflower ((F.filter (T ⊆ ·)).image (· \ T)) p ε) ∧
    (∀ (C_mult r : Nat), 2 ≤ r →
      ∃ W₀ : Nat, ∀ w : Nat, W₀ ≤ w →
        (C_mult : ℝ) * ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w <
          (w.factorial : ℝ) * (((r - 1 : Nat) : ℝ) ^ w)) ∧
    (∀ {α : Type} [DecidableEq α] (ℓ p : Nat) (_hp : 1 ≤ p) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card ≤ ℓ) →
      ℓ.factorial * (p - 1) ^ ℓ < F.card →
      ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core) ∧
    (∀ {n w : Nat} {p γ : ℝ},
      0 < p → p ≤ 1 → 1 ≤ γ →
      ∀ F : Finset (Finset (UndirEdge n)),
        (∀ A ∈ F, A.card ≤ w) →
        (2 ^ (w + 2) * γ) ^ w < thresholdWeight p F →
        ∃ B : Finset (UndirEdge n),
          (∃ A ∈ F, B ⊂ A) ∧ IsQuasiSunflower p γ (F.filter fun A => B ⊆ A) B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α _ r w hr F hcard hbig
    exact alwz_improved_sunflower_lemma r w hr F hcard hbig
  · intro ι _ _ F p ε w hp0 hp1 hε0 hε1 hcard hbig
    exact alwz_robust_sunflower_bound F p ε w hp0 hp1 hε0 hε1 hcard hbig
  · intro C_mult r hr
    exact alwz_beats_erdos_rado C_mult r hr
  · intro α _ ℓ p hp F hcard hbig
    exact ab_erdos_rado_sunflower ℓ p hp F hcard hbig
  · intro n w p γ hp0 hp1 hγ F hw hheavy
    exact rossman_quasi_sunflower_lemma hp0 hp1 hγ F hw hheavy

/-- **LMMPZ vs. GPW Lifting Hierarchy (`lmmpz_vs_gpw_lifting_hierarchy`):**
Compares GPW's `(256 * n)^5` deterministic Index lifting (`gpw_lifting_rel`) side-by-side with
LMMPZ's ALWZ-driven full-range hitting (`O(n log n)` / `O(log n)`), unconditional sharpened
quadratic (`m = O(n^2)`, `d ≤ 2c`) and cubic-log (`m = O(n^3 log n)`, `d · log₂ m ≤ 32 * c`)
lifting, bounded-cost `O(n · budget)` lifting, and explicit gadget-size strict separation
against `(256 * n)^5`. -/
theorem lmmpz_vs_gpw_lifting_hierarchy :
    (∀ n k : Nat, 4 ≤ n → 2 ≤ k →
      let m_lin := 1048576 * n * (Nat.log 2 (n + 1) + 2)
      let m_quad := 1048576 * n * n * (Nat.log 2 (n + 1) + 2)
      let m_gpw := (256 * n) ^ 5
      m_lin < m_quad ∧ m_quad < m_gpw ∧
      (∀ b : Nat, b ≤ Nat.log 2 n →
        2 ^ b * (1048576 * (Nat.log 2 (n + 1) + 2)) ≤
          1048576 * n * (Nat.log 2 (n + 1) + 2))) ∧
    (∀ {n c : Nat} {αOut : Type} {R : Assignment n → αOut → Prop},
      1 ≤ n →
      HasRelCCCost (liftedRel R (2 * (262144 * (2 * (2 * n + 4) * n)))) c →
      ∃ d : Nat, HasRelDTDepth R d ∧ d ≤ 2 * c) ∧
    (∀ {n c : Nat} {αOut : Type} {R : Assignment n → αOut → Prop},
      4 ≤ n →
      HasRelCCCost (liftedRel R
        (2 ^ Nat.log 2 (n + 2) * (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n)))) c →
      ∃ d : Nat, HasRelDTDepth R d ∧
        d * Nat.log 2 (2 ^ Nat.log 2 (n + 2) *
          (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n))) ≤ 32 * c) ∧
    (∀ {n M c : Nat} {α : Type} {R : Assignment n → α → Prop},
      1 ≤ n → 256 * n ≤ M →
      HasRelCCCost (liftedRel R (M ^ 5)) c →
      ∃ d : Nat, HasRelDTDepth R d ∧ d * Nat.log 2 M ≤ 2 * c ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c) :=
  ⟨lmmpz_gadget_beats_gpw,
   fun hn hcc => lmmpz_lifting_quad_gadget hn hcc,
   fun hn hcc => lmmpz_lifting_cubic_log_gadget hn hcc,
   fun hn hM hcc => gpw_deterministic_lifting_grand_atlas.gpw_rel_lifting hn hM hcc⟩

/-- Bundled grand atlas package unifying:
1. ALWZ / Rao single-round coding, spread restriction, and robust sunflower equivalence;
2. ALWZ improved classical/robust sunflowers, Erdős–Rado, Rossman quasi-sunflowers, and
   Alon–Boppana monotone clique lower bounds;
3. Lovett–Meka–Mertz–Pitassi–Zhang sunflower lifting over `Ind_m^n`, linear-in-`r` moment
   projection, gadget compression, and lifted search / Tseitin / pebbling / KW theorems;
4. The published GPW deterministic lifting and communication-lifting grand atlases. -/
structure SunflowerLiftingLMMPZ22AtlasPackage : Prop where
  -- Maximal-violating-subset restriction extracting a nonempty `κ`-spread link family.
  spread_reduction_core :
    ∀ {α : Type} [DecidableEq α] (F : Finset (Finset α)) (κ : ℝ),
      0 < κ → F.Nonempty →
      ∃ T : Finset α,
        (F.filter (T ⊆ ·)).Nonempty ∧
        (F.card : ℝ) ≤ ((F.filter (T ⊆ ·)).card : ℝ) * κ ^ T.card ∧
        IsSpread ((F.filter (T ⊆ ·)).image (· \ T)) κ
  -- Complement characterization of `(p, ε)`-robust sunflowers.
  robust_sunflower_iff_complement :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) (p ε : ℝ),
      IsRobustSunflower F p ε ↔
        bernoulliProb p (fun W => ∀ S ∈ F, ¬ (S ⊆ boolSupp W)) ≤ ε
  -- Single-round Rao / ALWZ coding-Markov expectation bound on finite `κ`-spread families.
  rao_single_round_bound :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (F : Finset (Finset ι)) (κ q M : ℝ) (w : Nat),
      F.Nonempty → 1 ≤ w → 0 < q → q ≤ 1 → 0 < κ → 1 ≤ M → 4 * M ^ 2 ≤ q * κ →
      (∀ S ∈ F, S.card ≤ w) → IsSpread F κ →
      ∑ S ∈ F, bernoulliProb q (fun W => BadStep F id ((w + 1) / 2) W S) ≤
        2 * (F.card : ℝ) / M ^ ((w + 1) / 2)
  -- The ALWZ / Rao Spread Lemma: `κ`-spreadness with `262144 * (log ((w + 1)/ε) + 1) ≤ p * κ`.
  alwz_spread_lemma :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (F : Finset (Finset ι)) (κ p ε : ℝ) (w : Nat),
      F.Nonempty → 0 < p → p ≤ 1 → 0 < ε → ε ≤ 1 → 0 < κ →
      (∀ S ∈ F, S.card ≤ w) → IsSpread F κ →
      262144 * (Real.log (((w + 1 : Nat) : ℝ) / ε) + 1) ≤ p * κ →
      IsRobustSunflower F p ε
  -- Improved ALWZ `(p, ε)`-robust sunflower lemma.
  alwz_robust_sunflower :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) (p ε : ℝ) (w : Nat),
      0 < p → p ≤ 1 → 0 < ε → ε ≤ 1 →
      (∀ S ∈ F, S.card ≤ w) →
      (max 1 (262144 * (Real.log (((w + 1 : Nat) : ℝ) / ε) + 1) / p)) ^ w < (F.card : ℝ) →
      ∃ T : Finset ι,
        T.card < w ∧ (F.filter (T ⊆ ·)).Nonempty ∧
        IsRobustSunflower ((F.filter (T ⊆ ·)).image (· \ T)) p ε
  -- Improved ALWZ classical `r`-petal sunflower lemma with `(O(r log w))^w` threshold.
  alwz_classical_sunflower :
    ∀ {α : Type} [DecidableEq α] (r w : Nat) (_hr : 1 ≤ r) (F : Finset (Finset α)),
      (∀ S ∈ F, S.card ≤ w) →
      ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w < (F.card : ℝ) →
      ∃ S ⊆ F, ∃ core : Finset α, S.card = r ∧ IsSunflower S core
  -- Asymptotic strict separation of ALWZ against classical Erdős–Rado `w! * (r - 1)^w`.
  alwz_beats_erdos_rado :
    ∀ (C_mult r : Nat), 2 ≤ r →
      ∃ W₀ : Nat, ∀ w : Nat, W₀ ≤ w →
        (C_mult : ℝ) * ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w <
          (w.factorial : ℝ) * (((r - 1 : Nat) : ℝ) ^ w)
  -- Three-way sunflower hierarchy bridging ALWZ, Erdős–Rado, and Rossman quasi-sunflowers.
  sunflower_hierarchy :
    (∀ {α : Type} [DecidableEq α] (r w : Nat) (_hr : 1 ≤ r) (F : Finset (Finset α)),
      (∀ S ∈ F, S.card ≤ w) →
      ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w < (F.card : ℝ) →
      ∃ S ⊆ F, ∃ core : Finset α, S.card = r ∧ IsSunflower S core) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) (p ε : ℝ) (w : Nat),
      0 < p → p ≤ 1 → 0 < ε → ε ≤ 1 →
      (∀ S ∈ F, S.card ≤ w) →
      (max 1 (262144 * (Real.log (((w + 1 : Nat) : ℝ) / ε) + 1) / p)) ^ w < (F.card : ℝ) →
      ∃ T : Finset ι,
        T.card < w ∧ (F.filter (T ⊆ ·)).Nonempty ∧
        IsRobustSunflower ((F.filter (T ⊆ ·)).image (· \ T)) p ε) ∧
    (∀ (C_mult r : Nat), 2 ≤ r →
      ∃ W₀ : Nat, ∀ w : Nat, W₀ ≤ w →
        (C_mult : ℝ) * ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w <
          (w.factorial : ℝ) * (((r - 1 : Nat) : ℝ) ^ w)) ∧
    (∀ {α : Type} [DecidableEq α] (ℓ p : Nat) (_hp : 1 ≤ p) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card ≤ ℓ) →
      ℓ.factorial * (p - 1) ^ ℓ < F.card →
      ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core) ∧
    (∀ {n w : Nat} {p γ : ℝ},
      0 < p → p ≤ 1 → 1 ≤ γ →
      ∀ F : Finset (Finset (UndirEdge n)),
        (∀ A ∈ F, A.card ≤ w) →
        (2 ^ (w + 2) * γ) ^ w < thresholdWeight p F →
        ∃ B : Finset (UndirEdge n),
          (∃ A ∈ F, B ⊂ A) ∧ IsQuasiSunflower p γ (F.filter fun A => B ⊆ A) B)
  -- Alon–Boppana exponential `2^t` monotone circuit lower bound for `Clique(n, t^2 + 1)`.
  alon_boppana_clique_lb :
    ∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      ∀ {C : MonotoneCircuit (n * n)}, ComputesClique n (t ^ 2 + 1) C → 2 ^ t ≤ C.size
  -- Exact equivalence between blockwise min-entropy `BlockMinEntropyDense p q` and `IsTupleSpread`.
  blockMinEntropy_iff_tupleSpread :
    ∀ {n m p q κ : Nat}, 0 < q → m ^ p = κ ^ q →
      ∀ (A : List (XDom n m)) (J : List (Fin n)),
        BlockMinEntropyDense p q A J ↔ IsTupleSpread A J κ
  -- Equivalence between `MDense A J M` and graph spreadness `IsSpread (tupleGraphFinset J A) (M^4)`.
  mDense_iff_graphSpread :
    ∀ {n m M : Nat}, 1 ≤ M →
      ∀ {J : List (Fin n)} {A : List (XDom n m)},
        A.Nodup → (∀ x ∈ A, ∀ y ∈ A, ∀ v : Fin n, v ∉ J → x v = y v) →
        (MDense A J M ↔ IsSpread (tupleGraphFinset J A) ((M ^ 4 : Nat) : ℝ))
  -- Pure ALWZ spread-lemma full-range Index hitting `g^n(A × B) = {0,1}^n` on dense `(A, B)`.
  spread_gadget_hitting :
    ∀ {n m s κ : Nat} (I J : List (Fin n)) (α : XDom n m) (ρ : Fin n → Bool)
      (A : List (XDom n m)) (B : List (YDom n m)),
      1 ≤ κ → I.Nodup → J.Nodup → (∀ v ∈ J, v ∉ I) → (∀ v : Fin n, v ∉ I → v ∈ J) →
      A.Nodup → A ≠ [] → (∀ x ∈ A, ∀ v ∈ I, x v = α v) → IsTupleSpread A J κ →
      B.Nodup → (∀ y ∈ B, y ∈ yFiber I α ρ) → (yFiber I α ρ).length ≤ B.length * 2 ^ s →
      (524288 : ℝ) * (Real.log (((n + 1 : Nat) : ℝ)) + ((s + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤
        (κ : ℝ) →
      ∀ z : Assignment n, (∀ v ∈ I, z v = ρ v) → ∃ x ∈ A, ∃ y ∈ B, indAssign x y = z
  -- Sharpened linear-in-`r` central-moment projection (`131072 * r * N ≤ κ`).
  sharpened_projection :
    ∀ {N m : Nat} (I J : List (Fin N)) (κ t : Nat) (α : XDom N m) (ρ : Fin N → Bool)
      (A : List (XDom N m)) (B1 : List (YDom N m)) (U : List (TaggedX N m)),
      I.Nodup → (∀ v ∈ J, v ∉ I) → 1 ≤ κ → IsTupleSpread A J κ → A ≠ [] →
      B1.Nodup → (∀ y ∈ B1, y ∈ yFiber I α ρ) →
      (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1) →
      (U.map TaggedX.x).Nodup → (∀ u ∈ U, u.x ∈ A) → A.length ≤ 8 * U.length →
      (∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J) →
      (let r := 2 * (2 * t + 4); 131072 * (r * N) ≤ κ) →
      ∃ u ∈ U, B1.length ≤
        2 * 2 ^ u.K.length * (B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v).length
  -- General deterministic lifting theorem parameterized by `(n, m, κ, b, budget)`.
  deterministic_lifting :
    ∀ {n m κ b budget : Nat} {αOut : Type} {R : Assignment n → αOut → Prop},
      1 ≤ n → 1 ≤ b → 1 ≤ κ → 2 ^ b * κ ≤ m → n * b ≤ 2 * budget →
      (524288 : ℝ) *
        (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤
        (κ : ℝ) →
      131072 * (2 * (2 * budget + 4) * n) ≤ κ →
      ∀ (P : DetCommProtocol (XDom n m) (YDom n m) αOut),
        P.SolvesRel (liftedRel R m) →
        ∃ T : QueryDT n αOut, dtSolvesRel T R ∧ dtDepth T * b ≤ 2 * P.ccCost
  -- LMMPZ vs. GPW gadget hierarchy and unconditional `O(n^2)` / `O(n^3 log n)` lifting.
  lmmpz_vs_gpw :
    (∀ n k : Nat, 4 ≤ n → 2 ≤ k →
      let m_lin := 1048576 * n * (Nat.log 2 (n + 1) + 2)
      let m_quad := 1048576 * n * n * (Nat.log 2 (n + 1) + 2)
      let m_gpw := (256 * n) ^ 5
      m_lin < m_quad ∧ m_quad < m_gpw ∧
      (∀ b : Nat, b ≤ Nat.log 2 n →
        2 ^ b * (1048576 * (Nat.log 2 (n + 1) + 2)) ≤
          1048576 * n * (Nat.log 2 (n + 1) + 2))) ∧
    (∀ {n c : Nat} {αOut : Type} {R : Assignment n → αOut → Prop},
      1 ≤ n →
      HasRelCCCost (liftedRel R (2 * (262144 * (2 * (2 * n + 4) * n)))) c →
      ∃ d : Nat, HasRelDTDepth R d ∧ d ≤ 2 * c) ∧
    (∀ {n c : Nat} {αOut : Type} {R : Assignment n → αOut → Prop},
      4 ≤ n →
      HasRelCCCost (liftedRel R
        (2 ^ Nat.log 2 (n + 2) * (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n)))) c →
      ∃ d : Nat, HasRelDTDepth R d ∧
        d * Nat.log 2 (2 ^ Nat.log 2 (n + 2) *
          (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n))) ≤ 32 * c) ∧
    (∀ {n M c : Nat} {α : Type} {R : Assignment n → α → Prop},
      1 ≤ n → 256 * n ≤ M →
      HasRelCCCost (liftedRel R (M ^ 5)) c →
      ∃ d : Nat, HasRelDTDepth R d ∧ d * Nat.log 2 M ≤ 2 * c ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c)
  -- Unconditional `O(n log n)` lifting for bounded-cost (`c ≤ budget`) protocols.
  bounded_cost_lifting :
    ∀ {n budget c : Nat} {αOut : Type} {R : Assignment n → αOut → Prop},
      1 ≤ n → 1 ≤ budget → c ≤ budget →
      HasRelCCCost (liftedRel R (2 * (262144 * (2 * (2 * budget + 4) * n)))) c →
      ∃ d : Nat, HasRelDTDepth R d ∧ d ≤ 2 * c
  -- Conditional sharp `O(n log n)` / `O(n^{1+1/k} log n)` / `O(n^2 log n)` lifting.
  sharp_of_proj_lifting :
    ∀ {n b c : Nat} {αOut : Type} {R : Assignment n → αOut → Prop},
      1 ≤ n → 1 ≤ b → b ≤ Nat.log 2 (n + 2) →
      HasUniversalSpreadProjection n
        (2 ^ b * (1048576 * n * (Nat.log 2 (n + 2) + 2)))
        (1048576 * n * (Nat.log 2 (n + 2) + 2)) (n * b) →
      HasRelCCCost (liftedRel R (2 ^ b * (1048576 * n * (Nat.log 2 (n + 2) + 2)))) c →
      ∃ d : Nat, HasRelDTDepth R d ∧ d * b ≤ 2 * c
  -- Lifted `QueryTFNP` search-problem lifting.
  search_problem_lifting :
    ∀ {n m κ b budget c : Nat},
      1 ≤ n → 1 ≤ b → 1 ≤ κ → 2 ^ b * κ ≤ m → n * b ≤ 2 * budget →
      (524288 : ℝ) *
        (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤
        (κ : ℝ) →
      131072 * (2 * (2 * budget + 4) * n) ≤ κ →
      ∀ (S : QueryTFNPProblem) (hQ : S.Q = Fin n) (hAns : S.Ans = Bool),
        HasRelCCCost (liftedRel (fun (x : Assignment n) (s : S.Sol) =>
          S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s) m) c →
        ∃ d : Nat,
          SolvesDT d (QueryTFNPProblem.mk (Fin n) Bool S.Sol
            (fun x s => S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s)
            (fun x => S.total (fun q => cast hAns.symm (x (cast hQ q))))) ∧
          d * b ≤ 2 * c
  -- Lifted star/dipole Tseitin and fan-in pebbling lower bounds at sharpened gadgets.
  lifted_tseitin_and_pebfan_lbs :
    (∀ {k c : Nat}, 1 ≤ k →
      HasRelCCCost (liftedRel (tseitinStar k).tseitinSearch
        (2 * (262144 * (2 * (2 * k + 4) * k)))) c → k ≤ 2 * c) ∧
    (∀ {k c : Nat}, 4 ≤ k →
      HasRelCCCost (liftedRel (tseitinStar k).tseitinSearch
        (2 ^ Nat.log 2 (k + 2) * (262144 * (2 * (2 * (k * Nat.log 2 (k + 2)) + 4) * k)))) c →
      k * Nat.log 2 (2 ^ Nat.log 2 (k + 2) *
        (262144 * (2 * (2 * (k * Nat.log 2 (k + 2)) + 4) * k))) ≤ 32 * c) ∧
    (∀ {k c : Nat}, 1 ≤ k →
      HasRelCCCost (liftedRel (tseitinDipole k).tseitinSearch
        (2 * (262144 * (2 * (2 * k + 4) * k)))) c → k ≤ 2 * c) ∧
    (∀ {k c : Nat},
      HasRelCCCost (liftedRel (pebFan k)
        (2 * (262144 * (2 * (2 * (k + 1) + 4) * (k + 1))))) c → k + 1 ≤ 2 * c) ∧
    (∀ {k c : Nat}, 3 ≤ k →
      HasRelCCCost (liftedRel (pebFan k)
        (2 ^ Nat.log 2 (k + 3) * (262144 * (2 * (2 * ((k + 1) * Nat.log 2 (k + 3)) + 4) * (k + 1))))) c →
      (k + 1) * Nat.log 2 (2 ^ Nat.log 2 (k + 3) *
        (262144 * (2 * (2 * ((k + 1) * Nat.log 2 (k + 3)) + 4) * (k + 1)))) ≤ 32 * c)
  -- Monotone formula / Karchmer–Wigderson vs. `O(n^3 log n)` lifted communication bridge.
  kw_formula_and_lifted_cc_bridge :
    ∀ {n c d_kw : Nat}, 4 ≤ n → ∀ f : Assignment n → Bool,
      (HasCCCost (liftedFn f
        (2 ^ Nat.log 2 (n + 2) * (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n)))) c →
        ∃ d : Nat, HasDTDepth f d ∧
          d * Nat.log 2 (2 ^ Nat.log 2 (n + 2) *
            (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n))) ≤ 32 * c) ∧
      ((∃ π : KWProtocol n, π.depth ≤ d_kw ∧ π.SolvesMonoKW f) ↔
        (∃ φ : MonoFormula n, φ.depth ≤ d_kw ∧ ∀ x : Assignment n, φ.eval x = f x))
  -- Published GPW Deterministic Lifting & Partition Atlas.
  gpwAtlas : GPWDeterministicLiftingAtlasPackage
  -- Published Communication Lifting Grand Atlas (`KW`, Raz–McKenzie, GGKS, Cutting Planes, KRW).
  commAtlas : CommunicationLiftingGrandAtlasPackage

/-- **Grand Atlas (`sunflower_lifting_lmmpz22_grand_atlas`):**
Master unification of the ALWZ / Rao spread and improved sunflower theorems, classical Erdős–Rado
and Rossman quasi-sunflower hierarchies, Lovett–Meka–Mertz–Pitassi–Zhang sunflower lifting over
`Ind_m^n`, and the published GPW and communication-lifting grand atlases. -/
theorem sunflower_lifting_lmmpz22_grand_atlas : SunflowerLiftingLMMPZ22AtlasPackage where
  spread_reduction_core := fun F κ hκ hF => spread_reduction_core F κ hκ hF
  robust_sunflower_iff_complement := fun F p ε => isRobustSunflower_iff_complement F p ε
  rao_single_round_bound := fun F κ q M w hF hw hq0 hq1 hκ hM hqκ hwidth hsp =>
    rao_single_round_encoding_bound_finset F κ q M w hF hw hq0 hq1 hκ hM hqκ hwidth hsp
  alwz_spread_lemma := fun F κ p ε w hF hp0 hp1 hε0 hε1 hκ hcard hsp hreq =>
    alwz_rao_spread_lemma F κ p ε w hF hp0 hp1 hε0 hε1 hκ hcard hsp hreq
  alwz_robust_sunflower := fun F p ε w hp0 hp1 hε0 hε1 hcard hbig =>
    alwz_robust_sunflower_bound F p ε w hp0 hp1 hε0 hε1 hcard hbig
  alwz_classical_sunflower := fun r w hr F hcard hbig =>
    alwz_improved_sunflower_lemma r w hr F hcard hbig
  alwz_beats_erdos_rado := alwz_beats_erdos_rado
  sunflower_hierarchy := sunflower_lemma_three_way_hierarchy
  alon_boppana_clique_lb := fun ht hn _C hC => alon_boppana_clique_monotone_lb ht hn hC
  blockMinEntropy_iff_tupleSpread := fun hq hpow A J =>
    blockMinEntropy_iff_tupleSpread hq hpow A J
  mDense_iff_graphSpread := fun hM _J _A hAnd hFix => mDense_iff_graphSpread hM hAnd hFix
  spread_gadget_hitting := fun I J α ρ A B hκ hInd hJnd hJd hJc hAnd hAne hAf hAs hBnd hBs hBb
      hALWZ z hz =>
    lmmpz_spread_gadget_hitting I J α ρ A B hκ hInd hJnd hJd hJc hAnd hAne hAf hAs hBnd hBs hBb
      hALWZ z hz
  sharpened_projection := fun I J κ t α ρ A B1 U hInd hdisj hκ1 hSp hAne hB1nd hB1sub hB1big
      hUxnd hUxsub hUbig hUK hκb =>
    lmmpz_sharpened_projection_lemma I J κ t α ρ A B1 U hInd hdisj hκ1 hSp hAne hB1nd hB1sub
      hB1big hUxnd hUxsub hUbig hUK hκb
  deterministic_lifting := fun hn hb hκ hgap hbud hALWZ hκb P hsol =>
    lmmpz_deterministic_lifting_theorem hn hb hκ hgap hbud hALWZ hκb P hsol
  lmmpz_vs_gpw := lmmpz_vs_gpw_lifting_hierarchy
  bounded_cost_lifting := fun hn hbud hc hcc => lmmpz_lifting_bounded_cost hn hbud hc hcc
  sharp_of_proj_lifting := fun hn hb hble hProj hcc =>
    lmmpz_lifting_sharp_of_proj hn hb hble hProj hcc
  search_problem_lifting := fun hn hb hκ hgap hbud hALWZ hκb S hQ hAns hcc =>
    lmmpz_lifting_search_problem hn hb hκ hgap hbud hALWZ hκb S hQ hAns hcc
  lifted_tseitin_and_pebfan_lbs :=
    ⟨fun hk hcc => lmmpz_tseitinStar_quad_lb hk hcc,
     fun hk hcc => lmmpz_tseitinStar_cubic_log_lb hk hcc,
     fun hk hcc => lmmpz_tseitinDipole_quad_lb hk hcc,
     fun hcc => lmmpz_pebFan_quad_lb hcc,
     fun hk hcc => lmmpz_pebFan_cubic_log_lb hk hcc⟩
  kw_formula_and_lifted_cc_bridge := fun hn f => lmmpz_kw_formula_and_lifted_cc_bridge hn f
  gpwAtlas := gpw_deterministic_lifting_grand_atlas
  commAtlas := communication_lifting_grand_atlas

end PNP.SunflowerLiftingLMMPZ22Atlas

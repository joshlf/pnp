/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MNSW98AsymmetricCommCore
import PNP.MNSW98RoundEliminationCore
import PNP.MNSW98CellProbePredecessorTheorem
import PNP.DeterministicQueryLiftingCore
import PNP.CommunicationComplexityClassesCore
import PNP.GPWQueryToCommLiftingTheorem
import PNP.DRNVRealCommRoundLifting

/-!
# Asymmetric Communication Complexity, Round Elimination, and Cell-Probe Data Structure Atlas (MNSW 1998)

This capstone atlas unifies the four-module formalization of Miltersen, Nisan, Safra, and
Wigderson (*On Data Structures and Asymmetric Communication Complexity*, *J. Comput. System Sci.*
**57**(1):37–49, 1998, `doi:10.1006/jcss.1998.1577`; STOC 1995, pp. 103–111) and bridges it to
published two-party communication, query-to-communication lifting, and round-based real
communication modules:

1. **Pillar 1 (`PNP.MNSW98AsymmetricCommCore`):**
   - Exact `r`-round `[a, b]^t_r` asymmetric deterministic and public-coin randomized protocols
     (`AsymDetProto`, `AsymRandProto`), total-bit-budget `[a, b]` protocols (`AsymTotalDetProto`,
     `AsymTotalRandProto`), and lossless compilation `AsymDetProto.toTotalDet`.
   - Static cell-probe data structures (`CellProbeDS`, `RandCellProbeDS`) with exact lossless
     simulations into `2t`-round `[a, w]^A_{2t}` protocols (`cellProbe_to_asymComm_det`,
     `cellProbe_to_asymComm_rand`) and `[t·a + 1, t·w]` total-bit protocols
     (`cellProbe_to_asymTotalDet`, `cellProbe_to_asymTotalRand`).
   - All three MNSW Richness Lemmas: deterministic (`mnsw_richness_lemma_det`), one-sided
     randomized (`mnsw_richness_lemma_one_sided`), and two-sided randomized
     (`mnsw_richness_lemma_two_sided`).
2. **Pillar 2 (`PNP.MNSW98RoundEliminationCore`):**
   - Self-contained finite discrete information theory with sharp Pinsker's inequality
     (`pinsker_ineq`: `2 · TV(p, q)² ≤ D_KL(p ‖ q)`), KL non-negativity, Shannon entropy upper
     bound `H(q) ≤ ln |α|`, and exact telescoping prefix chain rule
     (`sum_prefix_kl_le_log_card`).
   - MNSW Round-Elimination Lemmas for both product distributions (Alice-first
     `mnsw_round_elimination_alice_dist`, Bob-first `mnsw_round_elimination_bob_dist`, and
     prefix-revealed `mnsw_round_elimination_prefix_alice_dist`) and arbitrary coupled joint
     distributions (`mnsw_round_elimination_joint_prefix_alice`,
     `mnsw_round_elimination_joint_block_bob`).
3. **Pillar 3 (`PNP.MNSW98CellProbePredecessorTheorem`):**
   - **Main Theorem 1:** Unconditional strict `r`-round vs. `(r - 1)`-round exponential
     communication separation on iterated block-selection `iterBlockSelect`
     (`iterBlockSelect_wrong_player_rand_lb`, `iterBlockSelect_r_minus_1_lb`, and matching exact
     deterministic `r`-round `O(log k)`-bit upper bound `iterBlockSelect_right_player_ub`).
   - **Main Theorem 2:** MNSW Static Predecessor Search cell-probe lower bound
     (`mnsw_predecessor_cell_probe_master_lb`) proved via zero-probe reduction from colored
     predecessor search (`predDS_to_colorPredDS`), coupled joint-distribution `2t`-round
     elimination (`colorPred_asymComm_round_elim_lb`), and explicit corollaries
     `mnsw_predecessor_loglogU_lb` (`Ω(log log U / log log s)`), `mnsw_predecessor_logn_lb`
     (`Ω(log n / (log w + log t))`), and `mnsw_predecessor_word_ram_lb`
     (`Ω(√(log n / log log n))` in the word-RAM regime `w = ℓ + 1`).
   - **Main Theorem 3:** Richness cell-probe lower bounds for Inner Product `IP_m`
     (`mnsw_ip_cell_probe_det_lb`, `mnsw_ip_cell_probe_rand_lb` via Walsh–Hadamard Lindsey's
     lemma `ipBool_rect_walsh_bound`) and asymmetric exact membership `Index_n`
     (`mnsw_index_cell_probe_det_lb`).
4. **Pillar 4 (Published Communication & Lifting Bridges):**
   - Constructive compilation of asymmetric total-bit protocols and static cell-probe data
     structures into `PNP.DeterministicQueryLiftingCore.DetCommProtocol` (`HasCCCost`) and
     monochromatic rectangle partitions (`MonoRectPartition`).
   - Live bridges to the BFS communication complexity hierarchy
     (`PNP.CommunicationComplexityClassesCore`), GPW deterministic query-to-communication lifting
     (`PNP.GPWQueryToCommLiftingTheorem`), and dRNV round-based real communication and monotone
     real-circuit depth lower bounds (`PNP.DRNVRealCommRoundLifting`).

## Honest Scope Boundaries

- **Two-Sided Richness Density Condition:** Without relating the error `p / q` to row density
  `u / |X|`, `EQ_n ⊗ 1_k` is `(k, 2^n)`-rich with a constant-cost `[2, 0]` two-sided protocol yet
  contains no dense rectangle of width `> 2`. Accordingly, `mnsw_richness_lemma_two_sided` states
  the exact density hypothesis `4 * p * d * |X| ≤ q * n * u` (which reduces to constant error
  `p / q = 1 / 40` for balanced problems such as `IP_m`), whereas `mnsw_richness_lemma_det` and
  `mnsw_richness_lemma_one_sided` require no density hypothesis.
- **Predecessor Boundary Convention & Tightness:** `predFn n ℓ` returns `0` when no database key
  is `≤ x` (matching the standard sentinel convention; every key in the hard distribution
  `predHardDist` has a valid predecessor). For word-RAM `w = ℓ + 1`, `mnsw_predecessor_word_ram_lb`
  requires the explicit universe-width condition
  `predBits (18 * t ^ 2 * a + 1) (Nat.clog 2 (18 * t ^ 2 * (ℓ + 1) + 1)) t ≤ ℓ`. The later
  tight `Θ(min(log log U / log log log U, √(log n / log log n)))` refinement of Beame and Fich
  (1999/2002) and Pǎtraşcu–Thorup (2006) lies outside this MNSW (1998) formalization.

## References

- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson (1998), *On Data Structures
  and Asymmetric Communication Complexity*, *J. Comput. System Sci.* 57(1):37–49,
  `doi:10.1006/jcss.1998.1577` (STOC 1995, pp. 103–111).
- Paul Beame and Faith E. Fich (2002), *Optimal Bounds for the Predecessor Problem and Related
  Problems*, *J. Comput. System Sci.* 65(1):38–72, `doi:10.1006/jcss.2002.1822`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2459, `doi:10.1137/16M1082007`.
- Susanna F. de Rezende, Jakob Nordström, and Marc Vinyals (2016), *How Limited Interaction
  Hinders Real Communication (and What It Means for Proof and Circuit Complexity)*, 57th IEEE FOCS,
  pp. 295–304, `doi:10.1109/FOCS.2016.40`.
-/

namespace PNP.AsymmetricCommDataStructuresMNSW98Atlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Clause)
open PNP.PudlakRealMonotoneCore (MonotoneRealCircuit)
open PNP.TreeCPDensityCore (XDom YDom tri tri_pos pebIndCNF)
open PNP.TreeCPVsDAGCP (indCombXY)
open PNP.RealCommunicationAndDAGProtocolCore (RoundRealProto)
open PNP.MNSW98AsymmetricCommCore
open PNP.MNSW98RoundEliminationCore
open PNP.MNSW98CellProbePredecessorTheorem
open PNP.DeterministicQueryLiftingCore
open PNP.CommunicationComplexityClassesCore
open PNP.GPWQueryToCommLiftingTheorem
open PNP.DRNVRealCommRoundLifting

/-! ## Section 1: Concrete Bridges from Asymmetric / Cell-Probe Protocols to `DetCommProtocol` -/

/-- Compile a total-bit-budget asymmetric deterministic protocol `AsymTotalDetProto X Y α a b`
into a standard symmetric binary communication protocol
`PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y α`. -/
def asymTotalDet_to_detComm {X Y α : Type} {a b : Nat} :
    AsymTotalDetProto X Y α a b → DetCommProtocol X Y α
  | .leaf out => .leaf out
  | .aliceBit send next =>
      .alice send (asymTotalDet_to_detComm (next false)) (asymTotalDet_to_detComm (next true))
  | .bobBit send next =>
      .bob send (asymTotalDet_to_detComm (next false)) (asymTotalDet_to_detComm (next true))

/-- Compiling `AsymTotalDetProto` into `DetCommProtocol` preserves evaluation identically. -/
theorem asymTotalDet_to_detComm_eval {X Y α : Type} {a b : Nat}
    (P : AsymTotalDetProto X Y α a b) (x : X) (y : Y) :
    (asymTotalDet_to_detComm P).eval x y = P.eval x y := by
  induction P with
  | leaf _ => rfl
  | aliceBit send next ih =>
      dsimp only [asymTotalDet_to_detComm, DetCommProtocol.eval, AsymTotalDetProto.eval]
      cases send x with
      | false => exact ih false
      | true => exact ih true
  | bobBit send next ih =>
      dsimp only [asymTotalDet_to_detComm, DetCommProtocol.eval, AsymTotalDetProto.eval]
      cases send y with
      | false => exact ih false
      | true => exact ih true

/-- Compiling `AsymTotalDetProto X Y α a b` into `DetCommProtocol` yields communication cost at
most `a + b`. -/
theorem asymTotalDet_to_detComm_ccCost {X Y α : Type} {a b : Nat} :
    ∀ P : AsymTotalDetProto X Y α a b, (asymTotalDet_to_detComm P).ccCost ≤ a + b
  | .leaf _ => Nat.zero_le _
  | .aliceBit (a := a0) (b := b0) _ next => by
      dsimp only [asymTotalDet_to_detComm, DetCommProtocol.ccCost]
      have hF := asymTotalDet_to_detComm_ccCost (next false)
      have hT := asymTotalDet_to_detComm_ccCost (next true)
      have hmax : max (asymTotalDet_to_detComm (next false)).ccCost
          (asymTotalDet_to_detComm (next true)).ccCost ≤ a0 + b0 := max_le hF hT
      omega
  | .bobBit (a := a0) (b := b0) _ next => by
      dsimp only [asymTotalDet_to_detComm, DetCommProtocol.ccCost]
      have hF := asymTotalDet_to_detComm_ccCost (next false)
      have hT := asymTotalDet_to_detComm_ccCost (next true)
      have hmax : max (asymTotalDet_to_detComm (next false)).ccCost
          (asymTotalDet_to_detComm (next true)).ccCost ≤ a0 + b0 := max_le hF hT
      omega

/-- Any function computed by an `AsymTotalDetProto X Y α a b` satisfies `HasCCCost f (a + b)`
in `PNP.DeterministicQueryLiftingCore`. -/
theorem asymTotalDet_to_hasCCCost {X Y α : Type} {a b : Nat} {f : X → Y → α}
    (P : AsymTotalDetProto X Y α a b) (hP : P.ComputesFn f) :
    HasCCCost f (a + b) :=
  ⟨asymTotalDet_to_detComm P, asymTotalDet_to_detComm_ccCost P, fun x y => by
    rw [asymTotalDet_to_detComm_eval, hP x y]⟩

/-- Any Boolean function computed by an `r`-round `AsymDetProto X Y Bool a b r t` satisfies
`HasCCCost f ((aliceRounds r t * a + 1) + (bobRounds r t * b + 1))`. -/
theorem asymDetProto_to_hasCCCost {X Y : Type} {a b r : Nat} {t : Turn} {f : X → Y → Bool}
    (P : AsymDetProto X Y Bool a b r t) (hP : P.ComputesFn f) :
    HasCCCost f ((aliceRounds r t * a + 1) + (bobRounds r t * b + 1)) :=
  asymTotalDet_to_hasCCCost P.toTotalDet fun x y => by
    rw [AsymDetProto.toTotalDet_eval, hP x y]

/-- Any Boolean function computed by a deterministic `t`-probe cell-probe data structure with
`s ≤ 2 ^ a` cells of `w` bits satisfies `HasCCCost f (t * a + 1 + t * w)`. -/
theorem cellProbe_to_hasCCCost {X Y : Type} {s w t a : Nat} {f : X → Y → Bool}
    (hs : s ≤ 2 ^ a) (D : CellProbeDS X Y Bool s w t) (hD : D.ComputesFn f) :
    HasCCCost f (t * a + 1 + t * w) :=
  asymTotalDet_to_hasCCCost (cellProbe_to_asymTotalDet hs D) fun x y => by
    rw [cellProbe_to_asymTotalDet_eval, hD x y]

/-- Every `AsymTotalDetProto X Y α a b` computing `f` induces a monochromatic rectangle partition
`MonoRectPartition f` of size at most `2 ^ (a + b)`. -/
theorem asymTotalDet_to_monoRectPartition {X Y α : Type} {a b : Nat} {f : X → Y → α}
    (P : AsymTotalDetProto X Y α a b) (hP : P.ComputesFn f) :
    ∃ R : MonoRectPartition f, R.size ≤ 2 ^ (a + b) := by
  have hcomp : (asymTotalDet_to_detComm P).ComputesFn f := fun x y => by
    rw [asymTotalDet_to_detComm_eval, hP x y]
  obtain ⟨R, hR⟩ := rectPartition_le_two_pow_ccCost (asymTotalDet_to_detComm P) hcomp
  exact ⟨R, Nat.le_trans hR
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (asymTotalDet_to_detComm_ccCost P))⟩

/-- Every deterministic `t`-probe Boolean cell-probe data structure (`s ≤ 2 ^ a` cells of `w` bits)
computing `f` induces a monochromatic rectangle partition `MonoRectPartition f` of size at most
`2 ^ (t * a + 1 + t * w)`. -/
theorem cellProbe_to_monoRectPartition {X Y : Type} {s w t a : Nat} {f : X → Y → Bool}
    (hs : s ≤ 2 ^ a) (D : CellProbeDS X Y Bool s w t) (hD : D.ComputesFn f) :
    ∃ R : MonoRectPartition f, R.size ≤ 2 ^ (t * a + 1 + t * w) :=
  asymTotalDet_to_monoRectPartition (cellProbe_to_asymTotalDet hs D) fun x y => by
    rw [cellProbe_to_asymTotalDet_eval, hD x y]

/-! ## Section 2: Grand MNSW (1998) Package & Capstone Atlas Theorem -/

/-- **Grand Package for MNSW (1998) Asymmetric Communication, Round Elimination, and Cell-Probe
Data Structure Lower Bounds (`MNSW98AsymmetricCommDataStructuresPackage`):**
Bundles all four pillars of the formalization together with live bridges to published
communication complexity, query-lifting, and real-communication modules. -/
structure MNSW98AsymmetricCommDataStructuresPackage : Prop where
  -- Pillar 1: Exact cell-probe to `2t`-round and total-bit asymmetric communication simulations.
  cellProbe_round_and_total_sim :
    (∀ {X Y α : Type} {s w t a : Nat} (hs : s ≤ 2 ^ a) (D : CellProbeDS X Y α s w t)
      (x : X) (y : Y), (cellProbe_to_asymComm_det hs D).eval x y = D.eval x y) ∧
    (∀ {X Y : Type} {s w t a : Nat} (hs : s ≤ 2 ^ a) (D : CellProbeDS X Y Bool s w t)
      (x : X) (y : Y), (cellProbe_to_asymTotalDet hs D).eval x y = D.eval x y) ∧
    (∀ {X Y α : Type} [DecidableEq α] {s w t a R : Nat} (hs : s ≤ 2 ^ a)
      (D : RandCellProbeDS X Y α s w t R) (f : X → Y → α) (x : X) (y : Y),
      (cellProbe_to_asymComm_rand hs D).errCount f x y = D.errCount f x y)
  -- Pillar 1: Deterministic MNSW Richness Lemma.
  richness_det : ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : X → Y → Bool} {u v a b : Nat},
    IsRich M u v → 0 < u → 0 < v →
    ∀ P : AsymTotalDetProto X Y Bool a b, P.ComputesFn M →
      ∃ (A : Finset X) (B : Finset Y),
        (∀ x ∈ A, ∀ y ∈ B, M x y = true) ∧
        u ≤ A.card * 2 ^ a ∧ v ≤ B.card * 2 ^ (a + b)
  -- Pillar 1: One-sided randomized MNSW Richness Lemma.
  richness_one_sided : ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : X → Y → Bool} {u v a b R : Nat},
    IsRich M u v → 0 < u → 0 < v →
    ∀ P : AsymTotalRandProto X Y Bool a b R, P.HasOneSidedErrorLe M 1 4 →
      ∃ (A : Finset X) (B : Finset Y),
        (∀ x ∈ A, ∀ y ∈ B, M x y = true) ∧
        u ≤ A.card * 2 ^ (a + 1) ∧ v ≤ B.card * 2 ^ (a + b + 1)
  -- Pillar 1: Two-sided randomized MNSW Richness Lemma.
  richness_two_sided : ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : X → Y → Bool} {u v a b R p q n d : Nat},
    IsRich M u v → 0 < u → 0 < v → 0 < q → 0 < n →
    4 * p ≤ q → 4 * p * d * Fintype.card X ≤ q * n * u →
    ∀ P : AsymTotalRandProto X Y Bool a b R, P.HasErrorLe M p q →
      ∃ (A : Finset X) (B : Finset Y),
        d * ((A ×ˢ B).filter fun xy => M xy.1 xy.2 = false).card ≤
          n * ((A ×ˢ B).filter fun xy => M xy.1 xy.2 = true).card ∧
        u ≤ A.card * 2 ^ (a + 2) ∧ v ≤ B.card * 2 ^ (a + b + 2)
  -- Pillar 2: Sharp Pinsker's inequality `2 * TV(p, q)^2 ≤ D_KL(p || q)`.
  pinsker : ∀ {α : Type} [Fintype α] {p q : α → ℝ},
    IsDist p → IsDist q → (∀ x, 0 < p x → 0 < q x) →
    2 * (tvDist p q) ^ 2 ≤ klDiv p q
  -- Pillar 2: Product-distribution Alice-first and Bob-first MNSW Round-Elimination Lemmas.
  round_elim_product :
    (∀ {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r k : Nat}, 0 < k →
      ∀ {μX : X → ℝ} {μY : Y → ℝ}, IsDist μX → IsDist μY →
      ∀ (P : AsymDetProto (Fin k → X) (Fin k × Y) α a b (r + 1) .alice) (f : X → Y → α),
        ∃ Q : AsymDetProto X Y α a b r .bob,
          distErr μX μY Q f ≤
            distErr (prodDist μX k) (pairDist (@unifDist (Fin k) _) μY) P (blockSelectA f k) +
              Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ)))) ∧
    (∀ {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r k : Nat}, 0 < k →
      ∀ {μX : X → ℝ} {μY : Y → ℝ}, IsDist μX → IsDist μY →
      ∀ (P : AsymDetProto (Fin k × X) (Fin k → Y) α a b (r + 1) .bob) (f : X → Y → α),
        ∃ Q : AsymDetProto X Y α a b r .alice,
          distErr μX μY Q f ≤
            distErr (pairDist (@unifDist (Fin k) _) μX) (prodDist μY k) P (blockSelectB f k) +
              Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))))
  -- Pillar 2: Coupled joint-distribution Alice-prefix and Bob-block Round-Elimination Lemmas.
  round_elim_joint :
    (∀ {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq α] {a b r k : Nat},
      0 < k → ∀ {ν : X × Y → ℝ}, IsDist ν →
      ∀ (P : AsymDetProto (Fin k → X) (Fin k × (Fin k → Option X) × Y) α a b (r + 1) .alice)
        (f : X → Y → α),
        ∃ Q : AsymDetProto X Y α a b r .bob,
          jointDistErr ν Q f ≤
            jointDistErr (liftPrefixAliceDist k ν) P (fun x ipy => f (x ipy.1) ipy.2.2) +
              Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ)))) ∧
    (∀ {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq α] {a b r k : Nat},
      0 < k → ∀ {ν : X × Y → ℝ}, IsDist ν →
      ∀ (P : AsymDetProto (Fin k × X) (Fin k → Y) α a b (r + 1) .bob) (f : X → Y → α),
        ∃ Q : AsymDetProto X Y α a b r .alice,
          jointDistErr ν Q f ≤
            jointDistErr (liftBlockBobDist k ν) P (blockSelectB f k) +
              Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))))
  -- Pillar 3 (Main Theorem 1): Strict `r`-round vs. `(r - 1)`-round exponential separation.
  iter_round_hierarchy_sep :
    (∀ {a b r k R : Nat}, 0 < k → ∀ (t : Turn)
      (P : AsymRandProto (IterAlice (List.replicate r k) t) (IterBob (List.replicate r k) t)
        Bool a b r t R),
      P.HasErrorLe (iterBlockSelect (List.replicate r k) t) 1 6 →
      2 * k ≤ 9 * r ^ 2 * max a b) ∧
    (∀ {a b r k R : Nat}, 0 < k → 0 < r → ∀ (t : Turn)
      (P : AsymRandProto (IterAlice (List.replicate r k) t) (IterBob (List.replicate r k) t)
        Bool a b (r - 1) t.other R),
      P.HasErrorLe (iterBlockSelect (List.replicate r k) t) 1 6 →
      2 * k ≤ 9 * r ^ 2 * max a b) ∧
    (∀ {k c : Nat}, 0 < k → k ≤ 2 ^ c → ∀ (r : Nat) (t : Turn),
      ∃ P : AsymDetProto (IterAlice (List.replicate r k) t) (IterBob (List.replicate r k) t)
        Bool c c r t.other, P.ComputesFn (iterBlockSelect (List.replicate r k) t))
  -- Pillar 3 (Main Theorem 2): Static Predecessor Search cell-probe master LB and corollaries.
  predecessor_cell_probe_lbs :
    (∀ {n ℓ s w t a R : Nat}, 0 < t → s ≤ 2 ^ a →
      ∀ D : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
        (Fin (2 ^ (ℓ + 1))) s w t R,
      D.HasErrorLe (predFn n (ℓ + 1)) 1 6 →
      let kA := 18 * t ^ 2 * a + 1
      let cB := Nat.clog 2 (18 * t ^ 2 * w + 1)
      n < (2 ^ cB) ^ t ∨ ℓ < predBits kA cB t) ∧
    (∀ {n ℓ s w t a R : Nat}, 0 < t → s ≤ 2 ^ a →
      (2 ^ Nat.clog 2 (18 * t ^ 2 * w + 1)) ^ t ≤ n →
      ∀ D : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
        (Fin (2 ^ (ℓ + 1))) s w t R,
      D.HasErrorLe (predFn n (ℓ + 1)) 1 6 →
      ℓ < Nat.clog 2 (18 * t ^ 2 * w + 1) * (18 * t ^ 2 * a + 2) ^ t) ∧
    (∀ {n ℓ s t a R : Nat}, 0 < t → s ≤ 2 ^ a →
      predBits (18 * t ^ 2 * a + 1) (Nat.clog 2 (18 * t ^ 2 * (ℓ + 1) + 1)) t ≤ ℓ →
      ∀ D : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
        (Fin (2 ^ (ℓ + 1))) s (ℓ + 1) t R,
      D.HasErrorLe (predFn n (ℓ + 1)) 1 6 →
      n < (36 * t ^ 2 * (ℓ + 1) + 2) ^ t)
  -- Pillar 3 (Main Theorem 3): Richness cell-probe lower bounds for `IP_m` and `Index_n`.
  richness_cell_probe_lbs :
    (∀ {m s w t a : Nat}, 2 ≤ m → s ≤ 2 ^ a →
      ∀ D : CellProbeDS (Fin m → Bool) (Fin m → Bool) Bool s w t,
      D.ComputesFn (ipBool m) → m ≤ t * (2 * a + w) + 4) ∧
    (∀ {m s w t a R : Nat}, 2 ≤ m → s ≤ 2 ^ a →
      ∀ D : RandCellProbeDS (Fin m → Bool) (Fin m → Bool) Bool s w t R,
      D.HasErrorLe (ipBool m) 1 40 → m ≤ t * (2 * a + w) + 10) ∧
    (∀ {n s w t a : Nat}, 0 < n → s ≤ 2 ^ a →
      ∀ D : CellProbeDS (Fin n) (Fin n → Bool) Bool s w t,
      D.ComputesFn (indexBool n) → n ≤ 2 * (t * (a + w) + 2) * 2 ^ (t * a + 1))
  -- Pillar 4 (Bridge 1): Asymmetric and cell-probe protocols embed into symmetric `HasCCCost` and
  -- `MonoRectPartition`.
  symmetric_cc_and_partition_bridge :
    (∀ {X Y α : Type} {a b : Nat} {f : X → Y → α} (P : AsymTotalDetProto X Y α a b),
      P.ComputesFn f → HasCCCost f (a + b)) ∧
    (∀ {X Y : Type} {s w t a : Nat} {f : X → Y → Bool}, s ≤ 2 ^ a →
      ∀ D : CellProbeDS X Y Bool s w t, D.ComputesFn f →
      HasCCCost f (t * a + 1 + t * w) ∧
      ∃ R : MonoRectPartition f, R.size ≤ 2 ^ (t * a + 1 + t * w))
  -- Pillar 4 (Bridge 2): Published BFS communication complexity hierarchy.
  bfs_comm_classes_bridge :
    ∀ F : CommFamily, InPcc F ↔ InNPcc F ∧ InCoNPcc F
  -- Pillar 4 (Bridge 3): Published GPW deterministic query-to-communication lifting theorem.
  gpw_lifting_bridge : ∀ {n M : Nat} {α : Type}, 1 ≤ n → 256 * n ≤ M →
    ∀ f : Assignment n → α,
      (∀ d : Nat, HasDTDepth f d →
        HasCCCost (liftedFn f (M ^ 5)) (d * (Nat.log 2 (M ^ 5) + 2)) ∧
        d * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (d * Nat.log 2 (M ^ 5))) ∧
      (∀ c : Nat, HasCCCost (liftedFn f (M ^ 5)) c →
        ∃ d : Nat, HasDTDepth f d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c)
  -- Pillar 4 (Bridge 4): Published dRNV round-based real communication and monotone real-circuit
  -- depth lower bounds.
  drnv_round_real_bridge :
    (∀ (h : Nat) (hh : 2 ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
      ∀ P : RoundRealProto (XDom N m) (YDom N m) (Clause (2 * N * m)),
        (∀ x : XDom N m, ∀ y : YDom N m,
          P.eval x y ∈ pebIndCNF h m (by omega) ∧
          (P.eval x y).eval (indCombXY N m hm x y) = false) →
        (h - 1) * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) ∧
        (h - 1) * Nat.log 2 m ≤ 12 * (P.rounds * P.maxRoundWidth)) ∧
    (∀ (h : Nat) (hh : 2 ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
      let K := (pebIndCNF h m (by omega)).length
      ∀ (C : MonotoneRealCircuit K), C.WellFormed →
        (∀ u v : Assignment K,
          pebIndMonoFn h m (by omega) hm u = true →
          pebIndMonoFn h m (by omega) hm v = false →
          C.eval v < C.eval u) →
        (h - 1) * Nat.log 2 M ≤ 2 * mrcDepth C ∧
        (h - 1) * Nat.log 2 m ≤ 12 * mrcDepth C)

/-- **Capstone Atlas Theorem (`mnsw98_asymmetric_comm_data_structures_atlas`):**
Instantiates `MNSW98AsymmetricCommDataStructuresPackage` using exclusively kernel-checked theorems
from the four-module MNSW (1998) chain and published communication/lifting modules. -/
theorem mnsw98_asymmetric_comm_data_structures_atlas :
    MNSW98AsymmetricCommDataStructuresPackage where
  cellProbe_round_and_total_sim :=
    ⟨fun hs D x y => cellProbe_to_asymComm_det_eval hs D x y,
     fun hs D x y => cellProbe_to_asymTotalDet_eval hs D x y,
     fun hs D f x y => cellProbe_to_asymComm_rand_errCount hs D f x y⟩
  richness_det := fun hR hu hv P hP => mnsw_richness_lemma_det hR hu hv P hP
  richness_one_sided := fun hR hu hv P hP => mnsw_richness_lemma_one_sided hR hu hv P hP
  richness_two_sided := fun hR hu hv hq hn hE hD P hP =>
    mnsw_richness_lemma_two_sided hR hu hv hq hn hE hD P hP
  pinsker := fun hp hq habs => pinsker_ineq hp hq habs
  round_elim_product :=
    ⟨fun {_ _ _ _ _ _ _ _ _ _} hk {_ _} hX hY P f => mnsw_round_elimination_alice_dist hk hX hY P f,
     fun {_ _ _ _ _ _ _ _ _ _} hk {_ _} hX hY P f => mnsw_round_elimination_bob_dist hk hX hY P f⟩
  round_elim_joint :=
    ⟨fun {_ _ _ _ _ _ _ _ _ _ _} hk {_} hν P f =>
       mnsw_round_elimination_joint_prefix_alice hk hν P f,
     fun {_ _ _ _ _ _ _ _ _ _ _} hk {_} hν P f =>
       mnsw_round_elimination_joint_block_bob hk hν P f⟩
  iter_round_hierarchy_sep :=
    ⟨fun hk t P hP => iterBlockSelect_wrong_player_rand_lb hk t P hP,
     fun hk hr t P hP => iterBlockSelect_r_minus_1_lb hk hr t P hP,
     fun hk hkc r t =>
       ⟨iterBlockSelect_right_player_ub hk hkc r t,
        iterBlockSelect_right_player_ub_spec hk hkc r t⟩⟩
  predecessor_cell_probe_lbs :=
    ⟨fun ht hs D hD => mnsw_predecessor_cell_probe_master_lb ht hs D hD,
     fun ht hs hn D hD => mnsw_predecessor_loglogU_lb ht hs hn D hD,
     fun ht hs hℓ D hD => mnsw_predecessor_word_ram_lb ht hs hℓ D hD⟩
  richness_cell_probe_lbs :=
    ⟨fun hm hs D hD => mnsw_ip_cell_probe_det_lb hm hs D hD,
     fun hm hs D hD => mnsw_ip_cell_probe_rand_lb hm hs D hD,
     fun hn hs D hD => mnsw_index_cell_probe_det_lb hn hs D hD⟩
  symmetric_cc_and_partition_bridge :=
    ⟨fun P hP => asymTotalDet_to_hasCCCost P hP,
     fun hs D hD => ⟨cellProbe_to_hasCCCost hs D hD, cellProbe_to_monoRectPartition hs D hD⟩⟩
  bfs_comm_classes_bridge := pcc_eq_npcc_inter_conpcc
  gpw_lifting_bridge := fun hn hM f => gpw_lifting_bool_fn_tight hn hM f
  drnv_round_real_bridge :=
    ⟨fun h hh => pebIndCNF_roundRealProto_lb h hh,
     fun h hh => (drnv_monotone_real_depth_lb h hh).2⟩

/-- **Headline Theorem (`mnsw98_headline`):**
Single-statement summary of the four flagship theorems of Miltersen–Nisan–Safra–Wigderson (1998):
1. Strict `r`-round vs. `(r - 1)`-round exponential communication separation (`iterBlockSelect`);
2. Static Predecessor Search cell-probe master lower bound (`predFn n (ℓ + 1)`);
3. Two-sided randomized cell-probe lower bound for Inner Product (`ipBool m`);
4. Asymmetric deterministic cell-probe lower bound for Exact Membership (`indexBool n`). -/
theorem mnsw98_headline :
    (∀ {a b r k R : Nat}, 0 < k → 0 < r → ∀ (t : Turn)
      (P : AsymRandProto (IterAlice (List.replicate r k) t) (IterBob (List.replicate r k) t)
        Bool a b (r - 1) t.other R),
      P.HasErrorLe (iterBlockSelect (List.replicate r k) t) 1 6 →
      2 * k ≤ 9 * r ^ 2 * max a b) ∧
    (∀ {n ℓ s w t a R : Nat}, 0 < t → s ≤ 2 ^ a →
      ∀ D : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
        (Fin (2 ^ (ℓ + 1))) s w t R,
      D.HasErrorLe (predFn n (ℓ + 1)) 1 6 →
      let kA := 18 * t ^ 2 * a + 1
      let cB := Nat.clog 2 (18 * t ^ 2 * w + 1)
      n < (2 ^ cB) ^ t ∨ ℓ < predBits kA cB t) ∧
    (∀ {m s w t a R : Nat}, 2 ≤ m → s ≤ 2 ^ a →
      ∀ D : RandCellProbeDS (Fin m → Bool) (Fin m → Bool) Bool s w t R,
      D.HasErrorLe (ipBool m) 1 40 → m ≤ t * (2 * a + w) + 10) ∧
    (∀ {n s w t a : Nat}, 0 < n → s ≤ 2 ^ a →
      ∀ D : CellProbeDS (Fin n) (Fin n → Bool) Bool s w t,
      D.ComputesFn (indexBool n) → n ≤ 2 * (t * (a + w) + 2) * 2 ^ (t * a + 1)) :=
  ⟨mnsw98_asymmetric_comm_data_structures_atlas.iter_round_hierarchy_sep.2.1,
   mnsw98_asymmetric_comm_data_structures_atlas.predecessor_cell_probe_lbs.1,
   mnsw98_asymmetric_comm_data_structures_atlas.richness_cell_probe_lbs.2.1,
   mnsw98_asymmetric_comm_data_structures_atlas.richness_cell_probe_lbs.2.2⟩

end PNP.AsymmetricCommDataStructuresMNSW98Atlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ST13SparseDisjointnessProtocolCore
import PNP.ST13DiscreteGridIsoperimetricCore
import PNP.ST13ExistsEqualRoundElimCore
import PNP.ST13ExistsEqualRoundElimLBTheorem
import PNP.CommunicationComplexityClassesCore
import PNP.DeterministicQueryLiftingCore
import PNP.RandomizedQueryAndCommCore
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.KRWMonotoneVsNonMonotoneBarrier
import PNP.AlgebrizationBarrier
import PNP.MachineAlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.HHL20SignRankVsDiscrepancyAtlas
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Sparse Set Disjointness, Exists-Equal Round Elimination, & Barriers (`ST13`)

This synthesis atlas unifies the complete zero-black-box formalization of Sağlam & Tardos,
*"On the Communication Complexity of Sparse Set Disjointness and Exists-Equal Problems"*
(*FOCS '13*, `arXiv:1304.1217`, `doi:10.1109/focs.2013.78`), imports zero `Mathlib` modules
directly (`PNP.*` only), keeps every communication-complexity, round-elimination, clocked `Type 0`
`BinaryMachine`, and barrier-synthesis theorem Peano-free, and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single final
capstone theorem.

## Four-Section Architecture

1. **Section 1 — Concrete Small-Domain Witnesses, `EQ` vs `EE_n` Embedding, & Negative Controls:**
   - Verifies exact small-domain evaluations of `eeFn`, `disjIntersectFn`, `disjDisjointFn`,
     `eeToSparseSet`, `expIterN`, and `logStarN` via `decide` and definitional identities.
   - Verifies negative controls: `zeroRound_elem_err_ge_022` (`0`-round protocols fail by `≥ 0.22`),
     `[ST13-E1]`/`[ST13-E2]` parameter and round guards, and `eq_one_round_const_bpp` (`EQ_t`
     has `HasBPPCost 3`).
2. **Section 2 — Master `ST13` Theorem Package & Tight `Θ(k log^(r) k)` Direct-Sum Separation:**
   - Bundles every core theorem across `ST13SparseDisjointnessProtocolCore`,
     `ST13DiscreteGridIsoperimetricCore`, `ST13ExistsEqualRoundElimCore`, and
     `ST13ExistsEqualRoundElimLBTheorem` (`Theorems 1–5`, `Corollary 1`, `Lemmas 1–11`,
     `HasCoRPCost`/`HasBPPCost` bridges).
   - Proves `st13_tight_round_theta` (matching `O(n log^(r) n)` upper bound and `Ω(n log^(r) n)`
     lower bound simultaneously for both `EE_n` and `DISJ^{4n²}_n`) and
     `ee_direct_sum_hasBPPCost_separation` (constant `3`-bit single-copy `EQ` cost vs. super-linear
     `1`-round `Ω(n log n)` and `r`-round `Ω(n log^(r) n)` lower bounds for the `n`-copy `OR`
     direct sum `EE_n`).
3. **Section 3 — `Type 0` Clocked `BinaryMachine` Witnesses & Peano-Free Barriers:**
   - Constructs clocked polynomial-time `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders
     `ee2BitWord` and `disj2BitWord` on `HeytingRefutationLattice.Word` and proves exact kernel
     agreement via `decide`.
   - Connects Peano-freely to `HeytingFPBinaryBridge`, `KRWMonotoneVsNonMonotoneBarrier`,
     `AlgebrizationBarrier`, `MachineAlgebrizationBarrier`, `NaturalProofsBarrier`,
     `AlgebraicNaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
     `HHL20SignRankVsDiscrepancyAtlas`, and `GrandBarrierSynthesis`.
4. **Section 4 — Isolated Peano-Consistent Grand Capstone (`st13_grand_barrier_and_escape_capstone`):**
   - The **sole** theorem in this formalization assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.SparseDisjAndExistsEqualAtlas

open PNP.CommunicationComplexityClassesCore (HasBPPCost HasCoRPCost countFin)
open PNP.ST13SparseDisjointnessProtocolCore
open PNP.ST13DiscreteGridIsoperimetricCore
open PNP.ST13ExistsEqualRoundElimCore
open PNP.ST13ExistsEqualRoundElimLBTheorem

/-! ## Section 1: Concrete Witnesses, Tower Arithmetic, & Negative Controls -/

section ConcreteWitnesses

private def eeVecHitA : Fin 3 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2

private def eeVecHitB : Fin 3 → Fin 4
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private def eeVecDisjB : Fin 3 → Fin 4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

private theorem st13_logStarN_eq_0 {n : Nat} (hlt : n < 2) : logStarN n = 0 := by
  have h0 : logStarN n ≤ 0 := (logStarN_le_iff n 0).mpr hlt
  omega

private theorem st13_logStarN_eq_succ {n r : Nat} (hlt : n < expIterN (r + 1) 2)
    (hge : expIterN r 2 ≤ n) : logStarN n = r + 1 := by
  have h1 : logStarN n ≤ r + 1 := (logStarN_le_iff n (r + 1)).mpr hlt
  have h2 : ¬ logStarN n ≤ r := by
    rw [logStarN_le_iff]
    exact Nat.not_lt.mpr hge
  omega

/-- Concrete `decide`-verified small-domain witness matching `EE^4_3` and `DISJ^{12}_3` on
intersecting (`eeVecHitA`, `eeVecHitB`) and disjoint (`eeVecHitA`, `eeVecDisjB`) inputs, together
with exact `expIterN` and `logStarN` base-2 tower evaluations. -/
theorem st13_concrete_small_domain_witnesses :
    (eeFn 4 3 eeVecHitA eeVecHitB = true ∧
     disjIntersectFn (4 * 3) 3 (eeToSparseSet 4 3 eeVecHitA) (eeToSparseSet 4 3 eeVecHitB) = true ∧
     disjDisjointFn (4 * 3) 3 (eeToSparseSet 4 3 eeVecHitA) (eeToSparseSet 4 3 eeVecHitB) = false) ∧
    (eeFn 4 3 eeVecHitA eeVecDisjB = false ∧
     disjIntersectFn (4 * 3) 3 (eeToSparseSet 4 3 eeVecHitA) (eeToSparseSet 4 3 eeVecDisjB) = false ∧
     disjDisjointFn (4 * 3) 3 (eeToSparseSet 4 3 eeVecHitA) (eeToSparseSet 4 3 eeVecDisjB) = true) ∧
    (expIterN 0 2 = 2 ∧ expIterN 1 2 = 4 ∧ expIterN 2 2 = 16 ∧ expIterN 3 2 = 65536) ∧
    (logStarN 1 = 0 ∧ logStarN 2 = 1 ∧ logStarN 3 = 1 ∧
     logStarN 4 = 2 ∧ logStarN 15 = 2 ∧ logStarN 16 = 3) := by
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, by decide,
    ⟨st13_logStarN_eq_0 (by decide), st13_logStarN_eq_succ (by decide) (by decide),
     st13_logStarN_eq_succ (by decide) (by decide), st13_logStarN_eq_succ (by decide) (by decide),
     st13_logStarN_eq_succ (by decide) (by decide), st13_logStarN_eq_succ (by decide) (by decide)⟩⟩
  · rw [disjIntersectFn_eeToSparseSet]; decide
  · rw [disjDisjointFn_eq_not_disjIntersectFn, disjIntersectFn_eeToSparseSet]; decide
  · rw [disjIntersectFn_eeToSparseSet]; decide
  · rw [disjDisjointFn_eq_not_disjIntersectFn, disjIntersectFn_eeToSparseSet]; decide

/-- Concrete domain and negative-control package:
1. `0`-round failure: every `0`-round deterministic protocol for `EE_n` (`n ≥ 1`) errs on at least
   `0.22` of uniform inputs (`zeroRound_elem_err_ge_022`).
2. `EQ_t` constant `1`-round cost: single-element equality satisfies `HasBPPCost 3` (`O(1)` bits,
   via `eq_one_round_const_bpp`).
3. Threshold characterization: `logStarN n ≤ r ↔ n < expIterN r 2` (`logStarN_le_iff`).
4. `[ST13-E1]` / `[ST13-E2]` explicit invariants: `exp_Z_le_41` holds cleanly under
   `1448 ≤ ctx.M` and `80 * ctx.M ≤ ctx.k`, and `logStarN 65536 = 4`. -/
theorem st13_domain_and_negative_controls :
    (∀ {n : Nat}, 1 ≤ n → ∀ {p : Player}
      (P : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool p 0),
      (22 : ℝ) / 100 ≤ eeUnifErrAny P) ∧
    (∀ t : Nat, HasBPPCost (fun x y : Fin t => decide (x = y)) 3) ∧
    (∀ n r : Nat, logStarN n ≤ r ↔ n < expIterN r 2) ∧
    logStarN 65536 = 4 ∧
    type_of% @EmbedCtx.exp_Z_le_41 := by
  refine ⟨fun hn => @zeroRound_elem_err_ge_022 _ hn, eq_one_round_const_bpp, logStarN_le_iff, ?_,
    @EmbedCtx.exp_Z_le_41⟩
  have h3 : expIterN 3 2 = 65536 := by decide
  exact st13_logStarN_eq_succ (by rw [← h3]; exact (expIterN_two_ge 3).2) (by rw [h3])

end ConcreteWitnesses

/-! ## Section 2: Master Theorem Package & Tight `Θ(k log^(r) k)` Direct-Sum Separation -/

section MasterAtlas

/-- Complete bundled theorem package for Sağlam & Tardos (*FOCS '13*):
upper bounds (`Theorem 1`, `HasCoRPCost`, `HasBPPCost`, `EQ_t` `O(1)`), grid isoperimetry &
Shearer/KL (`Lemmas 1, 3, 4, 5, 7` & `Theorem 3`), `1`-round `EE_n` lower bounds (`Lemma 2` &
`Theorem 2`), random embedding & uniformity (`Lemmas 6, 8, 9`), round elimination & terminal base
(`Lemmas 10–11`), and main `Ω(n log^(r) n)` lower bounds (`Theorems 5, 4` & `Corollary 1`). -/
structure ST13SparseDisjAndEEPackage : Prop where
  ee_symm : type_of% @eeFn_symm
  disj_symm : type_of% @disjIntersectFn_symm
  ee_to_sparse : type_of% @disjIntersectFn_eeToSparseSet
  theorem1_ub : type_of% @st13_theorem1_sparse_disj_ub
  theorem1_cor : type_of% @st13_theorem1_hasCoRPCost
  theorem1_bpp : type_of% @st13_theorem1_hasBPPCost
  eq_const_bpp : type_of% @eq_one_round_const_bpp
  lemma1_shearer : type_of% @st13_lemma1_shearer.{0}
  lemma3_down : type_of% @st13_lemma3_down
  lemma4_sum : type_of% @st13_lemma4_sum
  lemma5_find_prod : type_of% @st13_lemma5_find_prod
  lemma7_kl_err : type_of% @st13_lemma7_kl_err
  theorem3_iso : type_of% @st13_theorem3_isoperimetry
  lemma2_det_s : type_of% @st13_lemma2_determine_s
  theorem2_det : type_of% @st13_theorem2_elem_det
  theorem2_bpp : type_of% @st13_theorem2_elem_bpp
  lemma6_err : type_of% @st13_lemma6_error
  lemma8_y_unif : type_of% @st13_lemma8_y_uniform
  lemma9_x_unif : type_of% @st13_lemma9_x_uniform
  lemma10_term : type_of% @st13_lemma10_terminal
  lemma11_elim : type_of% @st13_lemma11_round_elim
  theorem5_det : type_of% @st13_theorem5_det_lb
  theorem4_bpp : type_of% @st13_theorem4_bpp_lb
  corollary1_rounds : type_of% @st13_corollary1_const_msg_rounds
  witnesses : type_of% @st13_concrete_small_domain_witnesses
  controls : type_of% @st13_domain_and_negative_controls

/-- Instantiation of the complete zero-black-box `ST13SparseDisjAndEEPackage`. -/
theorem st13_sparse_disj_and_ee_grand_atlas : ST13SparseDisjAndEEPackage where
  ee_symm := @eeFn_symm
  disj_symm := @disjIntersectFn_symm
  ee_to_sparse := @disjIntersectFn_eeToSparseSet
  theorem1_ub := @st13_theorem1_sparse_disj_ub
  theorem1_cor := @st13_theorem1_hasCoRPCost
  theorem1_bpp := @st13_theorem1_hasBPPCost
  eq_const_bpp := @eq_one_round_const_bpp
  lemma1_shearer := @st13_lemma1_shearer.{0}
  lemma3_down := @st13_lemma3_down
  lemma4_sum := @st13_lemma4_sum
  lemma5_find_prod := @st13_lemma5_find_prod
  lemma7_kl_err := @st13_lemma7_kl_err
  theorem3_iso := @st13_theorem3_isoperimetry
  lemma2_det_s := @st13_lemma2_determine_s
  theorem2_det := @st13_theorem2_elem_det
  theorem2_bpp := @st13_theorem2_elem_bpp
  lemma6_err := @st13_lemma6_error
  lemma8_y_unif := @st13_lemma8_y_uniform
  lemma9_x_unif := @st13_lemma9_x_uniform
  lemma10_term := @st13_lemma10_terminal
  lemma11_elim := @st13_lemma11_round_elim
  theorem5_det := @st13_theorem5_det_lb
  theorem4_bpp := @st13_theorem4_bpp_lb
  corollary1_rounds := @st13_corollary1_const_msg_rounds
  witnesses := st13_concrete_small_domain_witnesses
  controls := st13_domain_and_negative_controls

/-- **Tight `Θ(n log^(r) n)` `r`-Round Characterization (`st13_tight_round_theta`):**
For every `n`, `1 ≤ r`, `r + 5 ≤ logStarN n`, and `c_ub > 1`, BOTH `DISJ^{4n²}_n` and `EE_n`
simultaneously possess explicit `r`-round `1/3`-error upper bounds of cost
`≤ (c_ub + 40) * n * log^(r) n` (`HasBPPCost` cost `≤ (c_ub + 40) * n * log^(r) n + 1`) AND
require `(n / 54000000) * log^(r) n ≤ c` maximum message length in every `r`-round `1/3`-error
public-coin protocol. -/
theorem st13_tight_round_theta {n r : Nat} (hr : 1 ≤ r) (hr_ls : r + 5 ≤ logStarN n)
    {c_ub : ℝ} (hc_ub : 1 < c_ub) :
    -- (1) Explicit `r`-round `DISJ^{4n²}_n` & `EE_n` `O(n log^(r) n)` upper bounds:
    ((∃ P : PubRandRoundProtocol (SparseSet (4 * n * n) n) (SparseSet (4 * n * n) n) Bool .alice r,
        (P.totalBound : ℝ) ≤ (c_ub + 40) * (n : ℝ) * logIter r (n : ℝ) ∧
        (∀ S T, disjIntersectFn (4 * n * n) n S T = true → ∀ s, (P.prot s).eval S T = true) ∧
        (∀ S T, disjIntersectFn (4 * n * n) n S T = false →
          (countFin (fun s => (P.prot s).eval S T != false) : ℝ) / (P.R : ℝ) ≤
            5 * (1 / expIterR r (c_ub * logIter r (n : ℝ)) + Real.exp (-Real.sqrt n)))) ∧
     (∃ P : PubRandRoundProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r,
        (P.totalBound : ℝ) ≤ (c_ub + 40) * (n : ℝ) * logIter r (n : ℝ) ∧
        (∀ x y, eeFn (4 * n) n x y = true → ∀ s, (P.prot s).eval x y = true) ∧
        (∀ x y, eeFn (4 * n) n x y = false →
          (countFin (fun s => (P.prot s).eval x y != false) : ℝ) / (P.R : ℝ) ≤
            5 * (1 / expIterR r (c_ub * logIter r (n : ℝ)) + Real.exp (-Real.sqrt n)))) ∧
     (∃ cost : Nat, (cost : ℝ) ≤ (c_ub + 40) * (n : ℝ) * logIter r (n : ℝ) + 1 ∧
        HasBPPCost (disjIntersectFn (4 * n * n) n) cost)) ∧
    -- (2) Matching `Ω(n log^(r) n)` `r`-round lower bounds for both `EE_n` and `DISJ^{4n²}_n`:
    (∀ c (Q : PubRandRoundProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r),
      Q.maxMsgBound ≤ c →
      (∀ x y, 3 * countFin (fun s : Fin Q.R => (Q.prot s).eval x y != eeFn (4 * n) n x y) ≤ Q.R) →
      (n : ℝ) / 54000000 * logIter r (n : ℝ) ≤ (c : ℝ)) ∧
    (∀ c (Q : PubRandRoundProtocol (SparseSet (4 * n * n) n) (SparseSet (4 * n * n) n) Bool .alice r),
      Q.maxMsgBound ≤ c →
      (∀ S T, 3 * countFin (fun s : Fin Q.R =>
        (Q.prot s).eval S T != disjIntersectFn (4 * n * n) n S T) ≤ Q.R) →
      (n : ℝ) / 54000000 * logIter r (n : ℝ) ≤ (c : ℝ)) := by
  have hr_ls_n : r ≤ logStarN n := Nat.le_trans (Nat.le_add_right r 5) hr_ls
  obtain ⟨P_disj, hP_bd, hP1, hP0⟩ := st13_theorem1_sparse_disj_ub (4 * n * n) n r hr hr_ls_n hc_ub
  have hmul_assoc : 4 * n * n = (4 * n) * n := by omega
  let emb : GridVec (4 * n) n → SparseSet (4 * n * n) n := fun x =>
    let S := eeToSparseSet (4 * n) n x
    ⟨hmul_assoc ▸ S.val, by cases hmul_assoc; exact S.property⟩
  let P_ee : PubRandRoundProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r :=
    { R := P_disj.R
      hR := P_disj.hR
      prot s := (P_disj.prot s).pullback emb emb
      maxMsgBound := P_disj.maxMsgBound
      maxMsg_le s := Nat.le_trans (le_of_eq (RoundCommProtocol.pullback_bounds emb emb _).1)
        (P_disj.maxMsg_le s)
      totalBound := P_disj.totalBound
      total_le s := Nat.le_trans (le_of_eq (RoundCommProtocol.pullback_bounds emb emb _).2)
        (P_disj.total_le s) }
  have hemb_fn : ∀ x y : GridVec (4 * n) n,
      disjIntersectFn (4 * n * n) n (emb x) (emb y) = eeFn (4 * n) n x y := fun x y => by
    dsimp only [emb]; clear * - hmul_assoc
    cases hmul_assoc
    exact disjIntersectFn_eeToSparseSet (4 * n) n x y
  refine ⟨⟨⟨P_disj, hP_bd, hP1, hP0⟩, ⟨P_ee, hP_bd, ?_, ?_⟩,
      st13_theorem1_hasBPPCost (4 * n * n) n r hr hr_ls_n hc_ub⟩,
    fun c Q hc herr => st13_theorem4_bpp_lb hr hr_ls Q hc herr, ?_⟩
  · intro x y hxy s
    change ((P_disj.prot s).pullback emb emb).eval x y = true
    rw [RoundCommProtocol.pullback_eval]
    exact hP1 (emb x) (emb y) (by rw [hemb_fn, hxy]) s
  · intro x y hxy
    have hf : disjIntersectFn (4 * n * n) n (emb x) (emb y) = false := by rw [hemb_fn, hxy]
    have hcnt : countFin (fun s => (P_ee.prot s).eval x y != false) =
        countFin (fun s => (P_disj.prot s).eval (emb x) (emb y) != false) :=
      congrArg countFin (funext fun s => by dsimp only [P_ee]; rw [RoundCommProtocol.pullback_eval])
    rw [hcnt]
    exact hP0 (emb x) (emb y) hf
  · intro c Q hc herr
    let Q_ee : PubRandRoundProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r :=
      { R := Q.R
        hR := Q.hR
        prot s := (Q.prot s).pullback emb emb
        maxMsgBound := Q.maxMsgBound
        maxMsg_le s := Nat.le_trans (le_of_eq (RoundCommProtocol.pullback_bounds emb emb _).1)
          (Q.maxMsg_le s)
        totalBound := Q.totalBound
        total_le s := Nat.le_trans (le_of_eq (RoundCommProtocol.pullback_bounds emb emb _).2)
          (Q.total_le s) }
    apply st13_theorem4_bpp_lb hr hr_ls Q_ee hc
    intro x y
    have hcnt : countFin (fun s => (Q_ee.prot s).eval x y != eeFn (4 * n) n x y) =
        countFin (fun s => (Q.prot s).eval (emb x) (emb y) !=
          disjIntersectFn (4 * n * n) n (emb x) (emb y)) :=
      congrArg countFin (funext fun s => by dsimp only [Q_ee]; rw [RoundCommProtocol.pullback_eval, hemb_fn])
    rw [hcnt]
    exact herr (emb x) (emb y)

/-- **Super-Linear `OR`-Direct-Sum Separation (`ee_direct_sum_hasBPPCost_separation`):**
Single-copy coordinate equality `EQ_{4n}` (`fun x y : Fin (4 * n) => decide (x = y)`) has
constant `1`-round randomized cost `HasBPPCost 3`, whereas its `n`-fold disjunction `EE_n` requires
`Ω(n log n)` bits in `1` round (`st13_theorem2_elem_bpp`), `Ω(n log^(r) n)` in `r` rounds
(`st13_theorem4_bpp_lb`), and `log* n - O(1)` rounds under `O(n)`-bit messages
(`st13_corollary1_const_msg_rounds`), matching `st13_theorem1_hasBPPCost`'s `O(n log^(r) n)`
upper bound. -/
theorem ee_direct_sum_hasBPPCost_separation :
    (∀ n : Nat, HasBPPCost (fun x y : Fin (4 * n) => decide (x = y)) 3) ∧
    (∀ {n c : Nat}, 1 ≤ n →
      ∀ P : PubRandRoundProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice 1,
        P.maxMsgBound ≤ c →
        (∀ x y, 3 * countFin (fun s : Fin P.R => (P.prot s).eval x y != eeFn (4 * n) n x y) ≤ P.R) →
        ((n : ℝ) * Real.logb 2 (n : ℝ) - 4) / 200 ≤ (c : ℝ)) ∧
    (∀ {r n c : Nat}, 1 ≤ r → r + 5 ≤ logStarN n →
      ∀ P : PubRandRoundProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r,
        P.maxMsgBound ≤ c →
        (∀ x y, 3 * countFin (fun s : Fin P.R => (P.prot s).eval x y != eeFn (4 * n) n x y) ≤ P.R) →
        (n : ℝ) / 54000000 * logIter r (n : ℝ) ≤ (c : ℝ)) ∧
    (∀ {r n c C : Nat}, 1 ≤ C → 1 ≤ r →
      ∀ P : PubRandRoundProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r,
        P.maxMsgBound ≤ c → c ≤ C * n →
        (∀ x y, 3 * countFin (fun s : Fin P.R => (P.prot s).eval x y != eeFn (4 * n) n x y) ≤ P.R) →
        logStarN n ≤ r + logStarN (54000000 * C) + 4) ∧
    (∀ (m k r : Nat), 1 ≤ r → r ≤ logStarN k → ∀ {c : ℝ}, 1 < c →
      ∃ cost : Nat, (cost : ℝ) ≤ (c + 40) * (k : ℝ) * logIter r (k : ℝ) + 1 ∧
        HasBPPCost (disjIntersectFn m k) cost) :=
  ⟨fun n => eq_one_round_const_bpp (4 * n),
   fun hn => @st13_theorem2_elem_bpp _ _ hn,
   fun hr hr_ls => @st13_theorem4_bpp_lb _ _ _ hr hr_ls,
   fun hC hr => @st13_corollary1_const_msg_rounds _ _ _ _ hC hr,
   fun m k r hr hr_ls _ hc => st13_theorem1_hasBPPCost m k r hr hr_ls hc⟩

end MasterAtlas

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Witnesses & Peano-Free Barriers -/

section Type0AndBarriers

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def ee2LeafBool (acc : Nat) : Bool :=
  let x0 : Bool := decide ((acc / 8) % 2 = 1)
  let x1 : Bool := decide ((acc / 4) % 2 = 1)
  let y0 : Bool := decide ((acc / 2) % 2 = 1)
  let y1 : Bool := decide (acc % 2 = 1)
  (x0 == y0) || (x1 == y1)

private def disj2LeafBool (acc : Nat) : Bool :=
  let a0 : Bool := decide ((acc / 8) % 2 = 1)
  let a1 : Bool := decide ((acc / 4) % 2 = 1)
  let b0 : Bool := decide ((acc / 2) % 2 = 1)
  let b1 : Bool := decide (acc % 2 = 1)
  (a0 && b0) || (a1 && b1)

private def fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then fourBitTree leaf (idx + 1) r (2 * acc + 1) w
      else fourBitTree leaf (idx + 1) r (2 * acc) w

private theorem core_fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [fourBitTree leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [fourBitTree]
          cases wordBitBool idx w <;> rfl

/-- Constructive `Type 0` Boolean decider on `Word` evaluating `EE^2_2` (`x₀ = y₀ ∨ x₁ = y₁`) on
4-bit binary words `[x₀, x₁, y₀, y₁]`. -/
def ee2BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree ee2LeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` evaluating `DISJ^2_2` bitmask intersection
`(a₀ && b₀) || (a₁ && b₁)` on 4-bit binary words `[a₀, a₁, b₀, b₁]`. -/
def disj2BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree disj2LeafBool 0 4 0 w

/-- Exact kernel-checked agreement of `ee2BitWord` and `disj2BitWord` with `EE^2_2` and
2-element sparse bitmask intersection across all `16` four-bit inputs. -/
theorem st13_type0_words_exact (x₀ x₁ y₀ y₁ : Bool) :
    ee2BitWord [x₀, x₁, y₀, y₁] = ((x₀ == y₀) || (x₁ == y₁)) ∧
    disj2BitWord [x₀, x₁, y₀, y₁] = ((x₀ && y₀) || (x₁ && y₁)) := by
  revert x₀ x₁ y₀ y₁
  decide

/-- Both `ee2BitWord` and `disj2BitWord` belong constructively to `CorePolyTimeFn`, `BMPolyTimeFn`,
and `PolyTimeFn`. -/
theorem st13_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ee2BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ee2BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [ee2BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [disj2BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [disj2BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [disj2BitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ee2BitWord w]) :=
    core_fourBitTree ee2LeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [disj2BitWord w]) :=
    core_fourBitTree disj2LeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `ST13` + `Type 0` + Peano-Free Complexity-Barrier Bridge:**
Combines `ST13SparseDisjAndEEPackage`, `st13_tight_round_theta`,
`ee_direct_sum_hasBPPCost_separation`, clocked `Type 0` witnesses,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, `KRWMonotoneVsNonMonotoneBarrier`,
Boolean & machine algebrization (`AlgebrizationBarrier`, `MachineAlgebrizationBarrier`),
Boolean natural proofs (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
`firstHardTable_useful_yet_anti_large`, `switchedHardTable_collapses_iff`), algebraic natural
proofs (`AlgebraicNaturalProofsBarrier`), bounded-arithmetic KPT & witnessing contrast
(`PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`), `HHL20`
Peano-free barriers, and choice-free constructive separations
(`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) without requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem st13_type0_and_peano_free_barriers_bridge :
    ST13SparseDisjAndEEPackage ∧
    type_of% @st13_tight_round_theta ∧
    type_of% @ee_direct_sum_hasBPPCost_separation ∧
    type_of% @st13_type0_words_exact ∧
    type_of% @st13_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.KRWMonotoneVsNonMonotoneBarrier.krw_direct_sum_and_nc1_frontier_atlas ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff ∧
    type_of% @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨st13_sparse_disj_and_ee_grand_atlas,
   @st13_tight_round_theta,
   ee_direct_sum_hasBPPCost_separation,
   @st13_type0_words_exact,
   st13_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.KRWMonotoneVsNonMonotoneBarrier.krw_direct_sum_and_nc1_frontier_atlas,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff,
   @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`st13_grand_barrier_and_escape_capstone`):**
The sole theorem in this formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`ST13` sparse disjointness & exists-equal atlas, tight `Θ(n log^(r) n)` separation, `Type 0`
clocked witnesses, and Peano-free barrier synthesis with
`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`,
`HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem st13_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ST13SparseDisjAndEEPackage ∧
    type_of% @st13_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨st13_sparse_disj_and_ee_grand_atlas,
   st13_type0_and_peano_free_barriers_bridge,
   @PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SparseDisjAndExistsEqualAtlas

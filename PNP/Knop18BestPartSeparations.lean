/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/

import PNP.Knop18ShiftAndSegerlindLifting
import PNP.GPWCommunicationSeparations
import PNP.RS10AC0SignRankLowerBoundTheorem
import PNP.Klauck10IntersectionSamplingCore

/-!
# Best-Partition Separations & Unconditional `DP_op ∩ coDP_op ⊈ P_op` (`TR18-177 §4`)

Formalizes the unconditional best-partition communication complexity separations from
Alexander Knop, *"The Diptych of Communication Complexity Classes in the Best-partition Model and
the Fixed-partition Model"* (*ECCC TR18-177*, `https://eccc.weizmann.ac.il/report/2018/177/`, §4),
together with the repaired unconditional `DP_op ∩ coDP_op ⊈ P_op` separation (`Theorem 4.29`):

1. **GPW Total-Function `_op` Lattice (`Section 2`):**
   Lifting `EQ`, `NEQ`, `DISJ`, `INTERSECT`, and `IP` via Segerlind's `GF(2^t)` affine transform
   `segerlindFamily` (`Theorem 3.6` + `Theorem 3.11`) yields `UP_op ⊊ NP_op`, `coUP_op ⊊ coNP_op`,
   `P_op ⊊ NP_op`, `P_op ⊊ coNP_op`, `NP_op ≠ coNP_op`, `P_op ⊊ RP_op`, `P_op ⊊ coRP_op`,
   `RP_op ≠ coRP_op`, `coNP_op ⊈ MA_op ∪ BPP_op`, `NP_op ⊈ BPP_op`, `BPP_op ⊊ MA_op`,
   `NP_op ⊊ MA_op`, `MA_op ⊊ Σ₂P_op`, `MA_op ⊊ Π₂P_op`, and `S_{⊕}(IP) ∉ MA_op ∪ BPP_op ∪ NP_op ∪ coNP_op`.
2. **Four Unconditional Beyond-GPW `_op` Separations (`Section 3`):**
   - `RP_op ⊈ US_op` (`Corollary 4.11`) via first-principles linear-rank lower bound `US(NEQ_n) ≥ n`
     (`Theorem 4.10`) lifted with `segerlindFamily`.
   - `⊕P_op ⊈ UPP_op` (`Corollary 4.17`) via `hadamard_ip_signRank_lb` +
     `paturi_simon_signRank_le_two_pow_upp` (`Theorem 4.16`) lifted with `segerlindFamily`.
   - `Π₂P_op ⊈ UPP_op` (`Corollary 4.19`) via `rs10_ac0_upp_linear_in_m` (`Theorem 4.18`) lifted with
     `segerlindFamily` and a constant-34-bit `Π₂` upper bound for `xorCompose`.
   - `coNP_op ⊈ SBP_op` (`Corollary 4.26`) via 2-fold `SBP` gap amplification +
     `razborov_lifted_all_universes` (`Theorem 4.25`) lifted with `segerlindFamily`.
-/

set_option autoImplicit false

namespace PNP.Knop18BestPartSeparations

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.BPSNOFDiscrepancyAndGIPBounds (sgn gip sgn_xorFinset)
open PNP.SherstovApproxDegreeDualCore (blockUnflatten)
open PNP.CommunicationComplexityClassesCore
open PNP.GPWQueryToCommClassLiftingCore
open PNP.GPWCommunicationSeparations
open PNP.RS10ForsterSignRankCore
open PNP.RS10SmoothDualMPPolyCore
open PNP.RS10AC0SignRankLowerBoundTheorem
open PNP.Klauck10IntersectionSamplingCore
open PNP.Knop18BestPartitionCore
open PNP.Knop18ShiftAndSegerlindLifting

/-! ## Section 1: Best-Partition Polylog Rejection, `Segerlind` Lifting Helpers, & Razborov Bridges -/

section Helpers

/-- Helper: `InP_op F → InUP_op F`. -/
theorem inP_op_to_up {F : BestPartFamily} (h : InP_op F) : InUP_op F :=
  (best_partition_inclusion_chain F).1 h

/-- Helper: `InUP_op F → InNP_op F`. -/
theorem inUP_op_to_np {F : BestPartFamily} (h : InUP_op F) : InNP_op F :=
  (best_partition_inclusion_chain F).2.2.1 h

/-- Helper: `InP_op F → InCoUP_op F`. -/
theorem inP_op_to_coup {F : BestPartFamily} (h : InP_op F) : InCoUP_op F :=
  (best_partition_inclusion_chain F).2.1 h

/-- Helper: `InCoUP_op F → InCoNP_op F`. -/
theorem inCoUP_op_to_conp {F : BestPartFamily} (h : InCoUP_op F) : InCoNP_op F :=
  (best_partition_inclusion_chain F).2.2.2.2.2.1 h

/-- Helper: `InRP_op F → InBPP_op F`. -/
theorem inRP_op_to_bpp {F : BestPartFamily} (h : InRP_op F) : InBPP_op F := by
  rcases best_partition_inclusion_chain F with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hRB, _⟩
  exact hRB h

/-- Helper: `InCoRP_op F → InBPP_op F`. -/
theorem inCoRP_op_to_bpp {F : BestPartFamily} (h : InCoRP_op F) : InBPP_op F := by
  rcases best_partition_inclusion_chain F with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hCB, _⟩
  exact hCB h

/-- Helper: `InBPP_op F → InMA_op F`. -/
theorem inBPP_op_to_ma {F : BestPartFamily} (h : InBPP_op F) : InMA_op F := by
  rcases best_partition_inclusion_chain F with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBM, _⟩
  exact hBM h

/-- Helper: `InNP_op F → InMA_op F`. -/
theorem inNP_op_to_ma {F : BestPartFamily} (h : InNP_op F) : InMA_op F := by
  rcases best_partition_inclusion_chain F with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNM, _⟩
  exact hNM h

/-- Helper: `InCoNP_op F → InSigma2_op F`. -/
theorem inCoNP_op_to_sigma2 {F : BestPartFamily} (h : InCoNP_op F) : InSigma2_op F := by
  rcases best_partition_inclusion_chain F with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCS, _⟩
  exact hCS h

/-- Helper: `InCoNP_op F → InPi2_op F`. -/
theorem inCoNP_op_to_pi2 {F : BestPartFamily} (h : InCoNP_op F) : InPi2_op F := by
  rcases best_partition_inclusion_chain F with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCP⟩
  exact hCP h

/-- Polylogarithmic rejection for `InBestPartClass`: if `F.numVars (2^s) ≤ 2^(A*s + B)` and
`2^s ≤ K * bestCommCost μ (F.fn (2^s)) + K` for all `s ≥ 1`, then `¬ InBestPartClass μ F`. -/
theorem bestPart_not_in_of_linear_lb (μ : LowerBoundCommMeasure) (F : BestPartFamily)
    (A B K : Nat)
    (hbits : ∀ s : Nat, 1 ≤ s → F.numVars (2 ^ s) ≤ 2 ^ (A * s + B))
    (hlb : ∀ s : Nat, 1 ≤ s → 2 ^ s ≤ K * bestCommCost μ (F.fn (2 ^ s)) + K) :
    ¬ InBestPartClass μ F := by
  rintro ⟨cost, hpoly, hcost⟩
  refine not_polylogCost_linear_lb A B K hbits hpoly fun s hs => ?_
  calc
    2 ^ s ≤ K * bestCommCost μ (F.fn (2 ^ s)) + K := hlb s hs
    _ ≤ K * cost (2 ^ s) + K :=
        Nat.add_le_add_right (Nat.mul_le_mul_left K (hcost (2 ^ s))) K

/-- Paired polynomial/square-root polylogarithmic rejection for `InBestPartClass`:
if `2^s ≤ K * (bestCommCost + 10) * (bestCommCost + 10)`, then `¬ InBestPartClass μ F`. -/
theorem bestPart_not_in_of_pair_lb (μ : LowerBoundCommMeasure) (F : BestPartFamily)
    (A B K : Nat)
    (hbits : ∀ s : Nat, 1 ≤ s → F.numVars (2 ^ s) ≤ 2 ^ (A * s + B))
    (hlb : ∀ s : Nat, 1 ≤ s →
      2 ^ s ≤ K * (bestCommCost μ (F.fn (2 ^ s)) + 10) * (bestCommCost μ (F.fn (2 ^ s)) + 10)) :
    ¬ InBestPartClass μ F := by
  rintro ⟨cost, hpoly, hcost⟩
  refine not_polylogCost_pair_sqrt_lb A B K hbits hpoly hpoly fun s hs => ?_
  have h1 := hcost (2 ^ s)
  have hle1 : bestCommCost μ (F.fn (2 ^ s)) + 10 ≤ cost (2 ^ s) + 10 := by omega
  calc
    2 ^ s ≤ K * (bestCommCost μ (F.fn (2 ^ s)) + 10) * (bestCommCost μ (F.fn (2 ^ s)) + 10) :=
        hlb s hs
    _ ≤ K * (cost (2 ^ s) + 10) * (cost (2 ^ s) + 10) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left K hle1) hle1

/-- Explicit input-width upper bound for `segerlindFamily F` whenever `F.numVars (2^s) ≤ 2^(A*s + B)`. -/
theorem segerlindFamily_numVars_le {F : BestPartFamily} {A B : Nat}
    (hbits : ∀ s : Nat, 1 ≤ s → F.numVars (2 ^ s) ≤ 2 ^ (A * s + B)) :
    ∀ s : Nat, 1 ≤ s → (segerlindFamily F).numVars (2 ^ s) ≤ 2 ^ (2 * A * s + (2 * B + 8)) := by
  intro s hs
  let n := F.numVars (2 ^ s)
  have hn : n ≤ 2 ^ (A * s + B) := hbits s hs
  have hprod : n * (100 * n) ≤ 2 ^ (2 * A * s + (2 * B + 7)) := by
    have h100 : 100 ≤ 2 ^ 7 := by decide
    calc
      n * (100 * n) ≤ 2 ^ (A * s + B) * (2 ^ 7 * 2 ^ (A * s + B)) :=
          Nat.mul_le_mul hn (Nat.mul_le_mul h100 hn)
      _ = 2 ^ (2 * A * s + (2 * B + 7)) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1; ring
  let t := max 6 (Nat.clog 2 (n * (100 * n)))
  have hclog : Nat.clog 2 (n * (100 * n)) ≤ 2 * A * s + (2 * B + 7) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hprod
  have ht : t ≤ 2 * A * s + (2 * B + 7) := max_le (by omega) hclog
  have h2t_gen : ∀ u : Nat, 6 ≤ u → 2 * u ≤ 2 ^ u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
        have hk2 : 2 ≤ 2 ^ k := by omega
        rw [Nat.pow_succ]
        omega
  have h2t : 2 * t ≤ 2 ^ t := h2t_gen t (le_max_left 6 _)
  dsimp only [segerlindFamily, segerlindNumVars]
  calc
    2 ^ t + 2 * t ≤ 2 ^ t + 2 ^ t := Nat.add_le_add_left h2t _
    _ = 2 ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    _ ≤ 2 ^ (2 * A * s + (2 * B + 8)) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)

/-- `Theorem 3.6` specialized to `segerlindFamily F`:
`μ.cost (F.fn m) part₀ ≤ bestCommCost μ ((segerlindFamily F).fn m)`. -/
theorem segerlindFamily_bestCommCost_ge (μ : LowerBoundCommMeasure) (F : BestPartFamily)
    {m : Nat} (hm : 1 ≤ F.numVars m) (part₀ : VarPartition (F.numVars m)) :
    μ.cost (F.fn m) part₀ ≤ bestCommCost μ ((segerlindFamily F).fn m) := by
  have hnk : F.numVars m * (100 * F.numVars m) ≤
      2 ^ max 6 (Nat.clog 2 (F.numVars m * (100 * F.numVars m))) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right 6 _))
  exact theorem_3_6_bestCommCost_ge μ (le_max_left 6 _) hm le_rfl hnk (F.fn m) part₀

/-- Wrap a two-party family `f m : (Fin (w m) → Bool) → (Fin (w m) → Bool) → Bool` into a
`BestPartFamily` with `numVars m = w m + w m` and `fn m = uncurryTwoParty (f m)`. -/
def twoPartyBestFamily (w : Nat → Nat)
    (f : ∀ m, (Fin (w m) → Bool) → (Fin (w m) → Bool) → Bool) : BestPartFamily where
  numVars m := w m + w m
  fn m := uncurryTwoParty (f m)

/-- Helper: bridge `μ.cost (uncurryTwoParty f) (stdPartition n n) ≤ k` to a two-party predicate
`P f k` satisfying `hiff` and `hpull`. -/
theorem twoParty_cost_le_of_stdPartition {n : Nat}
    {P : ∀ {X Y : Type}, (X → Y → Bool) → Nat → Prop} {μ : LowerBoundCommMeasure}
    (hiff : ∀ {m : Nat} (g : (Fin m → Bool) → Bool) (part : VarPartition m) (k : Nat),
      μ.cost g part ≤ k ↔ P (evalUnderPartition g part) k)
    (hpull : ∀ {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
      (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁), (∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y)) →
      ∀ k, P f₁ k → P f₂ k)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) {k : Nat}
    (hk : μ.cost (uncurryTwoParty f) (stdPartition n n) ≤ k) : P f k := by
  refine hpull (stdPartitionAliceEquiv n n).symm (stdPartitionBobEquiv n n).symm
    (fun x y => by
      rw [evalUnderPartition_uncurryTwoParty, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    k ((hiff _ _ _).mp hk)

/-- Whnf-free generic linear lower-bound rejection for `segerlindFamily (twoPartyBestFamily w f)`:
isolates the concrete `c : Nat` variable before arithmetic so `Nat.find` is never unfolded. -/
theorem twoParty_segerlind_not_inBestPartClass
    {P : ∀ {X Y : Type}, (X → Y → Bool) → Nat → Prop} (μ : LowerBoundCommMeasure)
    (hiff : ∀ {m : Nat} (g : (Fin m → Bool) → Bool) (part : VarPartition m) (k : Nat),
      μ.cost g part ≤ k ↔ P (evalUnderPartition g part) k)
    (hpull : ∀ {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
      (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁), (∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y)) →
      ∀ k, P f₁ k → P f₂ k)
    (w : Nat → Nat) (f : ∀ m, (Fin (w m) → Bool) → (Fin (w m) → Bool) → Bool)
    (A B K : Nat)
    (hw : ∀ s : Nat, 1 ≤ s → 1 ≤ w (2 ^ s))
    (hbits : ∀ s : Nat, 1 ≤ s → w (2 ^ s) + w (2 ^ s) ≤ 2 ^ (A * s + B))
    (hlb : ∀ s c : Nat, 1 ≤ s → P (f (2 ^ s)) c → 2 ^ s ≤ K * c + K) :
    ¬ InBestPartClass μ (segerlindFamily (twoPartyBestFamily w f)) := by
  refine bestPart_not_in_of_linear_lb μ (segerlindFamily (twoPartyBestFamily w f))
    (2 * A) (2 * B + 8) K (segerlindFamily_numVars_le hbits) fun s hs => ?_
  let F := twoPartyBestFamily w f
  have hm : 1 ≤ F.numVars (2 ^ s) := by dsimp [F, twoPartyBestFamily]; have := hw s hs; omega
  have h36 : μ.cost (uncurryTwoParty (f (2 ^ s))) (stdPartition (w (2 ^ s)) (w (2 ^ s))) ≤
      bestCommCost μ ((segerlindFamily F).fn (2 ^ s)) :=
    segerlindFamily_bestCommCost_ge μ F hm (stdPartition (w (2 ^ s)) (w (2 ^ s)))
  let c := μ.cost (uncurryTwoParty (f (2 ^ s))) (stdPartition (w (2 ^ s)) (w (2 ^ s)))
  have hcP : P (f (2 ^ s)) c :=
    twoParty_cost_le_of_stdPartition hiff hpull (f (2 ^ s)) (le_rfl : c ≤ c)
  have hlin := hlb s c hs hcP
  exact hlin.trans (Nat.add_le_add_right (Nat.mul_le_mul_left K h36) K)

/-- Whnf-free paired lower-bound rejection (`K * (c + 10) * (c + 10)`) for
`segerlindFamily (twoPartyBestFamily w f)`. -/
theorem twoParty_segerlind_not_inBestPartClass_pair
    {P : ∀ {X Y : Type}, (X → Y → Bool) → Nat → Prop} (μ : LowerBoundCommMeasure)
    (hiff : ∀ {m : Nat} (g : (Fin m → Bool) → Bool) (part : VarPartition m) (k : Nat),
      μ.cost g part ≤ k ↔ P (evalUnderPartition g part) k)
    (hpull : ∀ {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
      (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁), (∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y)) →
      ∀ k, P f₁ k → P f₂ k)
    (w : Nat → Nat) (f : ∀ m, (Fin (w m) → Bool) → (Fin (w m) → Bool) → Bool)
    (A B K : Nat)
    (hw : ∀ s : Nat, 1 ≤ s → 1 ≤ w (2 ^ s))
    (hbits : ∀ s : Nat, 1 ≤ s → w (2 ^ s) + w (2 ^ s) ≤ 2 ^ (A * s + B))
    (hlb : ∀ s c : Nat, 1 ≤ s → P (f (2 ^ s)) c → 2 ^ s ≤ K * (c + 10) * (c + 10)) :
    ¬ InBestPartClass μ (segerlindFamily (twoPartyBestFamily w f)) := by
  refine bestPart_not_in_of_pair_lb μ (segerlindFamily (twoPartyBestFamily w f))
    (2 * A) (2 * B + 8) K (segerlindFamily_numVars_le hbits) fun s hs => ?_
  let F := twoPartyBestFamily w f
  have hm : 1 ≤ F.numVars (2 ^ s) := by dsimp [F, twoPartyBestFamily]; have := hw s hs; omega
  have h36 : μ.cost (uncurryTwoParty (f (2 ^ s))) (stdPartition (w (2 ^ s)) (w (2 ^ s))) ≤
      bestCommCost μ ((segerlindFamily F).fn (2 ^ s)) :=
    segerlindFamily_bestCommCost_ge μ F hm (stdPartition (w (2 ^ s)) (w (2 ^ s)))
  let c := μ.cost (uncurryTwoParty (f (2 ^ s))) (stdPartition (w (2 ^ s)) (w (2 ^ s)))
  have hcP : P (f (2 ^ s)) c :=
    twoParty_cost_le_of_stdPartition hiff hpull (f (2 ^ s)) (le_rfl : c ≤ c)
  have hsq := hlb s c hs hcP
  have hle : c + 10 ≤ bestCommCost μ ((segerlindFamily F).fn (2 ^ s)) + 10 :=
    Nat.add_le_add_right h36 10
  exact hsq.trans (Nat.mul_le_mul (Nat.mul_le_mul_left K hle) hle)

/-- Local-XOR pullback identity for `xorCompose (uncurryTwoParty (eqFn w))`:
`(aL ⊕ bL) = (aR ⊕ bR)` reduces by local XORs to `(aL ⊕ aR) = (bL ⊕ bR)`. -/
theorem xorCompose_eq_pullback_eq (w : Nat) :
    ∀ (x : (stdPartition (w + w) (w + w)).AliceInput)
      (y : (stdPartition (w + w) (w + w)).BobInput),
      evalUnderPartition (xorCompose (uncurryTwoParty (eqFn w)))
        (stdPartition (w + w) (w + w)) x y =
      eqFn w
        (fun i => xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩)
          (stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩))
        (fun i => xor (stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩)
          (stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩)) := by
  intro x y
  dsimp only [xorCompose]
  rw [evalUnderPartition_uncurryTwoParty]
  dsimp only [uncurryTwoParty, eqFn]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, funext_iff]
  constructor
  · intro h i
    have hi := h i
    cases ha0 : stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩ <;>
      cases ha1 : stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩ <;>
      cases hb0 : stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩ <;>
      cases hb1 : stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩ <;>
      simp_all
  · intro h i
    have hi := h i
    cases ha0 : stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩ <;>
      cases ha1 : stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩ <;>
      cases hb0 : stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩ <;>
      cases hb1 : stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩ <;>
      simp_all

/-- Dual local-XOR pullback identity for `xorCompose (uncurryTwoParty (neqFn w))`. -/
theorem xorCompose_neq_pullback_neq (w : Nat) :
    ∀ (x : (stdPartition (w + w) (w + w)).AliceInput)
      (y : (stdPartition (w + w) (w + w)).BobInput),
      evalUnderPartition (xorCompose (uncurryTwoParty (neqFn w)))
        (stdPartition (w + w) (w + w)) x y =
      neqFn w
        (fun i => xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩)
          (stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩))
        (fun i => xor (stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩)
          (stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩)) := by
  intro x y
  dsimp only [xorCompose]
  rw [evalUnderPartition_uncurryTwoParty]
  dsimp only [uncurryTwoParty, neqFn]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, ne_eq, not_iff_not, funext_iff]
  constructor
  · intro h i
    have hi := h i
    cases ha0 : stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩ <;>
      cases ha1 : stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩ <;>
      cases hb0 : stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩ <;>
      cases hb1 : stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩ <;>
      simp_all
  · intro h i
    have hi := h i
    cases ha0 : stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩ <;>
      cases ha1 : stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩ <;>
      cases hb0 : stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩ <;>
      cases hb1 : stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩ <;>
      simp_all

/-- Decompose every `target`-valued leaf of a `DetCommProtocol` into a list of at most `2 ^ ccCost`
disjoint combinatorial rectangles `BoolRect X Y` (`l` is the `false` branch, `r` is the `true` branch). -/
def detProtRects {X Y : Type} (target : Bool) :
    DetCommProtocol X Y Bool → List (BoolRect X Y)
  | .leaf b => if b = target then [{ A := fun _ => true, B := fun _ => true }] else []
  | .alice f l r =>
      (detProtRects target l).map (fun R => { A := fun x => R.A x && !f x, B := R.B }) ++
      (detProtRects target r).map (fun R => { A := fun x => R.A x && f x, B := R.B })
  | .bob g l r =>
      (detProtRects target l).map (fun R => { A := R.A, B := fun y => R.B y && !g y }) ++
      (detProtRects target r).map (fun R => { A := R.A, B := fun y => R.B y && g y })

/-- Length upper bound: `(detProtRects target P).length ≤ 2 ^ P.ccCost`. -/
theorem detProtRects_length_le {X Y : Type} (target : Bool) (P : DetCommProtocol X Y Bool) :
    (detProtRects target P).length ≤ 2 ^ P.ccCost := by
  induction P with
  | leaf b =>
      by_cases hb : b = target <;> simp [detProtRects, hb, DetCommProtocol.ccCost]
  | alice f l r ihl ihr =>
      simp only [detProtRects, List.length_append, List.length_map, DetCommProtocol.ccCost]
      have hmax1 : 2 ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_left _ _)
      have hmax2 : 2 ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right _ _)
      rw [Nat.pow_succ, Nat.mul_two]; omega
  | bob g l r ihl ihr =>
      simp only [detProtRects, List.length_append, List.length_map, DetCommProtocol.ccCost]
      have hmax1 : 2 ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_left _ _)
      have hmax2 : 2 ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right _ _)
      rw [Nat.pow_succ, Nat.mul_two]; omega

/-- Exact rectangle-partition identity for `detProtRects target P`: the sum of `muRectOn V k m'`
over `R ∈ detProtRects target P` equals the exact `muOn V k m'` mass accepted by `P`. -/
theorem sum_muRectOn_detProtRects_eq {u k m' : Nat} (V : Finset (Fin u))
    (target : Bool) (P : DetCommProtocol (Assignment u) (Assignment u) Bool) :
    (detProtRects target P).foldr
      (fun R acc => muRectOn V k m' (SetRect.ofBoolRect R) + acc) 0 =
    ∑ p ∈ interSupportOn V k m',
      (if P.eval (finsetToAssign p.1) (finsetToAssign p.2) = target then muOn V k m' p else 0) := by
  have hcount : ∀ (P : DetCommProtocol (Assignment u) (Assignment u) Bool)
      (x y : Assignment u),
      (detProtRects target P).countP (fun R => decide (R.mem x y = true)) =
      if P.eval x y = target then 1 else 0 := by
    intro P x y
    induction P with
    | leaf b =>
        by_cases hb : b = target <;> simp [detProtRects, DetCommProtocol.eval, BoolRect.mem, hb]
    | alice f l r ihl ihr =>
        dsimp only [DetCommProtocol.eval, detProtRects]
        rw [List.countP_append, List.countP_map, List.countP_map]
        by_cases hfx : f x = true
        · simp only [Function.comp_def, hfx, ↓reduceIte]
          rw [show List.countP (fun R : BoolRect _ _ =>
                decide (BoolRect.mem { A := fun x => R.A x && !f x, B := R.B } x y = true))
                (detProtRects target l) = 0 from by
                  rw [List.countP_eq_zero]; intro R _; simp [BoolRect.mem, hfx]]
          rw [show (fun R : BoolRect _ _ =>
                decide (BoolRect.mem { A := fun x => R.A x && f x, B := R.B } x y = true)) =
                fun R => decide (R.mem x y = true) by funext R; simp [BoolRect.mem, hfx]]
          rw [Nat.zero_add, ihr]
        · have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
          simp only [Function.comp_def, hfx', Bool.false_eq_true, ↓reduceIte]
          rw [show (fun R : BoolRect _ _ =>
                decide (BoolRect.mem { A := fun x => R.A x && !f x, B := R.B } x y = true)) =
                fun R => decide (R.mem x y = true) by funext R; simp [BoolRect.mem, hfx']]
          rw [show List.countP (fun R : BoolRect _ _ =>
                decide (BoolRect.mem { A := fun x => R.A x && f x, B := R.B } x y = true))
                (detProtRects target r) = 0 from by
                  rw [List.countP_eq_zero]; intro R _; simp [BoolRect.mem, hfx']]
          rw [ihl, Nat.add_zero]
    | bob g l r ihl ihr =>
        dsimp only [DetCommProtocol.eval, detProtRects]
        rw [List.countP_append, List.countP_map, List.countP_map]
        by_cases hgy : g y = true
        · simp only [Function.comp_def, hgy, ↓reduceIte]
          rw [show List.countP (fun R : BoolRect _ _ =>
                decide (BoolRect.mem { A := R.A, B := fun y => R.B y && !g y } x y = true))
                (detProtRects target l) = 0 from by
                  rw [List.countP_eq_zero]; intro R _; simp [BoolRect.mem, hgy]]
          rw [show (fun R : BoolRect _ _ =>
                decide (BoolRect.mem { A := R.A, B := fun y => R.B y && g y } x y = true)) =
                fun R => decide (R.mem x y = true) by funext R; simp [BoolRect.mem, hgy]]
          rw [Nat.zero_add, ihr]
        · have hgy' : g y = false := Bool.eq_false_iff.mpr hgy
          simp only [Function.comp_def, hgy', Bool.false_eq_true, ↓reduceIte]
          rw [show (fun R : BoolRect _ _ =>
                decide (BoolRect.mem { A := R.A, B := fun y => R.B y && !g y } x y = true)) =
                fun R => decide (R.mem x y = true) by funext R; simp [BoolRect.mem, hgy']]
          rw [show List.countP (fun R : BoolRect _ _ =>
                decide (BoolRect.mem { A := R.A, B := fun y => R.B y && g y } x y = true))
                (detProtRects target r) = 0 from by
                  rw [List.countP_eq_zero]; intro R _; simp [BoolRect.mem, hgy']]
          rw [ihl, Nat.add_zero]
  have hfold : ∀ (Rs : List (BoolRect (Assignment u) (Assignment u))),
      Rs.foldr (fun R acc => muRectOn V k m' (SetRect.ofBoolRect R) + acc) 0 =
      ∑ p ∈ interSupportOn V k m',
        ((Rs.countP fun R =>
          decide (R.mem (finsetToAssign p.1) (finsetToAssign p.2) = true) : Nat) : ℝ) *
          muOn V k m' p := by
    intro Rs
    induction Rs with
    | nil => simp
    | cons R Rs ih =>
        dsimp only [List.foldr]
        rw [ih, muRectOn_eq_sum_muOn, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [SetRect.ofBoolRect_mem]
        by_cases hm : R.mem (finsetToAssign p.1) (finsetToAssign p.2) = true
        · simp [hm]; ring
        · simp [hm]
  rw [hfold]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hcount]
  split_ifs <;> simp

/-- Helper: `(50 / 51 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ (d / 36)` from `Klauck10`. -/
theorem pow_50_51_le_half_div36 (d : Nat) : (50 / 51 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ (d / 36) := by
  have hdecomp : 36 * (d / 36) ≤ d := Nat.mul_div_le d 36
  calc
    (50 / 51 : ℝ) ^ d ≤ (50 / 51 : ℝ) ^ (36 * (d / 36)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hdecomp
    _ = ((50 / 51 : ℝ) ^ 36) ^ (d / 36) := pow_mul _ _ _
    _ ≤ (1 / 2 : ℝ) ^ (d / 36) :=
        pow_le_pow_left₀ (by positivity) (le_of_lt fifty_over_fifty_one_pow_36_lt_half.2.2) _

/-- **Razborov–Klauck Promise Deterministic Lower Bound (`uniqueInter_promise_det_lb`):**
For any `1 ≤ m'`, `u ≥ 4 * m' - 1`, and any `DetCommProtocol` `P` of cost `c` distinguishing
`interSupportOn univ 0 m'` (returning `b0`) from `interSupportOn univ 1 m'` (returning `!b0`),
`m' / 180000 ≤ c + 6`. Handles both `b0 = false` and `b0 = true` uniformly for `Claim 4.29.2`. -/
theorem uniqueInter_promise_det_lb {u m' c : Nat} (hm' : 1 ≤ m') (hV : 4 * m' - 1 ≤ u)
    (b0 : Bool) (P : DetCommProtocol (Assignment u) (Assignment u) Bool)
    (hcost : P.ccCost ≤ c)
    (hD0 : ∀ A B, (A, B) ∈ interSupportOn (Finset.univ : Finset (Fin u)) 0 m' →
      P.eval (finsetToAssign A) (finsetToAssign B) = b0)
    (hD1 : ∀ A B, (A, B) ∈ interSupportOn (Finset.univ : Finset (Fin u)) 1 m' →
      P.eval (finsetToAssign A) (finsetToAssign B) = !b0) :
    m' / 180000 ≤ c + 6 := by
  let V : Finset (Fin u) := Finset.univ
  have hVc : 4 * m' - 1 ≤ V.card := by simpa [V] using hV
  have hsum0 : (detProtRects b0 P).foldr
      (fun R acc => muRectOn V 0 m' (SetRect.ofBoolRect R) + acc) 0 = 1 := by
    rw [sum_muRectOn_detProtRects_eq]
    have hcongr : ∑ p ∈ interSupportOn V 0 m',
        (if P.eval (finsetToAssign p.1) (finsetToAssign p.2) = b0 then muOn V 0 m' p else 0) =
        ∑ p ∈ interSupportOn V 0 m', muOn V 0 m' p :=
      Finset.sum_congr rfl fun p hp => by simp [hD0 p.1 p.2 hp]
    rw [hcongr]
    exact sum_muOn_eq_one V (Nat.zero_le m') (by omega)
  have hsum1 : (detProtRects b0 P).foldr
      (fun R acc => muRectOn V 1 m' (SetRect.ofBoolRect R) + acc) 0 = 0 := by
    rw [sum_muRectOn_detProtRects_eq]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hne : P.eval (finsetToAssign p.1) (finsetToAssign p.2) ≠ b0 := by
      rw [hD1 p.1 p.2 hp]
      cases b0 <;> decide
    simp [hne]
  have hcor_list : ∀ Rs : List (BoolRect (Assignment u) (Assignment u)),
      Rs.foldr (fun R acc => muRectOn V 1 m' (SetRect.ofBoolRect R) + acc) 0 ≥
      (2 / 3 : ℝ) * Rs.foldr (fun R acc => muRectOn V 0 m' (SetRect.ofBoolRect R) + acc) 0 -
        (Rs.length : ℝ) * (32 * (50 / 51 : ℝ) ^ (m' / 5000)) := by
    intro Rs
    induction Rs with
    | nil => simp
    | cons R Rs ih =>
        dsimp only [List.foldr, List.length]
        push_cast
        have hR := (razborov_lifted_all_universes hm' hVc (SetRect.ofBoolRect R)).2
        linarith
  have hbound := hcor_list (detProtRects b0 P)
  rw [hsum0, hsum1] at hbound
  have hlen : ((detProtRects b0 P).length : ℝ) ≤ (2 : ℝ) ^ c := by
    have := (detProtRects_length_le b0 P).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hcost)
    exact_mod_cast this
  have herr : (50 / 51 : ℝ) ^ (m' / 5000) ≤ (1 / 2 : ℝ) ^ (m' / 180000) := by
    have hdiv : (m' / 5000) / 36 = m' / 180000 := by rw [Nat.div_div_eq_div_mul]
    simpa [hdiv] using pow_50_51_le_half_div36 (m' / 5000)
  have hmul1 : (32 : ℝ) * (50 / 51 : ℝ) ^ (m' / 5000) ≤ 32 * (1 / 2 : ℝ) ^ (m' / 180000) :=
    mul_le_mul_of_nonneg_left herr (by norm_num)
  have hcomb : (2 / 3 : ℝ) ≤ (2 : ℝ) ^ c * (32 * (1 / 2 : ℝ) ^ (m' / 180000)) := by
    have hmul := mul_le_mul hlen hmul1 (by positivity) (by positivity)
    linarith
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (m' / 180000) := by positivity
  have hstep : (2 / 3 : ℝ) * (2 : ℝ) ^ (m' / 180000) ≤ 32 * (2 : ℝ) ^ c := by
    have := mul_le_mul_of_nonneg_right hcomb (le_of_lt hpos_pow)
    have hinv : ((1 / 2 : ℝ) * 2) ^ (m' / 180000) = 1 := by norm_num
    have hmul_pow : (1 / 2 : ℝ) ^ (m' / 180000) * (2 : ℝ) ^ (m' / 180000) = 1 := by
      rw [← mul_pow, hinv]
    nlinarith
  have h2pow : (2 : ℝ) ^ (m' / 180000) ≤ (2 : ℝ) ^ (c + 6) := by
    have h48 : (2 : ℝ) ^ (m' / 180000) ≤ 48 * (2 : ℝ) ^ c := by linarith
    have h64 : (48 : ℝ) * (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (c + 6) := by
      rw [pow_add]
      have : (2 : ℝ) ^ 6 = 64 := by norm_num
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ c by positivity]
    linarith
  have hnat : 2 ^ (m' / 180000) ≤ 2 ^ (c + 6) := by exact_mod_cast h2pow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hnat

end Helpers

/-! ## Section 2: Unconditional GPW Total-Function `_op` Lattice via `segerlindFamily` -/

section GPWLiftedSeparations

/-- Canonical `BestPartFamily` wrapper for `EQ_n`. -/
def eqBestFamily : BestPartFamily := twoPartyBestFamily id eqFn

/-- Canonical `BestPartFamily` wrapper for `NEQ_n`. -/
def neqBestFamily : BestPartFamily := twoPartyBestFamily id neqFn

/-- Canonical `BestPartFamily` wrapper for `DISJ_n`. -/
def disjBestFamily : BestPartFamily := twoPartyBestFamily id disjFn

/-- Canonical `BestPartFamily` wrapper for `INTERSECT_n`. -/
def intersectBestFamily : BestPartFamily := twoPartyBestFamily id intersectFn

/-- Canonical `BestPartFamily` wrapper for `DISJ_{192r - 1}` (Razborov width schedule). -/
def disjRazBestFamily : BestPartFamily := twoPartyBestFamily razU fun r => disjFn (razU r)

/-- Canonical `BestPartFamily` wrapper for `INTERSECT_{192r - 1}` (Razborov width schedule). -/
def intersectRazBestFamily : BestPartFamily :=
  twoPartyBestFamily razU fun r => intersectFn (razU r)

/-- Canonical `BestPartFamily` wrapper for `IP_n`. -/
def ipBestFamily : BestPartFamily := twoPartyBestFamily id ipFn

/-- `segerlindFamily eqBestFamily` is in `coRP_op` (`xorCompose` reduces by local XORs to `eqFn`). -/
theorem segerlind_eq_in_corp_op : InCoRP_op (segerlindFamily eqBestFamily) := by
  refine segerlindFamily_inBestPartClass_of_xorCompose corpMeasure corpMeasure_supportsPullback
    eqBestFamily (fun _ => 3) (polylogCost_const _ 3) fun m => ?_
  dsimp only [eqBestFamily, twoPartyBestFamily, id_eq]
  rw [corpMeasure_cost_le_iff]
  exact hasCoRPCost_pullback _ _ (xorCompose_eq_pullback_eq m) (eq_hasCoRPCost_three m)

/-- `segerlindFamily neqBestFamily` is in `RP_op` (`xorCompose` reduces by local XORs to `neqFn`). -/
theorem segerlind_neq_in_rp_op : InRP_op (segerlindFamily neqBestFamily) := by
  refine segerlindFamily_inBestPartClass_of_xorCompose rpMeasure rpMeasure_supportsPullback
    neqBestFamily (fun _ => 3) (polylogCost_const _ 3) fun m => ?_
  dsimp only [neqBestFamily, twoPartyBestFamily, id_eq]
  rw [rpMeasure_cost_le_iff]
  exact hasRPCost_pullback _ _ (xorCompose_neq_pullback_neq m) (neq_hasRPCost_three m)

/-- Polylog cost bound helper for `Nat.clog 2 (2 * w m)` whenever `w m ≤ inputBits m`. -/
theorem polylogCost_clog2 {inputBits w : Nat → Nat} (hle : ∀ m, w m ≤ inputBits m) :
    PolylogCost inputBits (fun m => Nat.clog 2 (2 * w m)) := by
  refine polylogCost_of_le (fun m => ?_) (polylogCost_add
    (polylogCost_log inputBits) (polylogCost_const inputBits 4))
  have h1 : 2 * w m ≤ 8 * (inputBits m + 2) := by have := hle m; omega
  have hlog1 : Nat.clog 2 (2 * w m) ≤ Nat.clog 2 (8 * (inputBits m + 2)) :=
    Nat.clog_mono_right 2 h1
  have hlog2 : Nat.clog 2 (8 * (inputBits m + 2)) ≤ Nat.log 2 (inputBits m + 2) + 4 := by
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (inputBits m + 2)
    have hpow' : 8 * (inputBits m + 2) ≤ 2 ^ (Nat.log 2 (inputBits m + 2) + 4) := by
      have : 2 ^ (Nat.log 2 (inputBits m + 2) + 4) =
          8 * 2 ^ (Nat.log 2 (inputBits m + 2) + 1) := by
        rw [show Nat.log 2 (inputBits m + 2) + 4 = (Nat.log 2 (inputBits m + 2) + 1) + 3 by omega,
          Nat.pow_add, Nat.mul_comm]
      omega
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow'
  exact hlog1.trans (hlog2.trans (by omega))

/-- `segerlindFamily neqBestFamily` is in `NP_op` (`neq_n1_ub` + local-XOR pullback). -/
theorem segerlind_neq_in_np_op : InNP_op (segerlindFamily neqBestFamily) := by
  refine segerlindFamily_inBestPartClass_of_xorCompose n1Measure n1Measure_supportsPullback
    neqBestFamily (fun m => Nat.clog 2 (2 * m))
    (polylogCost_clog2 fun m => by dsimp [neqBestFamily, twoPartyBestFamily]; omega)
    fun m => ?_
  dsimp only [neqBestFamily, twoPartyBestFamily, id_eq]
  rw [n1Measure_cost_le_iff]
  exact hasN1Cost_pullback _ _ (xorCompose_neq_pullback_neq m) (neq_n1_ub m)

/-- `segerlindFamily eqBestFamily` is in `coNP_op` (`eq_n0_ub` + local-XOR pullback). -/
theorem segerlind_eq_in_conp_op : InCoNP_op (segerlindFamily eqBestFamily) := by
  refine segerlindFamily_inBestPartClass_of_xorCompose n0Measure n0Measure_supportsPullback
    eqBestFamily (fun m => Nat.clog 2 (2 * m))
    (polylogCost_clog2 fun m => by dsimp [eqBestFamily, twoPartyBestFamily]; omega)
    fun m => ?_
  dsimp only [eqBestFamily, twoPartyBestFamily, id_eq]
  rw [n0Measure_cost_le_iff]
  exact hasN0Cost_pullback _ _ (xorCompose_eq_pullback_eq m) (eq_n0_ub m)

/-- `segerlindFamily eqBestFamily` is in `BPP_op` and `MA_op`. -/
theorem segerlind_eq_in_bpp_and_ma_op :
    InBPP_op (segerlindFamily eqBestFamily) ∧ InMA_op (segerlindFamily eqBestFamily) :=
  ⟨inCoRP_op_to_bpp segerlind_eq_in_corp_op,
    inBPP_op_to_ma (inCoRP_op_to_bpp segerlind_eq_in_corp_op)⟩

/-- `segerlindFamily neqBestFamily` is in `BPP_op` and `MA_op`. -/
theorem segerlind_neq_in_bpp_and_ma_op :
    InBPP_op (segerlindFamily neqBestFamily) ∧ InMA_op (segerlindFamily neqBestFamily) :=
  ⟨inRP_op_to_bpp segerlind_neq_in_rp_op,
    inBPP_op_to_ma (inRP_op_to_bpp segerlind_neq_in_rp_op)⟩

/-- Exact `4w`-rectangle `N⁰` upper bound for `xorCompose (uncurryTwoParty (disjFn w))` under
`stdPartition (w + w) (w + w)`: `(disjFn w)(x ⊕ y, x' ⊕ y') = false` iff
`∃ i < w, ∃ u v : Bool, (a_i = u ∧ a_{w+i} = v) ∧ (b_i = !u ∧ b_{w+i} = !v)`. -/
theorem disj_xorCompose_n0_ub (w : Nat) :
    n0Measure.cost (xorCompose (uncurryTwoParty (disjFn w))) (stdPartition (w + w) (w + w)) ≤
      Nat.clog 2 (4 * w + 1) := by
  rw [n0Measure_cost_le_iff, hasN0Cost_iff_hasN1Cost_neg]
  let mkRect (i : Fin w) (u v : Bool) : BoolRect (stdPartition (w + w) (w + w)).AliceInput
      (stdPartition (w + w) (w + w)).BobInput :=
    { A := fun x =>
        let xV := stdPartitionAliceEquiv (w + w) (w + w) x
        decide (xV ⟨i.val, by omega⟩ = u ∧ xV ⟨w + i.val, by omega⟩ = v)
      B := fun y =>
        let yV := stdPartitionBobEquiv (w + w) (w + w) y
        decide (yV ⟨i.val, by omega⟩ = !u ∧ yV ⟨w + i.val, by omega⟩ = !v) }
  let rects : List (BoolRect _ _) :=
    (List.finRange w).flatMap fun i =>
      [mkRect i false false, mkRect i false true, mkRect i true false, mkRect i true true]
  have hlen : rects.length ≤ 2 ^ Nat.clog 2 (4 * w + 1) := by
    have hr : rects.length = 4 * w := by
      dsimp only [rects]
      rw [List.length_flatMap]
      simp only [List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul, List.length_finRange]
      omega
    rw [hr]
    exact (Nat.le_succ (4 * w)).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  refine ⟨{ rects := rects, mono := fun R hR x y hmem => ?_, covers := fun x y hneg => ?_ }, hlen⟩
  · dsimp only [rects] at hR
    rw [List.mem_flatMap] at hR
    obtain ⟨i, _, hi⟩ := hR
    have hcase : ∃ u v : Bool, R = mkRect i u v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    obtain ⟨u, v, rfl⟩ := hcase
    simp only [mkRect, BoolRect.mem, decide_eq_true_eq, Bool.and_eq_true] at hmem
    rcases hmem with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    dsimp only [negFn, xorCompose]
    rw [evalUnderPartition_uncurryTwoParty]
    dsimp only [uncurryTwoParty, disjFn]
    have hfalse : ((List.finRange w).all fun j =>
        !(xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨j.val, by omega⟩)
              (stdPartitionBobEquiv (w + w) (w + w) y ⟨j.val, by omega⟩) &&
          xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + j.val, by omega⟩)
              (stdPartitionBobEquiv (w + w) (w + w) y ⟨w + j.val, by omega⟩))) = false := by
      by_contra hne
      have htrue : ((List.finRange w).all fun j => _) = true := Bool.eq_true_of_not_eq_false hne
      rw [List.all_eq_true] at htrue
      have hj := htrue i (List.mem_finRange i)
      rw [ha1, ha2, hb1, hb2] at hj
      cases u <;> cases v <;> simp at hj
    change (!((List.finRange w).all fun j =>
      !(xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨j.val, by omega⟩)
            (stdPartitionBobEquiv (w + w) (w + w) y ⟨j.val, by omega⟩) &&
        xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + j.val, by omega⟩)
            (stdPartitionBobEquiv (w + w) (w + w) y ⟨w + j.val, by omega⟩)))) = true
    rw [hfalse]
    rfl
  · dsimp only [negFn, xorCompose] at hneg
    rw [evalUnderPartition_uncurryTwoParty] at hneg
    dsimp only [uncurryTwoParty, disjFn] at hneg
    have hnot : ¬ ((List.finRange w).all fun i =>
        !(xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩)
              (stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩) &&
          xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩)
              (stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩))) = true := by
      intro h
      have ht : (!true) = true := h ▸ hneg
      cases ht
    rw [List.all_eq_true] at hnot
    push Not at hnot
    obtain ⟨i, _, hi⟩ := hnot
    have hand :
        xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩)
            (stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩) = true ∧
        xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩)
            (stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩) = true := by
      by_cases h1 : xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩)
          (stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩) = true
      · by_cases h2 : xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩)
            (stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩) = true
        · exact ⟨h1, h2⟩
        · have h2f : xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩)
              (stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩) = false :=
            Bool.eq_false_iff.mpr h2
          exact False.elim (hi (by rw [h1, h2f]; rfl))
      · have h1f : xor (stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩)
            (stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩) = false :=
          Bool.eq_false_iff.mpr h1
        exact False.elim (hi (by rw [h1f]; rfl))
    let u := stdPartitionAliceEquiv (w + w) (w + w) x ⟨i.val, by omega⟩
    let v := stdPartitionAliceEquiv (w + w) (w + w) x ⟨w + i.val, by omega⟩
    have hb1 : stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩ = !u := by
      have h1 := hand.1
      cases hu : u <;> cases hb : stdPartitionBobEquiv (w + w) (w + w) y ⟨i.val, by omega⟩
      all_goals try simp [u] at hu
      all_goals simp_all
    have hb2 : stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩ = !v := by
      have h2 := hand.2
      cases hv : v <;> cases hb : stdPartitionBobEquiv (w + w) (w + w) y ⟨w + i.val, by omega⟩
      all_goals try simp [v] at hv
      all_goals simp_all
    refine ⟨mkRect i u v, ?_, ?_⟩
    · dsimp only [rects]
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_finRange i, ?_⟩
      cases u <;> cases v <;> simp
    · simp only [mkRect, BoolRect.mem, decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨⟨rfl, rfl⟩, hb1, hb2⟩

/-- Dual `4w`-rectangle `N¹` upper bound for `xorCompose (uncurryTwoParty (intersectFn w))`. -/
theorem intersect_xorCompose_n1_ub (w : Nat) :
    n1Measure.cost (xorCompose (uncurryTwoParty (intersectFn w))) (stdPartition (w + w) (w + w)) ≤
      Nat.clog 2 (4 * w + 1) := by
  have hd := disj_xorCompose_n0_ub w
  rw [n0Measure_cost_le_iff, hasN0Cost_iff_hasN1Cost_neg] at hd
  rw [n1Measure_cost_le_iff]
  have hneg : negFn (evalUnderPartition (xorCompose (uncurryTwoParty (disjFn w)))
      (stdPartition (w + w) (w + w))) =
      evalUnderPartition (xorCompose (uncurryTwoParty (intersectFn w)))
        (stdPartition (w + w) (w + w)) := by
    funext x y; rfl
  rwa [← hneg]

/-- Polylog cost bound helper for `Nat.clog 2 (4 * w m + 1)` whenever `w m ≤ inputBits m`. -/
theorem polylogCost_clog4 {inputBits w : Nat → Nat} (hle : ∀ m, w m ≤ inputBits m) :
    PolylogCost inputBits (fun m => Nat.clog 2 (4 * w m + 1)) := by
  refine polylogCost_of_le (fun m => ?_) (polylogCost_add
    (polylogCost_log inputBits) (polylogCost_const inputBits 4))
  have h1 : 4 * w m + 1 ≤ 8 * (inputBits m + 2) := by have := hle m; omega
  have hlog1 : Nat.clog 2 (4 * w m + 1) ≤ Nat.clog 2 (8 * (inputBits m + 2)) :=
    Nat.clog_mono_right 2 h1
  have hlog2 : Nat.clog 2 (8 * (inputBits m + 2)) ≤ Nat.log 2 (inputBits m + 2) + 4 := by
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (inputBits m + 2)
    have hpow' : 8 * (inputBits m + 2) ≤ 2 ^ (Nat.log 2 (inputBits m + 2) + 4) := by
      have : 2 ^ (Nat.log 2 (inputBits m + 2) + 4) =
          8 * 2 ^ (Nat.log 2 (inputBits m + 2) + 1) := by
        rw [show Nat.log 2 (inputBits m + 2) + 4 = (Nat.log 2 (inputBits m + 2) + 1) + 3 by omega,
          Nat.pow_add, Nat.mul_comm]
      omega
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow'
  exact hlog1.trans (hlog2.trans (by omega))

/-- `segerlindFamily (twoPartyBestFamily w (fun r => disjFn (w r)))` is in `coNP_op`. -/
theorem segerlind_disjWidth_in_conp_op (w : Nat → Nat) :
    InCoNP_op (segerlindFamily (twoPartyBestFamily w fun r => disjFn (w r))) := by
  refine segerlindFamily_inBestPartClass_of_xorCompose n0Measure n0Measure_supportsPullback
    (twoPartyBestFamily w fun r => disjFn (w r))
    (fun r => Nat.clog 2 (4 * w r + 1))
    (polylogCost_clog4 fun r => by dsimp [twoPartyBestFamily]; omega)
    fun r => disj_xorCompose_n0_ub (w r)

/-- `segerlindFamily disjBestFamily` is in `coNP_op`. -/
theorem segerlind_disj_in_conp_op : InCoNP_op (segerlindFamily disjBestFamily) :=
  segerlind_disjWidth_in_conp_op id

/-- `segerlindFamily intersectBestFamily` is in `NP_op`. -/
theorem segerlind_intersect_in_np_op : InNP_op (segerlindFamily intersectBestFamily) := by
  refine segerlindFamily_inBestPartClass_of_xorCompose n1Measure n1Measure_supportsPullback
    intersectBestFamily (fun m => Nat.clog 2 (4 * m + 1))
    (polylogCost_clog4 fun m => by dsimp [intersectBestFamily, twoPartyBestFamily]; omega)
    fun m => intersect_xorCompose_n1_ub m

/-- `segerlindFamily eqBestFamily ∉ NP_op`, `∉ coUP_op`, and `∉ P_op`. -/
theorem segerlind_eq_not_in_np_not_coup :
    ¬ InNP_op (segerlindFamily eqBestFamily) ∧
    ¬ InCoUP_op (segerlindFamily eqBestFamily) ∧
    ¬ InP_op (segerlindFamily eqBestFamily) := by
  have hnot_np : ¬ InNP_op (segerlindFamily eqBestFamily) := by
    refine twoParty_segerlind_not_inBestPartClass n1Measure.toLowerBoundCommMeasure
      (P := @HasN1Cost) n1Measure_cost_le_iff
      (fun ϕX ϕY hrel _ h => hasN1Cost_pullback ϕX ϕY hrel h)
      id eqFn 1 1 1
      (fun s _ => Nat.one_le_two_pow)
      (fun s _ => by
        dsimp only [id_eq]
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        rw [Nat.one_mul, Nat.pow_succ]; omega)
      fun s c _ hc => by have := eq_n1_lb (2 ^ s) c hc; omega
  have hnot_coup : ¬ InCoUP_op (segerlindFamily eqBestFamily) := by
    refine twoParty_segerlind_not_inBestPartClass u0Measure.toLowerBoundCommMeasure
      (P := @HasU0Cost) u0Measure_cost_le_iff
      (fun ϕX ϕY hrel _ h => hasU0Cost_pullback ϕX ϕY hrel h)
      id eqFn 1 1 1
      (fun s _ => Nat.one_le_two_pow)
      (fun s _ => by
        dsimp only [id_eq]
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        rw [Nat.one_mul, Nat.pow_succ]; omega)
      fun s c _ hc => by
        rw [hasU0Cost_iff_hasU1Cost_neg, negFn_eqFn] at hc
        have := neq_u1_lb (Nat.one_le_two_pow (n := s)) hc
        omega
  exact ⟨hnot_np, hnot_coup, fun hP => hnot_coup (inP_op_to_coup hP)⟩

/-- `segerlindFamily neqBestFamily ∉ coNP_op`, `∉ UP_op`, and `∉ P_op`. -/
theorem segerlind_neq_not_in_conp_not_up :
    ¬ InCoNP_op (segerlindFamily neqBestFamily) ∧
    ¬ InUP_op (segerlindFamily neqBestFamily) ∧
    ¬ InP_op (segerlindFamily neqBestFamily) := by
  have hnot_conp : ¬ InCoNP_op (segerlindFamily neqBestFamily) := by
    refine twoParty_segerlind_not_inBestPartClass n0Measure.toLowerBoundCommMeasure
      (P := @HasN0Cost) n0Measure_cost_le_iff
      (fun ϕX ϕY hrel _ h => hasN0Cost_pullback ϕX ϕY hrel h)
      id neqFn 1 1 1
      (fun s _ => Nat.one_le_two_pow)
      (fun s _ => by
        dsimp only [id_eq]
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        rw [Nat.one_mul, Nat.pow_succ]; omega)
      fun s c _ hc => by have := neq_n0_lb (2 ^ s) c hc; omega
  have hnot_up : ¬ InUP_op (segerlindFamily neqBestFamily) := by
    refine twoParty_segerlind_not_inBestPartClass u1Measure.toLowerBoundCommMeasure
      (P := @HasU1Cost) u1Measure_cost_le_iff
      (fun ϕX ϕY hrel _ h => hasU1Cost_pullback ϕX ϕY hrel h)
      id neqFn 1 1 1
      (fun s _ => Nat.one_le_two_pow)
      (fun s _ => by
        dsimp only [id_eq]
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        rw [Nat.one_mul, Nat.pow_succ]; omega)
      fun s c _ hc => by
        have := neq_u1_lb (Nat.one_le_two_pow (n := s)) hc
        omega
  exact ⟨hnot_conp, hnot_up, fun hP => hnot_up (inP_op_to_up hP)⟩

/-- `segerlindFamily disjRazBestFamily ∈ coNP_op \ (MA_op ∪ BPP_op)` (also `∈ Σ₂P_op ∩ Π₂P_op`). -/
theorem segerlind_disjRaz_in_conp_not_ma_not_bpp :
    InCoNP_op (segerlindFamily disjRazBestFamily) ∧
    InSigma2_op (segerlindFamily disjRazBestFamily) ∧
    InPi2_op (segerlindFamily disjRazBestFamily) ∧
    ¬ InMA_op (segerlindFamily disjRazBestFamily) ∧
    ¬ InBPP_op (segerlindFamily disjRazBestFamily) := by
  have hin_conp : InCoNP_op (segerlindFamily disjRazBestFamily) :=
    segerlind_disjWidth_in_conp_op razU
  have hnot_ma : ¬ InMA_op (segerlindFamily disjRazBestFamily) := by
    refine twoParty_segerlind_not_inBestPartClass_pair maMeasure.toLowerBoundCommMeasure
      (P := fun g K => HasMAMaxCost g K) maMeasure_cost_le_iff
      (fun ϕX ϕY hrel _ h => hasMACost_pullback ϕX ϕY hrel h)
      razU (fun r => disjFn (razU r)) 1 9 12
      (fun s _ => by dsimp [razU]; have := Nat.one_le_two_pow (n := s); omega)
      (fun s _ => by
        dsimp [razU]
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        have h512 : 2 ^ 9 = 512 := by decide
        rw [Nat.one_mul, Nat.pow_add, h512]; omega)
      fun s c _ hc => by
        have hlb := disj_ma_lb (Nat.one_le_two_pow (n := s)) hc
        nlinarith
  exact ⟨hin_conp, inCoNP_op_to_sigma2 hin_conp, inCoNP_op_to_pi2 hin_conp, hnot_ma,
    fun hb => hnot_ma (inBPP_op_to_ma hb)⟩

/-- `segerlindFamily intersectRazBestFamily ∈ NP_op \ BPP_op` (hence `BPP_op ⊊ MA_op`). -/
theorem segerlind_intersectRaz_in_np_not_bpp :
    InNP_op (segerlindFamily intersectRazBestFamily) ∧
    ¬ InBPP_op (segerlindFamily intersectRazBestFamily) := by
  have hin_np : InNP_op (segerlindFamily intersectRazBestFamily) := by
    refine segerlindFamily_inBestPartClass_of_xorCompose n1Measure n1Measure_supportsPullback
      intersectRazBestFamily (fun r => Nat.clog 2 (4 * razU r + 1))
      (polylogCost_clog4 fun r => by dsimp [intersectRazBestFamily, twoPartyBestFamily]; omega)
      fun r => intersect_xorCompose_n1_ub (razU r)
  have hnot_bpp : ¬ InBPP_op (segerlindFamily intersectRazBestFamily) := by
    refine twoParty_segerlind_not_inBestPartClass bppMeasure.toLowerBoundCommMeasure
      (P := @HasBPPCost) bppMeasure_cost_le_iff
      (fun ϕX ϕY hrel _ h => hasBPPCost_pullback ϕX ϕY hrel h)
      razU (fun r => intersectFn (razU r)) 1 9 120
      (fun s _ => by dsimp [razU]; have := Nat.one_le_two_pow (n := s); omega)
      (fun s _ => by
        dsimp [razU]
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        have h512 : 2 ^ 9 = 512 := by decide
        rw [Nat.one_mul, Nat.pow_add, h512]; omega)
      fun s c _ hc => by
        have hdisj : HasBPPCost (disjFn (razU (2 ^ s))) c := by
          have h := hasBPP_neg hc
          rwa [negFn_intersectFn] at h
        have hlb := disj_bpp_lb (Nat.one_le_two_pow (n := s)) hdisj
        omega
  exact ⟨hin_np, hnot_bpp⟩

/-- Helper: appending `(true, true)` at index `m` embeds `negFn (ipFn m)` into `ipFn (m + 1)`. -/
theorem ipFn_snoc_true (m : Nat) (x y : Fin m → Bool) :
    ipFn (m + 1)
      (fun i => if h : i.val < m then x ⟨i.val, h⟩ else true)
      (fun i => if h : i.val < m then y ⟨i.val, h⟩ else true) = negFn (ipFn m) x y := by
  have hstep : sgn (ipFn (m + 1)
      (fun i => if h : i.val < m then x ⟨i.val, h⟩ else true)
      (fun i => if h : i.val < m then y ⟨i.val, h⟩ else true)) = -sgn (ipFn m x y) := by
    dsimp only [ipFn, gip]
    rw [sgn_xorFinset, sgn_xorFinset, Fin.prod_univ_castSucc]
    have hlast : sgn ((List.finRange 2).all fun j =>
        (fun idx : Fin 2 => if idx = 0 then
            (fun i : Fin (m + 1) => if h : i.val < m then x ⟨i.val, h⟩ else true)
          else (fun i : Fin (m + 1) => if h : i.val < m then y ⟨i.val, h⟩ else true))
          j (Fin.last m)) = -1 := by
      simp [List.finRange_succ, List.finRange_zero, sgn]
    rw [hlast, mul_neg_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [List.finRange_succ, List.finRange_zero, i.isLt]
  cases h1 : ipFn m x y <;>
    cases h2 : ipFn (m + 1)
      (fun i => if h : i.val < m then x ⟨i.val, h⟩ else true)
      (fun i => if h : i.val < m then y ⟨i.val, h⟩ else true) <;>
    simp [sgn, negFn, h1, h2] at hstep ⊢

/-- `segerlindFamily ipBestFamily ∉ MA_op ∪ BPP_op ∪ NP_op ∪ coNP_op`. -/
theorem segerlind_ip_outside_ma_bpp_np_conp :
    ¬ InMA_op (segerlindFamily ipBestFamily) ∧
    ¬ InBPP_op (segerlindFamily ipBestFamily) ∧
    ¬ InNP_op (segerlindFamily ipBestFamily) ∧
    ¬ InCoNP_op (segerlindFamily ipBestFamily) := by
  have hnot_ma : ¬ InMA_op (segerlindFamily ipBestFamily) := by
    refine twoParty_segerlind_not_inBestPartClass_pair maMeasure.toLowerBoundCommMeasure
      (P := fun g K => HasMAMaxCost g K) maMeasure_cost_le_iff
      (fun ϕX ϕY hrel _ h => hasMACost_pullback ϕX ϕY hrel h)
      id ipFn 1 1 26
      (fun s _ => Nat.one_le_two_pow)
      (fun s _ => by
        dsimp only [id_eq]
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        rw [Nat.one_mul, Nat.pow_succ]; omega)
      fun s c _ hc => by
        have hlb := ip_ma_lb (Nat.one_le_two_pow (n := s)) hc
        nlinarith
  have hnot_bpp : ¬ InBPP_op (segerlindFamily ipBestFamily) :=
    fun h => hnot_ma (inBPP_op_to_ma h)
  have hnot_np : ¬ InNP_op (segerlindFamily ipBestFamily) :=
    fun h => hnot_ma (inNP_op_to_ma h)
  have hnot_conp : ¬ InCoNP_op (segerlindFamily ipBestFamily) := by
    refine twoParty_segerlind_not_inBestPartClass n0Measure.toLowerBoundCommMeasure
      (P := @HasN0Cost) n0Measure_cost_le_iff
      (fun ϕX ϕY hrel _ h => hasN0Cost_pullback ϕX ϕY hrel h)
      id ipFn 1 1 201
      (fun s _ => Nat.one_le_two_pow)
      (fun s _ => by
        dsimp only [id_eq]
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        rw [Nat.one_mul, Nat.pow_succ]; omega)
      fun s c hs hc => by
        have h2s : 2 ≤ 2 ^ s := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
        let m := 2 ^ s - 1
        have hm_eq : m + 1 = 2 ^ s := Nat.sub_add_cancel (by omega)
        have h1m : 1 ≤ m := by omega
        have hn0_sub : HasN0Cost (ipFn (m + 1)) c := by
          have heq : ∀ {a b : Nat}, a = b → HasN0Cost (ipFn b) c → HasN0Cost (ipFn a) c := by
            rintro a b rfl h; exact h
          exact heq hm_eq hc
        have hn1_m : HasN1Cost (ipFn m) c := by
          have hneg0 : HasN0Cost (negFn (ipFn m)) c :=
            hasN0Cost_pullback
              (fun (x : Fin m → Bool) (i : Fin (m + 1)) =>
                if h : i.val < m then x ⟨i.val, h⟩ else true)
              (fun (y : Fin m → Bool) (i : Fin (m + 1)) =>
                if h : i.val < m then y ⟨i.val, h⟩ else true)
              (fun x y => (ipFn_snoc_true m x y).symm) hn0_sub
          have hnn : negFn (negFn (ipFn m)) = ipFn m := by
            funext x y; simp [negFn]
          have hn1 := (hasN0Cost_iff_hasN1Cost_neg (negFn (ipFn m)) c).mp hneg0
          rwa [hnn] at hn1
        have hlb := ip_n1_lb h1m hn1_m
        omega
  exact ⟨hnot_ma, hnot_bpp, hnot_np, hnot_conp⟩

/-- **GPW Best-Partition `_op` Total-Function Lattice (`gpw_best_partition_op_lattice`):**
Collects all unconditional total-function `_op` separations lifted via `segerlindFamily`:
`UP_op ⊊ NP_op`, `coUP_op ⊊ coNP_op`, `P_op ⊊ NP_op`, `P_op ⊊ coNP_op`, `NP_op ≠ coNP_op`,
`P_op ⊊ RP_op`, `P_op ⊊ coRP_op`, `RP_op ≠ coRP_op`, `coNP_op ⊈ MA_op ∪ BPP_op`,
`NP_op ⊈ BPP_op`, `BPP_op ⊊ MA_op`, `NP_op ⊊ MA_op`, `MA_op ⊊ Σ₂P_op`, `MA_op ⊊ Π₂P_op`,
and `S_{⊕}(IP) ∉ MA_op ∪ BPP_op ∪ NP_op ∪ coNP_op`. -/
theorem gpw_best_partition_op_lattice :
    (∃ F, InNP_op F ∧ ¬ InUP_op F) ∧
    (∃ F, InCoNP_op F ∧ ¬ InCoUP_op F) ∧
    (∃ F, InRP_op F ∧ ¬ InP_op F) ∧
    (∃ F, InCoRP_op F ∧ ¬ InP_op F) ∧
    (∃ F, InCoNP_op F ∧ ¬ InMA_op F ∧ ¬ InBPP_op F) ∧
    (∃ F, InMA_op F ∧ ¬ InBPP_op F) ∧
    (∃ F, InMA_op F ∧ ¬ InNP_op F) ∧
    (∃ F, InSigma2_op F ∧ ¬ InMA_op F) ∧
    (∃ F, InPi2_op F ∧ ¬ InMA_op F) ∧
    (∃ F, ¬ InMA_op F ∧ ¬ InBPP_op F ∧ ¬ InNP_op F ∧ ¬ InCoNP_op F) := by
  refine ⟨⟨_, segerlind_neq_in_np_op, segerlind_neq_not_in_conp_not_up.2.1⟩,
    ⟨_, segerlind_eq_in_conp_op, segerlind_eq_not_in_np_not_coup.2.1⟩,
    ⟨_, segerlind_neq_in_rp_op, segerlind_neq_not_in_conp_not_up.2.2⟩,
    ⟨_, segerlind_eq_in_corp_op, segerlind_eq_not_in_np_not_coup.2.2⟩,
    ⟨_, segerlind_disjRaz_in_conp_not_ma_not_bpp.1,
      segerlind_disjRaz_in_conp_not_ma_not_bpp.2.2.2.1,
      segerlind_disjRaz_in_conp_not_ma_not_bpp.2.2.2.2⟩,
    ⟨_, inNP_op_to_ma segerlind_intersectRaz_in_np_not_bpp.1,
      segerlind_intersectRaz_in_np_not_bpp.2⟩,
    ⟨_, segerlind_eq_in_bpp_and_ma_op.2, segerlind_eq_not_in_np_not_coup.1⟩,
    ⟨_, segerlind_disjRaz_in_conp_not_ma_not_bpp.2.1,
      segerlind_disjRaz_in_conp_not_ma_not_bpp.2.2.2.1⟩,
    ⟨_, segerlind_disjRaz_in_conp_not_ma_not_bpp.2.2.1,
      segerlind_disjRaz_in_conp_not_ma_not_bpp.2.2.2.1⟩,
    ⟨segerlindFamily ipBestFamily, segerlind_ip_outside_ma_bpp_np_conp⟩⟩

end GPWLiftedSeparations

/-! ## Section 3: Knop's Four Unconditional Beyond-GPW `_op` Separations -/

section BeyondGPWSeparations

/-- Elementary Gaussian-elimination kernel theorem over `ℚ`: any `K < N` `ℚ`-linear functionals
`T : Fin K → (Fin N → ℚ) → ℚ` vanish simultaneously on some nonzero vector `v : Fin N → ℚ`. -/
theorem rat_linear_kernel_nontrivial :
    ∀ (K N : Nat), K < N →
      ∀ (T : Fin K → (Fin N → ℚ) → ℚ),
        (∀ j (c : ℚ) x, T j (fun i => c * x i) = c * T j x) →
        (∀ j x y, T j (fun i => x i + y i) = T j x + T j y) →
        ∃ v : Fin N → ℚ, (∃ i : Fin N, v i ≠ 0) ∧ ∀ j : Fin K, T j v = 0 := by
  intro K
  induction K with
  | zero =>
      intro N hKN T _ _
      refine ⟨fun _ => 1, ⟨⟨0, hKN⟩, by norm_num⟩, fun j => Fin.elim0 j⟩
  | succ K ih =>
      intro N hKN T hsmul hadd
      obtain ⟨N', hN⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      subst hN
      let δ : Fin (N' + 1) → Fin (N' + 1) → ℚ := fun p q => if q = p then 1 else 0
      have hbasis : ∀ (j : Fin (K + 1)) (v : Fin (N' + 1) → ℚ),
          T j v = ∑ p : Fin (N' + 1), v p * T j (δ p) := by
        intro j v
        have hdecomp : v = ∑ p : Fin (N' + 1), (fun q => v p * δ p q) := by
          funext q
          rw [Finset.sum_apply]
          have hq : ∑ p : Fin (N' + 1), v p * δ p q = v q := by
            rw [Finset.sum_eq_single q]
            · simp [δ]
            · intro p _ hp; simp [δ, hp.symm]
            · simp
          exact hq.symm
        have hsum_lin : ∀ (s : Finset (Fin (N' + 1))) (f : Fin (N' + 1) → Fin (N' + 1) → ℚ),
            T j (∑ p ∈ s, f p) = ∑ p ∈ s, T j (f p) := by
          intro s
          classical
          induction s using Finset.induction with
          | empty =>
              intro f
              have hzero : T j (fun _ => 0) = 0 := by
                have h0 := hsmul j 0 (fun _ => 0)
                simp only [zero_mul] at h0
                exact h0
              exact hzero
          | @insert a s ha ihs =>
              intro f
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              have heq : (f a + ∑ p ∈ s, f p) = fun q => f a q + (∑ p ∈ s, f p) q := rfl
              rw [heq, hadd, ihs]
        conv_lhs => rw [hdecomp]
        rw [hsum_lin]
        refine Finset.sum_congr rfl fun p _ => ?_
        exact hsmul j (v p) (δ p)
      by_cases hex : ∃ p : Fin (N' + 1), T 0 (δ p) ≠ 0
      · obtain ⟨p, hp0⟩ := hex
        let c0 := T 0 (δ p)
        let b : Fin N' → Fin (N' + 1) → ℚ := fun k q =>
          δ (p.succAbove k) q - (T 0 (δ (p.succAbove k)) / c0) * δ p q
        let lift : (Fin N' → ℚ) → (Fin (N' + 1) → ℚ) := fun w q =>
          ∑ k : Fin N', w k * b k q
        have hlift_lin0 : ∀ w, T 0 (lift w) = 0 := by
          intro w
          have hb_lin : ∀ k, T 0 (b k) = 0 := by
            intro k
            have hadd_b : b k = fun q => δ (p.succAbove k) q +
                (-(T 0 (δ (p.succAbove k)) / c0)) * δ p q := by
              funext q; simp [b, sub_eq_add_neg]
            rw [hadd_b, hadd, hsmul]
            have hc0 : T 0 (δ p) = c0 := rfl
            have hc0_ne : c0 ≠ 0 := hp0
            rw [hc0]
            field_simp [hc0_ne]
            ring
          have hsum_T : ∀ (s : Finset (Fin N')) (f : Fin N' → Fin (N' + 1) → ℚ),
              T 0 (∑ k ∈ s, f k) = ∑ k ∈ s, T 0 (f k) := by
            intro s
            classical
            induction s using Finset.induction with
            | empty =>
                intro f
                have h0 := hsmul 0 0 (fun _ => 0)
                simp only [zero_mul] at h0
                exact h0
            | @insert a s ha ihs =>
                intro f
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                have heq : (f a + ∑ k ∈ s, f k) = fun q => f a q + (∑ k ∈ s, f k) q := rfl
                rw [heq, hadd, ihs]
          have hlift_eq : lift w = ∑ k : Fin N', fun q => w k * b k q := by
            funext q; rw [Finset.sum_apply]
          rw [hlift_eq, hsum_T]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [hsmul, hb_lin, mul_zero]
        let T' : Fin K → (Fin N' → ℚ) → ℚ := fun j w => T j.succ (lift w)
        have hKN' : K < N' := by omega
        obtain ⟨w, ⟨k₀, hk₀⟩, hw⟩ := ih N' hKN' T'
          (fun j c w => by
            dsimp only [T']
            have hsc : lift (fun k => c * w k) = fun q => c * lift w q := by
              funext q; simp [lift, Finset.mul_sum, mul_assoc]
            rw [hsc, hsmul])
          (fun j w₁ w₂ => by
            dsimp only [T']
            have had : lift (fun k => w₁ k + w₂ k) = fun q => lift w₁ q + lift w₂ q := by
              funext q; simp [lift, ← Finset.sum_add_distrib, add_mul]
            rw [had, hadd])
        refine ⟨lift w, ⟨p.succAbove k₀, ?_⟩, fun j => ?_⟩
        · have hne_p : p.succAbove k₀ ≠ p := Fin.succAbove_ne p k₀
          have hval : lift w (p.succAbove k₀) = w k₀ := by
            dsimp only [lift]
            rw [Finset.sum_eq_single k₀]
            · simp [b, δ, hne_p]
            · intro k _ hk
              have hne_k : p.succAbove k₀ ≠ p.succAbove k :=
                fun he => hk (Fin.succAbove_right_injective he).symm
              simp [b, δ, hne_p, hne_k]
            · simp
          rw [hval]; exact hk₀
        · refine Fin.cases (hlift_lin0 w) (fun j' => hw j') j
      · push Not at hex
        have hzero0 : ∀ v, T 0 v = 0 := fun v => by
          rw [hbasis]
          exact Finset.sum_eq_zero fun p _ => by simp [hex p]
        obtain ⟨v, hv_nz, hv_ker⟩ := ih (N' + 1) (by omega) (fun j => T j.succ)
          (fun j => hsmul j.succ) (fun j => hadd j.succ)
        exact ⟨v, hv_nz, fun j => Fin.cases (hzero0 v) hv_ker j⟩

/-- **Knop `Theorem 4.10` (`US(NEQ_n) ≥ n`, Göös–Pitassi–Watson Obs. 26):**
Any unique-acceptance cover of `NEQ_n` requires at least `n` bits (`2^n ≤ 2^c + 1`), hence
`n ≤ c` whenever `2 ≤ n`. -/
theorem neq_us_lb {n c : Nat} (hn : 2 ≤ n) (h : HasUSCost (neqFn n) c) : n ≤ c := by
  by_contra hlt
  have hcn : c < n := Nat.lt_of_not_le hlt
  have hpow_lt : 2 ^ c + 1 < 2 ^ n := by
    have hle1 : c ≤ n - 1 := by omega
    have hpow1 : 2 ^ c ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle1
    have hn1 : 1 ≤ n - 1 := by omega
    have hge2 : 2 ≤ 2 ^ (n - 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn1
    have heq : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
      omega
    omega
  obtain ⟨rects, hspec⟩ := h
  let T : Fin (2 ^ c + 1) → (Fin (2 ^ n) → ℚ) → ℚ := fun j v =>
    if hj : j.val < 2 ^ c then
      ∑ i : Fin (2 ^ n), if (rects ⟨j.val, hj⟩).A (natToBits n i.val) then v i else 0
    else
      ∑ i : Fin (2 ^ n), v i
  obtain ⟨v, ⟨i₀, hi₀⟩, hT⟩ := rat_linear_kernel_nontrivial (2 ^ c + 1) (2 ^ n) hpow_lt T
    (fun j coeff x => by
      dsimp only [T]
      split_ifs
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      · rw [Finset.mul_sum])
    (fun j x y => by
      dsimp only [T]
      split_ifs
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      · rw [← Finset.sum_add_distrib])
  let y₀ := natToBits n i₀.val
  have hS1 : ∑ i : Fin (2 ^ n),
      v i * ((Finset.univ.filter fun w : Fin (2 ^ c) =>
        (rects w).mem (natToBits n i.val) y₀ = true).card : ℚ) = 0 := by
    have hcast : ∀ i : Fin (2 ^ n),
        ((Finset.univ.filter fun w : Fin (2 ^ c) =>
          (rects w).mem (natToBits n i.val) y₀ = true).card : ℚ) =
        ∑ w : Fin (2 ^ c),
          (if (rects w).A (natToBits n i.val) then (1 : ℚ) else 0) *
          (if (rects w).B y₀ then (1 : ℚ) else 0) := by
      intro i
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [BoolRect.mem]
      by_cases hA : (rects w).A (natToBits n i.val) = true <;>
        by_cases hB : (rects w).B y₀ = true <;> simp [hA, hB]
    simp_rw [hcast, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hw0 := hT ⟨w.val, by omega⟩
    dsimp only [T] at hw0
    simp only [w.isLt, ↓reduceDIte] at hw0
    have hfac : ∑ i : Fin (2 ^ n),
        v i * ((if (rects w).A (natToBits n i.val) = true then (1 : ℚ) else 0) *
          (if (rects w).B y₀ = true then (1 : ℚ) else 0)) =
        (if (rects w).B y₀ = true then (1 : ℚ) else 0) *
          ∑ i : Fin (2 ^ n), if (rects w).A (natToBits n i.val) = true then v i else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hfac, hw0, mul_zero]
  have hS2 : ∑ i : Fin (2 ^ n), v i * (1 : ℚ) = 0 := by
    have hlast := hT ⟨2 ^ c, Nat.lt_succ_self _⟩
    dsimp only [T] at hlast
    simp only [Nat.lt_irrefl, ↓reduceDIte] at hlast
    simpa using hlast
  have hdiff : ∑ i : Fin (2 ^ n),
      v i * (((Finset.univ.filter fun w : Fin (2 ^ c) =>
        (rects w).mem (natToBits n i.val) y₀ = true).card : ℚ) - 1) = 0 := by
    have heq : ∑ i : Fin (2 ^ n),
        v i * (((Finset.univ.filter fun w : Fin (2 ^ c) =>
          (rects w).mem (natToBits n i.val) y₀ = true).card : ℚ) - 1) =
        (∑ i : Fin (2 ^ n), v i * ((Finset.univ.filter fun w : Fin (2 ^ c) =>
          (rects w).mem (natToBits n i.val) y₀ = true).card : ℚ)) -
        ∑ i : Fin (2 ^ n), v i * (1 : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, hS1, hS2, sub_zero]
  have hsingle : ∑ i : Fin (2 ^ n),
      v i * (((Finset.univ.filter fun w : Fin (2 ^ c) =>
        (rects w).mem (natToBits n i.val) y₀ = true).card : ℚ) - 1) =
      v i₀ * (((Finset.univ.filter fun w : Fin (2 ^ c) =>
        (rects w).mem y₀ y₀ = true).card : ℚ) - 1) := by
    refine Finset.sum_eq_single i₀ (fun i _ hne => ?_) (fun h => absurd (Finset.mem_univ i₀) h)
    have hneq_bits : natToBits n i.val ≠ y₀ := by
      intro heq
      have h1 := congrArg (bitsToNat n) heq
      rw [bitsToNat_natToBits n i.val i.isLt, bitsToNat_natToBits n i₀.val i₀.isLt] at h1
      exact hne (Fin.ext h1)
    have htrue : neqFn n (natToBits n i.val) y₀ = true := decide_eq_true hneq_bits
    have hcard := (hspec (natToBits n i.val) y₀).mp htrue
    rw [hcard]
    norm_num
  rw [hsingle] at hdiff
  have hdiag : (Finset.univ.filter fun w : Fin (2 ^ c) =>
      (rects w).mem y₀ y₀ = true).card ≠ 1 := by
    intro h1
    have hfalse : neqFn n y₀ y₀ = true := (hspec y₀ y₀).mpr h1
    simp [neqFn] at hfalse
  have hnz : ((Finset.univ.filter fun w : Fin (2 ^ c) =>
      (rects w).mem y₀ y₀ = true).card : ℚ) - 1 ≠ 0 := by
    intro h0
    have h1 : ((Finset.univ.filter fun w : Fin (2 ^ c) =>
        (rects w).mem y₀ y₀ = true).card : ℚ) = 1 := sub_eq_zero.mp h0
    exact hdiag (by exact_mod_cast h1)
  rcases mul_eq_zero.mp hdiff with hz | hz
  · exact hi₀ hz
  · exact hnz hz

/-- **Knop `Corollary 4.11` (`RP_op ⊈ US_op`, unconditional):**
`segerlindFamily neqBestFamily ∈ RP_op \ US_op`. -/
theorem rp_op_not_subset_us_op :
    ∃ F : BestPartFamily, InRP_op F ∧ ¬ InUS_op F := by
  refine ⟨segerlindFamily neqBestFamily, segerlind_neq_in_rp_op, ?_⟩
  refine twoParty_segerlind_not_inBestPartClass usMeasure.toLowerBoundCommMeasure
    (P := @HasUSCost) usMeasure_cost_le_iff
    (fun ϕX ϕY hrel _ h => hasUSCost_pullback ϕX ϕY hrel h)
    id neqFn 1 1 1
    (fun s _ => Nat.one_le_two_pow)
    (fun s _ => by dsimp only [id_eq]; have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow; rw [Nat.one_mul, Nat.pow_succ]; omega)
    fun s c hs hc => by
      have h2s : 2 ≤ 2 ^ s := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
      have hlb := neq_us_lb h2s hc
      omega

/-- Canonical `BestPartFamily` wrapper for `ipBool` (matched directly to `hadamardMatrix`). -/
def ipBoolBestFamily : BestPartFamily := twoPartyBestFamily id ipBool

/-- Helper: Boolean expansion of `(a0 ⊕ b0) && (a1 ⊕ b1)` into 4 parity terms. -/
private theorem ipBool_loc_step (init a0 a1 b0 b1 : Bool) :
    (if xor init (xor a0 b0 && xor a1 b1) then 1 else 0) % 2 =
    ((if init then 1 else 0) +
      ((if (a0 && a1) then 1 else 0) +
       ((if (a0 && b1) then 1 else 0) +
        ((if (a1 && b0) then 1 else 0) +
         (if (b0 && b1) then 1 else 0))))) % 2 := by
  cases init <;> cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

/-- Explicit `4w`-rectangle `⊕P` upper bound for `xorCompose (uncurryTwoParty (ipBool w))`
via `(a_i ⊕ b_i) && (a_{w+i} ⊕ b_{w+i}) = (a_i && a_{w+i}) ⊕ (a_i && b_{w+i}) ⊕ (b_i && a_{w+i}) ⊕ (b_i && b_{w+i})`. -/
theorem ipBool_xorCompose_parityP_ub (w : Nat) :
    parityPMeasure.cost (xorCompose (uncurryTwoParty (ipBool w)))
      (stdPartition (w + w) (w + w)) ≤ Nat.clog 2 (4 * w + 1) := by
  rw [parityPMeasure_cost_le_iff]
  let c := Nat.clog 2 (4 * w + 1)
  let rectAt (i : Fin w) (tag : Fin 4) : BoolRect (stdPartition (w + w) (w + w)).AliceInput
      (stdPartition (w + w) (w + w)).BobInput :=
    { A := fun x =>
        let xV := stdPartitionAliceEquiv (w + w) (w + w) x
        if tag = 0 then xV ⟨i.val, by omega⟩ && xV ⟨w + i.val, by omega⟩
        else if tag = 1 then xV ⟨i.val, by omega⟩
        else if tag = 2 then xV ⟨w + i.val, by omega⟩
        else true
      B := fun y =>
        let yV := stdPartitionBobEquiv (w + w) (w + w) y
        if tag = 0 then true
        else if tag = 1 then yV ⟨w + i.val, by omega⟩
        else if tag = 2 then yV ⟨i.val, by omega⟩
        else yV ⟨i.val, by omega⟩ && yV ⟨w + i.val, by omega⟩ }
  let emptyR : BoolRect (stdPartition (w + w) (w + w)).AliceInput
      (stdPartition (w + w) (w + w)).BobInput :=
    { A := fun _ => false, B := fun _ => false }
  let rects : Fin (2 ^ c) → BoolRect (stdPartition (w + w) (w + w)).AliceInput
      (stdPartition (w + w) (w + w)).BobInput := fun idx =>
    let q := idx.val / 4
    let r := idx.val % 4
    if hq : q < w then
      rectAt ⟨q, hq⟩ ⟨r, Nat.mod_lt _ (by decide)⟩
    else emptyR
  have hle_pow : 4 * w + 1 ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) _
  refine ⟨rects, fun x y => ?_⟩
  let xV := stdPartitionAliceEquiv (w + w) (w + w) x
  let yV := stdPartitionBobEquiv (w + w) (w + w) y
  have hmod2_eq : (Finset.univ.filter fun u : Fin (2 ^ c) => (rects u).mem x y = true).card % 2 =
      ((∑ i : Fin w, ∑ tag : Fin 4,
        if (rectAt i tag).mem x y = true then 1 else 0) % 2) := by
    congr 1
    rw [Finset.card_filter]
    let e : (Fin w × Fin 4) ↪ Fin (2 ^ c) := {
      toFun := fun p => ⟨p.1.val * 4 + p.2.val,
        Nat.lt_of_lt_of_le (by have := p.1.isLt; have := p.2.isLt; omega) hle_pow⟩
      inj' := fun p q h => by
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)) }
    have hsum_img : ∑ u : Fin (2 ^ c), (if (rects u).mem x y = true then 1 else 0) =
        ∑ p : Fin w × Fin 4, (if (rects (e p)).mem x y = true then 1 else 0) := by
      have hsub : Finset.univ.map e ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
      · intro u _ hu
        have hnq : ¬ u.val / 4 < w := by
          intro hlt'
          apply hu
          rw [Finset.mem_map]
          refine ⟨(⟨u.val / 4, hlt'⟩, ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩),
            Finset.mem_univ _, ?_⟩
          apply Fin.ext
          change (u.val / 4) * 4 + u.val % 4 = u.val
          have hdm := Nat.div_add_mod u.val 4
          omega
        simp [rects, hnq, emptyR, BoolRect.mem]
    rw [hsum_img, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun tag _ => ?_
    have hdiv : (e (i, tag)).val / 4 = i.val := by
      change (i.val * 4 + tag.val) / 4 = i.val
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 4),
        Nat.div_eq_of_lt tag.isLt, Nat.zero_add]
    have hmod : (e (i, tag)).val % 4 = tag.val := by
      change (i.val * 4 + tag.val) % 4 = tag.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt tag.isLt]
    have hr : rects (e (i, tag)) = rectAt i tag := by
      dsimp only [rects]
      split_ifs with hq
      · congr 1
        · exact Fin.ext hdiv
        · exact Fin.ext hmod
      · exact absurd (hdiv ▸ i.isLt) hq
    rw [hr]
  rw [hmod2_eq]
  have hfold_parity : ∀ (l : List (Fin w)) (init : Bool),
      l.foldl (fun acc i => xor acc
        (xor (xV ⟨i.val, by omega⟩) (yV ⟨i.val, by omega⟩) &&
         xor (xV ⟨w + i.val, by omega⟩) (yV ⟨w + i.val, by omega⟩))) init = true ↔
      ((if init then 1 else 0) +
        (l.map fun i => ∑ tag : Fin 4, if (rectAt i tag).mem x y = true then 1 else 0).sum) % 2 = 1 := by
    intro l
    induction l with
    | nil => intro init; cases init <;> simp
    | cons i ls ih =>
        intro init
        dsimp only [List.foldl_cons]
        rw [List.map_cons, List.sum_cons, ih]
        have hsum4 : ∑ tag : Fin 4, (if (rectAt i tag).mem x y = true then 1 else 0) =
            (if (xV ⟨i.val, by omega⟩ && xV ⟨w + i.val, by omega⟩) then 1 else 0) +
            ((if (xV ⟨i.val, by omega⟩ && yV ⟨w + i.val, by omega⟩) then 1 else 0) +
             ((if (xV ⟨w + i.val, by omega⟩ && yV ⟨i.val, by omega⟩) then 1 else 0) +
              (if (yV ⟨i.val, by omega⟩ && yV ⟨w + i.val, by omega⟩) then 1 else 0))) := by
          rw [Fin.sum_univ_four]
          dsimp only [rectAt, BoolRect.mem, xV, yV]
          simp [Bool.and_true, Bool.true_and, Nat.add_assoc]
        have hloc := ipBool_loc_step init
          (xV ⟨i.val, by omega⟩) (xV ⟨w + i.val, by omega⟩)
          (yV ⟨i.val, by omega⟩) (yV ⟨w + i.val, by omega⟩)
        rw [← hsum4] at hloc
        have heq_mod :
            ((if xor init (xor (xV ⟨i.val, by omega⟩) (yV ⟨i.val, by omega⟩) &&
                xor (xV ⟨w + i.val, by omega⟩) (yV ⟨w + i.val, by omega⟩)) then 1 else 0) +
              (ls.map fun j => ∑ tag : Fin 4, if (rectAt j tag).mem x y = true then 1 else 0).sum) % 2 =
            ((if init then 1 else 0) +
              ((∑ tag : Fin 4, if (rectAt i tag).mem x y = true then 1 else 0) +
              (ls.map fun j => ∑ tag : Fin 4, if (rectAt j tag).mem x y = true then 1 else 0).sum)) % 2 := by
          rw [Nat.add_mod, hloc, ← Nat.add_mod, Nat.add_assoc]
        rw [heq_mod]
  have heval_eq : evalUnderPartition (xorCompose (uncurryTwoParty (ipBool w)))
      (stdPartition (w + w) (w + w)) x y =
      (List.finRange w).foldl (fun acc i => xor acc
        (xor (xV ⟨i.val, by omega⟩) (yV ⟨i.val, by omega⟩) &&
         xor (xV ⟨w + i.val, by omega⟩) (yV ⟨w + i.val, by omega⟩))) false := by
    dsimp only [xorCompose]
    rw [evalUnderPartition_uncurryTwoParty]
    rfl
  have hsum_list : (∑ i : Fin w, ∑ tag : Fin 4, if (rectAt i tag).mem x y = true then 1 else 0) =
      ((List.finRange w).map fun i => ∑ tag : Fin 4, if (rectAt i tag).mem x y = true then 1 else 0).sum := by
    rw [← Fin.sum_univ_def]
  rw [heval_eq, hfold_parity (List.finRange w) false]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsum_list]

/-- **Knop `Theorem 4.16` (`UPP(HAD_n) ≥ n / 2`):**
Any private-coin `UPP` protocol for `ipBool n` under `stdPartition n n` has cost at least `n / 2`. -/
theorem ipBool_upp_lb (n : Nat) :
    n / 2 ≤ uppMeasure.cost (uncurryTwoParty (ipBool n)) (stdPartition n n) := by
  have hstd := twoParty_cost_le_of_stdPartition (μ := uppMeasure.toLowerBoundCommMeasure)
    (P := @HasUPPCost) uppMeasure_cost_le_iff
    (fun ϕX ϕY hrel _ h => hasUPPCost_pullback ϕX ϕY hrel h)
    (ipBool n) (le_rfl : uppMeasure.cost (uncurryTwoParty (ipBool n)) (stdPartition n n) ≤ _)
  obtain ⟨P, hP, hcost⟩ := hstd
  have hsr := paturi_simon_signRank_le_two_pow_upp (ipBool n) P hP
  have hhad := (hadamard_ip_signRank_lb n).2
  have hmat : hadamardMatrix n = sgnMatrix (ipBool n) := rfl
  rw [hmat] at hhad
  have hpow : 2 ^ (n / 2) ≤ 2 ^ uppMeasure.cost (uncurryTwoParty (ipBool n)) (stdPartition n n) :=
    hhad.trans (hsr.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hcost))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-- **Knop `Corollary 4.17` (`⊕P_op ⊈ UPP_op`, unconditional):**
`segerlindFamily ipBoolBestFamily ∈ ⊕P_op \ UPP_op`. -/
theorem parityP_op_not_subset_upp_op :
    ∃ F : BestPartFamily, InParityP_op F ∧ ¬ InUPP_op F := by
  have hin : InParityP_op (segerlindFamily ipBoolBestFamily) := by
    refine segerlindFamily_inBestPartClass_of_xorCompose parityPMeasure parityPMeasure_supportsPullback
      ipBoolBestFamily (fun w => Nat.clog 2 (4 * w + 1))
      (polylogCost_clog4 fun w => by dsimp [ipBoolBestFamily, twoPartyBestFamily]; omega)
      fun w => ipBool_xorCompose_parityP_ub w
  refine ⟨segerlindFamily ipBoolBestFamily, hin, ?_⟩
  refine twoParty_segerlind_not_inBestPartClass uppMeasure.toLowerBoundCommMeasure
    (P := @HasUPPCost) uppMeasure_cost_le_iff
    (fun ϕX ϕY hrel _ h => hasUPPCost_pullback ϕX ϕY hrel h)
    id ipBool 1 1 2
    (fun s _ => Nat.one_le_two_pow)
    (fun s _ => by dsimp only [id_eq]; have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow; rw [Nat.one_mul, Nat.pow_succ]; omega)
    fun s c _ hc => by
      obtain ⟨P, hP, hcost⟩ := hc
      have hsr := paturi_simon_signRank_le_two_pow_upp (ipBool (2 ^ s)) P hP
      have hhad := (hadamard_ip_signRank_lb (2 ^ s)).2
      have hmat : hadamardMatrix (2 ^ s) = sgnMatrix (ipBool (2 ^ s)) := rfl
      rw [hmat] at hhad
      have hpow : 2 ^ (2 ^ s / 2) ≤ 2 ^ c :=
        hhad.trans (hsr.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hcost))
      have hdiv := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
      omega

/-- Helper: strict upper bound `∑ j : Fin b, (if f j then 2 ^ j.val else 0) < 2 ^ b`. -/
theorem sum_ite_two_pow_lt (b : Nat) (f : Fin b → Bool) :
    (∑ j : Fin b, if f j then 2 ^ j.val else 0) < 2 ^ b := by
  have hle : (∑ j : Fin b, if f j then 2 ^ j.val else 0) ≤ ∑ j : Fin b, 2 ^ j.val :=
    Finset.sum_le_sum fun j _ => by cases f j <;> simp
  have hgeom : ∀ k : Nat, (∑ j : Fin k, 2 ^ j.val) + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.pow_succ]
        simp only [Fin.val_castSucc]
        omega
  have := hgeom b
  omega

/-- Helper: reconstruct natural number `< 2 ^ b` from its `b` low binary bits via `testBit`. -/
theorem sum_fin_testBit_eq : ∀ (b v : Nat), v < 2 ^ b →
    (∑ j : Fin b, if v.testBit j.val then 2 ^ j.val else 0) = v := by
  intro b
  induction b with
  | zero => intro v hv; simp at hv; simp [hv]
  | succ b ih =>
      intro v hv
      rw [Fin.sum_univ_succ]
      have hsub : v / 2 < 2 ^ b := by
        rw [Nat.pow_succ, Nat.mul_comm] at hv
        exact Nat.div_lt_of_lt_mul hv
      have hshift : (∑ j : Fin b, if v.testBit j.succ.val then 2 ^ j.succ.val else 0) =
          2 * ∑ j : Fin b, if (v / 2).testBit j.val then 2 ^ j.val else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have htb : v.testBit (j.val + 1) = (v / 2).testBit j.val := by
          rw [Nat.testBit_succ]
        rw [Fin.val_succ, htb, Nat.pow_succ, Nat.mul_comm (2 ^ j.val) 2]
        split_ifs <;> ring
      rw [hshift, ih (v / 2) hsub]
      have hv0 : (if v.testBit (0 : Fin (b + 1)).val then 2 ^ (0 : Fin (b + 1)).val else 0) = v % 2 := by
        simp only [Fin.val_zero, Nat.testBit_zero, pow_zero]
        rcases Nat.mod_two_eq_zero_or_one v with hm | hm <;> simp [hm]
      rw [hv0]
      omega

/-- Index bound helper for `(p.val * L + off) < m * (4 * m^2) * L` whenever `off < L`. -/
private theorem rs10_block_idx_lt {m L off : Nat} (p : Fin (m * (4 * m ^ 2))) (hoff : off < L) :
    p.val * L + off < m * (4 * m ^ 2) * L := by
  have hp1 : p.val + 1 ≤ m * (4 * m ^ 2) := p.isLt
  have h1 : p.val * L + off < (p.val + 1) * L := by
    calc p.val * L + off < p.val * L + L := Nat.add_lt_add_left hoff _
      _ = (p.val + 1) * L := by ring
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right L hp1)

/-- Exact bit-level decoder `rs10DecodedFn m` on `Fin (rs10InputBits m) → Bool`: decodes `(V_p, w_p)`
from each `65553`-bit block `p` of `z` and computes `mpBool m (fun p => xor (x_p(V_p)) w_p)`. -/
def rs10DecodedFn (m : Nat) (z : Fin (rs10InputBits m) → Bool) : Bool :=
  let b := rs10BlockBits
  let L := 2 ^ b + b + 1
  mpBool m fun p : Fin (m * (4 * m ^ 2)) =>
    let vVal := ∑ j : Fin b,
      if z ⟨p.val * L + 2 ^ b + j.val, by
        rw [Nat.add_assoc]
        exact rs10_block_idx_lt p (by have := j.isLt; dsimp [L]; omega)⟩
      then 2 ^ j.val else 0
    have hv : vVal < 2 ^ b := sum_ite_two_pow_lt b _
    let xBit := z ⟨p.val * L + vVal, rs10_block_idx_lt p (by dsimp [L]; omega)⟩
    let wBit := z ⟨p.val * L + 2 ^ b + b, by
      rw [Nat.add_assoc]
      exact rs10_block_idx_lt p (by dsimp [L]; omega)⟩
    xor xBit wBit

/-- Canonical `BestPartFamily` wrapper for `rs10DecodedFn`. -/
def rs10DecodedBestFamily : BestPartFamily where
  numVars m := rs10InputBits m
  fn m := rs10DecodedFn m

/-- Alice/Bob variable partition of `rs10InputBits m` matching `pmEncodeVec`: Alice owns all row-table
bits (`isRS10RowBit = true`), Bob owns all pointer/mask bits (`isRS10RowBit = false`). -/
def rs10RowColPartition (m : Nat) : VarPartition (rs10InputBits m) where
  side idx := !isRS10RowBit m rs10BlockBits idx

/-- `rs10DecodedFn m (pmEncodeVec m rs10BlockBits x vw) = rs10AC0Fn m x vw` identically. -/
theorem rs10DecodedFn_pmEncodeVec (m : Nat) (x : RS10Row m) (vw : RS10Col m) :
    rs10DecodedFn m (pmEncodeVec m rs10BlockBits x vw) = rs10AC0Fn m x vw := by
  let x' : SherstovPatternMatrixSpectrumCore.PMRow (m * (4 * m ^ 2)) (2 ^ rs10BlockBits) := x
  let vw' : SherstovPatternMatrixSpectrumCore.PMCol (m * (4 * m ^ 2)) (2 ^ rs10BlockBits) := vw
  change rs10DecodedFn m (pmEncodeVec m rs10BlockBits x' vw') =
    mpBool m (SherstovPatternMatrixSpectrumCore.pmExtract x' vw')
  dsimp only [rs10DecodedFn]
  refine congrArg (mpBool m) (funext fun p => ?_)
  let b := rs10BlockBits
  let L := 2 ^ b + b + 1
  have hL : 0 < L := by positivity
  have hcongr : ∀ j : Fin b,
      pmEncodeVec m b x' vw' ⟨p.val * L + 2 ^ b + j.val, by
        rw [Nat.add_assoc]
        exact rs10_block_idx_lt p (by have := j.isLt; dsimp [L]; omega)⟩ =
      (vw'.1 p).val.testBit j.val := by
    intro j
    dsimp only [pmEncodeVec]
    have hj := j.isLt
    have hdiv : (p.val * L + 2 ^ b + j.val) / L = p.val := by
      rw [show p.val * L + 2 ^ b + j.val = (2 ^ b + j.val) + p.val * L by ring,
        Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by dsimp [L]; omega), Nat.zero_add]
    have hmod : (p.val * L + 2 ^ b + j.val) % L = 2 ^ b + j.val := by
      rw [show p.val * L + 2 ^ b + j.val = (2 ^ b + j.val) + p.val * L by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
    have h1 : ¬ (p.val * L + 2 ^ b + j.val) % (2 ^ b + b + 1) < 2 ^ b := by
      change ¬ (p.val * L + 2 ^ b + j.val) % L < 2 ^ b; rw [hmod]; omega
    have h2 : (p.val * L + 2 ^ b + j.val) % (2 ^ b + b + 1) < 2 ^ b + b := by
      change (p.val * L + 2 ^ b + j.val) % L < 2 ^ b + b; rw [hmod]; omega
    split_ifs
    have hpi : (⟨(p.val * L + 2 ^ b + j.val) / (2 ^ b + b + 1),
        Nat.div_lt_of_lt_mul (Nat.mul_comm _ (2 ^ b + b + 1) ▸ (by
          rw [Nat.add_assoc]; exact rs10_block_idx_lt p (by dsimp [L]; omega)))⟩ :
        Fin (m * (4 * m ^ 2))) = p := Fin.ext hdiv
    have hmod' : (p.val * L + 2 ^ b + j.val) % (2 ^ b + b + 1) = 2 ^ b + j.val := hmod
    rw [hpi, hmod', Nat.add_sub_cancel_left]
  have hv_eq : (∑ j : Fin b,
      if pmEncodeVec m b x' vw' ⟨p.val * L + 2 ^ b + j.val, by
        rw [Nat.add_assoc]
        exact rs10_block_idx_lt p (by have := j.isLt; dsimp [L]; omega)⟩ then 2 ^ j.val else 0) =
      (vw'.1 p).val := by
    have hcong : ∀ j : Fin b,
        (if pmEncodeVec m b x' vw' ⟨p.val * L + 2 ^ b + j.val, by
          rw [Nat.add_assoc]
          exact rs10_block_idx_lt p (by have := j.isLt; dsimp [L]; omega)⟩
        then 2 ^ j.val else 0) =
        (if (vw'.1 p).val.testBit j.val then 2 ^ j.val else 0) := by
      intro j
      exact congrArg (fun c => if c then 2 ^ j.val else 0) (hcongr j)
    rw [Finset.sum_congr rfl fun j _ => hcong j]
    exact sum_fin_testBit_eq b (vw'.1 p).val (vw'.1 p).isLt
  have hx_eq : pmEncodeVec m b x' vw' ⟨p.val * L + (vw'.1 p).val,
      rs10_block_idx_lt p (by have := (vw'.1 p).isLt; dsimp [L, b]; omega)⟩ =
      x' p (vw'.1 p) := by
    dsimp only [pmEncodeVec]
    have hv' : (vw'.1 p).val < 2 ^ b := (vw'.1 p).isLt
    have hdiv : (p.val * L + (vw'.1 p).val) / L = p.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL,
        Nat.div_eq_of_lt (by dsimp [L]; omega), Nat.zero_add]
    have hmod : (p.val * L + (vw'.1 p).val) % L = (vw'.1 p).val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
    have h1 : (p.val * L + (vw'.1 p).val) % L < 2 ^ b := by rw [hmod]; exact hv'
    split_ifs with ha
    · have hpi : (⟨(p.val * L + (vw'.1 p).val) / L,
          Nat.div_lt_of_lt_mul (Nat.mul_comm _ L ▸
            rs10_block_idx_lt p (by dsimp [L]; omega))⟩ : Fin (m * (4 * m ^ 2))) = p := Fin.ext hdiv
      have hvi : (⟨(p.val * L + (vw'.1 p).val) % L, ha⟩ : Fin (2 ^ b)) = vw'.1 p := Fin.ext hmod
      rw [hpi, hvi]
    · exact absurd h1 ha
  have hw_eq : pmEncodeVec m b x' vw' ⟨p.val * L + 2 ^ b + b, by
      rw [Nat.add_assoc]; exact rs10_block_idx_lt p (by dsimp [L]; omega)⟩ = vw'.2 p := by
    dsimp only [pmEncodeVec]
    have hdiv : (p.val * L + 2 ^ b + b) / L = p.val := by
      rw [show p.val * L + 2 ^ b + b = (2 ^ b + b) + p.val * L by ring,
        Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by dsimp [L]; omega), Nat.zero_add]
    have hmod : (p.val * L + 2 ^ b + b) % L = 2 ^ b + b := by
      rw [show p.val * L + 2 ^ b + b = (2 ^ b + b) + p.val * L by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
    have h1 : ¬ (p.val * L + 2 ^ b + b) % (2 ^ b + b + 1) < 2 ^ b := by
      change ¬ (p.val * L + 2 ^ b + b) % L < 2 ^ b; rw [hmod]; omega
    have h2 : ¬ (p.val * L + 2 ^ b + b) % (2 ^ b + b + 1) < 2 ^ b + b := by
      change ¬ (p.val * L + 2 ^ b + b) % L < 2 ^ b + b; rw [hmod]; omega
    split_ifs
    have hpi : (⟨(p.val * L + 2 ^ b + b) / (2 ^ b + b + 1),
        Nat.div_lt_of_lt_mul (Nat.mul_comm _ (2 ^ b + b + 1) ▸ (by
          rw [Nat.add_assoc]; exact rs10_block_idx_lt p (by dsimp [L]; omega)))⟩ :
        Fin (m * (4 * m ^ 2))) = p := Fin.ext hdiv
    rw [hpi]
  let vVal := ∑ j : Fin b,
    if pmEncodeVec m b x' vw' ⟨p.val * L + 2 ^ b + j.val, by
      rw [Nat.add_assoc]
      exact rs10_block_idx_lt p (by have := j.isLt; dsimp [L]; omega)⟩
    then 2 ^ j.val else 0
  have hv_lt : vVal < 2 ^ b := sum_ite_two_pow_lt b _
  have hx_eq' : pmEncodeVec m b x' vw' ⟨p.val * L + vVal,
      rs10_block_idx_lt p (by dsimp [L]; omega)⟩ = x' p (vw'.1 p) := by
    calc
      pmEncodeVec m b x' vw' ⟨p.val * L + vVal, rs10_block_idx_lt p (by dsimp [L]; omega)⟩
          = pmEncodeVec m b x' vw' ⟨p.val * L + (vw'.1 p).val,
              rs10_block_idx_lt p (by have := (vw'.1 p).isLt; dsimp [L, b]; omega)⟩ :=
            congrArg (pmEncodeVec m b x' vw') (Fin.ext (congrArg (p.val * L + ·) hv_eq))
      _ = x' p (vw'.1 p) := hx_eq
  change xor (pmEncodeVec m b x' vw' ⟨p.val * L + vVal,
      rs10_block_idx_lt p (by dsimp [L]; omega)⟩)
    (pmEncodeVec m b x' vw' ⟨p.val * L + 2 ^ b + b, by
      rw [Nat.add_assoc]; exact rs10_block_idx_lt p (by dsimp [L]; omega)⟩) =
    xor (x' p (vw'.1 p)) (vw'.2 p)
  rw [hx_eq', hw_eq]

/-- **Knop `Theorem 4.18` (`UPP` Linear Lower Bound on `rs10DecodedFn m`):**
For `m ≥ 8`, `uppMeasure.cost (rs10DecodedFn m) (rs10RowColPartition m) ≥ m / 4`. -/
theorem rs10Decoded_upp_lb {m : Nat} (hm : 8 ≤ m) :
    m / 4 ≤ uppMeasure.cost (rs10DecodedFn m) (rs10RowColPartition m) := by
  let part := rs10RowColPartition m
  let ϕX : RS10Row m → part.AliceInput := fun x ⟨idx, _⟩ =>
    rs10RowBitVal m rs10BlockBits x idx
  let ϕY : RS10Col m → part.BobInput := fun vw ⟨idx, _⟩ =>
    rs10ColBitVal m rs10BlockBits vw idx
  have hrel : ∀ (x : RS10Row m) (vw : RS10Col m),
      rs10AC0Fn m x vw = evalUnderPartition (rs10DecodedFn m) part (ϕX x) (ϕY vw) := by
    intro x vw
    rw [← rs10DecodedFn_pmEncodeVec]
    dsimp only [evalUnderPartition]
    refine congrArg (rs10DecodedFn m) (funext fun idx => ?_)
    rw [pmEncodeVec_eq_row_or_col m rs10BlockBits x vw idx]
    cases hrow : isRS10RowBit m rs10BlockBits idx <;>
      simp [part, rs10RowColPartition, VarPartition.combine, hrow, ϕX, ϕY]
  have hupp := (uppMeasure_cost_le_iff (rs10DecodedFn m) part
    (uppMeasure.cost (rs10DecodedFn m) part)).mp le_rfl
  obtain ⟨P, hP, hcost⟩ := hasUPPCost_pullback ϕX ϕY hrel hupp
  exact (rs10_ac0_upp_linear_in_m hm P hP).trans hcost

/-- Helper protocol: Alice sends `b` Boolean bits `(msg x : Fin b → Bool)` to Bob, then runs `cont`. -/
def sendAliceBits {X Y α : Type} :
    (b : Nat) → (X → Fin b → Bool) → ((Fin b → Bool) → DetCommProtocol X Y α) →
      DetCommProtocol X Y α
  | 0, _, cont => cont (fun j => Fin.elim0 j)
  | b + 1, msg, cont =>
      .alice (fun x => msg x 0)
        (sendAliceBits b (fun x j => msg x j.succ) fun rest =>
          cont (Fin.cases false rest))
        (sendAliceBits b (fun x j => msg x j.succ) fun rest =>
          cont (Fin.cases true rest))

/-- Exact `ccCost` bound for `sendAliceBits`. -/
theorem sendAliceBits_ccCost {X Y α : Type} (b : Nat) (msg : X → Fin b → Bool)
    (cont : (Fin b → Bool) → DetCommProtocol X Y α) (C : Nat)
    (hC : ∀ v, (cont v).ccCost ≤ C) :
    (sendAliceBits b msg cont).ccCost ≤ b + C := by
  induction b with
  | zero => simpa [sendAliceBits] using hC _
  | succ b ih =>
      dsimp only [sendAliceBits, DetCommProtocol.ccCost]
      have hl := ih (fun x j => msg x j.succ) (fun rest => cont (Fin.cases false rest))
        fun v => hC _
      have hr := ih (fun x j => msg x j.succ) (fun rest => cont (Fin.cases true rest))
        fun v => hC _
      omega

/-- Exact evaluation of `sendAliceBits`. -/
theorem sendAliceBits_eval {X Y α : Type} (b : Nat) (msg : X → Fin b → Bool)
    (cont : (Fin b → Bool) → DetCommProtocol X Y α) (x : X) (y : Y) :
    (sendAliceBits b msg cont).eval x y = (cont (msg x)).eval x y := by
  induction b with
  | zero =>
      dsimp only [sendAliceBits]
      congr 2; funext j; exact Fin.elim0 j
  | succ b ih =>
      dsimp only [sendAliceBits, DetCommProtocol.eval]
      by_cases h0 : msg x 0 = true
      · simp only [h0, ↓reduceIte]
        rw [ih]
        congr 2; funext j; refine Fin.cases h0.symm (fun _ => rfl) j
      · have h0' : msg x 0 = false := Bool.eq_false_iff.mpr h0
        simp only [h0', Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        congr 2; funext j; refine Fin.cases h0'.symm (fun _ => rfl) j

/-- Helper protocol: Bob sends `b` Boolean bits `(msg y : Fin b → Bool)` to Alice, then runs `cont`. -/
def sendBobBits {X Y α : Type} :
    (b : Nat) → (Y → Fin b → Bool) → ((Fin b → Bool) → DetCommProtocol X Y α) →
      DetCommProtocol X Y α
  | 0, _, cont => cont (fun j => Fin.elim0 j)
  | b + 1, msg, cont =>
      .bob (fun y => msg y 0)
        (sendBobBits b (fun y j => msg y j.succ) fun rest =>
          cont (Fin.cases false rest))
        (sendBobBits b (fun y j => msg y j.succ) fun rest =>
          cont (Fin.cases true rest))

/-- Exact `ccCost` bound for `sendBobBits`. -/
theorem sendBobBits_ccCost {X Y α : Type} (b : Nat) (msg : Y → Fin b → Bool)
    (cont : (Fin b → Bool) → DetCommProtocol X Y α) (C : Nat)
    (hC : ∀ v, (cont v).ccCost ≤ C) :
    (sendBobBits b msg cont).ccCost ≤ b + C := by
  induction b with
  | zero => simpa [sendBobBits] using hC _
  | succ b ih =>
      dsimp only [sendBobBits, DetCommProtocol.ccCost]
      have hl := ih (fun y j => msg y j.succ) (fun rest => cont (Fin.cases false rest))
        fun v => hC _
      have hr := ih (fun y j => msg y j.succ) (fun rest => cont (Fin.cases true rest))
        fun v => hC _
      omega

/-- Exact evaluation of `sendBobBits`. -/
theorem sendBobBits_eval {X Y α : Type} (b : Nat) (msg : Y → Fin b → Bool)
    (cont : (Fin b → Bool) → DetCommProtocol X Y α) (x : X) (y : Y) :
    (sendBobBits b msg cont).eval x y = (cont (msg y)).eval x y := by
  induction b with
  | zero =>
      dsimp only [sendBobBits]
      congr 2; funext j; exact Fin.elim0 j
  | succ b ih =>
      dsimp only [sendBobBits, DetCommProtocol.eval]
      by_cases h0 : msg y 0 = true
      · simp only [h0, ↓reduceIte]
        rw [ih]
        congr 2; funext j; refine Fin.cases h0.symm (fun _ => rfl) j
      · have h0' : msg y 0 = false := Bool.eq_false_iff.mpr h0
        simp only [h0', Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        congr 2; funext j; refine Fin.cases h0'.symm (fun _ => rfl) j

/-- Constant `34`-bit deterministic protocol computing block `p` of `xorCompose (rs10DecodedFn m)`
under `stdPartition (rs10InputBits m) (rs10InputBits m)`. -/
def rs10XorBlockProtocol (m : Nat) (p : Fin (m * (4 * m ^ 2))) :
    DetCommProtocol (stdPartition (rs10InputBits m) (rs10InputBits m)).AliceInput
      (stdPartition (rs10InputBits m) (rs10InputBits m)).BobInput Bool :=
  let b := rs10BlockBits
  let L := 2 ^ b + b + 1
  let N := rs10InputBits m
  let aliceMsg (x : (stdPartition N N).AliceInput) (j : Fin b) : Bool :=
    stdPartitionAliceEquiv N N x ⟨p.val * L + 2 ^ b + j.val, by
      rw [Nat.add_assoc]
      exact rs10_block_idx_lt p (by have := j.isLt; dsimp [L]; omega)⟩
  let bobVBits (y : (stdPartition N N).BobInput) (j : Fin b) : Bool :=
    stdPartitionBobEquiv N N y ⟨p.val * L + 2 ^ b + j.val, by
      rw [Nat.add_assoc]
      exact rs10_block_idx_lt p (by have := j.isLt; dsimp [L]; omega)⟩
  sendAliceBits b aliceMsg fun vA =>
    sendBobBits b bobVBits fun vB =>
      let vVal := ∑ j : Fin b, if xor (vA j) (vB j) then 2 ^ j.val else 0
      have hv : vVal < 2 ^ b := sum_ite_two_pow_lt b _
      let bobParityBit (y : (stdPartition N N).BobInput) : Bool :=
        let yV := stdPartitionBobEquiv N N y
        xor (yV ⟨p.val * L + vVal, rs10_block_idx_lt p (by dsimp [L]; omega)⟩)
          (yV ⟨p.val * L + 2 ^ b + b, by
            rw [Nat.add_assoc]
            exact rs10_block_idx_lt p (by dsimp [L]; omega)⟩)
      let aliceParityBit (x : (stdPartition N N).AliceInput) : Bool :=
        let xV := stdPartitionAliceEquiv N N x
        xor (xV ⟨p.val * L + vVal, rs10_block_idx_lt p (by dsimp [L]; omega)⟩)
          (xV ⟨p.val * L + 2 ^ b + b, by
            rw [Nat.add_assoc]
            exact rs10_block_idx_lt p (by dsimp [L]; omega)⟩)
      .bob bobParityBit
        (.alice aliceParityBit (.leaf false) (.leaf true))
        (.alice aliceParityBit (.leaf true) (.leaf false))

/-- `rs10XorBlockProtocol m p` costs at most `34` bits (`16 + 16 + 2 = 34`, constant in `m`). -/
theorem rs10XorBlockProtocol_ccCost (m : Nat) (p : Fin (m * (4 * m ^ 2))) :
    (rs10XorBlockProtocol m p).ccCost ≤ 34 := by
  dsimp only [rs10XorBlockProtocol]
  refine (sendAliceBits_ccCost _ _ _ 18 fun _ => ?_).trans (by decide)
  refine (sendBobBits_ccCost _ _ _ 2 fun _ => ?_).trans (by decide)
  dsimp only [DetCommProtocol.ccCost]
  decide

/-- Helper: Boolean equivalence of the 2-bit XOR leaf gadget with `xor a b`. -/
private theorem rs10_leaf_xor_eq (a b : Bool) :
    (if b = true then (if a = true then false else true)
     else (if a = true then true else false)) = xor a b := by
  cases a <;> cases b <;> decide

/-- Helper: four-input Boolean XOR commutativity/reassociation `((a ⊕ c) ⊕ (b ⊕ d)) = ((a ⊕ b) ⊕ (c ⊕ d))`. -/
private theorem rs10_xor_swap4 (a c b d : Bool) :
    xor (xor a c) (xor b d) = xor (xor a b) (xor c d) := by
  cases a <;> cases c <;> cases b <;> cases d <;> decide

/-- Exact evaluation of `rs10XorBlockProtocol m p` as the decoded block `p` of `xorCompose`. -/
theorem rs10XorBlockProtocol_eval (m : Nat) (p : Fin (m * (4 * m ^ 2)))
    (x : (stdPartition (rs10InputBits m) (rs10InputBits m)).AliceInput)
    (y : (stdPartition (rs10InputBits m) (rs10InputBits m)).BobInput) :
    (rs10XorBlockProtocol m p).eval x y =
    (let N := rs10InputBits m
     let z : Fin N → Bool := fun r =>
       xor (stdPartitionAliceEquiv N N x r) (stdPartitionBobEquiv N N y r)
     let b := rs10BlockBits
     let L := 2 ^ b + b + 1
     let vVal := ∑ j : Fin b, if z ⟨p.val * L + 2 ^ b + j.val, by
       rw [Nat.add_assoc]; exact rs10_block_idx_lt p (by have := j.isLt; dsimp [L]; omega)⟩
       then 2 ^ j.val else 0
     have hv : vVal < 2 ^ b := sum_ite_two_pow_lt b _
     xor (z ⟨p.val * L + vVal, rs10_block_idx_lt p (by dsimp [L]; omega)⟩)
       (z ⟨p.val * L + 2 ^ b + b, by
         rw [Nat.add_assoc]; exact rs10_block_idx_lt p (by dsimp [L]; omega)⟩)) := by
  dsimp only [rs10XorBlockProtocol]
  rw [sendAliceBits_eval, sendBobBits_eval]
  dsimp only [DetCommProtocol.eval]
  rw [rs10_leaf_xor_eq]
  exact rs10_xor_swap4 _ _ _ _

/-- Exact `Π₂P` upper bound (`O(log m)`) for `xorCompose (rs10DecodedFn m)`. -/
theorem rs10Decoded_xorCompose_pi2_ub (m : Nat) :
    pi2Measure.cost (xorCompose (rs10DecodedFn m))
      (stdPartition (rs10InputBits m) (rs10InputBits m)) ≤
      max 34 (max (Nat.clog 2 (max m 1)) (Nat.clog 2 (max (4 * m ^ 2) 1))) := by
  rw [pi2Measure_cost_le_iff]
  let N := rs10InputBits m
  let K := max 34 (max (Nat.clog 2 (max m 1)) (Nat.clog 2 (max (4 * m ^ 2) 1)))
  have hm_le : m ≤ 2 ^ K := by
    calc m ≤ max m 1 := le_max_left _ _
      _ ≤ 2 ^ Nat.clog 2 (max m 1) := Nat.le_pow_clog (by decide : 1 < 2) _
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          ((le_max_left _ _).trans (le_max_right 34 _))
  have hm2_le : 4 * m ^ 2 ≤ 2 ^ K := by
    calc 4 * m ^ 2 ≤ max (4 * m ^ 2) 1 := le_max_left _ _
      _ ≤ 2 ^ Nat.clog 2 (max (4 * m ^ 2) 1) := Nat.le_pow_clog (by decide : 1 < 2) _
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          ((le_max_right _ _).trans (le_max_right 34 _))
  let prot : Fin (2 ^ K) → Fin (2 ^ K) →
      DetCommProtocol (stdPartition N N).AliceInput (stdPartition N N).BobInput Bool :=
    fun u v =>
      if hu : u.val < m then
        if hv : v.val < 4 * m ^ 2 then
          rs10XorBlockProtocol m ⟨u.val * (4 * m ^ 2) + v.val, by
            calc u.val * (4 * m ^ 2) + v.val < u.val * (4 * m ^ 2) + 4 * m ^ 2 := by omega
              _ = (u.val + 1) * (4 * m ^ 2) := (Nat.succ_mul _ _).symm
              _ ≤ m * (4 * m ^ 2) := Nat.mul_le_mul_right _ hu⟩
        else .leaf false
      else .leaf true
  refine ⟨prot, fun u v => ?_, fun x y => ?_⟩
  · dsimp only [prot]
    split_ifs
    · exact (rs10XorBlockProtocol_ccCost m _).trans (le_max_left 34 _)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · dsimp only [xorCompose]
    rw [evalUnderPartition_uncurryTwoParty]
    dsimp only [uncurryTwoParty, rs10DecodedFn, mpBool]
    simp only [decide_eq_true_eq]
    constructor
    · intro hall u
      by_cases hu : u.val < m
      · obtain ⟨j, hj⟩ := hall ⟨u.val, hu⟩
        refine ⟨⟨j.val, j.isLt.trans_le hm2_le⟩, ?_⟩
        dsimp only [prot]
        simp only [hu, j.isLt, ↓reduceDIte]
        rw [rs10XorBlockProtocol_eval]
        exact hj
      · refine ⟨⟨0, Nat.one_le_two_pow⟩, ?_⟩
        simp [prot, hu, DetCommProtocol.eval]
    · intro hall i
      obtain ⟨v, hv⟩ := hall ⟨i.val, i.isLt.trans_le hm_le⟩
      dsimp only [prot] at hv
      simp only [i.isLt, ↓reduceDIte] at hv
      by_cases hvm : v.val < 4 * m ^ 2
      · simp only [hvm, ↓reduceDIte] at hv
        refine ⟨⟨v.val, hvm⟩, ?_⟩
        rw [rs10XorBlockProtocol_eval] at hv
        exact hv
      · simp [hvm, DetCommProtocol.eval] at hv

/-- **Knop `Corollary 4.19` (`Π₂P_op ⊈ UPP_op`, unconditional):**
`segerlindFamily rs10DecodedBestFamily ∈ Π₂P_op \ UPP_op`. -/
theorem pi2_op_not_subset_upp_op :
    ∃ F : BestPartFamily, InPi2_op F ∧ ¬ InUPP_op F := by
  have hin : InPi2_op (segerlindFamily rs10DecodedBestFamily) := by
    refine segerlindFamily_inBestPartClass_of_xorCompose pi2Measure pi2Measure_supportsPullback
      rs10DecodedBestFamily
      (fun m => max 34 (max (Nat.clog 2 (max m 1)) (Nat.clog 2 (max (4 * m ^ 2) 1))))
      ?_ fun m => rs10Decoded_xorCompose_pi2_ub m
    refine polylogCost_of_le (fun m => ?_) (polylogCost_add
      (polylogCost_const _ 34) (polylogCost_add (polylogCost_log _) (polylogCost_log _)))
    have hm1 : max m 1 ≤ rs10DecodedBestFamily.numVars m + 2 := by
      dsimp only [rs10DecodedBestFamily]
      rw [rs10InputBits_eq]
      by_cases h0 : m = 0
      · simp [h0]
      · have h1 : 1 ≤ m := Nat.pos_of_ne_zero h0
        have h3 : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
        have hmul : m ≤ 262212 * m ^ 3 := by nlinarith
        have hm_max : max m 1 = m := max_eq_left h1
        rw [hm_max]; omega
    have hm2 : max (4 * m ^ 2) 1 ≤ rs10DecodedBestFamily.numVars m + 2 := by
      dsimp only [rs10DecodedBestFamily]
      rw [rs10InputBits_eq]
      by_cases h0 : m = 0
      · simp [h0]
      · have h1 : 1 ≤ m := Nat.pos_of_ne_zero h0
        have hmul : 4 * m ^ 2 ≤ 262212 * m ^ 3 := by nlinarith
        have h1le : 1 ≤ 4 * m ^ 2 := by nlinarith
        rw [max_eq_left h1le]; omega
    have hlog1 : Nat.clog 2 (max m 1) ≤ Nat.log 2 (rs10DecodedBestFamily.numVars m + 2) + 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
        (hm1.trans (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)))
    have hlog2 : Nat.clog 2 (max (4 * m ^ 2) 1) ≤
        Nat.log 2 (rs10DecodedBestFamily.numVars m + 2) + 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
        (hm2.trans (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)))
    omega
  refine ⟨segerlindFamily rs10DecodedBestFamily, hin, ?_⟩
  refine bestPart_not_in_of_linear_lb uppMeasure.toLowerBoundCommMeasure
    (segerlindFamily rs10DecodedBestFamily) 6 46 4 ?_ fun s _ => ?_
  · refine segerlindFamily_numVars_le (A := 3) (B := 19) fun s _ => ?_
    dsimp only [rs10DecodedBestFamily]
    rw [rs10InputBits_eq]
    have h262 : 262212 ≤ 2 ^ 19 := by decide
    have hpow : (2 ^ s) ^ 3 = 2 ^ (3 * s) := by rw [← Nat.pow_mul]; ring
    calc
      262212 * (2 ^ s) ^ 3 ≤ 2 ^ 19 * 2 ^ (3 * s) := by rw [hpow]; exact Nat.mul_le_mul_right _ h262
      _ = 2 ^ (3 * s + 19) := by rw [← Nat.pow_add]; ring
  · by_cases hs3 : s < 3
    · have h4 : 2 ^ s ≤ 4 := by
        calc 2 ^ s ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          _ = 4 := by decide
      omega
    · have hm8 : 8 ≤ 2 ^ s := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hpow_pos : 1 ≤ (2 ^ s) ^ 3 := Nat.one_le_pow 3 (2 ^ s) (by omega)
      have hm1 : 1 ≤ rs10DecodedBestFamily.numVars (2 ^ s) := by
        dsimp only [rs10DecodedBestFamily]
        rw [rs10InputBits_eq]
        omega
      have h36 := segerlindFamily_bestCommCost_ge uppMeasure.toLowerBoundCommMeasure
        rs10DecodedBestFamily hm1 (rs10RowColPartition (2 ^ s))
      have hlb := rs10Decoded_upp_lb hm8
      let c := uppMeasure.cost (rs10DecodedFn (2 ^ s)) (rs10RowColPartition (2 ^ s))
      have h4s : 2 ^ s ≤ 4 * c + 4 := by change 2 ^ s / 4 ≤ c at hlb; omega
      exact h4s.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h36) 4)

/-- **Knop `Theorem 4.25` (`SBP(DISJ_{4m - 1}) = Ω(m)`, Göös–Watson Cor. 2):**
Using 2-fold AND-amplification of `HasSBPMaxCost` together with `razborov_lifted_all_universes`
and `sum_muRectOn_detProtRects_eq`, any `SBP` protocol for `disjFn (4 * m' - 1)` satisfies
`m' / 180000 ≤ 4 * K + 7`. -/
theorem disj_sbp_lb {m' K : Nat} (hm' : 1 ≤ m')
    (h : HasSBPMaxCost (disjFn (4 * m' - 1)) K) : m' / 180000 ≤ 4 * K + 7 := by
  let u := 4 * m' - 1
  let V : Finset (Fin u) := Finset.univ
  have hVc : 4 * m' - 1 ≤ V.card := by simp [V, u]
  obtain ⟨prot, hcost, hgap⟩ := h
  have hD0_pos : 0 < (interSupportOn V 0 m').card :=
    card_interSupportOn_pos V (Nat.zero_le m') (by omega)
  have hD1_pos : 0 < (interSupportOn V 1 m').card :=
    card_interSupportOn_pos V hm' (by omega)
  obtain ⟨p1₀, hp1₀⟩ := Finset.card_pos.mp hD1_pos
  have hdisj_of_D0 : ∀ p ∈ interSupportOn V 0 m',
      disjFn u (finsetToAssign p.1) (finsetToAssign p.2) = true := by
    intro p hp
    have hcard0 : (p.1 ∩ p.2).card = 0 := (Finset.mem_filter.mp hp).2
    have hdisj : Disjoint p.1 p.2 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hcard0)
    dsimp only [disjFn, finsetToAssign]
    rw [List.all_eq_true]
    intro i _
    by_contra hne
    simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hne
    exact Finset.disjoint_left.mp hdisj hne.1 hne.2
  have hinter_of_D1 : ∀ p ∈ interSupportOn V 1 m',
      disjFn u (finsetToAssign p.1) (finsetToAssign p.2) = false := by
    intro p hp
    have hcard1 : (p.1 ∩ p.2).card = 1 := (Finset.mem_filter.mp hp).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (p.1 ∩ p.2).card)
    obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
    dsimp only [disjFn, finsetToAssign]
    by_contra hne
    have htrue : ((List.finRange u).all fun j => !(decide (j ∈ p.1) && decide (j ∈ p.2))) = true :=
      Bool.eq_true_of_not_eq_false hne
    rw [List.all_eq_true] at htrue
    have hj := htrue i (List.mem_finRange i)
    simp [hi1, hi2] at hj
  let c1 (p : SetPair (Fin u)) : Nat :=
    countFin fun w : Fin (2 ^ K) => (prot w).eval (finsetToAssign p.1) (finsetToAssign p.2)
  let c1Vals := (interSupportOn V 0 m').image c1
  have hc1_ne : c1Vals.Nonempty := (Finset.card_pos.mp hD0_pos).image c1
  let cMin := c1Vals.min' hc1_ne
  have hcMin_mem : cMin ∈ c1Vals := Finset.min'_mem c1Vals hc1_ne
  obtain ⟨pMin, hpMin, _⟩ := Finset.mem_image.mp hcMin_mem
  have hcMin_ge1 : 1 ≤ cMin := by
    have hg := hgap (finsetToAssign pMin.1) (finsetToAssign pMin.2)
      (finsetToAssign p1₀.1) (finsetToAssign p1₀.2)
      (hdisj_of_D0 pMin hpMin) (hinter_of_D1 p1₀ hp1₀)
    change 2 * c1 p1₀ < c1 pMin at hg
    omega
  have hc1_lb : ∀ p ∈ interSupportOn V 0 m', cMin ≤ c1 p := fun p hp =>
    Finset.min'_le c1Vals (c1 p) (Finset.mem_image_of_mem c1 hp)
  have hc0_ub : ∀ p ∈ interSupportOn V 1 m', 2 * c1 p < cMin := by
    intro p hp
    have hg := hgap (finsetToAssign pMin.1) (finsetToAssign pMin.2)
      (finsetToAssign p.1) (finsetToAssign p.2)
      (hdisj_of_D0 pMin hpMin) (hinter_of_D1 p hp)
    change 2 * c1 p < c1 pMin at hg
    omega
  let protAnd (w₁ w₂ : Fin (2 ^ K)) : DetCommProtocol (Assignment u) (Assignment u) Bool :=
    protBind (prot w₁) fun b => if b then prot w₂ else .leaf false
  have hAnd_cost : ∀ w₁ w₂, (protAnd w₁ w₂).ccCost ≤ 2 * K := by
    intro w₁ w₂
    dsimp only [protAnd]
    refine (protBind_ccCost_le K (prot w₁) _ fun b => by
      cases b <;> simp [DetCommProtocol.ccCost, hcost w₂]).trans ?_
    have := hcost w₁; omega
  have hAnd_eval : ∀ w₁ w₂ x y,
      (protAnd w₁ w₂).eval x y = ((prot w₁).eval x y && (prot w₂).eval x y) := by
    intro w₁ w₂ x y
    dsimp only [protAnd]
    rw [protBind_eval]
    cases (prot w₁).eval x y <;> simp [DetCommProtocol.eval]
  have hsum_pair : ∀ (k : Nat) (p : SetPair (Fin u)),
      (∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K),
        if (protAnd w₁ w₂).eval (finsetToAssign p.1) (finsetToAssign p.2) = true
        then muOn V k m' p else 0) = ((c1 p ^ 2 : Nat) : ℝ) * muOn V k m' p := by
    intro k p
    have hc_sum : (∑ w : Fin (2 ^ K),
        if (prot w).eval (finsetToAssign p.1) (finsetToAssign p.2) = true then (1 : ℝ) else 0) =
        (c1 p : ℝ) := by
      dsimp only [c1, countFin]
      rw [← Finset.sum_filter]
      simp
    calc
      (∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K),
          if (protAnd w₁ w₂).eval (finsetToAssign p.1) (finsetToAssign p.2) = true
          then muOn V k m' p else 0)
          = ∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K),
              ((if (prot w₁).eval (finsetToAssign p.1) (finsetToAssign p.2) = true
                then (1 : ℝ) else 0) *
               (if (prot w₂).eval (finsetToAssign p.1) (finsetToAssign p.2) = true
                then (1 : ℝ) else 0)) * muOn V k m' p := by
            refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
            rw [hAnd_eval]
            cases (prot w₁).eval (finsetToAssign p.1) (finsetToAssign p.2) <;>
              cases (prot w₂).eval (finsetToAssign p.1) (finsetToAssign p.2) <;> simp
      _ = (∑ w₁ : Fin (2 ^ K),
            (if (prot w₁).eval (finsetToAssign p.1) (finsetToAssign p.2) = true
             then (1 : ℝ) else 0)) *
          (∑ w₂ : Fin (2 ^ K),
            (if (prot w₂).eval (finsetToAssign p.1) (finsetToAssign p.2) = true
             then (1 : ℝ) else 0)) * muOn V k m' p := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w₁ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ((c1 p ^ 2 : Nat) : ℝ) * muOn V k m' p := by
            rw [hc_sum]; push_cast; ring
  have hcor_pair : ∀ w₁ w₂ : Fin (2 ^ K),
      (detProtRects true (protAnd w₁ w₂)).foldr
        (fun R acc => muRectOn V 1 m' (SetRect.ofBoolRect R) + acc) 0 ≥
      (2 / 3 : ℝ) * (detProtRects true (protAnd w₁ w₂)).foldr
        (fun R acc => muRectOn V 0 m' (SetRect.ofBoolRect R) + acc) 0 -
        (2 : ℝ) ^ (2 * K) * (32 * (50 / 51 : ℝ) ^ (m' / 5000)) := by
    intro w₁ w₂
    have hcor_list : ∀ Rs : List (BoolRect (Assignment u) (Assignment u)),
        Rs.foldr (fun R acc => muRectOn V 1 m' (SetRect.ofBoolRect R) + acc) 0 ≥
        (2 / 3 : ℝ) * Rs.foldr (fun R acc => muRectOn V 0 m' (SetRect.ofBoolRect R) + acc) 0 -
          (Rs.length : ℝ) * (32 * (50 / 51 : ℝ) ^ (m' / 5000)) := by
      intro Rs
      induction Rs with
      | nil => simp
      | cons R Rs ih =>
          dsimp only [List.foldr, List.length]
          push_cast
          have hR := (razborov_lifted_all_universes hm' hVc (SetRect.ofBoolRect R)).2
          linarith
    have hlen : ((detProtRects true (protAnd w₁ w₂)).length : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
      have := (detProtRects_length_le true (protAnd w₁ w₂)).trans
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hAnd_cost w₁ w₂))
      exact_mod_cast this
    have h1 := hcor_list (detProtRects true (protAnd w₁ w₂))
    have herr_nn : (0 : ℝ) ≤ 32 * (50 / 51 : ℝ) ^ (m' / 5000) := by positivity
    nlinarith
  have havg_cor : ∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K),
      (detProtRects true (protAnd w₁ w₂)).foldr
        (fun R acc => muRectOn V 1 m' (SetRect.ofBoolRect R) + acc) 0 ≥
      (2 / 3 : ℝ) * (∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K),
        (detProtRects true (protAnd w₁ w₂)).foldr
          (fun R acc => muRectOn V 0 m' (SetRect.ofBoolRect R) + acc) 0) -
        (2 : ℝ) ^ (4 * K) * (32 * (50 / 51 : ℝ) ^ (m' / 5000)) := by
    have hsum := Finset.sum_le_sum fun w₁ (_ : w₁ ∈ Finset.univ) =>
      Finset.sum_le_sum fun w₂ (_ : w₂ ∈ Finset.univ) => hcor_pair w₁ w₂
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    have hpow4 : (2 : ℝ) ^ K * ((2 : ℝ) ^ K * ((2 : ℝ) ^ (2 * K) *
        (32 * (50 / 51 : ℝ) ^ (m' / 5000)))) =
        (2 : ℝ) ^ (4 * K) * (32 * (50 / 51 : ℝ) ^ (m' / 5000)) := by
      rw [← mul_assoc ((2 : ℝ) ^ K) ((2 : ℝ) ^ K), ← pow_add, ← mul_assoc, ← pow_add,
        show K + K + 2 * K = 4 * K by omega]
    linarith
  have hswap : ∀ k : Nat, ∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K),
      (detProtRects true (protAnd w₁ w₂)).foldr
        (fun R acc => muRectOn V k m' (SetRect.ofBoolRect R) + acc) 0 =
      ∑ p ∈ interSupportOn V k m', ((c1 p ^ 2 : Nat) : ℝ) * muOn V k m' p := by
    intro k
    calc
      ∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K),
          (detProtRects true (protAnd w₁ w₂)).foldr
            (fun R acc => muRectOn V k m' (SetRect.ofBoolRect R) + acc) 0
          = ∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K), ∑ p ∈ interSupportOn V k m',
              (if (protAnd w₁ w₂).eval (finsetToAssign p.1) (finsetToAssign p.2) = true
               then muOn V k m' p else 0) :=
            Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ =>
              sum_muRectOn_detProtRects_eq V true (protAnd w₁ w₂)
      _ = ∑ w₁ : Fin (2 ^ K), ∑ p ∈ interSupportOn V k m', ∑ w₂ : Fin (2 ^ K),
              (if (protAnd w₁ w₂).eval (finsetToAssign p.1) (finsetToAssign p.2) = true
               then muOn V k m' p else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p ∈ interSupportOn V k m', ∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K),
              (if (protAnd w₁ w₂).eval (finsetToAssign p.1) (finsetToAssign p.2) = true
               then muOn V k m' p else 0) := Finset.sum_comm
      _ = ∑ p ∈ interSupportOn V k m', ((c1 p ^ 2 : Nat) : ℝ) * muOn V k m' p :=
            Finset.sum_congr rfl fun p _ => hsum_pair k p
  have hLHS_ub : ∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K),
      (detProtRects true (protAnd w₁ w₂)).foldr
        (fun R acc => muRectOn V 1 m' (SetRect.ofBoolRect R) + acc) 0 ≤
      (cMin : ℝ) ^ 2 / 4 := by
    rw [hswap 1]
    calc
      ∑ p ∈ interSupportOn V 1 m', ((c1 p ^ 2 : Nat) : ℝ) * muOn V 1 m' p
          ≤ ∑ p ∈ interSupportOn V 1 m', ((cMin : ℝ) ^ 2 / 4) * muOn V 1 m' p := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hlt2 := hc0_ub p hp
            have hsq : 4 * (c1 p ^ 2) ≤ cMin ^ 2 := by nlinarith
            have hsqR : ((c1 p ^ 2 : Nat) : ℝ) ≤ (cMin : ℝ) ^ 2 / 4 := by
              have : (4 : ℝ) * ((c1 p ^ 2 : Nat) : ℝ) ≤ (cMin : ℝ) ^ 2 := by exact_mod_cast hsq
              linarith
            have hmu : 0 ≤ muOn V 1 m' p := by dsimp only [muOn]; split_ifs <;> positivity
            exact mul_le_mul_of_nonneg_right hsqR hmu
      _ = ((cMin : ℝ) ^ 2 / 4) * ∑ p ∈ interSupportOn V 1 m', muOn V 1 m' p :=
            (Finset.mul_sum _ _ _).symm
      _ = (cMin : ℝ) ^ 2 / 4 := by rw [sum_muOn_eq_one V hm' (by omega), mul_one]
  have hRHS_lb : (cMin : ℝ) ^ 2 ≤ ∑ w₁ : Fin (2 ^ K), ∑ w₂ : Fin (2 ^ K),
      (detProtRects true (protAnd w₁ w₂)).foldr
        (fun R acc => muRectOn V 0 m' (SetRect.ofBoolRect R) + acc) 0 := by
    rw [hswap 0]
    calc
      (cMin : ℝ) ^ 2 = (cMin : ℝ) ^ 2 * ∑ p ∈ interSupportOn V 0 m', muOn V 0 m' p := by
            rw [sum_muOn_eq_one V (Nat.zero_le m') (by omega), mul_one]
      _ = ∑ p ∈ interSupportOn V 0 m', (cMin : ℝ) ^ 2 * muOn V 0 m' p := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ interSupportOn V 0 m', ((c1 p ^ 2 : Nat) : ℝ) * muOn V 0 m' p := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hle := hc1_lb p hp
            have hsq : cMin ^ 2 ≤ c1 p ^ 2 := Nat.pow_le_pow_left hle 2
            have hsqR : (cMin : ℝ) ^ 2 ≤ ((c1 p ^ 2 : Nat) : ℝ) := by exact_mod_cast hsq
            have hmu : 0 ≤ muOn V 0 m' p := by dsimp only [muOn]; split_ifs <;> positivity
            exact mul_le_mul_of_nonneg_right hsqR hmu
  have herr : (50 / 51 : ℝ) ^ (m' / 5000) ≤ (1 / 2 : ℝ) ^ (m' / 180000) := by
    have hdiv : (m' / 5000) / 36 = m' / 180000 := by rw [Nat.div_div_eq_div_mul]
    simpa [hdiv] using pow_50_51_le_half_div36 (m' / 5000)
  have hcMinR : (1 : ℝ) ≤ (cMin : ℝ) ^ 2 := by
    exact_mod_cast (by nlinarith [hcMin_ge1] : 1 ≤ cMin ^ 2)
  have h5_12 : (5 / 12 : ℝ) ≤ (2 : ℝ) ^ (4 * K) * (32 * (1 / 2 : ℝ) ^ (m' / 180000)) := by
    have h1 : (5 / 12 : ℝ) * (cMin : ℝ) ^ 2 ≤ (2 : ℝ) ^ (4 * K) * (32 * (50 / 51 : ℝ) ^ (m' / 5000)) := by
      linarith
    have h2 : (5 / 12 : ℝ) ≤ (5 / 12 : ℝ) * (cMin : ℝ) ^ 2 := by nlinarith
    have h3 : (2 : ℝ) ^ (4 * K) * (32 * (50 / 51 : ℝ) ^ (m' / 5000)) ≤
        (2 : ℝ) ^ (4 * K) * (32 * (1 / 2 : ℝ) ^ (m' / 180000)) := by
      gcongr
    linarith
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (m' / 180000) := by positivity
  have hstep : (5 / 12 : ℝ) * (2 : ℝ) ^ (m' / 180000) ≤ 32 * (2 : ℝ) ^ (4 * K) := by
    have := mul_le_mul_of_nonneg_right h5_12 (le_of_lt hpos_pow)
    have hinv : ((1 / 2 : ℝ) * 2) ^ (m' / 180000) = 1 := by norm_num
    have hmul_pow : (1 / 2 : ℝ) ^ (m' / 180000) * (2 : ℝ) ^ (m' / 180000) = 1 := by
      rw [← mul_pow, hinv]
    nlinarith
  have h2pow : (2 : ℝ) ^ (m' / 180000) ≤ (2 : ℝ) ^ (4 * K + 7) := by
    have h77 : (2 : ℝ) ^ (m' / 180000) ≤ 77 * (2 : ℝ) ^ (4 * K) := by linarith
    have h128 : (128 : ℝ) * (2 : ℝ) ^ (4 * K) = (2 : ℝ) ^ (4 * K + 7) := by
      rw [pow_add]
      have : (2 : ℝ) ^ 7 = 128 := by norm_num
      ring
    linarith
  have hnat : 2 ^ (m' / 180000) ≤ 2 ^ (4 * K + 7) := by exact_mod_cast h2pow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hnat

/-- Canonical `BestPartFamily` wrapper for `DISJ_{720000 * r - 1}` (`m' = 180000 * r`). -/
def disjKlauckBestFamily : BestPartFamily :=
  twoPartyBestFamily (fun r => 720000 * r - 1) fun r => disjFn (720000 * r - 1)

/-- **Knop `Corollary 4.26` (`coNP_op ⊈ SBP_op`, unconditional):**
`segerlindFamily disjKlauckBestFamily ∈ coNP_op \ SBP_op`. -/
theorem conp_op_not_subset_sbp_op :
    ∃ F : BestPartFamily, InCoNP_op F ∧ ¬ InSBP_op F := by
  refine ⟨segerlindFamily disjKlauckBestFamily,
    segerlind_disjWidth_in_conp_op (fun r => 720000 * r - 1), ?_⟩
  refine twoParty_segerlind_not_inBestPartClass sbpMeasure
    (P := fun g K => HasSBPMaxCost g K) sbpMeasure_cost_le_iff
    (fun ϕX ϕY hrel _ h => hasSBPCost_pullback ϕX ϕY hrel h)
    (fun r => 720000 * r - 1) (fun r => disjFn (720000 * r - 1)) 1 21 7
    (fun s _ => by have := Nat.one_le_two_pow (n := s); omega)
    (fun s _ => by
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have hpow : 720000 ≤ 2 ^ 20 := by decide
      calc
        (720000 * 2 ^ s - 1) + (720000 * 2 ^ s - 1) ≤ 2 * (720000 * 2 ^ s) := by omega
        _ ≤ 2 * (2 ^ 20 * 2 ^ s) := by nlinarith [hpow]
        _ = 2 ^ (1 * s + 21) := by
            rw [Nat.one_mul, Nat.pow_add, show 2 ^ 21 = 2 * 2 ^ 20 by decide]; ring)
    fun s c _ hc => by
      have hm' : 1 ≤ 180000 * 2 ^ s := by
        have := Nat.one_le_two_pow (n := s); omega
      have h4m : 4 * (180000 * 2 ^ s) - 1 = 720000 * 2 ^ s - 1 := by omega
      have hlb := disj_sbp_lb hm' (by rw [h4m]; exact hc)
      have hdiv : (180000 * 2 ^ s) / 180000 = 2 ^ s := Nat.mul_div_right _ (by decide)
      rw [hdiv] at hlb
      omega

end BeyondGPWSeparations

/-! ## Section 4: Unconditional `DP_op ∩ coDP_op ⊈ P_op` (`TR18-177 Thm 4.29`, Repaired `fn'`) -/

section Theorem429

/-- Row-major linear index `i * n + j` for entry `(i, j)` of an `n × n` Boolean matrix. -/
def matIdx (n : Nat) (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    nlinarith⟩

/-- Row index recovery `(matIdx n i j).val / n = i.val`. -/
theorem matIdx_val_div {n : Nat} (i j : Fin n) : (matIdx n i j).val / n = i.val := by
  have hj := j.isLt
  have hn : 0 < n := by omega
  change (i.val * n + j.val) / n = i.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]

/-- Column index recovery `(matIdx n i j).val % n = j.val`. -/
theorem matIdx_val_mod {n : Nat} (i j : Fin n) : (matIdx n i j).val % n = j.val := by
  have hj := j.isLt
  change (i.val * n + j.val) % n = j.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- Injectivity of `matIdx n`: `matIdx n i₁ j₁ = matIdx n i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂`. -/
theorem matIdx_eq_iff {n : Nat} {i₁ j₁ i₂ j₂ : Fin n} :
    matIdx n i₁ j₁ = matIdx n i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have hd : (matIdx n i₁ j₁).val / n = (matIdx n i₂ j₂).val / n :=
      congrArg (·.val / n) h
    have hm : (matIdx n i₁ j₁).val % n = (matIdx n i₂ j₂).val % n :=
      congrArg (·.val % n) h
    rw [matIdx_val_div, matIdx_val_div] at hd
    rw [matIdx_val_mod, matIdx_val_mod] at hm
    exact ⟨Fin.ext hd, Fin.ext hm⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Entry `(i, j)` of an `n × n` Boolean matrix encoded in row-major order. -/
def matEntry {n : Nat} (A : Fin (n * n) → Bool) (i j : Fin n) : Bool :=
  A (matIdx n i j)

/-- Hamming weight (number of `true` entries) in row `i` of `A`. -/
def rowOnes {n : Nat} (A : Fin (n * n) → Bool) (i : Fin n) : Nat :=
  (Finset.univ.filter fun j : Fin n => matEntry A i j = true).card

/-- Hamming weight (number of `true` entries) in column `j` of `A`. -/
def colOnes {n : Nat} (A : Fin (n * n) → Bool) (j : Fin n) : Nat :=
  (Finset.univ.filter fun i : Fin n => matEntry A i j = true).card

/-- Row `i` is *good* (`TR18-177 §4.1`) iff it contains exactly two `1`'s. -/
def isGoodRow {n : Nat} (A : Fin (n * n) → Bool) (i : Fin n) : Bool :=
  decide (rowOnes A i = 2)

/-- Column `j` is *good* (`TR18-177 §4.1`) iff it contains exactly two `1`'s. -/
def isGoodCol {n : Nat} (A : Fin (n * n) → Bool) (j : Fin n) : Bool :=
  decide (colOnes A j = 2)

/-- Number of good rows in matrix `A`. -/
def goodRowCount {n : Nat} (A : Fin (n * n) → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => isGoodRow A i = true).card

/-- Number of good columns in matrix `A`. -/
def goodColCount {n : Nat} (A : Fin (n * n) → Bool) : Nat :=
  (Finset.univ.filter fun j : Fin n => isGoodCol A j = true).card

/-- Number of bad (non-good) columns in matrix `A`. -/
def badColCount {n : Nat} (A : Fin (n * n) → Bool) : Nat :=
  (Finset.univ.filter fun j : Fin n => isGoodCol A j = false).card

/-- Repaired Knop function `fn'(A) := (goodRowCount A = 1) ∧ (goodColCount A ≠ 1)`
avoiding the Case-2 `m = 3` constant-`1` collapse of `knopFnOrig`. -/
def knopFnPrime (n : Nat) (A : Fin (n * n) → Bool) : Bool :=
  decide (goodRowCount A = 1 ∧ goodColCount A ≠ 1)

/-- Original Knop function `f_n(A) := (goodRowCount A = 1) ∧ (badColCount A ≠ 1)` from `TR18-177`
Proof of `Thm 4.29`, shown in `knopOrigCase2_collapse_n10` to collapse identically to `true`
under Knop's Case-2 `C` (`n × (m - 3)`) embedding. -/
def knopFnOrig (n : Nat) (A : Fin (n * n) → Bool) : Bool :=
  decide (goodRowCount A = 1 ∧ badColCount A ≠ 1)

/-- Canonical `BestPartFamily` wrapper for `knopFnPrime n` over `n * n` Boolean variables. -/
def knopFnPrimeFamily : BestPartFamily where
  numVars n := n * n
  fn n := knopFnPrime n

-- Row/column decomposition helper for `Fin (n * n)` when `0 < n`.
private def matDecompose {n : Nat} (hn : 0 < n) (idx : Fin (n * n)) : Fin n × Fin n :=
  (⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩, ⟨idx.val % n, Nat.mod_lt _ hn⟩)

private theorem matIdx_matDecompose {n : Nat} (hn : 0 < n) (idx : Fin (n * n)) :
    matIdx n (matDecompose hn idx).1 (matDecompose hn idx).2 = idx := by
  apply Fin.ext
  change (idx.val / n) * n + idx.val % n = idx.val
  have hm := Nat.div_add_mod idx.val n
  rw [Nat.mul_comm] at hm
  exact hm

private theorem matDecompose_matIdx {n : Nat} (hn : 0 < n) (i j : Fin n) :
    matDecompose hn (matIdx n i j) = (i, j) := by
  ext <;> simp [matDecompose, matIdx_val_div, matIdx_val_mod]

/-- Column-major transpose index involution `colMajorIdx n` mapping `(i, j)` to `(j, i)`. -/
def colMajorIdx (n : Nat) (k : Fin (n * n)) : Fin (n * n) :=
  let i := k.val / n
  let j := k.val % n
  have hn : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    have hk := k.isLt
    simp [h0'] at hk
  have hi : i < n := Nat.div_lt_of_lt_mul k.isLt
  have hj : j < n := Nat.mod_lt _ hn
  ⟨j * n + i, by nlinarith⟩

/-- `colMajorIdx n` sends `matIdx n i j` to `matIdx n j i`. -/
theorem colMajorIdx_matIdx {n : Nat} (i j : Fin n) :
    colMajorIdx n (matIdx n i j) = matIdx n j i := by
  apply Fin.ext
  change (matIdx n i j).val % n * n + (matIdx n i j).val / n = j.val * n + i.val
  rw [matIdx_val_mod, matIdx_val_div]

/-- `colMajorIdx n` is an involution (`colMajorIdx n (colMajorIdx n k) = k`). -/
theorem colMajorIdx_invol {n : Nat} (k : Fin (n * n)) :
    colMajorIdx n (colMajorIdx n k) = k := by
  have hn : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    have hk := k.isLt
    simp [h0'] at hk
  let p := matDecompose hn k
  have hk : k = matIdx n p.1 p.2 := (matIdx_matDecompose hn k).symm
  rw [hk, colMajorIdx_matIdx, colMajorIdx_matIdx]

/-- Transpose of an `n × n` Boolean matrix `A`. -/
def matTranspose {n : Nat} (A : Fin (n * n) → Bool) : Fin (n * n) → Bool :=
  fun k => A (colMajorIdx n k)

/-- `matEntry (matTranspose A) i j = matEntry A j i`. -/
theorem matEntry_transpose {n : Nat} (A : Fin (n * n) → Bool) (i j : Fin n) :
    matEntry (matTranspose A) i j = matEntry A j i := by
  dsimp only [matEntry, matTranspose]
  rw [colMajorIdx_matIdx]

/-- `rowOnes (matTranspose A) i = colOnes A i` and `colOnes (matTranspose A) j = rowOnes A j`. -/
theorem rowOnes_colOnes_transpose {n : Nat} (A : Fin (n * n) → Bool) :
    (∀ i, rowOnes (matTranspose A) i = colOnes A i) ∧
    (∀ j, colOnes (matTranspose A) j = rowOnes A j) := by
  constructor
  · intro i; dsimp only [rowOnes, colOnes]; congr 1; ext j; simp [matEntry_transpose]
  · intro j; dsimp only [colOnes, rowOnes]; congr 1; ext i; simp [matEntry_transpose]

/-- `goodRowCount (matTranspose A) = goodColCount A` and `goodColCount (matTranspose A) = goodRowCount A`. -/
theorem goodCounts_transpose {n : Nat} (A : Fin (n * n) → Bool) :
    goodRowCount (matTranspose A) = goodColCount A ∧
    goodColCount (matTranspose A) = goodRowCount A := by
  have hrc := rowOnes_colOnes_transpose A
  constructor
  · dsimp only [goodRowCount, goodColCount, isGoodRow, isGoodCol]; congr 1; ext i; simp [hrc.1]
  · dsimp only [goodColCount, goodRowCount, isGoodCol, isGoodRow]; congr 1; ext j; simp [hrc.2]

/-- Row-major half-split partition of `Fin (n * n)` variables (`side idx = decide (n * n / 2 ≤ idx.val)`),
balanced for EVERY `n : Nat` (both even and odd). -/
def rowBalancedPart (n : Nat) : VarPartition (n * n) where
  side idx := decide (n * n / 2 ≤ idx.val)

/-- Column-major half-split partition of `Fin (n * n)` variables obtained by transposing
`rowBalancedPart n`, balanced for EVERY `n : Nat` (both even and odd). -/
def colBalancedPart (n : Nat) : VarPartition (n * n) where
  side idx := decide (n * n / 2 ≤ (colMajorIdx n idx).val)

/-- Balancedness of `rowBalancedPart n` for every `n : Nat`. -/
theorem rowBalancedPart_isBalanced (n : Nat) : (rowBalancedPart n).IsBalanced := by
  have hle : n * n / 2 ≤ n * n := Nat.div_le_self _ 2
  have h0 : (rowBalancedPart n).sideCount false = n * n / 2 := by
    dsimp only [VarPartition.sideCount, rowBalancedPart]
    let e : Fin (n * n / 2) ↪ Fin (n * n) :=
      { toFun := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
        inj' := fun a b h => Fin.ext (by have hv := congrArg Fin.val h; exact hv) }
    have hset : (Finset.univ.filter fun i : Fin (n * n) => decide (n * n / 2 ≤ i.val) = false) =
        Finset.univ.map e := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
        not_le, Finset.mem_map]
      exact ⟨fun hlt => ⟨⟨k.val, hlt⟩, Fin.ext rfl⟩,
        fun ⟨a, ha⟩ => (congrArg Fin.val ha) ▸ a.isLt⟩
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum := (rowBalancedPart n).sideCount_add
  dsimp only [VarPartition.IsBalanced]; omega

/-- Balancedness of `colBalancedPart n` for every `n : Nat` via `colMajorIdx n` involution. -/
theorem colBalancedPart_isBalanced (n : Nat) : (colBalancedPart n).IsBalanced := by
  have hrow := rowBalancedPart_isBalanced n
  have heq_side : ∀ b : Bool,
      (colBalancedPart n).sideCount b = (rowBalancedPart n).sideCount b := by
    intro b
    dsimp only [VarPartition.sideCount, colBalancedPart, rowBalancedPart]
    let e : Fin (n * n) ≃ Fin (n * n) :=
      { toFun := colMajorIdx n, invFun := colMajorIdx n,
        left_inv := colMajorIdx_invol, right_inv := colMajorIdx_invol }
    refine Finset.card_bij (fun k _ => e k) (fun _ hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk)
      (fun _ _ _ _ h => e.injective h) fun k hk => by
        refine ⟨e k, ?_, e.right_inv k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        change decide (n * n / 2 ≤ (colMajorIdx n (colMajorIdx n k)).val) = b
        rwa [colMajorIdx_invol]
  rcases hrow with ⟨h0, h1⟩
  exact ⟨by simpa [heq_side] using h0, by simpa [heq_side] using h1⟩

/-- Concrete `n = 10` Case-2 embedding demonstrating why Knop's original `badCols ≠ 1` formula
`knopFnOrig` collapses to constant `true` (`B \ C` contributes `3` bad columns for all `x, y`),
while the repaired `goodCols ≠ 1` formula `knopFnPrime` faithfully computes
`!(decide (|{t : Fin 2 | x t = true ∧ y t = true}| = 1))`. -/
def knopOrigCase2Embed (x y : Fin 2 → Bool) : Fin (10 * 10) → Bool := fun idx =>
  let i := idx.val / 10
  let j := idx.val % 10
  if j < 3 then if i = 0 then decide (j < 2) else true
  else if j < 5 then
    let t : Fin 2 := if j = 3 then 0 else 1
    if i = 1 then x t else if i = 2 then y t else false
  else false

/-- Explicit Case-2 collapse witness at `n = 10`: `knopFnOrig 10` is identically `true` on every
`(x, y)` (due to the `3` bad columns in `B \ C`), whereas `knopFnPrime 10` matches
`!(|{t | x t ∧ y t}| = 1)` and distinguishes `(false, false)` from `(true, false)` on `(x, y)`. -/
theorem knopOrigCase2_collapse_n10 :
    (∀ x y : Fin 2 → Bool, knopFnOrig 10 (knopOrigCase2Embed x y) = true) ∧
    (∀ x y : Fin 2 → Bool,
      knopFnPrime 10 (knopOrigCase2Embed x y) =
        !decide ((Finset.univ.filter fun t : Fin 2 => x t = true ∧ y t = true).card = 1)) ∧
    knopFnPrime 10 (knopOrigCase2Embed (fun _ => false) (fun _ => false)) = true ∧
    knopFnPrime 10 (knopOrigCase2Embed (fun _ => true) (fun t => decide (t.val = 0))) = false := by
  have hmat : ∀ x y (i j : Fin 10), matEntry (knopOrigCase2Embed x y) i j =
      (if j.val < 3 then (if i.val = 0 then decide (j.val < 2) else true)
       else if j.val < 5 then
         let t : Fin 2 := if j.val = 3 then 0 else 1
         if i.val = 1 then x t else if i.val = 2 then y t else false
       else false) := fun x y i j => by
    dsimp only [matEntry, knopOrigCase2Embed]; rw [matIdx_val_div, matIdx_val_mod]
  have hrow0 : ∀ x y, rowOnes (knopOrigCase2Embed x y) 0 = 2 := fun x y => by
    have hset : (Finset.univ.filter fun j : Fin 10 =>
        matEntry (knopOrigCase2Embed x y) 0 j = true) = {0, 1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmat, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases h3 : j.val < 3
      · simp only [h3, ↓reduceIte, Fin.val_zero, decide_eq_true_eq]
        exact ⟨fun hj => (by omega : j.val = 0 ∨ j.val = 1).elim
            (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h)),
          by rintro (rfl | rfl) <;> decide⟩
      · by_cases h5 : j.val < 5 <;> simp [h3, h5] <;>
          exact ⟨fun h0 => by rw [h0] at h3; exact h3 (by decide),
            fun h1 => by rw [h1] at h3; exact h3 (by decide)⟩
    dsimp only [rowOnes]; rw [hset, Finset.card_pair (by decide)]
  have hgoodRow : ∀ x y, goodRowCount (knopOrigCase2Embed x y) = 1 := fun x y => by
    dsimp only [goodRowCount]
    have hset : (Finset.univ.filter fun i : Fin 10 =>
        isGoodRow (knopOrigCase2Embed x y) i = true) = {(0 : Fin 10)} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGoodRow,
        decide_eq_true_eq, Finset.mem_singleton]
      by_cases hi0 : i.val = 0
      · have hir : i = 0 := Fin.ext hi0; subst hir; simp [hrow0]
      · have hsub : ({0, 1, 2} : Finset (Fin 10)) ⊆
            Finset.univ.filter fun j : Fin 10 => matEntry (knopOrigCase2Embed x y) i j = true := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmat]
          rcases hj with rfl | rfl | rfl <;> simp [hi0]
        have hc3 : 3 ≤ rowOnes (knopOrigCase2Embed x y) i :=
          (by decide : ({0, 1, 2} : Finset (Fin 10)).card = 3) ▸ Finset.card_le_card hsub
        exact ⟨fun h => by omega, fun h => absurd (congrArg Fin.val h) hi0⟩
    rw [hset, Finset.card_singleton]
  have hcol_lt3_ge3 : ∀ x y (j : Fin 10), j.val < 3 → 3 ≤ colOnes (knopOrigCase2Embed x y) j := by
    intro x y j hj3; dsimp only [colOnes]
    have hsub3 : ({1, 2, 3} : Finset (Fin 10)) ⊆
        Finset.univ.filter fun i : Fin 10 => matEntry (knopOrigCase2Embed x y) i j = true := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmat]
      rcases hi with rfl | rfl | rfl <;> simp [hj3]
    exact (by decide : ({1, 2, 3} : Finset (Fin 10)).card = 3) ▸ Finset.card_le_card hsub3
  have hbadCol : ∀ x y, 3 ≤ badColCount (knopOrigCase2Embed x y) := fun x y => by
    dsimp only [badColCount]
    have hsub : ({0, 1, 2} : Finset (Fin 10)) ⊆
        Finset.univ.filter fun j : Fin 10 => isGoodCol (knopOrigCase2Embed x y) j = false := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGoodCol, decide_eq_false_iff_not]
      have := hcol_lt3_ge3 x y j (by rcases hj with rfl | rfl | rfl <;> decide); omega
    exact (by decide : ({0, 1, 2} : Finset (Fin 10)).card = 3) ▸ Finset.card_le_card hsub
  have hgoodCol : ∀ x y, goodColCount (knopOrigCase2Embed x y) =
      (Finset.univ.filter fun t : Fin 2 => x t = true ∧ y t = true).card := fun x y => by
    let e : Fin 2 ↪ Fin 10 :=
      ⟨fun t => ⟨3 + t.val, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hcol34 : ∀ t : Fin 2, colOnes (knopOrigCase2Embed x y) (e t) =
        (if x t then 1 else 0) + (if y t then 1 else 0) := fun t => by
      have ht : t = 0 ∨ t = 1 :=
        (by omega : t.val = 0 ∨ t.val = 1).elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
      have heval : ∀ t : Fin 2, (e t).val = 3 + t.val := fun _ => rfl
      have hmat_e : ∀ i : Fin 10, matEntry (knopOrigCase2Embed x y) i (e t) =
          if i.val = 1 then x t else if i.val = 2 then y t else false := fun i => by
        have het : (if (e t).val = 3 then (0 : Fin 2) else 1) = t := by rcases ht with rfl | rfl <;> decide
        have he3 : ¬ (e t).val < 3 := by rw [heval]; omega
        have he5 : (e t).val < 5 := by rw [heval]; omega
        rw [hmat]; simp only [he3, he5, het, ↓reduceIte]
      have hset : (Finset.univ.filter fun i : Fin 10 =>
          matEntry (knopOrigCase2Embed x y) i (e t) = true) =
          (if x t then {(1 : Fin 10)} else ∅) ∪ (if y t then {(2 : Fin 10)} else ∅) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmat_e]
        by_cases hi1 : i.val = 1
        · have hie1 : i = 1 := Fin.ext hi1; cases x t <;> cases y t <;> simp [hie1]
        · by_cases hi2 : i.val = 2
          · have hie2 : i = 2 := Fin.ext hi2; cases x t <;> cases y t <;> simp [hie2]
          · have hne1 : i ≠ 1 := fun h => hi1 (congrArg Fin.val h)
            have hne2 : i ≠ 2 := fun h => hi2 (congrArg Fin.val h)
            cases x t <;> cases y t <;> simp [hi1, hi2, hne1, hne2]
      dsimp only [colOnes]
      rw [hset, Finset.card_union_of_disjoint (by cases x t <;> cases y t <;> simp [show (1 : Fin 10) ≠ 2 by decide])]
      cases x t <;> cases y t <;> simp
    dsimp only [goodColCount]; rw [← Finset.card_map e]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGoodCol, decide_eq_true_eq, Finset.mem_map]
    constructor
    · intro hj
      by_cases h3 : j.val < 3
      · have := hcol_lt3_ge3 x y j h3; omega
      · by_cases h5 : j.val < 5
        · let t : Fin 2 := ⟨j.val - 3, by omega⟩
          have heval : (e t).val = 3 + t.val := rfl
          have hje : e t = j := Fin.ext (by dsimp [t] at *; omega)
          rw [← hje, hcol34] at hj; refine ⟨t, ?_, hje⟩
          cases hx : x t <;> cases hy : y t <;> simp [hx, hy] at hj; exact ⟨rfl, rfl⟩
        · have h0 : colOnes (knopOrigCase2Embed x y) j = 0 := by
            dsimp only [colOnes]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _; simp only [hmat, h3, h5, ↓reduceIte]; decide
          omega
    · rintro ⟨t, ⟨hx, hy⟩, rfl⟩; rw [hcol34, hx, hy]; decide
  refine ⟨fun x y => ?_, fun x y => ?_, ?_, ?_⟩
  · dsimp only [knopFnOrig]; have hb := hbadCol x y
    simp [hgoodRow x y, show badColCount (knopOrigCase2Embed x y) ≠ 1 by omega]
  · dsimp only [knopFnPrime]; rw [hgoodRow x y, hgoodCol x y]; simp
  · dsimp only [knopFnPrime]; rw [hgoodRow, hgoodCol]; simp
  · dsimp only [knopFnPrime]; rw [hgoodRow, hgoodCol]
    have h1 : (Finset.univ.filter fun t : Fin 2 =>
        (fun _ => true) t = true ∧ decide (t.val = 0) = true) = {(0 : Fin 2)} := by
      ext t; rcases t with ⟨tv, htv⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [h1, Finset.card_singleton]; decide

-- Half-split row threshold index for `rowBalancedPart n` (`n > 0`).
private def rowSplitMid (n : Nat) : Nat := (n * n / 2) / n

-- Clamp a natural number at `2` (sufficient for `0, 1, ≥2` good-row/col counts).
private def clamp2 (k : Nat) : Fin 3 :=
  if k = 0 then 0 else if k = 1 then 1 else 2

-- Clamp a natural number at `3` (sufficient for `= 2` sum tests `a + b = 2`).
private def clamp3 (k : Nat) : Fin 4 :=
  if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 2 else 3

private theorem clamp2_val_eq_one_iff (a b c : Nat) (hb : b ≤ 1) :
    (clamp2 a).val + b + (clamp2 c).val = 1 ↔ a + b + c = 1 := by
  dsimp only [clamp2]; split_ifs <;> simp <;> omega

private theorem clamp3_add_eq_two_iff (a b : Nat) :
    (clamp3 a).val + (clamp3 b).val = 2 ↔ a + b = 2 := by
  dsimp only [clamp3]; split_ifs <;> simp <;> omega

-- Side characterization of `rowBalancedPart n` for rows strictly above/below `rowSplitMid n`.
private theorem rowBalancedPart_side_lt_mid {n : Nat} (i j : Fin n) (hi : i.val < rowSplitMid n) :
    (rowBalancedPart n).side (matIdx n i j) = false := by
  have hj := j.isLt; have hn : 0 < n := by omega
  dsimp only [rowBalancedPart, matIdx, rowSplitMid] at hi ⊢
  simp only [decide_eq_false_iff_not, not_le]
  have h1 := Nat.mul_le_mul_right n hi
  have h2 : ((n * n / 2) / n) * n ≤ n * n / 2 := by
    have := Nat.div_add_mod (n * n / 2) n; rw [Nat.mul_comm] at this; omega
  rw [Nat.succ_mul] at h1; omega

private theorem rowBalancedPart_side_gt_mid {n : Nat} (i j : Fin n) (hi : rowSplitMid n < i.val) :
    (rowBalancedPart n).side (matIdx n i j) = true := by
  have hj := j.isLt; have hn : 0 < n := by omega
  dsimp only [rowBalancedPart, matIdx, rowSplitMid] at hi ⊢; simp only [decide_eq_true_eq]
  have h1 := Nat.mul_le_mul_right n hi; have hm := Nat.mod_lt (n * n / 2) hn
  have hd := Nat.div_add_mod (n * n / 2) n; rw [Nat.mul_comm] at hd; rw [Nat.succ_mul] at h1; omega

-- Shared partition-entry split: counts along `i` or `j` decompose into Alice (`false`) + Bob (`true`).
private theorem rowBalancedPart_card_split {n : Nat} (x : (rowBalancedPart n).AliceInput)
    (y : (rowBalancedPart n).BobInput) (f : Fin n → Fin (n * n))
    (P : Fin n → Bool) (hP : ∀ u, P u = (rowBalancedPart n).combine x y (f u)) :
    (Finset.univ.filter fun u : Fin n => P u = true).card =
      (Finset.univ.filter fun u : Fin n =>
        ∃ h : (rowBalancedPart n).side (f u) = false, x ⟨f u, h⟩ = true).card +
      (Finset.univ.filter fun u : Fin n =>
        ∃ h : (rowBalancedPart n).side (f u) = true, y ⟨f u, h⟩ = true).card := by
  have hdisj : Disjoint
      (Finset.univ.filter fun u : Fin n => ∃ h : (rowBalancedPart n).side (f u) = false, x ⟨f u, h⟩ = true)
      (Finset.univ.filter fun u : Fin n => ∃ h : (rowBalancedPart n).side (f u) = true, y ⟨f u, h⟩ = true) := by
    rw [Finset.disjoint_filter]; rintro u _ ⟨hf, _⟩ ⟨ht, _⟩; rw [hf] at ht; cases ht
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [hP u]; dsimp only [VarPartition.combine]; split_ifs with h
  · exact ⟨fun hx => Or.inl ⟨h, hx⟩, fun hm => hm.elim (fun ⟨_, hx⟩ => hx)
      (fun ⟨ht, _⟩ => Bool.noConfusion (h.symm.trans ht))⟩
  · have ht := Bool.eq_true_of_not_eq_false h
    exact ⟨fun hy => Or.inr ⟨ht, hy⟩, fun hm => hm.elim (fun ⟨hf, _⟩ => absurd hf h) (fun ⟨_, hy⟩ => hy)⟩

private def aliceRowOnesRaw {n : Nat} (x : (rowBalancedPart n).AliceInput) (i : Fin n) : Nat :=
  (Finset.univ.filter fun j : Fin n =>
    ∃ h : (rowBalancedPart n).side (matIdx n i j) = false, x ⟨matIdx n i j, h⟩ = true).card

private def bobRowOnesRaw {n : Nat} (y : (rowBalancedPart n).BobInput) (i : Fin n) : Nat :=
  (Finset.univ.filter fun j : Fin n =>
    ∃ h : (rowBalancedPart n).side (matIdx n i j) = true, y ⟨matIdx n i j, h⟩ = true).card

private theorem rowOnes_split {n : Nat} (x : (rowBalancedPart n).AliceInput)
    (y : (rowBalancedPart n).BobInput) (i : Fin n) :
    rowOnes ((rowBalancedPart n).combine x y) i = aliceRowOnesRaw x i + bobRowOnesRaw y i :=
  rowBalancedPart_card_split x y (matIdx n i) (fun j => matEntry ((rowBalancedPart n).combine x y) i j) (fun _ => rfl)

private theorem rowOnes_lt_mid_eq {n : Nat} (x : (rowBalancedPart n).AliceInput)
    (y : (rowBalancedPart n).BobInput) (i : Fin n) (hi : i.val < rowSplitMid n) :
    rowOnes ((rowBalancedPart n).combine x y) i = aliceRowOnesRaw x i := by
  rw [rowOnes_split]; have hb0 : bobRowOnesRaw y i = 0 := by
    dsimp only [bobRowOnesRaw]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j _ ⟨ht, _⟩; rw [rowBalancedPart_side_lt_mid i j hi] at ht; cases ht
  omega

private theorem rowOnes_gt_mid_eq {n : Nat} (x : (rowBalancedPart n).AliceInput)
    (y : (rowBalancedPart n).BobInput) (i : Fin n) (hi : rowSplitMid n < i.val) :
    rowOnes ((rowBalancedPart n).combine x y) i = bobRowOnesRaw y i := by
  rw [rowOnes_split]; have ha0 : aliceRowOnesRaw x i = 0 := by
    dsimp only [aliceRowOnesRaw]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j _ ⟨hf, _⟩; rw [rowBalancedPart_side_gt_mid i j hi] at hf; cases hf
  omega

private def aliceRowGoodClamp {n : Nat} (x : (rowBalancedPart n).AliceInput) : Fin 3 :=
  clamp2 (Finset.univ.filter fun i : Fin n => i.val < rowSplitMid n ∧ aliceRowOnesRaw x i = 2).card

private def aliceRowMidClamp {n : Nat} (x : (rowBalancedPart n).AliceInput) : Fin 4 :=
  if h : rowSplitMid n < n then clamp3 (aliceRowOnesRaw x ⟨rowSplitMid n, h⟩) else 0

private def bobRowGoodClamp {n : Nat} (y : (rowBalancedPart n).BobInput) : Fin 3 :=
  clamp2 (Finset.univ.filter fun i : Fin n => rowSplitMid n < i.val ∧ bobRowOnesRaw y i = 2).card

private def bobRowMidClamp {n : Nat} (y : (rowBalancedPart n).BobInput) : Fin 4 :=
  if h : rowSplitMid n < n then clamp3 (bobRowOnesRaw y ⟨rowSplitMid n, h⟩) else 0

private theorem rowBalancedPart_goodRowCount_eq_one_iff {n : Nat} (hn : 0 < n)
    (x : (rowBalancedPart n).AliceInput) (y : (rowBalancedPart n).BobInput) :
    goodRowCount ((rowBalancedPart n).combine x y) = 1 ↔ (aliceRowGoodClamp x).val +
      (if (aliceRowMidClamp x).val + (bobRowMidClamp y).val = 2 then 1 else 0) + (bobRowGoodClamp y).val = 1 := by
  have hmid_lt : rowSplitMid n < n := by
    dsimp only [rowSplitMid]; exact Nat.div_lt_of_lt_mul (Nat.div_lt_self (Nat.mul_pos hn hn) (by decide : 1 < 2))
  let A := (rowBalancedPart n).combine x y
  let S := Finset.univ.filter fun i : Fin n => isGoodRow A i = true
  let SA := S.filter fun i : Fin n => i.val < rowSplitMid n
  let SM := S.filter fun i : Fin n => i.val = rowSplitMid n
  let SB := S.filter fun i : Fin n => rowSplitMid n < i.val
  have hS : S.card = SA.card + SM.card + SB.card := by
    have hun1 : SA ∪ SM = S.filter fun i : Fin n => i.val ≤ rowSplitMid n := by
      ext i; simp only [SA, SM, Finset.mem_union, Finset.mem_filter]
      by_cases hiS : i ∈ S <;> simp [hiS]; omega
    have hun2 : (SA ∪ SM) ∪ SB = S := by
      ext i; rw [hun1]; simp only [SB, Finset.mem_union, Finset.mem_filter]
      by_cases hiS : i ∈ S <;> simp [hiS]; omega
    have hd1 : Disjoint SA SM := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hd2 : Disjoint (SA ∪ SM) SB := by rw [hun1, Finset.disjoint_filter]; intro i _ h1 h2; omega
    rw [← hun2, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hSA_eq : SA.card = (Finset.univ.filter fun i : Fin n =>
      i.val < rowSplitMid n ∧ aliceRowOnesRaw x i = 2).card := by
    congr 1; ext i; simp only [SA, S, Finset.mem_filter, Finset.mem_univ, true_and, isGoodRow, decide_eq_true_eq]
    exact ⟨fun ⟨hr, hlt⟩ => ⟨hlt, (rowOnes_lt_mid_eq x y i hlt) ▸ hr⟩,
      fun ⟨hlt, hr⟩ => ⟨(rowOnes_lt_mid_eq x y i hlt).symm ▸ hr, hlt⟩⟩
  have hSB_eq : SB.card = (Finset.univ.filter fun i : Fin n =>
      rowSplitMid n < i.val ∧ bobRowOnesRaw y i = 2).card := by
    congr 1; ext i; simp only [SB, S, Finset.mem_filter, Finset.mem_univ, true_and, isGoodRow, decide_eq_true_eq]
    exact ⟨fun ⟨hr, hgt⟩ => ⟨hgt, (rowOnes_gt_mid_eq x y i hgt) ▸ hr⟩,
      fun ⟨hgt, hr⟩ => ⟨(rowOnes_gt_mid_eq x y i hgt).symm ▸ hr, hgt⟩⟩
  have hSM_eq : SM.card = if (aliceRowMidClamp x).val + (bobRowMidClamp y).val = 2 then 1 else 0 := by
    let rMid : Fin n := ⟨rowSplitMid n, hmid_lt⟩
    have hmid_mem : isGoodRow A rMid = true ↔ (aliceRowMidClamp x).val + (bobRowMidClamp y).val = 2 := by
      dsimp only [isGoodRow, aliceRowMidClamp, bobRowMidClamp]; simp only [hmid_lt, ↓reduceDIte]
      rw [decide_eq_true_eq, rowOnes_split x y rMid, ← clamp3_add_eq_two_iff]
    by_cases hm : isGoodRow A rMid = true
    · have hsing : SM = {rMid} := by
        ext i; simp only [SM, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, hi⟩ => Fin.ext hi, fun h => h ▸ ⟨hm, rfl⟩⟩
      have hmid := hmid_mem.mp hm; rw [hsing, Finset.card_singleton]; simp only [hmid, ↓reduceIte]
    · have hemp : SM = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
        simp only [SM, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hir : i = rMid := Fin.ext hi.2; rw [hir] at hi; exact hm hi.1
      have hmid : (aliceRowMidClamp x).val + (bobRowMidClamp y).val ≠ 2 := fun h => hm (hmid_mem.mpr h)
      rw [hemp, Finset.card_empty]; simp only [hmid, ↓reduceIte]
  dsimp only [goodRowCount, aliceRowGoodClamp, bobRowGoodClamp]; change S.card = 1 ↔ _
  rw [hS, hSA_eq, hSB_eq, hSM_eq]; exact (clamp2_val_eq_one_iff _ _ _ (by split_ifs <;> omega)).symm

private def aliceColClamp {n : Nat} (x : (rowBalancedPart n).AliceInput) (c : Fin n) : Fin 4 :=
  clamp3 (Finset.univ.filter fun i : Fin n =>
    ∃ h : (rowBalancedPart n).side (matIdx n i c) = false, x ⟨matIdx n i c, h⟩ = true).card

private def bobColClamp {n : Nat} (y : (rowBalancedPart n).BobInput) (c : Fin n) : Fin 4 :=
  clamp3 (Finset.univ.filter fun i : Fin n =>
    ∃ h : (rowBalancedPart n).side (matIdx n i c) = true, y ⟨matIdx n i c, h⟩ = true).card

private theorem rowBalancedPart_isGoodCol_iff {n : Nat}
    (x : (rowBalancedPart n).AliceInput) (y : (rowBalancedPart n).BobInput) (c : Fin n) :
    isGoodCol ((rowBalancedPart n).combine x y) c = true ↔
      ∃ s : Fin 3, (aliceColClamp x c).val = s.val ∧ (bobColClamp y c).val = 2 - s.val := by
  have hcol : colOnes ((rowBalancedPart n).combine x y) c =
      (Finset.univ.filter fun i : Fin n =>
        ∃ h : (rowBalancedPart n).side (matIdx n i c) = false, x ⟨matIdx n i c, h⟩ = true).card +
      (Finset.univ.filter fun i : Fin n =>
        ∃ h : (rowBalancedPart n).side (matIdx n i c) = true, y ⟨matIdx n i c, h⟩ = true).card :=
    rowBalancedPart_card_split x y (fun i => matIdx n i c)
      (fun i => matEntry ((rowBalancedPart n).combine x y) i c) (fun _ => rfl)
  dsimp only [isGoodCol, aliceColClamp, bobColClamp]; rw [decide_eq_true_eq, hcol, ← clamp3_add_eq_two_iff]
  constructor
  · intro hab; refine ⟨⟨(clamp3 _).val, by omega⟩, rfl, by dsimp; omega⟩
  · rintro ⟨s, ha, hb⟩; have hs := s.isLt
    have ha3 := Nat.lt_succ_iff.mp (clamp3 (Finset.univ.filter fun i : Fin n =>
      ∃ h : (rowBalancedPart n).side (matIdx n i c) = false, x ⟨matIdx n i c, h⟩ = true).card).isLt
    have hb3 := Nat.lt_succ_iff.mp (clamp3 (Finset.univ.filter fun i : Fin n =>
      ∃ h : (rowBalancedPart n).side (matIdx n i c) = true, y ⟨matIdx n i c, h⟩ = true).card).isLt
    omega

private def rowSumMatches {n : Nat} (gm : Fin 12) (y : (rowBalancedPart n).BobInput) (wantOne : Bool) : Bool :=
  decide ((gm.val / 4 + (if gm.val % 4 + (bobRowMidClamp y).val = 2 then 1 else 0) +
    (bobRowGoodClamp y).val = 1) = wantOne)

private def aliceRowSummary {n : Nat} (x : (rowBalancedPart n).AliceInput) : Fin 12 :=
  ⟨(aliceRowGoodClamp x).val * 4 + (aliceRowMidClamp x).val, by
    have := (aliceRowGoodClamp x).isLt; have := (aliceRowMidClamp x).isLt; omega⟩

private theorem pack2_lt {A B a b : Nat} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h : a * B + b < (a + 1) * B := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact lt_of_lt_of_le h (Nat.mul_le_mul_right B ha)

private theorem pack2_div {B a b : Nat} (hb : b < B) : (a * B + b) / B = a := by
  have hB : 0 < B := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem pack2_mod {B a b : Nat} (hb : b < B) : (a * B + b) % B = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem rowSumMatches_aliceRowSummary {n : Nat} (hn : 0 < n)
    (x : (rowBalancedPart n).AliceInput) (y : (rowBalancedPart n).BobInput) (wantOne : Bool) :
    rowSumMatches (aliceRowSummary x) y wantOne = true ↔
      (goodRowCount ((rowBalancedPart n).combine x y) = 1 ↔ wantOne = true) := by
  have h1 : (aliceRowSummary x).val / 4 = (aliceRowGoodClamp x).val := pack2_div (aliceRowMidClamp x).isLt
  have h2 : (aliceRowSummary x).val % 4 = (aliceRowMidClamp x).val := pack2_mod (aliceRowMidClamp x).isLt
  simp only [rowSumMatches, decide_eq_true_eq]
  rw [h1, h2, rowBalancedPart_goodRowCount_eq_one_iff hn x y]; cases wantOne <;> simp

private def emptyRect (X Y : Type) : BoolRect X Y := { A := fun _ => false, B := fun _ => false }

private def goodColRect1 {n : Nat} (cs : Fin (3 * n)) :
    BoolRect (rowBalancedPart n).AliceInput (rowBalancedPart n).BobInput :=
  if hn : 0 < n then
    let c : Fin n := ⟨cs.val / 3, Nat.div_lt_of_lt_mul (by have := cs.isLt; omega)⟩
    let s : Fin 3 := ⟨cs.val % 3, Nat.mod_lt _ (by decide)⟩
    { A := fun x => decide ((aliceColClamp x c).val = s.val)
      B := fun y => decide ((bobColClamp y c).val = 2 - s.val) }
  else emptyRect _ _

private theorem goodColRect1_mem {n : Nat} (hn : 0 < n) (x : (rowBalancedPart n).AliceInput)
    (y : (rowBalancedPart n).BobInput) (c : Fin n) (s : Fin 3) (hc3 : c.val * 3 + s.val < 3 * n) :
    (goodColRect1 ⟨c.val * 3 + s.val, hc3⟩).mem x y = true ↔
      (aliceColClamp x c).val = s.val ∧ (bobColClamp y c).val = 2 - s.val := by
  dsimp only [goodColRect1, BoolRect.mem]; simp only [hn, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
  have hd : (⟨(c.val * 3 + s.val) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = c := Fin.ext (pack2_div s.isLt)
  rw [hd, pack2_mod s.isLt]

private theorem exists_goodColRect1_iff {n : Nat} (hn : 0 < n)
    (x : (rowBalancedPart n).AliceInput) (y : (rowBalancedPart n).BobInput) :
    (∃ cs : Fin (3 * n), (goodColRect1 cs).mem x y = true) ↔ 1 ≤ goodColCount ((rowBalancedPart n).combine x y) := by
  constructor
  · rintro ⟨cs, hcs⟩; dsimp only [goodColRect1, BoolRect.mem] at hcs
    simp only [hn, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hcs
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (rowBalancedPart_isGoodCol_iff x y _).mpr ⟨⟨cs.val % 3, Nat.mod_lt _ (by decide)⟩, hcs⟩⟩⟩
  · intro h1; obtain ⟨c, hc⟩ := Finset.card_pos.mp h1
    obtain ⟨s, ha, hb⟩ := (rowBalancedPart_isGoodCol_iff x y c).mp (Finset.mem_filter.mp hc).2
    have hc3 : c.val * 3 + s.val < 3 * n := by have := c.isLt; have := s.isLt; omega
    exact ⟨_, (goodColRect1_mem hn x y c s hc3).mpr ⟨ha, hb⟩⟩

private def twoGoodColRect {n : Nat} (p : Fin (9 * n * n)) :
    BoolRect (rowBalancedPart n).AliceInput (rowBalancedPart n).BobInput :=
  if hn : 0 < n then
    let c₁s₁ : Fin (3 * n) := ⟨p.val / (3 * n), Nat.div_lt_of_lt_mul (by have := p.isLt; nlinarith)⟩
    let c₂s₂ : Fin (3 * n) := ⟨p.val % (3 * n), Nat.mod_lt _ (by omega)⟩
    { A := fun x => decide (c₁s₁.val / 3 < c₂s₂.val / 3) && (goodColRect1 c₁s₁).A x && (goodColRect1 c₂s₂).A x
      B := fun y => (goodColRect1 c₁s₁).B y && (goodColRect1 c₂s₂).B y }
  else emptyRect _ _

private theorem exists_twoGoodColRect_iff {n : Nat} (hn : 0 < n)
    (x : (rowBalancedPart n).AliceInput) (y : (rowBalancedPart n).BobInput) :
    (∃ p : Fin (9 * n * n), (twoGoodColRect p).mem x y = true) ↔
      2 ≤ goodColCount ((rowBalancedPart n).combine x y) := by
  let S := Finset.univ.filter fun c : Fin n => isGoodCol ((rowBalancedPart n).combine x y) c = true
  have hmem_cs : ∀ c : Fin n, c ∈ S ↔ ∃ cs : Fin (3 * n), cs.val / 3 = c.val ∧ (goodColRect1 cs).mem x y = true := by
    intro c; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rowBalancedPart_isGoodCol_iff]
    constructor
    · rintro ⟨s, ha, hb⟩; have hc3 : c.val * 3 + s.val < 3 * n := by have := c.isLt; have := s.isLt; omega
      exact ⟨⟨c.val * 3 + s.val, hc3⟩, pack2_div s.isLt, (goodColRect1_mem hn x y c s hc3).mpr ⟨ha, hb⟩⟩
    · rintro ⟨cs, hdiv, hcs⟩; dsimp only [goodColRect1, BoolRect.mem] at hcs
      simp only [hn, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hcs
      have hc_eq : (⟨cs.val / 3, Nat.div_lt_of_lt_mul (by have := cs.isLt; omega)⟩ : Fin n) = c := Fin.ext hdiv
      rw [hc_eq] at hcs; exact ⟨⟨cs.val % 3, Nat.mod_lt _ (by decide)⟩, hcs⟩
  constructor
  · rintro ⟨p, hp⟩; dsimp only [twoGoodColRect, BoolRect.mem] at hp
    simp only [hn, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨⟨⟨hlt, hA1⟩, hA2⟩, ⟨hB1, hB2⟩⟩
    have hp1 : p.val / (3 * n) < 3 * n := Nat.div_lt_of_lt_mul (by have := p.isLt; nlinarith)
    have hdiv1 : (p.val / (3 * n)) / 3 < n := by omega
    have hdiv2 : (p.val % (3 * n)) / 3 < n := by have := Nat.mod_lt p.val (by omega : 0 < 3 * n); omega
    let c1 : Fin n := ⟨(p.val / (3 * n)) / 3, hdiv1⟩; let c2 : Fin n := ⟨(p.val % (3 * n)) / 3, hdiv2⟩
    have hc1 : c1 ∈ S := (hmem_cs c1).mpr ⟨⟨p.val / (3 * n), hp1⟩, rfl, by simp [BoolRect.mem]; exact ⟨hA1, hB1⟩⟩
    have hc2 : c2 ∈ S := (hmem_cs c2).mpr
      ⟨⟨p.val % (3 * n), Nat.mod_lt _ (by omega)⟩, rfl, by simp [BoolRect.mem]; exact ⟨hA2, hB2⟩⟩
    have hne : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; dsimp [c1, c2] at this; omega
    exact Finset.one_lt_card.mpr ⟨c1, hc1, c2, hc2, hne⟩
  · intro h2; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    obtain ⟨csa, hda, ha_mem⟩ := (hmem_cs a).mp ha; obtain ⟨csb, hdb, hb_mem⟩ := (hmem_cs b).mp hb
    have hmk : ∀ u v : Fin (3 * n), u.val / 3 < v.val / 3 → (goodColRect1 u).mem x y = true →
        (goodColRect1 v).mem x y = true → ∃ p : Fin (9 * n * n), (twoGoodColRect p).mem x y = true := by
      intro u v huv hu hv
      have h9 : u.val * (3 * n) + v.val < 9 * n * n := (pack2_lt u.isLt v.isLt).trans_eq (by ring)
      have hdiv : (u.val * (3 * n) + v.val) / (3 * n) = u.val := pack2_div v.isLt
      have hmod : (u.val * (3 * n) + v.val) % (3 * n) = v.val := pack2_mod v.isLt
      refine ⟨⟨u.val * (3 * n) + v.val, h9⟩, ?_⟩
      simp only [twoGoodColRect, BoolRect.mem, hn, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, hdiv, hmod]
      simp only [BoolRect.mem, Bool.and_eq_true] at hu hv; simp [huv, hu.1, hu.2, hv.1, hv.2]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hmk csa csb (by rw [hda, hdb]; exact hlt) ha_mem hb_mem
    · exact hmk csb csa (by rw [hdb, hda]; exact hgt) hb_mem ha_mem

private theorem polylogCost_knop_ub :
    PolylogCost (fun n => n * n) (fun n => Nat.clog 2 (108 * n * n + 3 * n + 13)) := by
  refine polylogCost_of_le (fun n => ?_) (polylogCost_add
    (polylogCost_add (polylogCost_log _) (polylogCost_log _)) (polylogCost_const _ 9))
  have h1 : 108 * n * n + 3 * n + 13 ≤ 256 * (n * n + 2) := by nlinarith
  have h256 : 256 * (n * n + 2) ≤ 2 ^ (Nat.log 2 (n * n + 2) + 9) := by
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n * n + 2); rw [Nat.succ_eq_add_one] at hpow
    have hpow9 : 2 ^ (Nat.log 2 (n * n + 2) + 9) = 256 * 2 ^ (Nat.log 2 (n * n + 2) + 1) := by
      rw [show Nat.log 2 (n * n + 2) + 9 = (Nat.log 2 (n * n + 2) + 1) + 8 by omega,
        Nat.pow_add, show 2 ^ 8 = 256 by decide]; ring
    nlinarith [hpow]
  exact ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (h1.trans h256)).trans (by omega)

/-- **Knop `Claim 4.29.1(a)` (`knopFnPrimeFamily ∈ DP_op`):**
Using `colBalancedPart n` (transposed via `matTranspose` to `rowBalancedPart n`), `dpMeasure`
cost of `knopFnPrime n` is at most `Nat.clog 2 (108 * n * n + 3 * n + 13) = O(log n)`. -/
theorem claim_4_29_1_dp_op : InDP_op knopFnPrimeFamily := by
  refine (inBestPartClass_iff_exists_balanced dpMeasure.toLowerBoundCommMeasure
    knopFnPrimeFamily).mpr ⟨colBalancedPart, colBalancedPart_isBalanced,
      fun n => Nat.clog 2 (108 * n * n + 3 * n + 13), polylogCost_knop_ub, fun n => ?_⟩
  dsimp only [knopFnPrimeFamily]; rw [dpMeasure_cost_le_iff]
  let k := Nat.clog 2 (108 * n * n + 3 * n + 13)
  by_cases hn0 : n = 0
  · subst hn0; refine ⟨fun _ => emptyRect _ _, fun _ => emptyRect _ _, fun x y => ?_⟩
    have hfn : evalUnderPartition (knopFnPrime 0) (colBalancedPart 0) x y = false := by
      dsimp only [evalUnderPartition, knopFnPrime, goodRowCount]; simp
    simp [hfn, emptyRect, BoolRect.mem]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let ϕX : (colBalancedPart n).AliceInput → (rowBalancedPart n).AliceInput := fun x ⟨idx, h⟩ =>
    x ⟨colMajorIdx n idx, by dsimp only [colBalancedPart]; rw [colMajorIdx_invol]; exact h⟩
  let ϕY : (colBalancedPart n).BobInput → (rowBalancedPart n).BobInput := fun y ⟨idx, h⟩ =>
    y ⟨colMajorIdx n idx, by dsimp only [colBalancedPart]; rw [colMajorIdx_invol]; exact h⟩
  have hrel : ∀ x y, evalUnderPartition (knopFnPrime n) (colBalancedPart n) x y =
      decide (goodColCount ((rowBalancedPart n).combine (ϕX x) (ϕY y)) = 1 ∧
        goodRowCount ((rowBalancedPart n).combine (ϕX x) (ϕY y)) ≠ 1) := by
    intro x y; let M : Fin (n * n) → Bool := (rowBalancedPart n).combine (ϕX x) (ϕY y)
    have hcomb : (colBalancedPart n).combine x y = matTranspose M := by
      funext idx; dsimp only [matTranspose, M, VarPartition.combine, colBalancedPart, rowBalancedPart, ϕX, ϕY]
      split_ifs
      · exact congrArg x (Subtype.ext (by dsimp only; exact (colMajorIdx_invol idx).symm))
      · exact congrArg y (Subtype.ext (by dsimp only; exact (colMajorIdx_invol idx).symm))
    dsimp only [evalUnderPartition, knopFnPrime]; rw [hcomb, (goodCounts_transpose M).1, (goodCounts_transpose M).2]
  suffices hrow : HasDPCost (fun (x : (rowBalancedPart n).AliceInput) (y : (rowBalancedPart n).BobInput) =>
      decide (goodColCount ((rowBalancedPart n).combine x y) = 1 ∧
        goodRowCount ((rowBalancedPart n).combine x y) ≠ 1)) k from hasDPCost_pullback ϕX ϕY hrel hrow
  have hpow : 108 * n * n + 3 * n + 13 ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) _
  let R : Fin (2 ^ k) → BoolRect (rowBalancedPart n).AliceInput (rowBalancedPart n).BobInput := fun idx =>
    if h : idx.val < 36 * n then
      let cs : Fin (3 * n) := ⟨idx.val / 12, Nat.div_lt_of_lt_mul (by omega)⟩
      let gm : Fin 12 := ⟨idx.val % 12, Nat.mod_lt _ (by decide)⟩
      { A := fun x => decide (aliceRowSummary x = gm) && (goodColRect1 cs).A x
        B := fun y => rowSumMatches gm y false && (goodColRect1 cs).B y }
    else emptyRect _ _
  let T : Fin (2 ^ k) → BoolRect (rowBalancedPart n).AliceInput (rowBalancedPart n).BobInput :=
    fun idx => if h : idx.val < 9 * n * n then twoGoodColRect ⟨idx.val, h⟩ else emptyRect _ _
  refine ⟨R, T, fun x y => ?_⟩
  have hR : (∃ w : Fin (2 ^ k), (R w).mem x y = true) ↔
      1 ≤ goodColCount ((rowBalancedPart n).combine x y) ∧ goodRowCount ((rowBalancedPart n).combine x y) ≠ 1 := by
    rw [← exists_goodColRect1_iff hn x y]; constructor
    · rintro ⟨w, hw⟩; dsimp only [R] at hw; split_ifs at hw with hlt
      · simp only [BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hw
        rcases hw with ⟨⟨hgm, hA⟩, ⟨hrow, hB⟩⟩
        rw [← hgm, rowSumMatches_aliceRowSummary hn x y false] at hrow
        exact ⟨⟨⟨w.val / 12, Nat.div_lt_of_lt_mul (by omega)⟩, by simp [BoolRect.mem]; exact ⟨hA, hB⟩⟩,
          fun h1 => by cases hrow.mp h1⟩
      · simp [emptyRect, BoolRect.mem] at hw
    · rintro ⟨⟨cs, hcs⟩, hne⟩; let idxVal := cs.val * 12 + (aliceRowSummary x).val
      have h36 : 36 * n ≤ 108 * n * n + 3 * n + 13 := by nlinarith
      have hlt : idxVal < 36 * n := by have := pack2_lt cs.isLt (aliceRowSummary x).isLt; omega
      refine ⟨⟨idxVal, lt_of_lt_of_le hlt (h36.trans hpow)⟩, ?_⟩; dsimp only [R]; simp only [hlt, ↓reduceDIte]
      have hd : (⟨idxVal / 12, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin (3 * n)) = cs :=
        Fin.ext (pack2_div (aliceRowSummary x).isLt)
      have hm : (⟨idxVal % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) = aliceRowSummary x :=
        Fin.ext (pack2_mod (aliceRowSummary x).isLt)
      simp only [BoolRect.mem, Bool.and_eq_true] at hcs
      rw [hd, hm]; simp [BoolRect.mem, rowSumMatches_aliceRowSummary hn x y false, hcs.1, hcs.2, hne]
  have hT : (∃ v : Fin (2 ^ k), (T v).mem x y = true) ↔ 2 ≤ goodColCount ((rowBalancedPart n).combine x y) := by
    rw [← exists_twoGoodColRect_iff hn x y]; constructor
    · rintro ⟨v, hv⟩; dsimp only [T] at hv; split_ifs at hv with hlt
      · exact ⟨_, hv⟩
      · simp [emptyRect, BoolRect.mem] at hv
    · rintro ⟨p, hp⟩; refine ⟨⟨p.val, lt_of_lt_of_le p.isLt (by nlinarith)⟩, ?_⟩
      dsimp only [T]; simp only [p.isLt, ↓reduceDIte]; exact hp
  rw [decide_eq_true_eq, hR, hT]; omega

/-- **Knop `Claim 4.29.1(b)` (`knopFnPrimeFamily ∈ coDP_op`):**
Under `rowBalancedPart n`, using `P ∨ (Q₁ ∧ ¬ Q₂) ↔ (P ∨ Q₁) ∧ ¬ (Q₂ ∧ ¬ P)`,
`coDPMeasure.cost (knopFnPrime n) (rowBalancedPart n) ≤ Nat.clog 2 (108 * n * n + 3 * n + 13)`. -/
theorem claim_4_29_1_codp_op : InCoDP_op knopFnPrimeFamily := by
  refine (inBestPartClass_iff_exists_balanced coDPMeasure.toLowerBoundCommMeasure
    knopFnPrimeFamily).mpr ⟨rowBalancedPart, rowBalancedPart_isBalanced,
      fun n => Nat.clog 2 (108 * n * n + 3 * n + 13), polylogCost_knop_ub, fun n => ?_⟩
  dsimp only [knopFnPrimeFamily]; rw [coDPMeasure_cost_le_iff]
  let k := Nat.clog 2 (108 * n * n + 3 * n + 13)
  by_cases hn0 : n = 0
  · subst hn0; refine ⟨fun _ => { A := fun _ => true, B := fun _ => true }, fun _ => emptyRect _ _, fun x y => ?_⟩
    have hfn : evalUnderPartition (knopFnPrime 0) (rowBalancedPart 0) x y = false := by
      dsimp only [evalUnderPartition, knopFnPrime, goodRowCount]; simp
    simp [negFn, hfn, emptyRect, BoolRect.mem]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hpow : 108 * n * n + 3 * n + 13 ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) _
  let R : Fin (2 ^ k) → BoolRect (rowBalancedPart n).AliceInput (rowBalancedPart n).BobInput := fun idx =>
    if h12 : idx.val < 12 then
      let gm : Fin 12 := ⟨idx.val, h12⟩
      { A := fun x => decide (aliceRowSummary x = gm), B := fun y => rowSumMatches gm y false }
    else if hrest : idx.val < 12 + 3 * n then goodColRect1 ⟨idx.val - 12, by omega⟩
    else emptyRect _ _
  let T : Fin (2 ^ k) → BoolRect (rowBalancedPart n).AliceInput (rowBalancedPart n).BobInput := fun idx =>
    if hT : idx.val < 108 * n * n then
      let p : Fin (9 * n * n) := ⟨idx.val / 12, Nat.div_lt_of_lt_mul (by nlinarith)⟩
      let gm : Fin 12 := ⟨idx.val % 12, Nat.mod_lt _ (by decide)⟩
      { A := fun x => decide (aliceRowSummary x = gm) && (twoGoodColRect p).A x
        B := fun y => rowSumMatches gm y true && (twoGoodColRect p).B y }
    else emptyRect _ _
  refine ⟨R, T, fun x y => ?_⟩
  have hR : (∃ w : Fin (2 ^ k), (R w).mem x y = true) ↔
      goodRowCount ((rowBalancedPart n).combine x y) ≠ 1 ∨ 1 ≤ goodColCount ((rowBalancedPart n).combine x y) := by
    rw [← exists_goodColRect1_iff hn x y]; constructor
    · rintro ⟨w, hw⟩; dsimp only [R] at hw; split_ifs at hw with h12 hrest
      · simp only [BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hw
        rw [← hw.1, rowSumMatches_aliceRowSummary hn x y false] at hw; exact Or.inl fun h1 => by cases hw.2.mp h1
      · exact Or.inr ⟨_, hw⟩
      · simp [emptyRect, BoolRect.mem] at hw
    · rintro (hne | ⟨cs, hcs⟩)
      · have hlt12 : (aliceRowSummary x).val < 12 := (aliceRowSummary x).isLt
        refine ⟨⟨(aliceRowSummary x).val, lt_of_lt_of_le hlt12 (le_trans (by nlinarith) hpow)⟩, ?_⟩
        dsimp only [R]; simp [hlt12, BoolRect.mem, rowSumMatches_aliceRowSummary hn x y false, hne]
      · have hnot12 : ¬ 12 + cs.val < 12 := by omega
        have hltR : 12 + cs.val < 12 + 3 * n := by have := cs.isLt; omega
        refine ⟨⟨12 + cs.val, lt_of_lt_of_le hltR (le_trans (by nlinarith) hpow)⟩, ?_⟩
        dsimp only [R]; simp only [hnot12, hltR, ↓reduceDIte]
        have hcs_eq : (⟨12 + cs.val - 12, by omega⟩ : Fin (3 * n)) = cs := Fin.ext (by dsimp; omega)
        simpa [hcs_eq] using hcs
  have hT : (∃ v : Fin (2 ^ k), (T v).mem x y = true) ↔
      2 ≤ goodColCount ((rowBalancedPart n).combine x y) ∧ goodRowCount ((rowBalancedPart n).combine x y) = 1 := by
    rw [← exists_twoGoodColRect_iff hn x y]; constructor
    · rintro ⟨v, hv⟩; dsimp only [T] at hv; split_ifs at hv with hlt
      · simp only [BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hv
        rcases hv with ⟨⟨hgm, hA⟩, ⟨hrow, hB⟩⟩
        rw [← hgm, rowSumMatches_aliceRowSummary hn x y true] at hrow
        exact ⟨⟨⟨v.val / 12, Nat.div_lt_of_lt_mul (by nlinarith)⟩,
          by simp [BoolRect.mem]; exact ⟨hA, hB⟩⟩, hrow.mpr rfl⟩
      · simp [emptyRect, BoolRect.mem] at hv
    · rintro ⟨⟨p, hp⟩, heq⟩; let idxVal := p.val * 12 + (aliceRowSummary x).val
      have h108 : 108 * n * n ≤ 108 * n * n + 3 * n + 13 := by omega
      have hlt9 : idxVal < 9 * n * n * 12 := pack2_lt p.isLt (aliceRowSummary x).isLt
      have hlt : idxVal < 108 * n * n := by rw [show 9 * n * n * 12 = 108 * n * n by ring] at hlt9; exact hlt9
      refine ⟨⟨idxVal, lt_of_lt_of_le hlt (h108.trans hpow)⟩, ?_⟩; dsimp only [T]; simp only [hlt, ↓reduceDIte]
      have hd : (⟨idxVal / 12, Nat.div_lt_of_lt_mul (by nlinarith)⟩ : Fin (9 * n * n)) = p :=
        Fin.ext (pack2_div (aliceRowSummary x).isLt)
      have hm : (⟨idxVal % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) = aliceRowSummary x :=
        Fin.ext (pack2_mod (aliceRowSummary x).isLt)
      simp only [BoolRect.mem, Bool.and_eq_true] at hp
      rw [hd, hm]; simp [BoolRect.mem, rowSumMatches_aliceRowSummary hn x y true, hp.1, hp.2, heq]
  dsimp only [negFn, evalUnderPartition, knopFnPrime]
  rw [Bool.not_eq_true', decide_eq_false_iff_not, hR, hT]; omega

-- Extend `S ⊆ T` (`S.card + d ≤ T.card`) to `U` with `S ⊆ U ⊆ T` and `U.card = S.card + d`.
private theorem finset_extend_card {α : Type} [DecidableEq α] :
    ∀ (d : Nat) (S T : Finset α), S ⊆ T → S.card + d ≤ T.card →
      ∃ U : Finset α, S ⊆ U ∧ U ⊆ T ∧ U.card = S.card + d := by
  intro d; induction d with
  | zero => intro S T hST _; exact ⟨S, Finset.Subset.rfl, hST, rfl⟩
  | succ d ih =>
      intro S T hST hle
      have hsub_ne : (T \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 => by
        have hceq := le_antisymm (Finset.card_le_card hST)
          (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0))
        omega
      obtain ⟨a, ha⟩ := hsub_ne; obtain ⟨haT, haS⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨U, hSU, hUT, hUcard⟩ := ih (insert a S) T
        (Finset.insert_subset_iff.mpr ⟨haT, hST⟩) (by rw [Finset.card_insert_of_notMem haS]; omega)
      exact ⟨U, (Finset.subset_insert a S).trans hSU, hUT,
        by rw [Finset.card_insert_of_notMem haS] at hUcard; omega⟩

-- Monochromatic Alice (or Bob) columns in a balanced partition have size `≤ n / 2`.
private theorem monoCols_card_le_half {n : Nat} (hn : 2 ≤ n) (part : VarPartition (n * n))
    (hbal : part.IsBalanced) (b : Bool)
    (C : Finset (Fin n)) (hC : ∀ j ∈ C, ∀ i : Fin n, part.side (matIdx n i j) = b) :
    C.card ≤ n / 2 := by
  let S := Finset.univ.filter fun k : Fin (n * n) => part.side k = b
  let img : Fin n × Fin n → Fin (n * n) := fun p => matIdx n p.1 p.2
  have hinj : Function.Injective img := fun p q h => by
    rcases matIdx_eq_iff.mp h with ⟨h1, h2⟩; exact Prod.ext h1 h2
  have hsub : (Finset.univ ×ˢ C).image img ⊆ S := by
    intro k hk; rw [Finset.mem_image] at hk; obtain ⟨⟨i, j⟩, hij, rfl⟩ := hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC j (Finset.mem_product.mp hij).2 i⟩
  have hcard1 : n * C.card ≤ S.card := by
    have hci := Finset.card_image_of_injective (Finset.univ ×ˢ C) hinj
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hci
    exact hci ▸ Finset.card_le_card hsub
  have hbound : (n * n + 1) / 2 < n * (n / 2 + 1) := by
    let m := n / 2; have hm := Nat.div_add_mod n 2
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hev : n = 2 * m := by dsimp [m]; omega
      rw [hev]
      have hsq : (2 * m * (2 * m) + 1) / 2 = 2 * (m * m) := by
        rw [show 2 * m * (2 * m) = 4 * (m * m) by ring]; omega
      have hhalf : 2 * m / 2 = m := by omega
      rw [hhalf]; nlinarith [hsq]
    · have hod : n = 2 * m + 1 := by dsimp [m]; omega
      rw [hod]
      have hsq : ((2 * m + 1) * (2 * m + 1) + 1) / 2 = 2 * (m * m + m) + 1 := by
        rw [show (2 * m + 1) * (2 * m + 1) + 1 = 4 * (m * m + m) + 2 by ring]; omega
      have hhalf : (2 * m + 1) / 2 = m := by omega
      have h1m : 1 ≤ m := by dsimp [m]; omega
      rw [hhalf]; nlinarith [hsq]
  have hlt : C.card < n / 2 + 1 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hcard1.trans (hbal.sideCount_le b)) hbound)
  omega

-- Shared two-point Boolean filter cardinality lemma for Case 1 and Case 2.
private theorem card_filter_two_bools {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Bool) (a b : α) (hab : a ≠ b) (u v : Bool)
    (hP : ∀ z : α, P z = true ↔ (z = a ∧ u = true) ∨ (z = b ∧ v = true)) :
    (Finset.univ.filter fun z : α => P z = true).card = (if u then 1 else 0) + (if v then 1 else 0) := by
  have hf : (Finset.univ.filter fun z : α => P z = true) =
      (if u then {a} else ∅) ∪ (if v then {b} else ∅) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hP]
    cases u <;> cases v <;> simp
  have hd : Disjoint (if u then ({a} : Finset α) else ∅) (if v then {b} else ∅) := by
    cases u <;> cases v <;> first | (simp; done) | simp [hab]
  rw [hf, Finset.card_union_of_disjoint hd]
  cases u <;> cases v <;> simp

-- Shared intersection-embedding card helper for Case 1 and Case 2 reductions.
private theorem card_filter_inter_emb {u n : Nat} (e : Fin u ↪ Fin n)
    (P : Fin n → Bool) (A B : Finset (Fin u))
    (hP : ∀ j, P j = true ↔ ∃ t : Fin u, e t = j ∧ t ∈ A ∧ t ∈ B) :
    (Finset.univ.filter fun j => P j = true).card = (A ∩ B).card := by
  have hab : (A ∩ B).card = (Finset.univ.filter fun t : Fin u => t ∈ A ∧ t ∈ B).card := by
    congr 1; ext t; simp [Finset.mem_inter]
  rw [hab, ← Finset.card_map e]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hP]
  exact ⟨fun ⟨t, htj, ha, hb⟩ => ⟨t, ⟨ha, hb⟩, htj⟩, fun ⟨t, ⟨ha, hb⟩, htj⟩ => ⟨t, htj, ha, hb⟩⟩

-- Case-1 helper (`mixedCols.card ≤ n / 2 - 1`): embed `Unique-INTER_{n - 3}` with `b₀ = false`.
private theorem claim_4_29_2_case1 {n c : Nat} (hn : 12 ≤ n) (part : VarPartition (n * n))
    (hP_all : HasCCCost (evalUnderPartition (knopFnPrime n) part) c)
    (jA jB : Fin n)
    (hjA_side : ∀ i : Fin n, part.side (matIdx n i jA) = false)
    (hjB_side : ∀ i : Fin n, part.side (matIdx n i jB) = true) :
    ((n - 4) / 8) / 180000 ≤ c + 6 := by
  let m' := (n - 4) / 8
  have hm' : 1 ≤ m' := by omega
  have hjAB_ne : jA ≠ jB := fun h => by
    have h0 := hjA_side ⟨0, by omega⟩; have h1 := hjB_side ⟨0, by omega⟩; rw [h, h1] at h0; cases h0
  let u := n - 3
  have hV : 4 * m' - 1 ≤ u := by omega
  have hn0 : 0 < n := by omega
  let embedMat (x y : Assignment u) (idx : Fin (n * n)) : Bool :=
    let p := matDecompose hn0 idx
    if hlast : n - 3 ≤ p.1.val then true
    else if p.2 = jA then x ⟨p.1.val, by omega⟩ else if p.2 = jB then y ⟨p.1.val, by omega⟩ else false
  let ϕX : Assignment u → part.AliceInput := fun x ⟨idx, _⟩ =>
    let p := matDecompose hn0 idx
    if hlast : n - 3 ≤ p.1.val then true else if p.2 = jA then x ⟨p.1.val, by omega⟩ else false
  let ϕY : Assignment u → part.BobInput := fun y ⟨idx, _⟩ =>
    let p := matDecompose hn0 idx
    if hlast : n - 3 ≤ p.1.val then true else if p.2 = jB then y ⟨p.1.val, by omega⟩ else false
  have hcomb : ∀ x y, part.combine (ϕX x) (ϕY y) = embedMat x y := fun x y => by
    funext idx; dsimp only [VarPartition.combine, embedMat, ϕX, ϕY]
    by_cases hlast : n - 3 ≤ (matDecompose hn0 idx).1.val
    · by_cases hs : part.side idx = false <;> simp [hlast, hs]
    · by_cases hs : part.side idx = false
      · by_cases hja : (matDecompose hn0 idx).2 = jA
        · simp [hlast, hs, hja]
        · by_cases hjb : (matDecompose hn0 idx).2 = jB
          · have ht := hjB_side (matDecompose hn0 idx).1; rw [← hjb, matIdx_matDecompose, hs] at ht; cases ht
          · simp [hlast, hs, hja, hjb]
      · by_cases hja : (matDecompose hn0 idx).2 = jA
        · have hf := hjA_side (matDecompose hn0 idx).1; rw [← hja, matIdx_matDecompose] at hf; exact absurd hf hs
        · by_cases hjb : (matDecompose hn0 idx).2 = jB
          · simp [hlast, hs, hjb, Ne.symm hjAB_ne]
          · simp [hlast, hs, hja, hjb]
  obtain ⟨P, hPc, hPev⟩ := hasCCCost_pullback ϕX ϕY
    (fun x y => show knopFnPrime n (embedMat x y) = evalUnderPartition (knopFnPrime n) part
      (ϕX x) (ϕY y) from by dsimp only [evalUnderPartition]; rw [hcomb]) hP_all
  have hcols_zero : ∀ x y, goodColCount (embedMat x y) = 0 := fun x y => by
    dsimp only [goodColCount]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _ hgood
    dsimp only [isGoodCol] at hgood; rw [decide_eq_true_eq] at hgood
    have hge3 : 3 ≤ colOnes (embedMat x y) j := by
      dsimp only [colOnes]
      let R3 : Finset (Fin n) := {⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
      have hsub : R3 ⊆ Finset.univ.filter fun i : Fin n => matEntry (embedMat x y) i j = true := fun i hi => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [R3, Finset.mem_insert, Finset.mem_singleton] at hi
        have hge : n - 3 ≤ i.val := by rcases hi with rfl | rfl | rfl <;> (dsimp only; omega)
        simp only [matEntry, embedMat, matDecompose_matIdx, hge, ↓reduceDIte]
      have hc3 : R3.card = 3 := by
        dsimp only [R3]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [Fin.ext_iff] <;> omega
      exact hc3 ▸ Finset.card_le_card hsub
    omega
  have hrow_iff : ∀ x y (i : Fin n), isGoodRow (embedMat x y) i = true ↔
      ∃ h : i.val < u, x ⟨i.val, h⟩ = true ∧ y ⟨i.val, h⟩ = true := fun x y i => by
    dsimp only [isGoodRow]; rw [decide_eq_true_eq]
    by_cases hlast : n - 3 ≤ i.val
    · have hfull : rowOnes (embedMat x y) i = n := by
        dsimp only [rowOnes]
        rw [Finset.filter_eq_self.mpr (fun j _ => by
          simp only [matEntry, embedMat, matDecompose_matIdx, hlast, ↓reduceDIte]),
          Finset.card_univ, Fintype.card_fin]
      rw [hfull]; exact ⟨fun h => by omega, fun ⟨h, _⟩ => by omega⟩
    · have hlt : i.val < u := by omega
      have hAB : rowOnes (embedMat x y) i =
          (if x ⟨i.val, hlt⟩ then 1 else 0) + (if y ⟨i.val, hlt⟩ then 1 else 0) :=
        card_filter_two_bools (fun j => matEntry (embedMat x y) i j) jA jB hjAB_ne
          (x ⟨i.val, hlt⟩) (y ⟨i.val, hlt⟩) fun j => by
            simp only [matEntry, embedMat, matDecompose_matIdx, hlast, ↓reduceDIte]
            by_cases hja : j = jA
            · subst hja; simp [hjAB_ne]
            · by_cases hjb : j = jB
              · subst hjb; simp [hja]
              · simp [hja, hjb]
      rw [hAB]; cases hx : x ⟨i.val, hlt⟩ <;> cases hy : y ⟨i.val, hlt⟩ <;> simp [hlt, hx, hy]
  have hgoodRow_eq : ∀ A B : Finset (Fin u),
      goodRowCount (embedMat (finsetToAssign A) (finsetToAssign B)) = (A ∩ B).card := fun A B => by
    dsimp only [goodRowCount]
    have hlt_u : ∀ t : Fin u, t.val < n := fun t => Nat.lt_of_lt_of_le t.isLt (Nat.sub_le n 3)
    exact card_filter_inter_emb
      ⟨fun t => ⟨t.val, hlt_u t⟩, fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; exact hv)⟩
      (fun i => isGoodRow (embedMat (finsetToAssign A) (finsetToAssign B)) i) A B fun i => by
        rw [hrow_iff]; simp only [finsetToAssign, decide_eq_true_eq]
        exact ⟨fun ⟨hlt, ha, hb⟩ => ⟨⟨i.val, hlt⟩, rfl, ha, hb⟩, fun ⟨t, hti, ha, hb⟩ => hti ▸ ⟨t.isLt, ha, hb⟩⟩
  refine uniqueInter_promise_det_lb hm' hV false P hPc
    (fun A B hAB => by rw [hPev]; dsimp only [knopFnPrime]; simp [hgoodRow_eq A B, (Finset.mem_filter.mp hAB).2])
    (fun A B hAB => by
      rw [hPev]; dsimp only [knopFnPrime]; simp [hgoodRow_eq A B, hcols_zero, (Finset.mem_filter.mp hAB).2])

-- Case-2 helper (`n / 2 ≤ mixedCols.card`): avoid ≤2-hit row `r` and embed `Unique-INTER` with `b₀ = true`.
private theorem claim_4_29_2_case2 {n c : Nat} (hn : 12 ≤ n) (part : VarPartition (n * n))
    (hP_all : HasCCCost (evalUnderPartition (knopFnPrime n) part) c)
    (mixedCols : Finset (Fin n)) (hmix_ge : n / 2 ≤ mixedCols.card)
    (haEx : ∀ j : Fin n, j ∈ mixedCols → ∃ i : Fin n, part.side (matIdx n i j) = false)
    (hbEx : ∀ j : Fin n, j ∈ mixedCols → ∃ i : Fin n, part.side (matIdx n i j) = true) :
    ((n - 4) / 8) / 180000 ≤ c + 6 := by
  let m' := (n - 4) / 8
  have hm' : 1 ≤ m' := by omega
  have hn0 : 0 < n := by omega
  classical
  let aRow (j : Fin n) : Fin n := if h : j ∈ mixedCols then Classical.choose (haEx j h) else ⟨0, hn0⟩
  let bRow (j : Fin n) : Fin n := if h : j ∈ mixedCols then Classical.choose (hbEx j h) else ⟨0, hn0⟩
  have haRow_side : ∀ {j}, j ∈ mixedCols → part.side (matIdx n (aRow j) j) = false := fun {j} hj => by
    dsimp only [aRow]; simp only [hj, ↓reduceDIte]; exact Classical.choose_spec (haEx j hj)
  have hbRow_side : ∀ {j}, j ∈ mixedCols → part.side (matIdx n (bRow j) j) = true := fun {j} hj => by
    dsimp only [bRow]; simp only [hj, ↓reduceDIte]; exact Classical.choose_spec (hbEx j hj)
  have hab_ne : ∀ {j}, j ∈ mixedCols → aRow j ≠ bRow j := fun hj heq => by
    have hf := haRow_side hj; have ht := hbRow_side hj; rw [heq, ht] at hf; cases hf
  let hitCols (r : Fin n) : Finset (Fin n) := mixedCols.filter fun j => aRow j = r ∨ bRow j = r
  have hfib : ∀ g : Fin n → Fin n,
      (∑ r : Fin n, (mixedCols.filter fun j => g j = r).card) = mixedCols.card := fun g => by
    rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hne => by
      dsimp [Function.onFun]; rw [Finset.disjoint_filter]; intro j _ h1 h2; exact hne (h1.symm.trans h2))]
    congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hm, _⟩ => hm, fun hm => ⟨g j, hm, rfl⟩⟩
  have hex_row : ∃ r : Fin n, (hitCols r).card ≤ 2 := by
    have hsum_le : (∑ r : Fin n, (hitCols r).card) ≤ 2 * mixedCols.card := by
      calc ∑ r : Fin n, (hitCols r).card
          ≤ ∑ r : Fin n, ((mixedCols.filter fun j => aRow j = r).card +
              (mixedCols.filter fun j => bRow j = r).card) := Finset.sum_le_sum fun r _ => by
                have hun : hitCols r = (mixedCols.filter fun j => aRow j = r) ∪
                    (mixedCols.filter fun j => bRow j = r) := by
                  ext j; simp only [hitCols, Finset.mem_union, Finset.mem_filter]; tauto
                rw [hun]; exact Finset.card_union_le _ _
        _ = 2 * mixedCols.card := by rw [Finset.sum_add_distrib, hfib aRow, hfib bRow]; omega
    have hmc_le : mixedCols.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ mixedCols
    by_contra hnone; push Not at hnone
    have h3 : 3 * n ≤ ∑ r : Fin n, (hitCols r).card := by
      calc 3 * n = ∑ _r : Fin n, 3 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
        _ ≤ ∑ r : Fin n, (hitCols r).card := Finset.sum_le_sum fun r _ => hnone r
    omega
  obtain ⟨r, hr_le⟩ := hex_row
  have hhit_sub : hitCols r ⊆ mixedCols := Finset.filter_subset _ _
  obtain ⟨outC, hhit_sub_out, hout_sub_mix, hout_card⟩ :=
    finset_extend_card (3 - (hitCols r).card) (hitCols r) mixedCols hhit_sub (by omega)
  have hout_card3 : outC.card = 3 := by omega
  obtain ⟨c₁, hc1_mem⟩ := Finset.card_pos.mp (by omega : 0 < outC.card)
  obtain ⟨c₂, hc2_mem⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc1_mem]; omega)
  have hc2_out : c₂ ∈ outC := (Finset.mem_erase.mp hc2_mem).2
  have hc12_ne : c₁ ≠ c₂ := (Finset.mem_erase.mp hc2_mem).1.symm
  let C := mixedCols \ outC
  have hC_card : 4 * m' - 1 ≤ C.card := by
    have hcs : C.card = mixedCols.card - outC.card := by
      dsimp only [C]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hout_sub_mix]
    omega
  let u := 4 * m' - 1
  have hV : 4 * m' - 1 ≤ u := le_rfl
  let CList := C.toList
  have hCList_len : u ≤ CList.length := by dsimp only [CList]; rw [Finset.length_toList]; exact hC_card
  let colEmb (t : Fin u) : Fin n := CList[t.val]'(lt_of_lt_of_le t.isLt hCList_len)
  have hcolEmb_mem : ∀ t : Fin u, colEmb t ∈ C := fun t => Finset.mem_toList.mp (List.getElem_mem _)
  have hcolEmb_inj : Function.Injective colEmb := fun _ _ h =>
    Fin.ext ((List.Nodup.getElem_inj_iff C.nodup_toList).mp h)
  have hcolEmb_mix : ∀ t, colEmb t ∈ mixedCols := fun t => (Finset.mem_sdiff.mp (hcolEmb_mem t)).1
  have hcolEmb_nout : ∀ t, colEmb t ∉ outC := fun t => (Finset.mem_sdiff.mp (hcolEmb_mem t)).2
  have hcolEmb_nohit : ∀ t, aRow (colEmb t) ≠ r ∧ bRow (colEmb t) ≠ r := fun t => by
    have hnh : colEmb t ∉ hitCols r := fun hm => hcolEmb_nout t (hhit_sub_out hm)
    simp only [hitCols, Finset.mem_filter, not_and, not_or] at hnh; exact hnh (hcolEmb_mix t)
  let embedMat (x y : Assignment u) (idx : Fin (n * n)) : Bool :=
    let p := matDecompose hn0 idx
    if p.2 ∈ outC then if p.1 = r then decide (p.2 = c₁ ∨ p.2 = c₂) else true
    else if h : ∃ t : Fin u, colEmb t = p.2 then
      let t := Classical.choose h
      if p.1 = aRow (colEmb t) then x t else if p.1 = bRow (colEmb t) then y t else false
    else false
  let ϕX : Assignment u → part.AliceInput := fun x ⟨idx, _⟩ =>
    let p := matDecompose hn0 idx
    if p.2 ∈ outC then if p.1 = r then decide (p.2 = c₁ ∨ p.2 = c₂) else true
    else if h : ∃ t : Fin u, colEmb t = p.2 then
      if p.1 = aRow (colEmb (Classical.choose h)) then x (Classical.choose h) else false
    else false
  let ϕY : Assignment u → part.BobInput := fun y ⟨idx, _⟩ =>
    let p := matDecompose hn0 idx
    if p.2 ∈ outC then if p.1 = r then decide (p.2 = c₁ ∨ p.2 = c₂) else true
    else if h : ∃ t : Fin u, colEmb t = p.2 then
      if p.1 = bRow (colEmb (Classical.choose h)) then y (Classical.choose h) else false
    else false
  have hcomb : ∀ x y, part.combine (ϕX x) (ϕY y) = embedMat x y := fun x y => by
    funext idx; dsimp only [VarPartition.combine, embedMat, ϕX, ϕY]
    by_cases hout : (matDecompose hn0 idx).2 ∈ outC
    · by_cases hs : part.side idx = false <;> simp [hs, hout]
    · by_cases hex : ∃ t : Fin u, colEmb t = (matDecompose hn0 idx).2
      · have ht := Classical.choose_spec hex; by_cases hs : part.side idx = false
        · by_cases hiA : (matDecompose hn0 idx).1 = aRow (colEmb (Classical.choose hex)) <;>
            by_cases hiB : (matDecompose hn0 idx).1 = bRow (colEmb (Classical.choose hex))
          · simp [hs, hout, hex, hiA]
          · simp [hs, hout, hex, hiA]
          · have hs' := hbRow_side (hcolEmb_mix (Classical.choose hex))
            rw [← hiB, ht, matIdx_matDecompose, hs] at hs'; cases hs'
          · simp [hs, hout, hex, hiA, hiB]
        · by_cases hiA : (matDecompose hn0 idx).1 = aRow (colEmb (Classical.choose hex))
          · have hs' := haRow_side (hcolEmb_mix (Classical.choose hex))
            rw [← hiA, ht, matIdx_matDecompose] at hs'; exact absurd hs' hs
          · by_cases hiB : (matDecompose hn0 idx).1 = bRow (colEmb (Classical.choose hex))
            · simp [hs, hout, hex, hiB, (hab_ne (hcolEmb_mix (Classical.choose hex))).symm]
            · simp [hs, hout, hex, hiA, hiB]
      · by_cases hs : part.side idx = false <;> simp [hs, hout, hex]
  obtain ⟨P, hPc, hPev⟩ := hasCCCost_pullback ϕX ϕY
    (fun x y => show knopFnPrime n (embedMat x y) = evalUnderPartition (knopFnPrime n) part
      (ϕX x) (ϕY y) from by dsimp only [evalUnderPartition]; rw [hcomb]) hP_all
  have hgoodRow_one : ∀ x y, goodRowCount (embedMat x y) = 1 := fun x y => by
    dsimp only [goodRowCount]
    have hset : (Finset.univ.filter fun i : Fin n => isGoodRow (embedMat x y) i = true) = {r} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGoodRow, decide_eq_true_eq, Finset.mem_singleton]
      by_cases hir : i = r
      · subst hir; have hr2 : rowOnes (embedMat x y) i = 2 := by
          dsimp only [rowOnes]
          have hf : (Finset.univ.filter fun j : Fin n => matEntry (embedMat x y) i j = true) = {c₁, c₂} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, matEntry, embedMat, matDecompose_matIdx]
            by_cases hout : j ∈ outC
            · simp [hout]
            · simp only [hout, ↓reduceIte]; by_cases hex : ∃ t : Fin u, colEmb t = j
              · simp only [hex, ↓reduceDIte]; have hnh := hcolEmb_nohit (Classical.choose hex)
                simp only [Ne.symm hnh.1, Ne.symm hnh.2, ↓reduceIte, Bool.false_eq_true, false_iff, not_or]
                exact ⟨fun h => hout (h ▸ hc1_mem), fun h => hout (h ▸ hc2_out)⟩
              · simp only [hex, ↓reduceDIte, Bool.false_eq_true, false_iff, not_or]
                exact ⟨fun h => hout (h ▸ hc1_mem), fun h => hout (h ▸ hc2_out)⟩
          rw [hf, Finset.card_pair hc12_ne]
        simp [hr2]
      · have hge3 : 3 ≤ rowOnes (embedMat x y) i := by
          dsimp only [rowOnes]
          have hsub : outC ⊆ Finset.univ.filter fun j : Fin n =>
              matEntry (embedMat x y) i j = true := fun j hj => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [matEntry, embedMat, matDecompose_matIdx, hj, hir, ↓reduceIte]
          exact hout_card3 ▸ Finset.card_le_card hsub
        exact ⟨fun h2 => by omega, fun h0 => absurd h0 hir⟩
    rw [hset, Finset.card_singleton]
  have hgoodCol_eq : ∀ A B : Finset (Fin u),
      goodColCount (embedMat (finsetToAssign A) (finsetToAssign B)) = (A ∩ B).card := fun A B => by
    dsimp only [goodColCount]
    refine card_filter_inter_emb ⟨colEmb, hcolEmb_inj⟩
      (fun j => isGoodCol (embedMat (finsetToAssign A) (finsetToAssign B)) j) A B fun j => by
      dsimp only [isGoodCol]; rw [decide_eq_true_eq]
      by_cases hout : j ∈ outC
      · have hge11 : 11 ≤ colOnes (embedMat (finsetToAssign A) (finsetToAssign B)) j := by
          dsimp only [colOnes]
          have hsub : (Finset.univ.erase r) ⊆ Finset.univ.filter fun i : Fin n =>
              matEntry (embedMat (finsetToAssign A) (finsetToAssign B)) i j = true := fun i hi => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [matEntry, embedMat, matDecompose_matIdx, hout, (Finset.mem_erase.mp hi).1, ↓reduceIte]
          have hcer : (Finset.univ.erase r).card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
          have := Finset.card_le_card hsub; omega
        exact ⟨fun h2 => by omega, fun ⟨t, ht, _⟩ => by
          have ht' : colEmb t = j := ht; rw [← ht'] at hout; exact absurd hout (hcolEmb_nout t)⟩
      · by_cases hex : ∃ t : Fin u, colEmb t = j
        · obtain ⟨t0, ht0⟩ := hex; have hne_ab := hab_ne (hcolEmb_mix t0)
          have hex' : ∃ t : Fin u, colEmb t = j := ⟨t0, ht0⟩
          have hcol_t : colOnes (embedMat (finsetToAssign A) (finsetToAssign B)) j =
              (if finsetToAssign A t0 then 1 else 0) + (if finsetToAssign B t0 then 1 else 0) :=
            card_filter_two_bools (fun i => matEntry (embedMat (finsetToAssign A) (finsetToAssign B)) i j)
              (aRow (colEmb t0)) (bRow (colEmb t0)) hne_ab (finsetToAssign A t0) (finsetToAssign B t0) fun i => by
                simp only [matEntry, embedMat, matDecompose_matIdx, hout, hex', ↓reduceIte, ↓reduceDIte]
                rw [hcolEmb_inj ((Classical.choose_spec hex').trans ht0.symm)]
                by_cases hia : i = aRow (colEmb t0)
                · subst hia; simp [hne_ab]
                · by_cases hib : i = bRow (colEmb t0)
                  · subst hib; simp [hne_ab.symm]
                  · simp [hia, hib]
          rw [hcol_t]; constructor
          · intro h2; cases ha : finsetToAssign A t0 <;> cases hb : finsetToAssign B t0 <;> simp [ha, hb] at h2
            exact ⟨t0, ht0, by simpa [finsetToAssign] using ha, by simpa [finsetToAssign] using hb⟩
          · rintro ⟨t, htj, ha, hb⟩
            have hteq : t = t0 := hcolEmb_inj ((htj : colEmb t = j).trans ht0.symm)
            subst hteq; simp [finsetToAssign, ha, hb]
        · have hzero : colOnes (embedMat (finsetToAssign A) (finsetToAssign B)) j = 0 := by
            dsimp only [colOnes]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _
            simp only [matEntry, embedMat, matDecompose_matIdx, hout, hex, ↓reduceIte, ↓reduceDIte]; decide
          rw [hzero]; exact ⟨fun h2 => Nat.noConfusion h2, fun ⟨t, htj, _⟩ => absurd ⟨t, htj⟩ hex⟩
  refine uniqueInter_promise_det_lb hm' hV true P hPc
    (fun A B hAB => by
      rw [hPev]; dsimp only [knopFnPrime]; simp [hgoodRow_one, hgoodCol_eq A B, (Finset.mem_filter.mp hAB).2])
    (fun A B hAB => by
      rw [hPev]; dsimp only [knopFnPrime]; simp [hgoodRow_one, hgoodCol_eq A B, (Finset.mem_filter.mp hAB).2])

/-- **Knop `Claim 4.29.2` (`P^{NP[1]}_op(fn') = Ω(n)`, hence `P_op(fn') = Ω(n)`):**
For every `n ≥ 12` and every balanced partition `Π : VarPartition (n * n)`,
`detCommMeasure.cost (knopFnPrime n) Π ≥ ((n - 4) / 8) / 180000 - 6`. -/
theorem claim_4_29_2_p_lb {n c : Nat} (hn : 12 ≤ n) (part : VarPartition (n * n))
    (hbal : part.IsBalanced) (hcost : detCommMeasure.cost (knopFnPrime n) part ≤ c) :
    ((n - 4) / 8) / 180000 ≤ c + 6 := by
  have hP_all := (detCommMeasure_cost_le_iff (knopFnPrime n) part c).mp hcost
  let allAlice (j : Fin n) : Bool := decide (∀ i : Fin n, part.side (matIdx n i j) = false)
  let allBob (j : Fin n) : Bool := decide (∀ i : Fin n, part.side (matIdx n i j) = true)
  let aliceCols := Finset.univ.filter fun j : Fin n => allAlice j = true
  let bobCols := Finset.univ.filter fun j : Fin n => allBob j = true
  let mixedCols := Finset.univ.filter fun j : Fin n => !allAlice j && !allBob j = true
  have hA_le : aliceCols.card ≤ n / 2 :=
    monoCols_card_le_half (by omega) part hbal false aliceCols fun j hj i => by
      dsimp only [aliceCols, allAlice] at hj; exact (decide_eq_true_eq.mp (Finset.mem_filter.mp hj).2) i
  have hB_le : bobCols.card ≤ n / 2 :=
    monoCols_card_le_half (by omega) part hbal true bobCols fun j hj i => by
      dsimp only [bobCols, allBob] at hj; exact (decide_eq_true_eq.mp (Finset.mem_filter.mp hj).2) i
  have hAB_disj : Disjoint aliceCols bobCols := by
    rw [Finset.disjoint_filter]; intro j _ hA hB; simp only [allAlice, allBob, decide_eq_true_eq] at hA hB
    have h0 := hA ⟨0, by omega⟩; have h1 := hB ⟨0, by omega⟩; rw [h0] at h1; cases h1
  have hAM_disj : Disjoint (aliceCols ∪ bobCols) mixedCols := by
    rw [Finset.disjoint_left]; intro j hj hm; dsimp only [aliceCols, bobCols, mixedCols] at hj hm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj hm
    cases hA : allAlice j <;> cases hB : allBob j <;> simp_all
  have hunion : (aliceCols ∪ bobCols) ∪ mixedCols = Finset.univ := by
    ext j; dsimp only [aliceCols, bobCols, mixedCols]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases allAlice j <;> cases allBob j <;> simp
  have hsum_cols : aliceCols.card + bobCols.card + mixedCols.card = n := by
    rw [← Finset.card_union_of_disjoint hAB_disj, ← Finset.card_union_of_disjoint hAM_disj,
      hunion, Finset.card_univ, Fintype.card_fin]
  by_cases hcase : mixedCols.card ≤ n / 2 - 1
  · obtain ⟨jA, hjA⟩ := Finset.card_pos.mp (by omega : 0 < aliceCols.card)
    obtain ⟨jB, hjB⟩ := Finset.card_pos.mp (by omega : 0 < bobCols.card)
    exact claim_4_29_2_case1 hn part hP_all jA jB
      (fun i => (decide_eq_true_eq.mp (Finset.mem_filter.mp hjA).2) i)
      (fun i => (decide_eq_true_eq.mp (Finset.mem_filter.mp hjB).2) i)
  · refine claim_4_29_2_case2 hn part hP_all mixedCols (by omega) (fun j hj => ?_) (fun j hj => ?_)
    · have hnb : allBob j = false := by
        have hm := (Finset.mem_filter.mp hj).2; cases hb : allBob j; rfl; simp [hb] at hm
      dsimp only [allBob] at hnb; rw [decide_eq_false_iff_not] at hnb; push Not at hnb
      obtain ⟨i, hi⟩ := hnb; exact ⟨i, Bool.eq_false_iff.mpr hi⟩
    · have hna : allAlice j = false := by
        have hm := (Finset.mem_filter.mp hj).2; cases ha : allAlice j; rfl; simp [ha] at hm
      dsimp only [allAlice] at hna; rw [decide_eq_false_iff_not] at hna; push Not at hna
      obtain ⟨i, hi⟩ := hna; exact ⟨i, Bool.eq_true_of_not_eq_false hi⟩

/-- `knopFnPrimeFamily ∉ P_op` (`Claim 4.29.2`). -/
theorem knopFnPrimeFamily_not_in_p_op : ¬ InP_op knopFnPrimeFamily := by
  refine bestPart_not_in_of_linear_lb detCommMeasure.toLowerBoundCommMeasure
    knopFnPrimeFamily 2 0 10100000
    (fun s _ => by dsimp only [knopFnPrimeFamily]; rw [Nat.add_zero, show 2 * s = s + s by omega, Nat.pow_add])
    fun s _ => ?_
  dsimp only [knopFnPrimeFamily]
  by_cases hs4 : s < 4
  · have h8 : 2 ^ s ≤ 8 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : s ≤ 3)).trans (by decide : 2 ^ 3 ≤ 8)
    omega
  · have hn12 : 12 ≤ 2 ^ s := le_trans (by decide : 12 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    obtain ⟨part, hbal, heq⟩ := bestCommCost_attained detCommMeasure.toLowerBoundCommMeasure (knopFnPrime (2 ^ s))
    have hlb := claim_4_29_2_p_lb hn12 part hbal (le_of_eq heq)
    omega

/-- **Unconditional `DP_op ∩ coDP_op ⊈ P_op` (`Claim 4.29.1–2`, Repaired `fn'`):**
`knopFnPrimeFamily ∈ DP_op ∩ coDP_op \ P_op`. -/
theorem dp_op_inter_codp_op_not_subset_p_op :
    ∃ F : BestPartFamily, InDP_op F ∧ InCoDP_op F ∧ ¬ InP_op F :=
  ⟨knopFnPrimeFamily, claim_4_29_1_dp_op, claim_4_29_1_codp_op, knopFnPrimeFamily_not_in_p_op⟩

end Theorem429

end PNP.Knop18BestPartSeparations


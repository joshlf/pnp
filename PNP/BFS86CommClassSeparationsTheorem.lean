/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFS86ProjectionReductionsAndCompleteCore
import PNP.GPWQueryToCommClassLiftingCore
import PNP.GPWCommunicationSeparations
import PNP.SherstovDiscrepancyAndCommLB
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Babai–Frankl–Simon (1986) Unconditional Communication Complexity Class Separations

This module establishes the full unconditional separation landscape of Babai, Frankl, and Simon
(*FOCS 1986*, pp. 337–347, `doi:10.1109/SFCS.1986.15`), combined with Razborov's (1992)
disjointness lower bound (imported from `PNP.GPWQueryToCommClassLiftingCore.disj_bpp_lb`) and
Forster's (2002) sign-rank lower bound (imported via `PNP.BFS86ProjectionReductionsAndCompleteCore`):

1. **`P^{cc} ⊊ RP^{cc} ⊆ NP^{cc}` and `P^{cc} ⊊ coRP^{cc} ⊆ coNP^{cc}` (`EQ_n`, `NEQ_n`):**
   `NEQ ∈ RP^{cc} \ P^{cc}` and `EQ ∈ coRP^{cc} \ P^{cc}` (via 3-bit public-coin inner-product
   tests vs. `2^n` fooling-set / rank lower bounds).
2. **`NP^{cc} ≠ coNP^{cc}` and `RP^{cc} ⊄ coNP^{cc}`, `coRP^{cc} ⊄ NP^{cc}` (`EQ_n`, `NEQ_n`):**
   `EQ ∈ coRP^{cc} ⊆ coNP^{cc}` yet `EQ ∉ NP^{cc}`; `NEQ ∈ RP^{cc} ⊆ NP^{cc}` yet `NEQ ∉ coNP^{cc}`.
3. **`BPP^{cc} ⊄ NP^{cc} ∪ coNP^{cc}` (`eqOrNeqFamily`):**
   Disjoint selector union `EQ_n ⊕ NEQ_n` (Alice holds a selector bit `b` and `x`, Bob holds `y`):
   computable in 4 bits in `BPP^{cc}`, yet reduces from both `EQ` and `NEQ` via `≤_{rect}`, hence
   lies in neither `NP^{cc}` nor `coNP^{cc}`. Consequently `RP^{cc} ⊊ BPP^{cc}` and
   `coRP^{cc} ⊊ BPP^{cc}`.
4. **`NP^{cc} ⊄ BPP^{cc}` and `coNP^{cc} ⊄ BPP^{cc}` (`DISJ_n`, `INTERSECT_n`):**
   Bridging directly to `PNP.GPWQueryToCommClassLiftingCore.disj_bpp_lb` (`R_{1/3}(DISJ_n) = Ω(n)`),
   both `stdDisjFamily ∈ coNP^{cc}` and `stdIntersectFamily ∈ NP^{cc}` lie outside `BPP^{cc}`,
   establishing that **`BPP^{cc}` is unconditionally incomparable with both `NP^{cc}` and
   `coNP^{cc}`**.
5. **`PP^{cc}`, `UPP^{cc}`, and `PSPACE^{cc}` Separations:**
   - `BPP^{cc} ⊊ PP^{cc}` (`DISJ ∈ coNP^{cc} ⊆ PP^{cc}`, `DISJ ∉ BPP^{cc}`).
   - `NP^{cc} ⊊ PP^{cc}` and `coNP^{cc} ⊊ PP^{cc}` (`eqOrNeqFamily ∈ BPP^{cc} ⊆ PP^{cc}`).
   - Direct discrepancy lower bound for `PP^{cc}` (`hasPPCost_discrepancy_lb` and
     `ip_pp_discrepancy_lb`) via 2-party Lindsey's lemma (`ip_rect_corr_sq_le`), reinforcing the
     stronger Forster sign-rank separation `IP ∉ UPP^{cc}`.
   - Unconditional `PSPACE^{cc} ⊄ UPP^{cc}` and `PSPACE^{cc} ⊄ PP^{cc}` witnessed by
     `IP ∈ PSPACE^{cc} \ UPP^{cc}`.

## Genuine Open Frontiers (Honest Scope Boundary)

The following landmark questions from Babai–Frankl–Simon (1986) remain famously open and are
deliberately not claimed here:
- Whether `PH^{cc}` is infinite (or even whether `NP^{cc} ⊊ Σ_2^{cc}` or `Σ_2^{cc} ≠ Π_2^{cc}`).
- Whether `PH^{cc} ⊆ UPP^{cc}` or `PH^{cc} ⊄ UPP^{cc}`.
- Whether `PH^{cc} ⊊ PSPACE^{cc}` (or whether `IP_n ∈ PH^{cc}`).
-/

namespace PNP.BFS86CommClassSeparationsTheorem

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost detComm_to_rectPartition
  detComm_to_rectPartition_size)
open PNP.CommunicationComplexityClassesCore
open PNP.BFS86CommClassTaxonomyCore
open PNP.BFS86ProjectionReductionsAndCompleteCore
open PNP.GPWQueryToCommClassLiftingCore (eqFn neqFn ipFn disjFn intersectFn rectCorr
  ip_rect_corr_sq_le disj_bpp_lb)
open PNP.GPWCommunicationSeparations (eqFamily neqFamily disjFamily intersectFamily ipFamily
  eq_hasCoRPCost_three neq_hasRPCost_three eqFamily_in_corpcc neqFamily_in_rpcc
  eqFamily_in_conpcc neqFamily_in_npcc eqFamily_not_in_npcc neqFamily_not_in_conpcc
  disjFamily_in_conpcc intersectFamily_in_npcc disjFamily_not_in_bppcc
  intersectFamily_not_in_bppcc ipFamily_not_in_bppcc ipFamily_not_in_npcc ipFamily_not_in_conpcc)

/-! ## Section 1: `P^{cc} ⊊ RP^{cc}`, `P^{cc} ⊊ coRP^{cc}`, and `NP^{cc} ≠ coNP^{cc}` -/

/-- `NEQ ∉ P^{cc}` (since `P^{cc} = NP^{cc} ∩ coNP^{cc}` and `NEQ ∉ coNP^{cc}`). -/
theorem neqFamily_not_in_pcc : ¬ InPcc neqFamily := fun hp =>
  neqFamily_not_in_conpcc ((pcc_eq_npcc_inter_conpcc neqFamily).mp hp).2

/-- `EQ ∉ P^{cc}` (since `P^{cc} = NP^{cc} ∩ coNP^{cc}` and `EQ ∉ NP^{cc}`). -/
theorem eqFamily_not_in_pcc : ¬ InPcc eqFamily := fun hp =>
  eqFamily_not_in_npcc ((pcc_eq_npcc_inter_conpcc eqFamily).mp hp).1

/-- **`P^{cc} ⊊ RP^{cc} ⊆ NP^{cc}` (`bfs86_pcc_strict_subset_rpcc`):** witnessed by `NEQ`. -/
theorem bfs86_pcc_strict_subset_rpcc :
    (∀ F, InPcc F → InRPcc F) ∧
    (∀ F, InRPcc F → InNPcc F) ∧
    (InRPcc neqFamily ∧ InNPcc neqFamily ∧ ¬ InPcc neqFamily) :=
  ⟨fun _ h => zppcc_subset_rpcc (pcc_subset_zppcc h),
   fun _ h => rpcc_subset_npcc h,
   ⟨neqFamily_in_rpcc, neqFamily_in_npcc, neqFamily_not_in_pcc⟩⟩

/-- **`P^{cc} ⊊ coRP^{cc} ⊆ coNP^{cc}` (`bfs86_pcc_strict_subset_corpcc`):** witnessed by `EQ`. -/
theorem bfs86_pcc_strict_subset_corpcc :
    (∀ F, InPcc F → InCoRPcc F) ∧
    (∀ F, InCoRPcc F → InCoNPcc F) ∧
    (InCoRPcc eqFamily ∧ InCoNPcc eqFamily ∧ ¬ InPcc eqFamily) :=
  ⟨fun _ h => zppcc_subset_corpcc (pcc_subset_zppcc h),
   fun _ h => corpcc_subset_conpcc h,
   ⟨eqFamily_in_corpcc, eqFamily_in_conpcc, eqFamily_not_in_pcc⟩⟩

/-- **`NP^{cc} ≠ coNP^{cc}` & One-Sided Randomized Non-Inclusions (`bfs86_npcc_ne_conpcc`):**
`coRP^{cc} ⊄ NP^{cc}` (`EQ`), `RP^{cc} ⊄ coNP^{cc}` (`NEQ`), hence `NP^{cc} ≠ coNP^{cc}` and
`RP^{cc} ≠ coRP^{cc}`. -/
theorem bfs86_npcc_ne_conpcc :
    (InCoRPcc eqFamily ∧ InCoNPcc eqFamily ∧ ¬ InNPcc eqFamily) ∧
    (InRPcc neqFamily ∧ InNPcc neqFamily ∧ ¬ InCoNPcc neqFamily) ∧
    (∃ F, InNPcc F ∧ ¬ InCoNPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InNPcc F) :=
  ⟨⟨eqFamily_in_corpcc, eqFamily_in_conpcc, eqFamily_not_in_npcc⟩,
   ⟨neqFamily_in_rpcc, neqFamily_in_npcc, neqFamily_not_in_conpcc⟩,
   ⟨neqFamily, neqFamily_in_npcc, neqFamily_not_in_conpcc⟩,
   ⟨eqFamily, eqFamily_in_conpcc, eqFamily_not_in_npcc⟩⟩

/-! ## Section 2: `BPP^{cc} ⊄ NP^{cc} ∪ coNP^{cc}` via `eqOrNeqFamily` (`EQ ⊕ NEQ`) -/

/-- Disjoint selector union `EQ_n ⊕ NEQ_n`: Alice holds `(b, x) : Bool × (Fin n → Bool)`,
Bob holds `y : Fin n → Bool`; the output is `EQ_n(x, y)` if `b = true` and `NEQ_n(x, y)` if
`b = false`. -/
def eqOrNeqFn (n : Nat) (bx : Bool × (Fin n → Bool)) (y : Fin n → Bool) : Bool :=
  if bx.1 then eqFn n bx.2 y else neqFn n bx.2 y

/-- Canonical `EQ ⊕ NEQ` communication family (`inputBits n = n + 1`). -/
def eqOrNeqFamily : CommFamily where
  X n := Bool × (Fin n → Bool)
  Y n := Fin n → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n + 1
  cardX_le n := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    rw [Nat.pow_succ']
  cardY_le n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ n)
  fn n := eqOrNeqFn n

/-- Explicit 4-bit public-coin `BPP` protocol for `eqOrNeqFn n`: Alice sends her selector bit `b`
(1 bit), then runs the 3-bit `coRP` protocol for `EQ_n` (when `b = true`) or the 3-bit `RP`
protocol for `NEQ_n` (when `b = false`), achieving error `≤ 1/3` on every input. -/
theorem eqOrNeq_hasBPPCost_four (n : Nat) : HasBPPCost (eqOrNeqFn n) 4 := by
  obtain ⟨πEq, hEq_cost, hEq_err⟩ := hasCoRP_to_hasBPP (eq_hasCoRPCost_three n)
  obtain ⟨πNeq, hNeq_cost, hNeq_err⟩ := hasRP_to_hasBPP (neq_hasRPCost_three n)
  let Rprod : Nat := πEq.R * πNeq.R
  have hRprod_pos : 0 < Rprod := Nat.mul_pos πEq.hR πNeq.hR
  let e : (Fin πEq.R × Fin πNeq.R) ≃ Fin Rprod := finProdFinEquiv
  let protBranch : Fin Rprod → DetCommProtocol (Bool × (Fin n → Bool)) (Fin n → Bool) Bool :=
    fun r =>
      let p := e.symm r
      .alice Prod.fst
        (detCommPullback Prod.snd id (πNeq.prot p.2))
        (detCommPullback Prod.snd id (πEq.prot p.1))
  let π : PubRandProtocol (Bool × (Fin n → Bool)) (Fin n → Bool) Bool :=
    { R := Rprod
      hR := hRprod_pos
      prot := protBranch
      cost := 4
      cost_le := fun r => by
        dsimp only [protBranch, DetCommProtocol.ccCost]
        rw [detCommPullback_ccCost, detCommPullback_ccCost]
        have h1 : (πNeq.prot (e.symm r).2).ccCost ≤ 3 := Nat.le_trans (πNeq.cost_le _) hNeq_cost
        have h2 : (πEq.prot (e.symm r).1).ccCost ≤ 3 := Nat.le_trans (πEq.cost_le _) hEq_cost
        omega }
  refine ⟨π, Nat.le_refl 4, fun bx y => ?_⟩
  rcases bx with ⟨b, x⟩
  cases b with
  | true =>
      have hcnt :
          countFin (fun r : Fin Rprod => (π.prot r).eval (true, x) y != eqOrNeqFn n (true, x) y) =
          countFin (fun r1 : Fin πEq.R => (πEq.prot r1).eval x y != eqFn n x y) * πNeq.R := by
        dsimp only [countFin, π, protBranch, eqOrNeqFn]
        have hbij :
            (Finset.univ.filter fun r : Fin Rprod =>
              ((detCommPullback Prod.snd id (πEq.prot (e.symm r).1)).eval (true, x) y !=
                eqFn n x y) = true).card =
            ((Finset.univ.filter fun r1 : Fin πEq.R =>
              ((πEq.prot r1).eval x y != eqFn n x y) = true) ×ˢ
              (Finset.univ : Finset (Fin πNeq.R))).card := by
          refine Finset.card_bij (fun r _ => e.symm r)
            (fun r hr => by
              have hmem := (Finset.mem_filter.mp hr).2
              rw [detCommPullback_eval] at hmem
              exact Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, Finset.mem_univ _⟩)
            (fun a _ b _ hab => e.symm.injective hab)
            (fun p hp => by
              have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
              refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
              rw [e.symm_apply_apply, detCommPullback_eval]
              exact h1)
        simpa [DetCommProtocol.eval, Finset.card_product, Finset.card_univ, Fintype.card_fin] using
          hbij
      rw [hcnt]
      have h1 := hEq_err x y
      dsimp only [π, Rprod]
      calc 3 * (countFin (fun r1 => (πEq.prot r1).eval x y != eqFn n x y) * πNeq.R)
          = (3 * countFin (fun r1 => (πEq.prot r1).eval x y != eqFn n x y)) * πNeq.R := by ring
        _ ≤ πEq.R * πNeq.R := Nat.mul_le_mul_right _ h1
  | false =>
      have hcnt :
          countFin (fun r : Fin Rprod => (π.prot r).eval (false, x) y != eqOrNeqFn n (false, x) y) =
          πEq.R * countFin (fun r2 : Fin πNeq.R => (πNeq.prot r2).eval x y != neqFn n x y) := by
        dsimp only [countFin, π, protBranch, eqOrNeqFn]
        have hbij :
            (Finset.univ.filter fun r : Fin Rprod =>
              ((detCommPullback Prod.snd id (πNeq.prot (e.symm r).2)).eval (false, x) y !=
                neqFn n x y) = true).card =
            ((Finset.univ : Finset (Fin πEq.R)) ×ˢ
              (Finset.univ.filter fun r2 : Fin πNeq.R =>
                ((πNeq.prot r2).eval x y != neqFn n x y) = true)).card := by
          refine Finset.card_bij (fun r _ => e.symm r)
            (fun r hr => by
              have hmem := (Finset.mem_filter.mp hr).2
              rw [detCommPullback_eval] at hmem
              exact Finset.mem_product.mpr
                ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)
            (fun a _ b _ hab => e.symm.injective hab)
            (fun p hp => by
              have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
              refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
              rw [e.symm_apply_apply, detCommPullback_eval]
              exact h2)
        simpa [DetCommProtocol.eval, Finset.card_product, Finset.card_univ, Fintype.card_fin] using
          hbij
      rw [hcnt]
      have h2 := hNeq_err x y
      dsimp only [π, Rprod]
      calc 3 * (πEq.R * countFin (fun r2 => (πNeq.prot r2).eval x y != neqFn n x y))
          = πEq.R * (3 * countFin (fun r2 => (πNeq.prot r2).eval x y != neqFn n x y)) := by ring
        _ ≤ πEq.R * πNeq.R := Nat.mul_le_mul_left _ h2

/-- `eqOrNeqFamily ∈ BPP^{cc}`. -/
theorem eqOrNeqFamily_in_bppcc : InBPPcc eqOrNeqFamily :=
  ⟨fun _ => 4, polylogCost_const _ 4, fun n => eqOrNeq_hasBPPCost_four n⟩

/-- `EQ ≤_{rect} (EQ ⊕ NEQ)`. -/
theorem eqFamily_rectReduces_eqOrNeq : RectReduces eqFamily eqOrNeqFamily := by
  refine ⟨{
    idx := fun n => n
    blowupExp := fun n => Nat.log 2 (n + 2) + 1
    blowup_polylog := polylogCost_log eqFamily.inputBits
    inputBits_le := fun n => by
      dsimp only [eqOrNeqFamily]
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
      omega
    mapX := fun _ x => (true, x)
    mapY := fun _ y => y
    correct := fun _ _ _ => rfl
  }⟩

/-- `NEQ ≤_{rect} (EQ ⊕ NEQ)`. -/
theorem neqFamily_rectReduces_eqOrNeq : RectReduces neqFamily eqOrNeqFamily := by
  refine ⟨{
    idx := fun n => n
    blowupExp := fun n => Nat.log 2 (n + 2) + 1
    blowup_polylog := polylogCost_log neqFamily.inputBits
    inputBits_le := fun n => by
      dsimp only [eqOrNeqFamily]
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
      omega
    mapX := fun _ x => (false, x)
    mapY := fun _ y => y
    correct := fun _ _ _ => rfl
  }⟩

/-- `eqOrNeqFamily ∉ NP^{cc}` (via `EQ ≤_{rect} eqOrNeqFamily` and `EQ ∉ NP^{cc}`). -/
theorem eqOrNeqFamily_not_in_npcc : ¬ InNPcc eqOrNeqFamily := fun h =>
  eqFamily_not_in_npcc (rectReduces_inNPcc eqFamily_rectReduces_eqOrNeq h)

/-- `eqOrNeqFamily ∉ coNP^{cc}` (via `NEQ ≤_{rect} eqOrNeqFamily` and `NEQ ∉ coNP^{cc}`). -/
theorem eqOrNeqFamily_not_in_conpcc : ¬ InCoNPcc eqOrNeqFamily := fun h =>
  neqFamily_not_in_conpcc (rectReduces_inCoNPcc neqFamily_rectReduces_eqOrNeq h)

/-- **`BPP^{cc} ⊄ NP^{cc} ∪ coNP^{cc}` (`bfs86_bppcc_not_subset_npcc_union_conpcc`):**
`eqOrNeqFamily` is in `BPP^{cc}` (cost 4 bits) yet lies in neither `NP^{cc}` nor `coNP^{cc}`
(and hence in neither `RP^{cc}` nor `coRP^{cc}`). -/
theorem bfs86_bppcc_not_subset_npcc_union_conpcc :
    InBPPcc eqOrNeqFamily ∧ ¬ InNPcc eqOrNeqFamily ∧ ¬ InCoNPcc eqOrNeqFamily ∧
    ¬ InRPcc eqOrNeqFamily ∧ ¬ InCoRPcc eqOrNeqFamily :=
  ⟨eqOrNeqFamily_in_bppcc, eqOrNeqFamily_not_in_npcc, eqOrNeqFamily_not_in_conpcc,
   fun h => eqOrNeqFamily_not_in_npcc (rpcc_subset_npcc h),
   fun h => eqOrNeqFamily_not_in_conpcc (corpcc_subset_conpcc h)⟩

/-! ## Section 3: `NP^{cc} ⊄ BPP^{cc}`, `coNP^{cc} ⊄ BPP^{cc}` & `BPP^{cc} ⊥ NP^{cc}, coNP^{cc}` -/

/-- `stdDisjFamily ∉ BPP^{cc}` (bridging to `GPWQueryToCommClassLiftingCore.disj_bpp_lb` via
rectangular equivalence `disjFamily ≤_{rect} stdDisjFamily`). -/
theorem stdDisjFamily_not_in_bppcc : ¬ InBPPcc stdDisjFamily := fun h =>
  disjFamily_not_in_bppcc (rectReduces_inBPPcc stdDisjFamily_rectEquiv_disjFamily.2 h)

/-- `stdIntersectFamily ∉ BPP^{cc}` (since `BPP^{cc}` is closed under negation). -/
theorem stdIntersectFamily_not_in_bppcc : ¬ InBPPcc stdIntersectFamily := fun h =>
  stdDisjFamily_not_in_bppcc (by
    have hnn : stdIntersectFamily.neg = stdDisjFamily := by
      simp only [stdIntersectFamily, CommFamily.neg, stdDisjFamily]
      congr 1; funext n x y; simp [negFn]
    exact hnn ▸ bppcc_neg h)

/-- **Unconditional Incomparability of `BPP^{cc}` with `NP^{cc}` and `coNP^{cc}`
(`bfs86_bppcc_incomparable_npcc_conpcc`):**
1. `BPP^{cc} ⊄ NP^{cc}` and `BPP^{cc} ⊄ coNP^{cc}` (witnessed by `eqOrNeqFamily`);
2. `NP^{cc} ⊄ BPP^{cc}` (witnessed by `stdIntersectFamily` and `intersectFamily`);
3. `coNP^{cc} ⊄ BPP^{cc}` (witnessed by `stdDisjFamily` and `disjFamily`). -/
theorem bfs86_bppcc_incomparable_npcc_conpcc :
    (∃ F, InBPPcc F ∧ ¬ InNPcc F ∧ ¬ InCoNPcc F) ∧
    (∃ F, InNPcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InBPPcc F) :=
  ⟨⟨eqOrNeqFamily, eqOrNeqFamily_in_bppcc, eqOrNeqFamily_not_in_npcc, eqOrNeqFamily_not_in_conpcc⟩,
   ⟨stdIntersectFamily, bfs86_intersect_np_complete.1, stdIntersectFamily_not_in_bppcc⟩,
   ⟨stdDisjFamily, stdDisjFamily_in_conpcc, stdDisjFamily_not_in_bppcc⟩⟩

/-! ## Section 4: `PP^{cc}` Discrepancy Lower Bound & `PP^{cc}` / `UPP^{cc}` / `PSPACE^{cc}` Separations -/

/-- **Direct Discrepancy Lower Bound for `PP^{cc}` (`hasPPCost_discrepancy_lb`):**
if `f : X → Y → Bool` admits a private-coin `PP^{cc}` protocol of cost `c` (error `≤ 1/2 - 2^{-(c+1)}`),
then there exists a combinatorial rectangle `R : BoolRect X Y` whose integer correlation satisfies
`|X| * |Y| ≤ 2 ^ (2 * c) * |rectCorr f R|`. -/
theorem hasPPCost_discrepancy_lb {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {c : Nat}
    (hPP : HasPPCost f c) :
    ∃ R : BoolRect X Y,
      Fintype.card X * Fintype.card Y ≤ 2 ^ (2 * c) * (rectCorr f R).natAbs := by
  classical
  obtain ⟨P, hcost, hbias⟩ := hPP
  let S : Nat := Fintype.card P.SeedA * Fintype.card P.SeedB
  have hS_pos : 0 < S := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  -- Step 1: On every `(x, y)`, the signed agreement sum over `(sa, sb)` is at least `S / 2^c`.
  have hpt_corr : ∀ x y,
      (S : Int) ≤ (2 ^ c : Int) * ∑ p : P.SeedA × P.SeedB,
        PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2)) := by
    intro x y
    let K := (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
      P.run.eval (x, p.1) (y, p.2) = f x y).card
    have hK_le : K ≤ S := by
      calc K ≤ (Finset.univ : Finset (P.SeedA × P.SeedB)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = S := by rw [Finset.card_univ, Fintype.card_prod]
    have hsum_eq :
        (∑ p : P.SeedA × P.SeedB,
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
            PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2))) =
        2 * (K : Int) - (S : Int) := by
      have hterm : ∀ p : P.SeedA × P.SeedB,
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
            PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2)) =
          (if P.run.eval (x, p.1) (y, p.2) = f x y then (2 : Int) else 0) - 1 := fun p => by
        cases f x y <;> cases P.run.eval (x, p.1) (y, p.2) <;>
          simp [PNP.BPSNOFDiscrepancyAndGIPBounds.sgn]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, nsmul_eq_mul, mul_one]
      have h2K : (∑ p : P.SeedA × P.SeedB,
          if P.run.eval (x, p.1) (y, p.2) = f x y then (2 : Int) else 0) = 2 * (K : Int) := by
        have hsplit : ∀ p : P.SeedA × P.SeedB,
            (if P.run.eval (x, p.1) (y, p.2) = f x y then (2 : Int) else 0) =
            2 * (if P.run.eval (x, p.1) (y, p.2) = f x y then (1 : Int) else 0) := fun p => by
          split_ifs <;> norm_num
        simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_boole]
        rfl
      rw [h2K]
    rw [hsum_eq]
    have hb := hbias x y
    have hb_int : ((2 ^ c + 1 : Nat) : Int) * (S : Int) ≤ (2 * 2 ^ c : Int) * (K : Int) := by
      exact_mod_cast hb
    push_cast at hb_int
    linarith
  -- Step 2: Sum over `(x, y)` and average over `p : SeedA × SeedB` to fix one seed pair `p₀`.
  have htot :
      ((Fintype.card X * Fintype.card Y : Nat) : Int) * (S : Int) ≤
      (2 ^ c : Int) * ∑ p : P.SeedA × P.SeedB, ∑ x : X, ∑ y : Y,
        PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2)) := by
    have hsum_xy :
        ∑ _x : X, ∑ _y : Y, (S : Int) ≤
        ∑ x : X, ∑ y : Y, (2 ^ c : Int) * ∑ p : P.SeedA × P.SeedB,
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
            PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2)) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt_corr x y
    have hlhs : (∑ _x : X, ∑ _y : Y, (S : Int)) =
        ((Fintype.card X * Fintype.card Y : Nat) : Int) * (S : Int) := by
      simp [Finset.sum_const, Nat.cast_mul]; ring
    have hrhs :
        (∑ x : X, ∑ y : Y, (2 ^ c : Int) * ∑ p : P.SeedA × P.SeedB,
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
            PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2))) =
        (2 ^ c : Int) * ∑ p : P.SeedA × P.SeedB, ∑ x : X, ∑ y : Y,
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
            PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2)) := by
      have hpull :
          (∑ x : X, ∑ y : Y, (2 ^ c : Int) * ∑ p : P.SeedA × P.SeedB,
            PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
              PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2))) =
          (2 ^ c : Int) * ∑ x : X, ∑ y : Y, ∑ p : P.SeedA × P.SeedB,
            PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
              PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
      rw [hpull]
      congr 1
      calc (∑ x : X, ∑ y : Y, ∑ p : P.SeedA × P.SeedB,
              PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
                PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2)))
          = ∑ x : X, ∑ p : P.SeedA × P.SeedB, ∑ y : Y,
              PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
                PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2)) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ p : P.SeedA × P.SeedB, ∑ x : X, ∑ y : Y,
              PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
                PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2)) :=
              Finset.sum_comm
    rw [hlhs, hrhs] at hsum_xy
    exact hsum_xy
  have hex_seed : ∃ p0 : P.SeedA × P.SeedB,
      ((Fintype.card X * Fintype.card Y : Nat) : Int) ≤
      (2 ^ c : Int) * ∑ x : X, ∑ y : Y,
        PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p0.1) (y, p0.2)) := by
    by_contra hall
    push Not at hall
    have hlt :
        ∑ p : P.SeedA × P.SeedB,
          ((2 ^ c : Int) * ∑ x : X, ∑ y : Y,
            PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
              PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (P.run.eval (x, p.1) (y, p.2))) <
        ∑ _p : P.SeedA × P.SeedB, ((Fintype.card X * Fintype.card Y : Nat) : Int) := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun p _ => hall p
      obtain ⟨sa0⟩ := P.seedANonempty
      obtain ⟨sb0⟩ := P.seedBNonempty
      exact ⟨(sa0, sb0), Finset.mem_univ _⟩
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul] at hlt
    change (2 ^ c : Int) * _ < (S : Int) * ((Fintype.card X * Fintype.card Y : Nat) : Int) at hlt
    linarith
  obtain ⟨p0, hp0⟩ := hex_seed
  -- Step 3: Fix `p0` to obtain a deterministic protocol `π0` of cost `≤ c` on `X × Y`,
  -- partition `X × Y` into `≤ 2^c` monochromatic rectangles, and pick the largest correlation.
  let π0 : DetCommProtocol X Y Bool :=
    detCommPullback (fun x => (x, p0.1)) (fun y => (y, p0.2)) P.run
  have hπ0_cost : π0.ccCost ≤ c := by
    dsimp only [π0]; rw [detCommPullback_ccCost]; exact hcost
  let part := detComm_to_rectPartition π0 (fun _ _ => rfl : π0.ComputesFn (fun x y => π0.eval x y))
  have hpart_sz : part.parts.length ≤ 2 ^ c := by
    calc part.parts.length
        = π0.leafCount := detComm_to_rectPartition_size π0 _
      _ ≤ 2 ^ π0.ccCost := π0.leafCount_le_two_pow_ccCost
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hπ0_cost
  -- Triangle inequality over the rectangle partition `part.parts`.
  have hcorr_split :
      (∑ x : X, ∑ y : Y,
        PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (π0.eval x y)) =
      (part.parts.map fun rc =>
        PNP.BPSNOFDiscrepancyAndGIPBounds.sgn rc.val *
          rectCorr f { A := rc.A, B := rc.B }).sum := by
    have huniq : ∀ x y, ∃! i : Fin part.parts.length, (part.parts[i.val]'i.isLt).mem x y = true := by
      intro x y
      obtain ⟨rc, hrc, hmem⟩ := part.covers x y
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrc
      refine ⟨⟨i, hi⟩, hmem, fun j hj => ?_⟩
      by_contra hne
      exact part.disjoint i j.val hi j.isLt (fun h => hne (Fin.ext h.symm)) x y ⟨hmem, hj⟩
    have hpt : ∀ x y,
        PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y) *
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (π0.eval x y) =
        ∑ i : Fin part.parts.length,
          if (part.parts[i.val]'i.isLt).mem x y = true then
            PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (part.parts[i.val]'i.isLt).val *
              PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y)
          else 0 := by
      intro x y
      obtain ⟨i0, hi0_mem, hi0_uniq⟩ := huniq x y
      rw [Finset.sum_eq_single i0]
      · simp only [hi0_mem, ↓reduceIte]
        have hval : π0.eval x y = (part.parts[i0.val]'i0.isLt).val :=
          part.monochromatic _ (List.getElem_mem i0.isLt) x y hi0_mem
        rw [hval, mul_comm]
      · intro j _ hne
        have hnot : (part.parts[j.val]'j.isLt).mem x y = false := by
          by_contra ht
          exact hne (hi0_uniq j (Bool.eq_true_of_not_eq_false ht))
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ i0) hnot
    simp_rw [hpt]
    have hswap :
        (∑ x : X, ∑ y : Y, ∑ i : Fin part.parts.length,
          if (part.parts[i.val]'i.isLt).mem x y = true then
            PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (part.parts[i.val]'i.isLt).val *
              PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y)
          else 0) =
        ∑ i : Fin part.parts.length,
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (part.parts[i.val]'i.isLt).val *
            rectCorr f { A := (part.parts[i.val]'i.isLt).A, B := (part.parts[i.val]'i.isLt).B } := by
      calc (∑ x : X, ∑ y : Y, ∑ i : Fin part.parts.length,
              if (part.parts[i.val]'i.isLt).mem x y = true then
                PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (part.parts[i.val]'i.isLt).val *
                  PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y)
              else 0)
          = ∑ x : X, ∑ i : Fin part.parts.length, ∑ y : Y,
              if (part.parts[i.val]'i.isLt).mem x y = true then
                PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (part.parts[i.val]'i.isLt).val *
                  PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y)
              else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin part.parts.length, ∑ x : X, ∑ y : Y,
              if (part.parts[i.val]'i.isLt).mem x y = true then
                PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (part.parts[i.val]'i.isLt).val *
                  PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (f x y)
              else 0 := Finset.sum_comm
        _ = ∑ i : Fin part.parts.length,
              PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (part.parts[i.val]'i.isLt).val *
                rectCorr f { A := (part.parts[i.val]'i.isLt).A, B := (part.parts[i.val]'i.isLt).B } := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [rectCorr]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              dsimp only [BoolRect.mem, PNP.DeterministicQueryLiftingCore.MonoRect.mem]
              by_cases hmem : ((part.parts[i.val]'i.isLt).A x && (part.parts[i.val]'i.isLt).B y) = true
              · simp [hmem]
              · simp [hmem]
    rw [hswap]
    -- Convert `∑ i : Fin L, g (l[i])` to `(l.map g).sum`.
    have hlist_sum : ∀ {α : Type} (l : List α) (g : α → Int),
        (∑ i : Fin l.length, g (l[i.val]'i.isLt)) = (l.map g).sum := by
      intro α l g
      induction l with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.length_cons]
          rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
          exact congrArg (g hd + ·) ih
    exact hlist_sum part.parts (fun rc =>
      PNP.BPSNOFDiscrepancyAndGIPBounds.sgn rc.val * rectCorr f { A := rc.A, B := rc.B })
  have hp0' : ((Fintype.card X * Fintype.card Y : Nat) : Int) ≤
      (2 ^ c : Int) * (part.parts.map fun rc =>
        PNP.BPSNOFDiscrepancyAndGIPBounds.sgn rc.val *
          rectCorr f { A := rc.A, B := rc.B }).sum := by
    have heval : ∀ x y, P.run.eval (x, p0.1) (y, p0.2) = π0.eval x y := fun x y => by
      dsimp only [π0]; rw [detCommPullback_eval]
    simp_rw [heval] at hp0
    rwa [hcorr_split] at hp0
  -- Bounding the sum of terms by `part.parts.length * max |rectCorr|`.
  have hsum_abs : ∀ (l : List (PNP.DeterministicQueryLiftingCore.MonoRect X Y Bool)),
      (l.map fun rc => PNP.BPSNOFDiscrepancyAndGIPBounds.sgn rc.val *
        rectCorr f { A := rc.A, B := rc.B }).sum ≤
      ((l.map fun rc => (rectCorr f { A := rc.A, B := rc.B }).natAbs).sum : Int) := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have hhd : PNP.BPSNOFDiscrepancyAndGIPBounds.sgn hd.val *
            rectCorr f { A := hd.A, B := hd.B } ≤
            ((rectCorr f { A := hd.A, B := hd.B }).natAbs : Int) := by
          have hle : |rectCorr f { A := hd.A, B := hd.B }| =
              ((rectCorr f { A := hd.A, B := hd.B }).natAbs : Int) := Int.abs_eq_natAbs _
          rw [← hle]
          cases hd.val <;> simp [PNP.BPSNOFDiscrepancyAndGIPBounds.sgn]
          · exact le_abs_self _
          · exact neg_le_abs _
        linarith
  have hnat_sum : Fintype.card X * Fintype.card Y ≤
      2 ^ c * (part.parts.map fun rc => (rectCorr f { A := rc.A, B := rc.B }).natAbs).sum := by
    have h1 := le_trans hp0' (mul_le_mul_of_nonneg_left (hsum_abs part.parts) (by positivity))
    exact_mod_cast h1
  -- Extract a rectangle achieving at least the average correlation.
  by_cases hemp : part.parts = []
  · rw [hemp] at hnat_sum
    simp only [List.map_nil, List.sum_nil, Nat.mul_zero] at hnat_sum
    refine ⟨{ A := fun _ => false, B := fun _ => false }, ?_⟩
    omega
  · have hex_max : ∃ rc ∈ part.parts,
        (part.parts.map fun rc => (rectCorr f { A := rc.A, B := rc.B }).natAbs).sum ≤
        part.parts.length * (rectCorr f { A := rc.A, B := rc.B }).natAbs := by
      have hgen : ∀ {α : Type} (l : List α) (h : l ≠ []) (g : α → Nat),
          ∃ a ∈ l, (l.map g).sum ≤ l.length * g a := by
        intro α l h g
        induction l with
        | nil => exact absurd rfl h
        | cons hd tl ih =>
            by_cases htl : tl = []
            · subst htl; exact ⟨hd, by simp, by simp⟩
            · obtain ⟨a, ha, hle⟩ := ih htl
              by_cases hcmp : g hd ≤ g a
              · refine ⟨a, List.mem_cons_of_mem hd ha, ?_⟩
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                omega
              · refine ⟨hd, List.mem_cons_self, ?_⟩
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                have hmul : tl.length * g a ≤ tl.length * g hd := Nat.mul_le_mul_left _ (by omega)
                omega
      exact hgen part.parts hemp _
    obtain ⟨rc, _, hrc_le⟩ := hex_max
    refine ⟨{ A := rc.A, B := rc.B }, ?_⟩
    calc Fintype.card X * Fintype.card Y
        ≤ 2 ^ c * (part.parts.map fun rc => (rectCorr f { A := rc.A, B := rc.B }).natAbs).sum :=
          hnat_sum
      _ ≤ 2 ^ c * (part.parts.length * (rectCorr f { A := rc.A, B := rc.B }).natAbs) :=
          Nat.mul_le_mul_left _ hrc_le
      _ ≤ 2 ^ c * (2 ^ c * (rectCorr f { A := rc.A, B := rc.B }).natAbs) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpart_sz)
      _ = 2 ^ (2 * c) * (rectCorr f { A := rc.A, B := rc.B }).natAbs := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.two_mul]

/-- **Lindsey-Discrepancy `PP^{cc}` Lower Bound for `IP_n` (`ip_pp_discrepancy_lb`):**
combining `hasPPCost_discrepancy_lb` with 2-party Lindsey's lemma (`ip_rect_corr_sq_le`) proves
directly that `HasPPCost (ipFn n) c → n ≤ 4 * c`. -/
theorem ip_pp_discrepancy_lb {n c : Nat} (h : HasPPCost (ipFn n) c) : n ≤ 4 * c := by
  obtain ⟨R, hR⟩ := hasPPCost_discrepancy_lb h
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hR
  have hlind := ip_rect_corr_sq_le n R
  have hsq : (2 ^ n * 2 ^ n) ^ 2 ≤ (2 ^ (2 * c) * (rectCorr (ipFn n) R).natAbs) ^ 2 :=
    Nat.pow_le_pow_left hR 2
  have hpow_lhs : (2 ^ n * 2 ^ n) ^ 2 = 2 ^ (4 * n) := by
    rw [← Nat.pow_add, ← Nat.pow_mul]; congr 1; omega
  have hpow_rhs : (2 ^ (2 * c) * (rectCorr (ipFn n) R).natAbs) ^ 2 ≤ 2 ^ (4 * c + 3 * n) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    calc 2 ^ (2 * c * 2) * (rectCorr (ipFn n) R).natAbs ^ 2
        ≤ 2 ^ (2 * c * 2) * 2 ^ (3 * n) := Nat.mul_le_mul_left _ hlind
      _ = 2 ^ (4 * c + 3 * n) := by rw [← Nat.pow_add]; congr 1; omega
  have hle : 2 ^ (4 * n) ≤ 2 ^ (4 * c + 3 * n) := by omega
  by_contra hgt
  have hlt : 4 * c + 3 * n < 4 * n := by omega
  have hpow_lt : 2 ^ (4 * c + 3 * n) < 2 ^ (4 * n) := Nat.pow_lt_pow_right (by decide) hlt
  omega

/-- **`BPP^{cc} ⊊ PP^{cc}` (`bfs86_bppcc_strict_subset_ppcc`):** witnessed by `DISJ`. -/
theorem bfs86_bppcc_strict_subset_ppcc :
    (∀ F, InBPPcc F → InPPcc F) ∧ (InPPcc stdDisjFamily ∧ ¬ InBPPcc stdDisjFamily) :=
  ⟨fun _ h => bppcc_subset_ppcc h,
   ⟨conpcc_subset_ppcc stdDisjFamily_in_conpcc, stdDisjFamily_not_in_bppcc⟩⟩

/-- **`NP^{cc} ⊊ PP^{cc}` and `coNP^{cc} ⊊ PP^{cc}` (`bfs86_npcc_conpcc_strict_subset_ppcc`):**
witnessed by `eqOrNeqFamily ∈ BPP^{cc} ⊆ PP^{cc}`. -/
theorem bfs86_npcc_conpcc_strict_subset_ppcc :
    (∀ F, InNPcc F → InPPcc F) ∧
    (∀ F, InCoNPcc F → InPPcc F) ∧
    (InPPcc eqOrNeqFamily ∧ ¬ InNPcc eqOrNeqFamily ∧ ¬ InCoNPcc eqOrNeqFamily) :=
  ⟨fun _ h => npcc_subset_ppcc h,
   fun _ h => conpcc_subset_ppcc h,
   ⟨bppcc_subset_ppcc eqOrNeqFamily_in_bppcc, eqOrNeqFamily_not_in_npcc,
    eqOrNeqFamily_not_in_conpcc⟩⟩

/-- **`PSPACE^{cc} ⊄ UPP^{cc}` and `PSPACE^{cc} ⊄ PP^{cc}` (`bfs86_pspacecc_not_subset_uppcc`):**
witnessed by `IP ∈ PSPACE^{cc} \ UPP^{cc}`. -/
theorem bfs86_pspacecc_not_subset_uppcc :
    InPSPACEcc ipFamily ∧ ¬ InUPPcc ipFamily ∧ ¬ InPPcc ipFamily ∧
    ¬ InBPPcc ipFamily ∧ ¬ InNPcc ipFamily ∧ ¬ InCoNPcc ipFamily :=
  ⟨ipFamily_in_pspacecc, ipFamily_not_in_uppcc, ipFamily_not_in_ppcc,
   ipFamily_not_in_bppcc, ipFamily_not_in_npcc, ipFamily_not_in_conpcc⟩

/-! ## Section 5: Master Unconditional BFS86 Separation Landscape -/

/-- **Complete Unconditional Babai–Frankl–Simon (1986) Separation Landscape
(`bfs86_complete_separation_landscape`):**
Bundles all unconditional class identities, completeness theorems, and strict separations:
1. Exact collapse `P^{cc} = NP^{cc} ∩ coNP^{cc}` (Aho–Ullman–Yannakakis);
2. Strict one-sided randomized separations `P^{cc} ⊊ RP^{cc} ⊆ NP^{cc}` and
   `P^{cc} ⊊ coRP^{cc} ⊆ coNP^{cc}` (`NEQ`, `EQ`);
3. Asymmetric nondeterminism `NP^{cc} ≠ coNP^{cc}`, `RP^{cc} ⊄ coNP^{cc}`, `coRP^{cc} ⊄ NP^{cc}`;
4. `BPP^{cc} ⊄ NP^{cc} ∪ coNP^{cc}` (`eqOrNeqFamily`) and `GT ∈ BPP^{cc} ∩ UPP^{cc} \ P^{cc}`;
5. `NP^{cc} ⊄ BPP^{cc}` and `coNP^{cc} ⊄ BPP^{cc}` (`INTERSECT`, `DISJ`), hence `BPP^{cc}` is
   incomparable with both `NP^{cc}` and `coNP^{cc}`;
6. `BPP^{cc} ⊊ PP^{cc}`, `NP^{cc} ⊊ PP^{cc}`, `coNP^{cc} ⊊ PP^{cc}`, `PP^{cc} ⊆ UPP^{cc}`;
7. `DISJ` is `coNP^{cc}`-complete, `INTERSECT` is `NP^{cc}`-complete, and `ExistsForallDisj` is
   `Σ_2^{cc}`-complete under rectangular reductions `≤_{rect}`;
8. `IP ∈ PSPACE^{cc} \ UPP^{cc}`, separating `PSPACE^{cc}` from `UPP^{cc}` and `PP^{cc}`. -/
theorem bfs86_complete_separation_landscape :
    (∀ F, InPcc F ↔ InNPcc F ∧ InCoNPcc F) ∧
    (∃ F, InRPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InCoRPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InNPcc F ∧ ¬ InCoNPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InNPcc F) ∧
    (∃ F, InBPPcc F ∧ ¬ InNPcc F ∧ ¬ InCoNPcc F) ∧
    (∃ F, InNPcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InBPPcc F) ∧
    (InBPPcc gtFamily ∧ InPPcc gtFamily ∧ InUPPcc gtFamily ∧ ¬ InPcc gtFamily) ∧
    (∃ F, InPPcc F ∧ ¬ InBPPcc F) ∧
    (InCoNPcc stdDisjFamily ∧ ∀ F, InCoNPcc F → RectReduces F stdDisjFamily) ∧
    (InNPcc stdIntersectFamily ∧ ∀ F, InNPcc F → RectReduces F stdIntersectFamily) ∧
    (InSigmaKcc 2 existsForallDisjFamily ∧
      ∀ F, InSigmaKcc 2 F → RectReduces F existsForallDisjFamily) ∧
    (InPSPACEcc ipFamily ∧ ¬ InUPPcc ipFamily ∧ ¬ InPPcc ipFamily) :=
  ⟨pcc_eq_npcc_inter_conpcc,
   ⟨neqFamily, neqFamily_in_rpcc, neqFamily_not_in_pcc⟩,
   ⟨eqFamily, eqFamily_in_corpcc, eqFamily_not_in_pcc⟩,
   ⟨neqFamily, neqFamily_in_npcc, neqFamily_not_in_conpcc⟩,
   ⟨eqFamily, eqFamily_in_conpcc, eqFamily_not_in_npcc⟩,
   ⟨eqOrNeqFamily, eqOrNeqFamily_in_bppcc, eqOrNeqFamily_not_in_npcc, eqOrNeqFamily_not_in_conpcc⟩,
   ⟨stdIntersectFamily, bfs86_intersect_np_complete.1, stdIntersectFamily_not_in_bppcc⟩,
   ⟨stdDisjFamily, stdDisjFamily_in_conpcc, stdDisjFamily_not_in_bppcc⟩,
   ⟨gtFamily_in_bppcc, gtFamily_in_ppcc, gtFamily_in_uppcc, gtFamily_not_in_pcc⟩,
   ⟨stdDisjFamily, conpcc_subset_ppcc stdDisjFamily_in_conpcc, stdDisjFamily_not_in_bppcc⟩,
   bfs86_disj_conp_complete,
   bfs86_intersect_np_complete,
   bfs86_existsForallDisj_sigma2_complete,
   ⟨ipFamily_in_pspacecc, ipFamily_not_in_uppcc, ipFamily_not_in_ppcc⟩⟩

end PNP.BFS86CommClassSeparationsTheorem

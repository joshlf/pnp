/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SavickySielingRestrictedBPModelCore
import PNP.Bollig08DSAOptimalROBPCore
import PNP.Bollig08DSAOptimalROBPTheorem

/-!
# Atlas: Optimal Read-Once Branching Program Complexity of `DSA_{2^k}` (Bollig '07/'08)

This zero-direct-`Mathlib` synthesis atlas integrates the clean-room, zero-black-box,
`HeytingRefutationLattice`-free, and `MeasureTheory`-free formalization of Beate Bollig,
*The Optimal Read-Once Branching Program Complexity for the Direct Storage Access Function*,
ECCC Report No. 110 (2007, `https://eccc.weizmann.ac.il/report/2007/110/`) and *Information
Processing Letters* **106**(4), pp. 165–169 (2008,
`https://doi.org/10.1016/j.ipl.2007.11.009`), anchored directly on
`PNP.SavickySielingRestrictedBPModelCore`:

1. **Kernel-Checked `decide` Witnesses & `[B8-L261-TYPO]` Sanity (`Section 1`):**
   - Verifies exact `dsaOBDD` sizes (`3, 5, 9`), `dsaFn` / `dsaSyntacticROBP` execution on `k = 0`,
     `k = 1`, and `k = 2` (`Figure 1` of `TR07-110`), and concrete `2 * 2^k + 1 ≠ 2 * 2^k - 1`
     erratum controls (`[B8-L261-TYPO]`).
2. **Unified `Bollig08DSAOptimalROBPPackage` & Exact Optimality (`Section 2`):**
   - Packages `dsaSyntacticROBP_spec`, `trimRedundant_spec` (`[B8-G-DIRECT]`),
     `case1_addrNode_spec`, `case2_data_expansion` (`[B8-CASE2-ASTAR]`), `zeroDataWalk_tree_ind`
     (`[B8-K0-GUARD]`), `bollig08_dsa_robp_lower_bound`, `bollig08_dsa_exact_bp1_complexity`, and
     `bollig08_p6_l261_typo_witness` into `Bollig08DSAOptimalROBPPackage` and
     `bollig08_dsa_optimal_robp_atlas`.
3. **Restricted BP Model Anchor & Zero-Black-Box Scope Summary (`Section 3`):**
   - Embeds `dsaSyntacticROBP k` into the `SavickySielingRestrictedBPModelCore` model suite
     (`completeROBP_exists`, `XorKBP`, `OrKBP`, `AndKBP` of size `2 * 2^k + 2`), while keeping the
     transitive import cone minimal (`SavickySielingRestrictedBPModelCore` + the `Bollig08DSA*`
     stack only, with zero `HeytingRefutationLattice`, zero `MeasureTheory`, and zero external
     black boxes).
-/

set_option autoImplicit false

namespace PNP.DSAOptimalROBPBollig08Atlas

open PNP.SavickySielingRestrictedBPModelCore
open PNP.Bollig08DSAOptimalROBPCore
open PNP.Bollig08DSAOptimalROBPTheorem

/-! ## Section 1: Kernel-Checked `decide` Witnesses & `[B8-L261-TYPO]` Controls -/

private def dsa2Input (a1 a0 x0 x1 x2 x3 : Bool) : Fin (2 + 2 ^ 2) → Bool :=
  fun i => match i.1 with
    | 0 => a1
    | 1 => a0
    | 2 => x0
    | 3 => x1
    | 4 => x2
    | _ => x3

/-- Exact kernel `decide` witness verifying optimal `dsaOBDD` sizes (`3, 5, 9, 17`),
exhaustive correctness on `k = 0` (`DSA_1`, `2` inputs) and `k = 1` (`DSA_2`, `8` inputs),
representative address-selection correctness on `k = 2` (`DSA_4`, `Figure 1`), and
the `[B8-L261-TYPO]` node-count check (`2 + 2^k + (2^k - 1) = 2 * 2^k + 1 ≠ 2 * 2^k - 1`)
for `k = 0, 1, 2, 3`. -/
theorem bollig08_dsa_small_k_decide_witnesses :
    ((dsaSyntacticROBP 0).size = 3 ∧
      (dsaSyntacticROBP 1).size = 5 ∧
      (dsaSyntacticROBP 2).size = 9 ∧
      (dsaSyntacticROBP 3).size = 17) ∧
    (∀ x : Fin (0 + 2 ^ 0) → Bool, (dsaSyntacticROBP 0).eval x = dsaFn 0 x) ∧
    (∀ x : Fin (1 + 2 ^ 1) → Bool, (dsaSyntacticROBP 1).eval x = dsaFn 1 x) ∧
    ((dsaSyntacticROBP 2).eval (dsa2Input false false true false false false) = true ∧
      (dsaSyntacticROBP 2).eval (dsa2Input false true false true false false) = true ∧
      (dsaSyntacticROBP 2).eval (dsa2Input true false false false true false) = true ∧
      (dsaSyntacticROBP 2).eval (dsa2Input true true false false false true) = true ∧
      (dsaSyntacticROBP 2).eval (dsa2Input true false true true false true) = false) ∧
    ((2 + 2 ^ 0 + (2 ^ 0 - 1) = 3 ∧ 3 ≠ 2 * 2 ^ 0 - 1) ∧
      (2 + 2 ^ 1 + (2 ^ 1 - 1) = 5 ∧ 5 ≠ 2 * 2 ^ 1 - 1) ∧
      (2 + 2 ^ 2 + (2 ^ 2 - 1) = 9 ∧ 9 ≠ 2 * 2 ^ 2 - 1) ∧
      (2 + 2 ^ 3 + (2 ^ 3 - 1) = 17 ∧ 17 ≠ 2 * 2 ^ 3 - 1)) := by
  refine ⟨?_, fun x => dsaOBDD_eval 0 x, fun x => dsaOBDD_eval 1 x, ?_, by decide⟩
  · simp only [dsaSyntacticROBP, SyntacticROBP.size, dsaOBDD_size]; decide
  · simp only [show ∀ x, (dsaSyntacticROBP 2).eval x = dsaFn 2 x from dsaOBDD_eval 2]
    decide

/-- Explicit `k = 0` (`DSA_1(x_0) = x_0`) size-`3` sharpness sanity check: `2 * 2 ^ 0 + 1 = 3`,
`(dsaSyntacticROBP 0).size = 3`, and every `SyntacticROBP 1` computing `dsaFn 0` has size `≥ 3`. -/
theorem bollig08_dsa_k0_root_sharp_witness :
    (dsaSyntacticROBP 0).size = 3 ∧
    (∀ x : Fin 1 → Bool, (dsaSyntacticROBP 0).eval x = x 0) ∧
    (∀ P : SyntacticROBP 1, (∀ x : Fin 1 → Bool, P.eval x = dsaFn 0 x) → 3 ≤ P.size) := by
  refine ⟨dsaOBDD_size 0, fun x => ?_, fun P hP => ?_⟩
  · change (dsaOBDD 0).eval x = x 0
    simpa [dsaFn, dsaAddr, dataVar] using dsaOBDD_eval 0 x
  · exact bollig08_dsa_robp_lower_bound 0 P hP

/-! ## Section 2: Unified `Bollig08DSAOptimalROBPPackage` & Master Atlas -/

/-- Complete zero-black-box formalized package for Bollig's (`2007`/`2008`) exact read-once
branching program optimality theorem `BP1(DSA_{2^k}) = OBDD(DSA_{2^k}) = 2 * 2^k + 1` for all
`k : Nat`, incorporating `[B8-G-DIRECT]`, `[B8-CASE2-ASTAR]`, `[B8-K0-GUARD]`, and
`[B8-L261-TYPO]`. -/
structure Bollig08DSAOptimalROBPPackage : Prop where
  -- Explicit `(2 * 2^k + 1)`-node `id`-OBDD and `SyntacticROBP` upper bound for all `k ≥ 0`.
  upper_bound : type_of% @bollig08_dsa_robp_upper_bound
  -- Non-redundant pruning (`[B8-G-DIRECT]`) preserving `eval`, `IsReadOnce`, and `≤ size`.
  trim_redundant :
    ∀ {n : Nat} (P : SyntacticROBP n),
      (trimRedundant P).size ≤ P.size ∧
      (∀ x : Fin n → Bool, (trimRedundant P).eval x = P.eval x)
  -- Case 1 separation on live address-group data variables.
  case1_addr_node : type_of% @case1_addrNode_spec
  -- Case 2 data-node expansion with `[B8-CASE2-ASTAR]` intermediate-bit guard.
  case2_data_node_expansion : type_of% @case2_data_expansion
  -- Inductive `G`-direct `0`-data-walk tree (`[B8-G-DIRECT]`, `[B8-K0-GUARD]`).
  zero_data_walk_tree : type_of% @zeroDataWalk_tree_ind
  -- Unconditional `SyntacticROBP` lower bound `2 * 2^k + 1 ≤ P.size` for all `k ≥ 0`.
  lower_bound : type_of% @bollig08_dsa_robp_lower_bound
  -- Combined sharp `BP1(DSA_{2^k}) = OBDD(DSA_{2^k}) = 2 * 2^k + 1` optimality theorem.
  exact_bp1_complexity : type_of% @bollig08_dsa_exact_bp1_complexity
  -- Minor p. 6 arithmetic typo witness (`[B8-L261-TYPO]`: `2n + 1` vs printed `2n - 1`).
  p6_l261_typo_witness : type_of% @bollig08_p6_l261_typo_witness
  -- Concrete small-`k` kernel `decide` witnesses and `k = 0` root sharpness.
  small_k_witnesses : type_of% @bollig08_dsa_small_k_decide_witnesses
  k0_root_sharpness : type_of% @bollig08_dsa_k0_root_sharp_witness

/-- **Master Atlas Witness (`bollig08_dsa_optimal_robp_atlas`):**
Constructs `Bollig08DSAOptimalROBPPackage` unconditionally using standard Lean axioms only, with
zero direct `Mathlib` imports, zero `HeytingRefutationLattice`, and zero `MeasureTheory`. -/
theorem bollig08_dsa_optimal_robp_atlas : Bollig08DSAOptimalROBPPackage where
  upper_bound := @bollig08_dsa_robp_upper_bound
  trim_redundant := fun P => ⟨(trimRedundant_spec P).1, (trimRedundant_spec P).2.1⟩
  case1_addr_node := @case1_addrNode_spec
  case2_data_node_expansion := @case2_data_expansion
  zero_data_walk_tree := @zeroDataWalk_tree_ind
  lower_bound := @bollig08_dsa_robp_lower_bound
  exact_bp1_complexity := @bollig08_dsa_exact_bp1_complexity
  p6_l261_typo_witness := @bollig08_p6_l261_typo_witness
  small_k_witnesses := bollig08_dsa_small_k_decide_witnesses
  k0_root_sharpness := bollig08_dsa_k0_root_sharp_witness

/-- **Clean Universal Sharp Optimality Statement (`bollig08_dsa_exact_optimality_all_k`):**
For every `k : Nat`, `DSA_{2^k}` on `k + 2 ^ k` Boolean variables has exact read-once branching
program complexity and exact `id`-OBDD complexity equal to `2 * 2 ^ k + 1`. -/
theorem bollig08_dsa_exact_optimality_all_k (k : Nat) :
    (∃ P : SyntacticROBP (k + 2 ^ k),
      P.toDetBP.IsOBDD (Equiv.refl (Fin (k + 2 ^ k))) ∧
      P.size = 2 * 2 ^ k + 1 ∧
      ∀ x : Fin (k + 2 ^ k) → Bool, P.eval x = dsaFn k x) ∧
    (∀ P : SyntacticROBP (k + 2 ^ k),
      (∀ x : Fin (k + 2 ^ k) → Bool, P.eval x = dsaFn k x) →
      2 * 2 ^ k + 1 ≤ P.size) :=
  bollig08_dsa_exact_bp1_complexity k

/-! ## Section 3: Restricted BP Model Anchor & Zero-Black-Box Scope Summary -/

/-- **`SavickySielingRestrictedBPModelCore` Anchor Bridge:**
1. Every `dsaSyntacticROBP k` trivially embeds as a `1`-branch `XorKBP`, `OrKBP`, and `AndKBP`
   OBDD of total size `2 * 2 ^ k + 2` computing `dsaFn k`;
2. Pairing `dsaSyntacticROBP k` with `completeROBP_exists` yields an equivalent complete
   `SyntacticROBP` of size `≤ (2 * (k + 2 ^ k) + 1) * (2 * 2 ^ k + 1)`, while our lower bound
   proves `2 * 2 ^ k + 1 ≤ P.size` directly on arbitrary (not necessarily complete) `SyntacticROBP`
   instances (`[B8-G-DIRECT]`). -/
theorem bollig08_dsa_restricted_bp_anchor (k : Nat) :
    let P := dsaSyntacticROBP k
    let X : XorKBP (k + 2 ^ k) 1 := ⟨fun _ => P⟩
    let O : OrKBP (k + 2 ^ k) 1 := ⟨fun _ => P⟩
    let A : AndKBP (k + 2 ^ k) 1 := ⟨fun _ => P⟩
    (X.IsOBDD ∧ X.size = 2 * 2 ^ k + 2 ∧ ∀ x, X.eval x = dsaFn k x) ∧
    (O.IsOBDD ∧ O.size = 2 * 2 ^ k + 2 ∧ ∀ x, O.eval x = dsaFn k x) ∧
    (A.size = 2 * 2 ^ k + 2 ∧ ∀ x, A.eval x = dsaFn k x) ∧
    (∃ P' : SyntacticROBP (k + 2 ^ k),
      P'.toDetBP.IsComplete ∧
      P'.size ≤ (2 * (k + 2 ^ k) + 1) * (2 * 2 ^ k + 1) ∧
      ∀ x, P'.eval x = dsaFn k x) := by
  intro P X O A
  have hP := dsaSyntacticROBP_spec k
  have hszP : P.size = 2 * 2 ^ k + 1 := hP.1
  have hevP : ∀ x, P.eval x = dsaFn k x := hP.2.2
  have hx : X.IsOBDD ∧ X.size = 2 * 2 ^ k + 2 ∧ ∀ x, X.eval x = dsaFn k x := by
    refine ⟨fun _ => ⟨Equiv.refl _, hP.2.1⟩, ?_, fun x => ?_⟩
    · simp only [X, XorKBP.size, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        hszP]
      omega
    · simp only [X, XorKBP.eval, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [hevP x]
      cases dsaFn k x <;> decide
  have ho : O.IsOBDD ∧ O.size = 2 * 2 ^ k + 2 ∧ ∀ x, O.eval x = dsaFn k x := by
    refine ⟨fun _ => ⟨Equiv.refl _, hP.2.1⟩, ?_, fun x => ?_⟩
    · simp only [O, OrKBP.size, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        hszP]
      omega
    · simp only [O, OrKBP.eval, hevP x]
      cases dsaFn k x <;> decide
  have ha : A.size = 2 * 2 ^ k + 2 ∧ ∀ x, A.eval x = dsaFn k x := by
    refine ⟨?_, fun x => ?_⟩
    · simp only [A, AndKBP.size, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        hszP]
      omega
    · simp only [A, AndKBP.eval, hevP x]
      cases dsaFn k x <;> decide
  obtain ⟨P', hsz, hcomp, hev, _⟩ := completeROBP_exists P
  refine ⟨hx, ho, ha, P', hcomp, ?_, fun x => (hev x).trans (hevP x)⟩
  rw [hszP] at hsz
  exact hsz

end PNP.DSAOptimalROBPBollig08Atlas

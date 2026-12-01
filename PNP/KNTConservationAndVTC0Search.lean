/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.V0V1SearchPrincipleExtensions
import PNP.SecondOrderBoundedArithHierarchy
import PNP.SecondOrderBoundedArithCarrySave
import PNP.SecondOrderBoundedArithInclusions

/-!
# `V⁰ + LOCAL-SEARCH` Inside `V¹`, Polynomial-Time Witnessing, and the Search Tower

This module draws the consequences of `PNP.V0V1SearchPrincipleExtensions` for the two-sorted
second-order search hierarchy of Kołodziejczyk–Nguyen–Thapen (*Ann. Pure Appl. Logic* 162(6):419–445,
2011, `doi:10.1016/j.apal.2010.12.002`) and the Cook–Morioka quantified-propositional/`VNC¹` framework
(*Arch. Math. Logic* 44(6):711–747, 2005, `doi:10.1007/s00153-005-0282-2`).

1. **`V⁰ + LOCAL-SEARCH ⊆ V¹` and `V⁰ + SoD ⊆ V¹` (`Section 1`):** closed `Σ^B_1` theorems of the
   search-principle calculi `SOPlusSearchProof .localSearch` and `SOPlusSearchProof .sod` are `V¹` theorems
   (`v0LocalSearch_to_v1_closed`, `v0Sod_to_v1_closed`).
2. **Polynomial-time witnessing (`Section 2`):** every closed `Σ^B_1` theorem of `V⁰ + LOCAL-SEARCH` or
   `V⁰ + SoD` has a Binary-Machine polynomial-time witness with the declared output length
   (`v0LocalSearch_sigmaB1_witnessing_in_bm_fp`, `v0Sod_sigmaB1_witnessing_in_bm_fp`). In particular, every
   `LocalSearchAC0Instance` has a polynomial-time solver whose output satisfies the exact-length local-optimality
   verifier (`localSearchAC0_solvable_in_bm_fp`).
3. **Search tower and a strict step (`Section 3`):** `V⁰ ⊆ VTC⁰ ⊆ VNC¹ ⊆ V¹` at the level of proofs, with
   `AC⁰`/`TC⁰`/`NC¹`/polynomial-time witnessing of closed `Σ^B_1` theorems. The running-parity prefix
   comprehension is provable in `V¹` but not in `V⁰` (`v0_strictly_below_v1_on_parity`). The atlas
   `knt_second_order_search_tower` collects these facts.

Scope: this module does not prove the converse inclusion `∀Σ^B_1(V¹) ⊆ ∀Σ^B_1(V⁰ + LOCAL-SEARCH)` (the
Kołodziejczyk–Nguyen–Thapen conservation theorem) or any oracle separation between `V⁰ + EoL` and
`V⁰ + LOCAL-SEARCH`.
-/

namespace PNP.KNTSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: `V⁰ + LOCAL-SEARCH ⊆ V¹` -/

/-- Closed `Σ^B_1` theorems of `V⁰ + LOCAL-SEARCH` are `V¹` theorems. -/
def v0LocalSearch_to_v1_closed (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : SOPlusSearchProof .localSearch [] [] [.bExStr 1 lenTerm φ]) :
    V1Proof [] [] [.bExStr 1 lenTerm φ] :=
  soPlusLocalSearch_to_v1 π

/-- Every `V⁰ + SoD` derivation is a `V¹` derivation (`V⁰ + SoD ⊆ V⁰ + LOCAL-SEARCH ⊆ V¹`). -/
def soPlusSod_to_v1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : SOPlusSearchProof .sod L Γ Δ) : V1Proof L Γ Δ :=
  soPlusLocalSearch_to_v1 (soPlus_sod_to_localSearch π)

/-- Closed `Σ^B_1` theorems of `V⁰ + SoD` are `V¹` theorems. -/
def v0Sod_to_v1_closed (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : SOPlusSearchProof .sod [] [] [.bExStr 1 lenTerm φ]) :
    V1Proof [] [] [.bExStr 1 lenTerm φ] :=
  soPlusSod_to_v1 π

/-- Every `V⁰` derivation (unified calculus) is a `V⁰ + LOCAL-SEARCH` derivation, hence a `V¹` derivation. -/
def v0Calc_to_v1_via_localSearch {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : V0CalcProof L Γ Δ) : V1Proof L Γ Δ :=
  soPlusLocalSearch_to_v1 (v0Calc_to_soPlusSearch .localSearch π)

/-! ## Section 2: Polynomial-Time Witnessing for `V⁰ + LOCAL-SEARCH` -/

/-- **Polynomial-time witnessing for `V⁰ + LOCAL-SEARCH`:** every closed `Σ^B_1` theorem
`∃ Y (|Y| = lenTerm), φ(x, Y)` of `V⁰ + LOCAL-SEARCH` has a Binary-Machine polynomial-time witness. -/
theorem v0LocalSearch_sigmaB1_witnessing_in_bm_fp (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : SOPlusSearchProof .localSearch [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      InBM_FP G ∧
      (∀ x : Word, (G x).length = lenTerm.eval (fun _ => 0) (singleStr x)) ∧
      (∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) :=
  v1_sigmaB1_witnessing_in_bm_fp lenTerm φ (v0LocalSearch_to_v1_closed lenTerm φ π)

/-- **Polynomial-time witnessing for `V⁰ + SoD`.** -/
theorem v0Sod_sigmaB1_witnessing_in_bm_fp (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : SOPlusSearchProof .sod [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      InBM_FP G ∧
      (∀ x : Word, (G x).length = lenTerm.eval (fun _ => 0) (singleStr x)) ∧
      (∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) :=
  v1_sigmaB1_witnessing_in_bm_fp lenTerm φ (v0Sod_to_v1_closed lenTerm φ π)

/-- **Polynomial-time solvability of `LOCAL-SEARCH`:** for every `L : LocalSearchAC0Instance` there is a
Binary-Machine polynomial-time function returning, on every input `x`, a string of length `L.stateLen(x)`
satisfying the exact-length verifier `L.exactLenVer` (an invalid initial state or a local optimum). -/
theorem localSearchAC0_solvable_in_bm_fp (L : LocalSearchAC0Instance) :
    ∃ G : Word → Word,
      InBM_FP G ∧
      (∀ x : Word, (G x).length = L.stateLen.eval (fun _ => 0) (singleStr x)) ∧
      (∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) L.exactLenVer = true) :=
  v1_sigmaB1_witnessing_in_bm_fp L.stateLen L.exactLenVer (v1_proves_localSearch_exact L)

/-- The polynomial-time `LOCAL-SEARCH` solver returns genuine solutions of the exact-length search problem
`L.exactLenSearchProblem`. -/
theorem localSearchAC0_exactLen_solvable_in_bm_fp (L : LocalSearchAC0Instance) :
    ∃ G : Word → Word, InBM_FP G ∧ ∀ x : Word, L.exactLenSearchProblem.Sol x (G x) = true := by
  obtain ⟨G, hG, hlen, hsat⟩ := localSearchAC0_solvable_in_bm_fp L
  refine ⟨G, hG, fun x => ?_⟩
  have hs := hsat x
  rw [updateEnv_singleStr_one] at hs
  have hl := hlen x
  dsimp only [AC0SearchProblem.Sol, LocalSearchAC0Instance.exactLenSearchProblem]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [numTerm_closed_eval_pair L.stateLen L.stateLen_str0 L.stateLen_closed _ x (G x),
      pairStrEnv_nil_eq_singleStr, hl]
    exact Nat.le_of_eq rfl
  · exact hs

/-! ## Section 3: The Second-Order Search Tower -/

/-- `V¹` proves the running-parity prefix comprehension (via `VTC⁰ ⊆ VNC¹ ⊆ V¹`). -/
theorem v1_proves_parityPrefix : Nonempty (V1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) :=
  ⟨vnc1_to_v1 (vtc0_to_vnc1 vtc0_proves_parity_comprehension)⟩

/-- **Strict step `V⁰ ⊊ V¹` on a concrete `Σ^B_1` search problem:** the running-parity prefix comprehension is
provable in `V¹` but not in `V⁰`. -/
theorem v0_strictly_below_v1_on_parity :
    Nonempty (V1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) :=
  ⟨v1_proves_parityPrefix, v0_strictly_below_vtc0.2.2.2.1⟩

/-- **Second-order search tower atlas.** For closed `Σ^B_1` theorems `∃ Y (|Y| = t), φ`:
1. `V⁰ ⊆ VTC⁰ ⊆ VNC¹ ⊆ V¹` and `V⁰ + SoD ⊆ V⁰ + LOCAL-SEARCH ⊆ V¹` as proof translations;
2. `VTC⁰`-theorems have `TC⁰` witnesses and `VNC¹`-theorems have `NC¹` witnesses;
3. `V¹`-, `V⁰ + LOCAL-SEARCH`-, and `V⁰ + SoD`-theorems have polynomial-time witnesses;
4. every `LocalSearchAC0Instance` is `V¹`-provably total and polynomial-time solvable;
5. the running-parity prefix comprehension separates `V⁰` from `V¹`. -/
theorem knt_second_order_search_tower :
    (∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
    (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
    (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
    (∀ L Γ Δ, Nonempty (SOPlusSearchProof .sod L Γ Δ) → Nonempty (SOPlusSearchProof .localSearch L Γ Δ)) ∧
    (∀ L Γ Δ, Nonempty (SOPlusSearchProof .localSearch L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
    (∀ (t : NumTerm) (φ : SigmaB0Form), Nonempty (VTC0Proof [] [] [.bExStr 1 t φ]) →
      ∃ G : Word → Word, TC0Witnessable G (fun n => t.evalLen (fun _ => 0) (singleLen n)) ∧
        ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
    (∀ (t : NumTerm) (φ : SigmaB0Form), Nonempty (VNC1Proof [] [] [.bExStr 1 t φ]) →
      ∃ G : Word → Word, NC1Witnessable G (fun n => t.evalLen (fun _ => 0) (singleLen n)) ∧
        ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
    (∀ (t : NumTerm) (φ : SigmaB0Form), Nonempty (SOPlusSearchProof .localSearch [] [] [.bExStr 1 t φ]) →
      ∃ G : Word → Word, InBM_FP G ∧ (∀ x : Word, (G x).length = t.eval (fun _ => 0) (singleStr x)) ∧
        ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
    (∀ L : LocalSearchAC0Instance, Nonempty (V1Proof [] [] [.bExStr 1 L.stateLen L.exactLenVer]) ∧
      ∃ G : Word → Word, InBM_FP G ∧ ∀ x : Word, L.exactLenSearchProblem.Sol x (G x) = true) ∧
    (Nonempty (V1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨fun _ _ _ h => h.map (v0Calc_to_theory .vtc0), fun _ _ _ h => h.map vtc0_to_vnc1,
    fun _ _ _ h => h.map vnc1_to_v1, fun _ _ _ h => h.map soPlus_sod_to_localSearch,
    fun _ _ _ h => h.map soPlusLocalSearch_to_v1,
    fun t φ ⟨π⟩ => vtc0_sigmaB1_witnessing_in_tc0 t φ π,
    fun t φ ⟨π⟩ => vnc1_sigmaB1_witnessing_in_nc1 t φ π,
    fun t φ ⟨π⟩ => v0LocalSearch_sigmaB1_witnessing_in_bm_fp t φ π,
    fun L => ⟨⟨v1_proves_localSearch_exact L⟩, localSearchAC0_exactLen_solvable_in_bm_fp L⟩,
    v0_strictly_below_v1_on_parity⟩

end PNP.KNTSecondOrder

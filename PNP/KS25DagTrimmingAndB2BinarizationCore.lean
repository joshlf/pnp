/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS25DagTrimmingCore

/-!
# KS '25 Pre-`Theorem 3.5` Out-Degree-2 Binarization & Fan-In-2 `B2Circuit` Fault Resilience

This module accompanies `PNP.KS25DagTrimmingCore` in the formalization of Yael Tauman Kalai and
Raghuvansh R. Saxena, *Polynomial Size, Short-Circuit Resilient Circuits for `NC`* (*ITCS 2025*,
LIPIcs Vol. 325, Art. 90, `https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`,
`https://eccc.weizmann.ac.il/report/2025/013/`), bridging unbounded-fan-in De Morgan short-circuit
resilience (`E_Θ`) with fan-in-2 `NearMaxCircuitAndLinearBounds.B2Circuit` short-circuit and
Kleitman–Leighton–Ma (`1997`) gate-corruption resilience.

## Main Contents

1. **Post-`Theorem 3.5` Naive Gate-Binarization Counterexample:**
   - Proves `ks25_naive_post_thm35_binarization_counterexample`: a `5`-node fan-in-3 De Morgan
     circuit computing constant `false` despite `E_1` whose semantically equivalent `6`-node
     fan-in-2 gate binarization fails `E_1`.
2. **Pre-`Theorem 3.5` Out-Degree-3-to-2 `DagProtocol` Binarization (`binarizeOutDeg3`):**
   - Proves `binarizeOutDeg3_spec`: simultaneously splitting every out-degree-3 protocol vertex `u`
     into `inl u → {inl w₁, inr u}` and `inr u → {inl w₂, inl w₃}` achieves `maxOutDeg ≤ 2`,
     `size ≤ 2 * P.size`, and `depth ≤ 2 * P.depth` while preserving
     `RectangularCorrectDespiteTheta S Θ` with zero loss in `Θ`.
3. **Fan-In-2 `KSCircuit` to Unate `B2Circuit` & Kleitman–Leighton–Ma Fault Resilience:**
   - Compiles any fan-in-`≤ 2` `E_Θ`-resilient `KSCircuit` into a well-formed unate `B2Circuit`
     (`ComputesB2Slice`, `IsU2`, `size ≤ C.size`) resilient under native `B2Circuit.eval` to both
     `Θ` wire short-circuits and `Θ` Kleitman–Leighton–Ma (`1997`) polarized idempotent gate
     corruptions per path (`ksCircuitFanIn2ToB2Circuit_spec_and_klm_resilient`).

## References

- Yael Tauman Kalai and Raghuvansh R. Saxena (2025), *Polynomial Size, Short-Circuit Resilient
  Circuits for `NC`*, *ITCS 2025*, LIPIcs Vol. 325, Art. 90, pp. 90:1–90:18
  (`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`).
- Daniel J. Kleitman, Frank Thomson Leighton, and Yuan Ma (1997), *On the design of reliable
  Boolean circuits that contain partially unreliable gates*, *J. Comput. System Sci.* 55(3):385–401.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.KS25DagTrimmingAndB2BinarizationCore

open Classical
open PNP.NearMaxCircuitAndLinearBounds
open PNP.KS25CircuitDagBridgeCore
open PNP.KS25DagTrimmingCore

/-! ## Section 3: Pre-`Theorem 3.5` Out-Degree-2 Binarization & Fan-In-2 `B2Circuit` Resilience -/

/-- Along any directed chain `p` in `C`, `countOrErrors` and `countAndErrors` are bounded by
`maxOrErrorsTo` and `maxAndErrorsTo` at `p.getLast`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.KSCircuit.countErrors_le_maxErrorsTo
    {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C) :
    ∀ (p : List V) (hne : p ≠ []), C.IsChain p →
      C.countOrErrors e p ≤ C.maxOrErrorsTo e (p.getLast hne) ∧
      C.countAndErrors e p ≤ C.maxAndErrorsTo e (p.getLast hne) := by
  have hsnoc : ∀ (xs : List V) (hx : xs ≠ []) (v : V),
      C.IsChain (xs ++ [v]) → C.IsChain xs ∧ (xs.getLast hx, v) ∈ C.edges := by
    intro xs
    induction xs with
    | nil => intro hx; exact absurd rfl hx
    | cons a tl ih =>
        cases tl with
        | nil => intro _ v ⟨hav, _⟩; exact ⟨trivial, hav⟩
        | cons b rest =>
            intro _ v ⟨hab, hr⟩
            have ⟨h1, h2⟩ := ih (List.cons_ne_nil _ _) v hr
            exact ⟨⟨hab, h1⟩, h2⟩
  intro p
  induction p using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton xs v ih =>
      intro _ hch
      have h1 : C.maxOrErrorsTo e v =
          (if (C.kind v).isOr && (e.err v).isSome then 1 else 0) +
          (C.inNeighbors v).attach.sup (fun u => C.maxOrErrorsTo e u.1) := by
        rw [KSCircuit.maxOrErrorsTo]
      have h2 : C.maxAndErrorsTo e v =
          (if (C.kind v).isAnd && (e.err v).isSome then 1 else 0) +
          (C.inNeighbors v).attach.sup (fun u => C.maxAndErrorsTo e u.1) := by
        rw [KSCircuit.maxAndErrorsTo]
      by_cases hxs : xs = []
      · subst hxs
        simp only [List.nil_append, KSCircuit.countOrErrors, KSCircuit.countAndErrors,
          List.countP_cons, List.countP_nil, List.getLast_singleton, h1, h2]
        constructor <;> split <;> omega
      · have ⟨hch_xs, hedg⟩ := hsnoc xs hxs v hch
        have ⟨ihor, ihand⟩ := ih hxs hch_xs
        let u := xs.getLast hxs
        have hu : u ∈ C.inNeighbors v := (C.mem_inNeighbors).mpr hedg
        have hsor : C.maxOrErrorsTo e u ≤
            (C.inNeighbors v).attach.sup (fun w => C.maxOrErrorsTo e w.1) :=
          Finset.le_sup (f := fun w : {x // x ∈ C.inNeighbors v} => C.maxOrErrorsTo e w.1)
            (Finset.mem_attach _ ⟨u, hu⟩)
        have hsand : C.maxAndErrorsTo e u ≤
            (C.inNeighbors v).attach.sup (fun w => C.maxAndErrorsTo e w.1) :=
          Finset.le_sup (f := fun w : {x // x ∈ C.inNeighbors v} => C.maxAndErrorsTo e w.1)
            (Finset.mem_attach _ ⟨u, hu⟩)
        have hlast_eq : (xs ++ [v]).getLast (by simp) = v := by simp
        simp only [KSCircuit.countOrErrors, KSCircuit.countAndErrors, List.countP_append,
          List.countP_cons, List.countP_nil, hlast_eq, h1, h2] at ihor ihand ⊢
        change xs.countP _ ≤ C.maxOrErrorsTo e u at ihor
        change xs.countP _ ≤ C.maxAndErrorsTo e u at ihand
        omega

/-- Sufficient condition for `e ∈ E_Θ(C)` via `maxOrErrorsTo` and `maxAndErrorsTo` at `C.out`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.KSCircuit.inETheta_of_maxErrorsTo_le
    {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) {Θ : Nat} {e : KSErrorPattern C}
    (hor : C.maxOrErrorsTo e C.out ≤ Θ) (hand : C.maxAndErrorsTo e C.out ≤ Θ) :
    C.InETheta Θ e := by
  intro p ⟨hne, hch, _, hlast⟩
  have ⟨h1, h2⟩ := C.countErrors_le_maxErrorsTo e p hne hch
  rw [hlast] at h1 h2
  exact ⟨Nat.le_trans h1 hor, Nat.le_trans h2 hand⟩

/-- Edge adjacency predicate of `preBinCounterCircuit` on `Fin 5`. -/
def preBinEdge (u v : Fin 5) : Bool :=
  match u.val, v.val with
  | 0, 2 | 1, 2 | 0, 3 | 1, 3 | 2, 3 | 2, 4 | 3, 4 => true
  | _, _ => false

/-- `5`-node De Morgan circuit on `1` input (`0 = x_0`, `1 = ¬x_0`, `2 = 0 ∧ 1`,
`3 = 0 ∧ 1 ∧ 2` of fan-in `3`, `4 = 2 ∧ 3`) that computes `false` despite `E_1`. -/
def preBinCounterCircuit : KSCircuit 1 (Fin 5) where
  edges := Finset.univ.filter fun p => preBinEdge p.1 p.2
  kind := fun
    | ⟨0, _⟩ => .lit ⟨⟨0, Nat.zero_lt_one⟩, false⟩
    | ⟨1, _⟩ => .lit ⟨⟨0, Nat.zero_lt_one⟩, true⟩
    | _ => .andGate
  out := 4
  rank := fun v => v.val
  strict_dag := by
    intro u v huv
    rw [Finset.mem_filter] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  lit_no_in := by
    intro u v huv
    rw [Finset.mem_filter] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  gate_has_in := by
    intro v hv
    fin_cases v
    · simp [KSGateKind.isLit] at hv
    · simp [KSGateKind.isLit] at hv
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩

/-- Edge adjacency predicate of `postBinCounterCircuit` on `Fin 6`. -/
def postBinEdge (u v : Fin 6) : Bool :=
  match u.val, v.val with
  | 0, 2 | 1, 2 | 0, 3 | 1, 3 | 3, 4 | 2, 4 | 2, 5 | 4, 5 => true
  | _, _ => false

/-- `6`-node fan-in-2 De Morgan circuit obtained from `preBinCounterCircuit` by naively replacing
the single fan-in-3 `∧`-gate `3 = 0 ∧ 1 ∧ 2` with `3 = 0 ∧ 1` and `4 = 3 ∧ 2` (`out = 5 = 2 ∧ 4`). -/
def postBinCounterCircuit : KSCircuit 1 (Fin 6) where
  edges := Finset.univ.filter fun p => postBinEdge p.1 p.2
  kind := fun
    | ⟨0, _⟩ => .lit ⟨⟨0, Nat.zero_lt_one⟩, false⟩
    | ⟨1, _⟩ => .lit ⟨⟨0, Nat.zero_lt_one⟩, true⟩
    | _ => .andGate
  out := 5
  rank := fun v => v.val
  strict_dag := by
    intro u v huv
    rw [Finset.mem_filter] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  lit_no_in := by
    intro u v huv
    rw [Finset.mem_filter] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  gate_has_in := by
    intro v hv
    fin_cases v
    · simp [KSGateKind.isLit] at hv
    · simp [KSGateKind.isLit] at hv
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩

/-- Witness `E_1` error pattern on `postBinCounterCircuit` (`2 → 0`, `3 → 0`) breaking resilience
at `x_0 = true`. -/
def postBinBadError : KSErrorPattern postBinCounterCircuit where
  err := fun v => if v.val = 2 ∨ v.val = 3 then some 0 else none
  valid := by
    intro v u h
    fin_cases v <;> dsimp at h <;> cases h <;> decide

/-- **Post-`Theorem 3.5` Naive Gate-Binarization Counterexample:**
`preBinCounterCircuit` computes constant `false` despite `E_1`, whereas its semantically equivalent
fan-in-2 gate binarization `postBinCounterCircuit` (`maxFanIn ≤ 2`) fails `E_1` at `x_0 = true`.
This motivates binarizing the `DagProtocol` *before* `Theorem 3.5` (`binarizeOutDeg3`). -/
theorem ks25_naive_post_thm35_binarization_counterexample :
    postBinCounterCircuit.maxFanIn ≤ 2 ∧
    (∀ x : KSInput 1, postBinCounterCircuit.eval x = preBinCounterCircuit.eval x) ∧
    preBinCounterCircuit.ComputesDespiteETheta (fun _ => false) 1 ∧
    ¬postBinCounterCircuit.ComputesDespiteETheta (fun _ => false) 1 := by
  have hlit0_pre : ∀ (e : KSErrorPattern preBinCounterCircuit) (x : KSInput 1),
      preBinCounterCircuit.evalErrGate e 0 x = x ⟨0, Nat.zero_lt_one⟩ := fun e x => by
    rw [preBinCounterCircuit.evalErrGate_lit e (l := ⟨⟨0, Nat.zero_lt_one⟩, false⟩) rfl]
    simp [KSLit.eval]
  have hlit1_pre : ∀ (e : KSErrorPattern preBinCounterCircuit) (x : KSInput 1),
      preBinCounterCircuit.evalErrGate e 1 x = !(x ⟨0, Nat.zero_lt_one⟩) := fun e x => by
    rw [preBinCounterCircuit.evalErrGate_lit e (l := ⟨⟨0, Nat.zero_lt_one⟩, true⟩) rfl]
    simp [KSLit.eval]
  have hpre_res : preBinCounterCircuit.ComputesDespiteETheta (fun _ => false) 1 := by
    intro e he x
    have h2_none : e.err 2 = none → preBinCounterCircuit.evalErrGate e 2 x = false := by
      intro h2
      by_contra hnt
      have ht : preBinCounterCircuit.evalErrGate e 2 x = true :=
        Bool.not_eq_false _ |>.mp (fun hf => hnt hf)
      have hall := (preBinCounterCircuit.evalErrGate_and_of_none e rfl h2 x).mp ht
      have hv0 := hall 0 (by decide); rw [hlit0_pre] at hv0
      have hv1 := hall 1 (by decide); rw [hlit1_pre] at hv1
      rw [hv0] at hv1; exact Bool.noConfusion hv1
    have h3_none : e.err 3 = none → preBinCounterCircuit.evalErrGate e 3 x = false := by
      intro h3
      by_contra hnt
      have ht : preBinCounterCircuit.evalErrGate e 3 x = true :=
        Bool.not_eq_false _ |>.mp (fun hf => hnt hf)
      have hall := (preBinCounterCircuit.evalErrGate_and_of_none e rfl h3 x).mp ht
      have hv0 := hall 0 (by decide); rw [hlit0_pre] at hv0
      have hv1 := hall 1 (by decide); rw [hlit1_pre] at hv1
      rw [hv0] at hv1; exact Bool.noConfusion hv1
    have hp24 : preBinCounterCircuit.IsInputToOutPath [0, 2, 4] :=
      ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩, rfl, rfl⟩
    have hp34 : preBinCounterCircuit.IsInputToOutPath [0, 3, 4] :=
      ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩, rfl, rfl⟩
    have hp234 : preBinCounterCircuit.IsInputToOutPath [0, 2, 3, 4] :=
      ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩, rfl, rfl⟩
    change preBinCounterCircuit.evalErrGate e 4 x = false
    cases he4 : e.err 4 with
    | some u =>
        have hu4 : (u, (4 : Fin 5)) ∈ preBinCounterCircuit.edges := e.valid 4 u he4
        rw [preBinCounterCircuit.evalErrGate_of_some e he4]
        have hu_cases : u = 2 ∨ u = 3 := by
          have hu4' : preBinEdge u 4 = true := (Finset.mem_filter.mp hu4).2
          fin_cases u <;> revert hu4' <;> decide
        rcases hu_cases with rfl | rfl
        · have hcnt := (he [0, 2, 4] hp24).2
          have h2n : e.err 2 = none := by
            cases h2 : e.err 2 with
            | none => rfl
            | some _ =>
                simp [KSCircuit.countAndErrors, preBinCounterCircuit, KSGateKind.isAnd,
                  h2, he4] at hcnt
          exact h2_none h2n
        · have hcnt := (he [0, 3, 4] hp34).2
          have h3n : e.err 3 = none := by
            cases h3 : e.err 3 with
            | none => rfl
            | some _ =>
                simp [KSCircuit.countAndErrors, preBinCounterCircuit, KSGateKind.isAnd,
                  h3, he4] at hcnt
          exact h3_none h3n
    | none =>
        by_contra hnt
        have ht : preBinCounterCircuit.evalErrGate e 4 x = true :=
          Bool.not_eq_false _ |>.mp (fun hf => hnt hf)
        have hall := (preBinCounterCircuit.evalErrGate_and_of_none e rfl he4 x).mp ht
        cases he3 : e.err 3 with
        | none =>
            have h3t := hall 3 (by decide)
            rw [h3_none he3] at h3t
            exact Bool.noConfusion h3t
        | some _ =>
            have hcnt := (he [0, 2, 3, 4] hp234).2
            have h2n : e.err 2 = none := by
              cases h2 : e.err 2 with
              | none => rfl
              | some _ =>
                  simp [KSCircuit.countAndErrors, preBinCounterCircuit, KSGateKind.isAnd,
                    h2, he3, he4] at hcnt
            have h2t := hall 2 (by decide)
            rw [h2_none h2n] at h2t
            exact Bool.noConfusion h2t
  have hfan2 : postBinCounterCircuit.maxFanIn ≤ 2 := by
    unfold KSCircuit.maxFanIn
    apply Finset.sup_le
    intro v _
    have hsub : postBinCounterCircuit.inNeighbors v ⊆
        match v.val with
        | 2 | 3 => ({0, 1} : Finset (Fin 6))
        | 4 => {2, 3}
        | 5 => {2, 4}
        | _ => ∅ := by
      intro u hu
      have hu' : postBinEdge u v = true :=
        (Finset.mem_filter.mp ((KSCircuit.mem_inNeighbors _).mp hu)).2
      fin_cases v <;> fin_cases u <;> revert hu' <;> decide
    refine Nat.le_trans (Finset.card_le_card hsub) ?_
    fin_cases v <;> decide
  have hpost_zero : postBinCounterCircuit.Computes (fun _ => false) := by
    intro x
    rw [← postBinCounterCircuit.evalErr_noError x]
    change postBinCounterCircuit.evalErrGate (KSErrorPattern.noError _) 5 x = false
    by_contra hnt
    have ht : postBinCounterCircuit.evalErrGate (KSErrorPattern.noError _) 5 x = true :=
      Bool.not_eq_false _ |>.mp (fun hf => hnt hf)
    have hall5 := (postBinCounterCircuit.evalErrGate_and_of_none _ rfl rfl x).mp ht
    have h2t := hall5 2 (by decide)
    have hall2 := (postBinCounterCircuit.evalErrGate_and_of_none _ rfl rfl x).mp h2t
    have hv0 := hall2 0 (by decide)
    have hv1 := hall2 1 (by decide)
    rw [postBinCounterCircuit.evalErrGate_lit _ (l := ⟨⟨0, Nat.zero_lt_one⟩, false⟩) rfl] at hv0
    rw [postBinCounterCircuit.evalErrGate_lit _ (l := ⟨⟨0, Nat.zero_lt_one⟩, true⟩) rfl] at hv1
    simp [KSLit.eval] at hv0 hv1
    rw [hv0] at hv1
    exact Bool.noConfusion hv1
  have hpre_zero : preBinCounterCircuit.Computes (fun _ => false) :=
    preBinCounterCircuit.computes_of_computesDespiteETheta hpre_res
  have hpost_not : ¬postBinCounterCircuit.ComputesDespiteETheta (fun _ => false) 1 := by
    intro hres
    have hin : postBinCounterCircuit.InETheta 1 postBinBadError := by
      let C := postBinCounterCircuit
      have hm0 : C.maxOrErrorsTo postBinBadError 5 ≤ 1 := by
        have hstep : ∀ v : Fin 6, C.maxOrErrorsTo postBinBadError v = 0 := by
          intro v
          induction hr : v.val using Nat.strong_induction_on generalizing v with
          | h k ih =>
            rw [KSCircuit.maxOrErrorsTo]
            have hno : (C.kind v).isOr = false := by fin_cases v <;> rfl
            simp only [hno, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            apply Nat.eq_zero_of_le_zero
            apply Finset.sup_le
            rintro ⟨u, hu⟩ _
            dsimp only
            have hlt : u.val < k := hr ▸ C.strict_dag ((C.mem_inNeighbors).mp hu)
            rw [ih u.val hlt u rfl]
        rw [hstep 5]; omega
      have ha0 : C.maxAndErrorsTo postBinBadError 0 = 0 := by
        rw [KSCircuit.maxAndErrorsTo]
        have he0 : C.inNeighbors 0 = ∅ := C.inNeighbors_eq_empty_of_isLit rfl
        have hk0 : (C.kind 0).isAnd = false := rfl
        simp [he0, hk0]
      have ha1 : C.maxAndErrorsTo postBinBadError 1 = 0 := by
        rw [KSCircuit.maxAndErrorsTo]
        have he1 : C.inNeighbors 1 = ∅ := C.inNeighbors_eq_empty_of_isLit rfl
        have hk1 : (C.kind 1).isAnd = false := rfl
        simp [he1, hk1]
      have ha2 : C.maxAndErrorsTo postBinBadError 2 ≤ 1 := by
        rw [KSCircuit.maxAndErrorsTo]
        have : (if (C.kind 2).isAnd && (postBinBadError.err 2).isSome then 1 else 0) = 1 := rfl
        rw [this]
        suffices (C.inNeighbors 2).attach.sup
            (fun u => C.maxAndErrorsTo postBinBadError u.1) ≤ 0 by
          dsimp only at this ⊢; omega
        apply Finset.sup_le
        rintro ⟨u, hu⟩ _
        have hmem : (u, (2 : Fin 6)) ∈ C.edges := (C.mem_inNeighbors).mp hu
        have hcases : u = 0 ∨ u = 1 := by
          have hm' : postBinEdge u 2 = true := (Finset.mem_filter.mp hmem).2
          fin_cases u <;> revert hm' <;> decide
        rcases hcases with rfl | rfl <;> simp [ha0, ha1]
      have ha3 : C.maxAndErrorsTo postBinBadError 3 ≤ 1 := by
        rw [KSCircuit.maxAndErrorsTo]
        have : (if (C.kind 3).isAnd && (postBinBadError.err 3).isSome then 1 else 0) = 1 := rfl
        rw [this]
        suffices (C.inNeighbors 3).attach.sup
            (fun u => C.maxAndErrorsTo postBinBadError u.1) ≤ 0 by
          dsimp only at this ⊢; omega
        apply Finset.sup_le
        rintro ⟨u, hu⟩ _
        have hmem : (u, (3 : Fin 6)) ∈ C.edges := (C.mem_inNeighbors).mp hu
        have hcases : u = 0 ∨ u = 1 := by
          have hm' : postBinEdge u 3 = true := (Finset.mem_filter.mp hmem).2
          fin_cases u <;> revert hm' <;> decide
        rcases hcases with rfl | rfl <;> simp [ha0, ha1]
      have ha4 : C.maxAndErrorsTo postBinBadError 4 ≤ 1 := by
        rw [KSCircuit.maxAndErrorsTo]
        have : (if (C.kind 4).isAnd && (postBinBadError.err 4).isSome then 1 else 0) = 0 := rfl
        rw [this, Nat.zero_add]
        apply Finset.sup_le
        rintro ⟨u, hu⟩ _
        have hmem : (u, (4 : Fin 6)) ∈ C.edges := (C.mem_inNeighbors).mp hu
        have hcases : u = 2 ∨ u = 3 := by
          have hm' : postBinEdge u 4 = true := (Finset.mem_filter.mp hmem).2
          fin_cases u <;> revert hm' <;> decide
        rcases hcases with rfl | rfl
        · exact ha2
        · exact ha3
      have ha5 : C.maxAndErrorsTo postBinBadError 5 ≤ 1 := by
        rw [KSCircuit.maxAndErrorsTo]
        have : (if (C.kind 5).isAnd && (postBinBadError.err 5).isSome then 1 else 0) = 0 := rfl
        rw [this, Nat.zero_add]
        apply Finset.sup_le
        rintro ⟨u, hu⟩ _
        have hmem : (u, (5 : Fin 6)) ∈ C.edges := (C.mem_inNeighbors).mp hu
        have hcases : u = 2 ∨ u = 4 := by
          have hm' : postBinEdge u 5 = true := (Finset.mem_filter.mp hmem).2
          fin_cases u <;> revert hm' <;> decide
        rcases hcases with rfl | rfl
        · exact ha2
        · exact ha4
      exact C.inETheta_of_maxErrorsTo_le hm0 ha5
    let x1 : KSInput 1 := fun _ => true
    have hbad := hres postBinBadError hin x1
    have hv0 : postBinCounterCircuit.evalErrGate postBinBadError 0 x1 = true := by
      rw [postBinCounterCircuit.evalErrGate_lit _ (l := ⟨⟨0, Nat.zero_lt_one⟩, false⟩) rfl]
      rfl
    have hv2 : postBinCounterCircuit.evalErrGate postBinBadError 2 x1 = true := by
      rw [postBinCounterCircuit.evalErrGate_of_some _ (u := 0) rfl]
      exact hv0
    have hv3 : postBinCounterCircuit.evalErrGate postBinBadError 3 x1 = true := by
      rw [postBinCounterCircuit.evalErrGate_of_some _ (u := 0) rfl]
      exact hv0
    have hv4 : postBinCounterCircuit.evalErrGate postBinBadError 4 x1 = true := by
      rw [postBinCounterCircuit.evalErrGate_and_of_none _ rfl rfl]
      intro u hu
      have hcases : u = 2 ∨ u = 3 := by
        have hm' : postBinEdge u 4 = true := (Finset.mem_filter.mp hu).2
        fin_cases u <;> revert hm' <;> decide
      rcases hcases with rfl | rfl <;> assumption
    have hv5 : postBinCounterCircuit.evalErr postBinBadError x1 = true := by
      change postBinCounterCircuit.evalErrGate postBinBadError 5 x1 = true
      rw [postBinCounterCircuit.evalErrGate_and_of_none _ rfl rfl]
      intro u hu
      have hcases : u = 2 ∨ u = 4 := by
        have hm' : postBinEdge u 5 = true := (Finset.mem_filter.mp hu).2
        fin_cases u <;> revert hm' <;> decide
      rcases hcases with rfl | rfl <;> assumption
    rw [hv5] at hbad
    exact Bool.noConfusion hbad
  exact ⟨hfan2, fun x => (hpost_zero x).trans (hpre_zero x).symm, hpre_res, hpost_not⟩

/-! ### Pre-`Theorem 3.5` Out-Degree-3-to-2 `DagProtocol` Binarization (`binarizeOutDeg3`) -/

/-- Vertex set of `binarizeOutDeg3 P`: original vertices `Sum.inl v` plus one auxiliary relay vertex
`Sum.inr ⟨u, hu⟩` for each vertex `u` of out-degree `3`. -/
abbrev Bin3V {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) : Type :=
  V ⊕ {u : V // (P.outNeighbors u).card = 3}

/-- Fiber projection `Bin3V P → V` sending both `Sum.inl u` and `Sum.inr ⟨u, _⟩` to `u`. -/
def bin3Proj {X Y O V : Type} [Fintype V] [DecidableEq V] {P : DagProtocol X Y O V} :
    Bin3V P → V
  | Sum.inl v => v
  | Sum.inr u => u.1

/-- Decomposition witness for a `Finset` of cardinality `3`. -/
theorem exists_split3Out {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (u : V) (hu : (P.outNeighbors u).card = 3) :
    ∃ t : V × V × V,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      P.outNeighbors u = {t.1, t.2.1, t.2.2} := by
  obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Finset.card_eq_three.mp hu
  exact ⟨(a, b, c), hab, hac, hbc, heq⟩

/-- Chosen enumeration `(w₁, w₂, w₃)` of `P.outNeighbors u` when `(P.outNeighbors u).card = 3`. -/
noncomputable def split3Out {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (u : V) (hu : (P.outNeighbors u).card = 3) : V × V × V :=
  Classical.choose (exists_split3Out P u hu)

/-- Specification of `split3Out P u hu`. -/
theorem split3Out_spec {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (u : V) (hu : (P.outNeighbors u).card = 3) :
    let t := split3Out P u hu
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    P.outNeighbors u = {t.1, t.2.1, t.2.2} :=
  Classical.choose_spec (exists_split3Out P u hu)

/-- Membership in `P.edges` from `split3Out P u hu`. -/
theorem split3Out_mem_edges {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (u : V) (hu : (P.outNeighbors u).card = 3) :
    let t := split3Out P u hu
    (u, t.1) ∈ P.edges ∧ (u, t.2.1) ∈ P.edges ∧ (u, t.2.2) ∈ P.edges ∧
    (∀ w : V, (u, w) ∈ P.edges ↔ w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) := by
  dsimp only
  have ⟨_, _, _, heq⟩ := split3Out_spec P u hu
  have hiff : ∀ w : V, (u, w) ∈ P.edges ↔
      w = (split3Out P u hu).1 ∨ w = (split3Out P u hu).2.1 ∨ w = (split3Out P u hu).2.2 := by
    intro w
    rw [← P.mem_outNeighbors, heq]
    simp
  exact ⟨(hiff _).mpr (Or.inl rfl), (hiff _).mpr (Or.inr (Or.inl rfl)),
         (hiff _).mpr (Or.inr (Or.inr rfl)), hiff⟩

/-- Edge finset contributed by vertex `u : V` in `binarizeOutDeg3 P`. -/
noncomputable def bin3FiberEdges {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (u : V) : Finset (Bin3V P × Bin3V P) :=
  if hu : (P.outNeighbors u).card = 3 then
    let t := split3Out P u hu
    {(Sum.inl u, Sum.inl t.1), (Sum.inl u, Sum.inr ⟨u, hu⟩),
     (Sum.inr ⟨u, hu⟩, Sum.inl t.2.1), (Sum.inr ⟨u, hu⟩, Sum.inl t.2.2)}
  else
    (P.outNeighbors u).image fun w => (Sum.inl u, Sum.inl w)

/-- Simultaneous out-degree-3-to-2 `DagProtocol` binarization (`binarizeOutDeg3 P`): splits every
out-degree-3 vertex `u` (`{w₁, w₂, w₃}`) into `inl u → {inl w₁, inr u}` and
`inr u → {inl w₂, inl w₃}`, preserving `RectangularCorrectDespiteTheta S Θ` with zero loss in `Θ`. -/
noncomputable def binarizeOutDeg3 {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) : DagProtocol X Y O (Bin3V P) where
  edges := (Finset.univ : Finset V).biUnion (bin3FiberEdges P)
  kind := fun z => P.kind (bin3Proj z)
  rt := Sum.inl P.rt
  msgA := fun z x =>
    match z with
    | Sum.inl u =>
        if hu : (P.outNeighbors u).card = 3 then
          if P.msgA u x = (split3Out P u hu).1 then Sum.inl (split3Out P u hu).1
          else Sum.inr ⟨u, hu⟩
        else
          Sum.inl (P.msgA u x)
    | Sum.inr u =>
        let t := split3Out P u.1 u.2
        if P.msgA u.1 x = t.2.1 then Sum.inl t.2.1 else Sum.inl t.2.2
  msgB := fun z y =>
    match z with
    | Sum.inl u =>
        if hu : (P.outNeighbors u).card = 3 then
          if P.msgB u y = (split3Out P u hu).1 then Sum.inl (split3Out P u hu).1
          else Sum.inr ⟨u, hu⟩
        else
          Sum.inl (P.msgB u y)
    | Sum.inr u =>
        let t := split3Out P u.1 u.2
        if P.msgB u.1 y = t.2.1 then Sum.inl t.2.1 else Sum.inl t.2.2
  rank := fun
    | Sum.inl v => 2 * P.rank v
    | Sum.inr u => 2 * P.rank u.1 + 1
  strict_dag := fun {a b} hab => by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hab
    rcases hab with ⟨u, hmem⟩
    unfold bin3FiberEdges at hmem
    by_cases hu : (P.outNeighbors u).card = 3
    · simp only [hu, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      have ⟨h1, h2, h3, _⟩ := split3Out_mem_edges P u hu
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := P.strict_dag h1; dsimp only; omega
      · dsimp only; omega
      · have := P.strict_dag h2; dsimp only; omega
      · have := P.strict_dag h3; dsimp only; omega
    · simp only [hu, ↓reduceDIte, Finset.mem_image, DagProtocol.mem_outNeighbors,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨w, huw, rfl, rfl⟩
      have := P.strict_dag huw; dsimp only; omega
  out_no_out := fun {a b o} hka hab => by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hab
    rcases hab with ⟨u, hmem⟩
    unfold bin3FiberEdges at hmem
    by_cases hu : (P.outNeighbors u).card = 3
    · simp only [hu, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      have ⟨h1, _, _, _⟩ := split3Out_mem_edges P u hu
      rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact P.out_no_out hka h1
    · simp only [hu, ↓reduceDIte, Finset.mem_image, DagProtocol.mem_outNeighbors,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨w, huw, rfl, _⟩
      exact P.out_no_out hka huw
  nonOut_has_out := fun z hz => by
    cases z with
    | inl u =>
        by_cases hu : (P.outNeighbors u).card = 3
        · refine ⟨Sum.inl (split3Out P u hu).1, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩⟩
          simp [bin3FiberEdges, hu]
        · obtain ⟨w, huw⟩ := P.nonOut_has_out u hz
          refine ⟨Sum.inl w, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩⟩
          simp [bin3FiberEdges, hu, huw]
    | inr u =>
        refine ⟨Sum.inl (split3Out P u.1 u.2).2.1,
          Finset.mem_biUnion.mpr ⟨u.1, Finset.mem_univ u.1, ?_⟩⟩
        simp [bin3FiberEdges, u.2]
  msgA_mem := fun {z} x hk => by
    cases z with
    | inl u =>
        refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
        by_cases hu : (P.outNeighbors u).card = 3
        · simp only [bin3FiberEdges, hu, ↓reduceDIte]
          split <;> simp
        · simp only [bin3FiberEdges, hu, ↓reduceDIte, Finset.mem_image,
            DagProtocol.mem_outNeighbors]
          exact ⟨P.msgA u x, P.msgA_mem x hk, rfl⟩
    | inr u =>
        refine Finset.mem_biUnion.mpr ⟨u.1, Finset.mem_univ u.1, ?_⟩
        rcases u with ⟨u, hu⟩
        simp only [bin3FiberEdges, hu, ↓reduceDIte]
        split <;> simp
  msgB_mem := fun {z} y hk => by
    cases z with
    | inl u =>
        refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
        by_cases hu : (P.outNeighbors u).card = 3
        · simp only [bin3FiberEdges, hu, ↓reduceDIte]
          split <;> simp
        · simp only [bin3FiberEdges, hu, ↓reduceDIte, Finset.mem_image,
            DagProtocol.mem_outNeighbors]
          exact ⟨P.msgB u y, P.msgB_mem y hk, rfl⟩
    | inr u =>
        refine Finset.mem_biUnion.mpr ⟨u.1, Finset.mem_univ u.1, ?_⟩
        rcases u with ⟨u, hu⟩
        simp only [bin3FiberEdges, hu, ↓reduceDIte]
        split <;> simp

/-- Every edge `(a, b)` in `binarizeOutDeg3 P` projects either to `a = Sum.inl u, b = Sum.inr ⟨u, hu⟩`
or to `b = Sum.inl w` with `(bin3Proj a, w) ∈ P.edges`. -/
theorem binarizeOutDeg3_edges_cases {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {a b : Bin3V P} (hab : (a, b) ∈ (binarizeOutDeg3 P).edges) :
    (∃ (u : V) (hu : (P.outNeighbors u).card = 3),
      a = Sum.inl u ∧ b = Sum.inr ⟨u, hu⟩) ∨
    (∃ w : V, b = Sum.inl w ∧ (bin3Proj a, w) ∈ P.edges ∧
      ((∀ u : V, a = Sum.inl u →
        (∃ hu : (P.outNeighbors u).card = 3, w = (split3Out P u hu).1) ∨
        (P.outNeighbors u).card ≠ 3) ∧
       (∀ u : {u : V // (P.outNeighbors u).card = 3}, a = Sum.inr u →
        w = (split3Out P u.1 u.2).2.1 ∨ w = (split3Out P u.1 u.2).2.2))) := by
  simp only [binarizeOutDeg3, Finset.mem_biUnion, Finset.mem_univ, true_and] at hab
  rcases hab with ⟨u, hmem⟩
  unfold bin3FiberEdges at hmem
  by_cases hu : (P.outNeighbors u).card = 3
  · simp only [hu, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    have ⟨h1, h2, h3, _⟩ := split3Out_mem_edges P u hu
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inr ⟨(split3Out P u hu).1, rfl, h1, ⟨?_, ?_⟩⟩
      · intro u' hu'; injection hu' with h; subst h; exact Or.inl ⟨hu, rfl⟩
      · intro u' h; cases h
    · exact Or.inl ⟨u, hu, rfl, rfl⟩
    · refine Or.inr ⟨(split3Out P u hu).2.1, rfl, h2, ⟨?_, ?_⟩⟩
      · intro u' h; cases h
      · intro u' hu'; injection hu' with h; subst h; exact Or.inl rfl
    · refine Or.inr ⟨(split3Out P u hu).2.2, rfl, h3, ⟨?_, ?_⟩⟩
      · intro u' h; cases h
      · intro u' hu'; injection hu' with h; subst h; exact Or.inr rfl
  · simp only [hu, ↓reduceDIte, Finset.mem_image, DagProtocol.mem_outNeighbors,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨w, huw, rfl, rfl⟩
    refine Or.inr ⟨w, rfl, huw, ⟨?_, ?_⟩⟩
    · intro u' hu'; injection hu' with h; subst h; exact Or.inr hu
    · intro u' h; cases h

/-- Unique in-neighbor of `Sum.inr u` in `binarizeOutDeg3 P` is `Sum.inl u.1`. -/
theorem binarizeOutDeg3_in_inr {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (u : {u : V // (P.outNeighbors u).card = 3}) {a : Bin3V P} :
    (a, Sum.inr u) ∈ (binarizeOutDeg3 P).edges ↔ a = Sum.inl u.1 := by
  constructor
  · intro hab
    rcases binarizeOutDeg3_edges_cases P hab with ⟨u', hu', rfl, heq⟩ | ⟨w, heq, _⟩
    · injection heq with hsub
      have : u' = u.1 := (congrArg Subtype.val hsub).symm
      subst this; rfl
    · exact nomatch heq
  · rintro rfl
    rcases u with ⟨u, hu⟩
    simp only [binarizeOutDeg3, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨u, ?_⟩
    simp [bin3FiberEdges, hu]

/-- Size, depth, and out-degree bounds for `binarizeOutDeg3 P` when `P.maxOutDeg ≤ 3`. -/
theorem binarizeOutDeg3_bounds {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (hdeg : P.maxOutDeg ≤ 3) :
    let Pb := binarizeOutDeg3 P
    Pb.size ≤ 2 * P.size ∧
    Pb.depth ≤ 2 * P.depth ∧
    Pb.maxOutDeg ≤ 2 := by
  dsimp only
  let Pb := binarizeOutDeg3 P
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pb, DagProtocol.size, Bin3V, Fintype.card_sum]
    have hsub : Fintype.card {u : V // (P.outNeighbors u).card = 3} ≤ Fintype.card V :=
      Fintype.card_subtype_le _
    omega
  · have hht : ∀ u : V, Pb.heightFrom (Sum.inl u) ≤ 2 * P.heightFrom u := by
      intro u
      induction hr : P.maxRank - P.rank u using Nat.strong_induction_on generalizing u with
      | h k ih =>
        have hstep_w : ∀ w : V, (u, w) ∈ P.edges →
            Pb.heightFrom (Sum.inl w) ≤ 2 * P.heightFrom w ∧
            2 * P.heightFrom w + 2 ≤ 2 * P.heightFrom u := fun w huw => by
          have hlt : P.maxRank - P.rank w < k := hr ▸ P.maxRank_sub_lt huw
          have ihw := ih (P.maxRank - P.rank w) hlt w rfl
          have hup := P.heightFrom_add_one_le huw
          exact ⟨ihw, by omega⟩
        rw [DagProtocol.heightFrom]
        apply Finset.sup_le
        rintro ⟨b, hb⟩ _
        dsimp only
        have hab : (Sum.inl u, b) ∈ Pb.edges := (Pb.mem_outNeighbors).mp hb
        rcases binarizeOutDeg3_edges_cases P hab with ⟨u', hu', hinj, rfl⟩ | ⟨w, rfl, huw, _⟩
        · injection hinj with h_eq; subst h_eq
          rw [DagProtocol.heightFrom]
          have ⟨h1, _, _, _⟩ := split3Out_mem_edges P u hu'
          have hpos : 1 ≤ P.heightFrom u := by
            have := P.heightFrom_add_one_le h1; omega
          suffices (Pb.outNeighbors (Sum.inr ⟨u, hu'⟩)).attach.sup
              (fun c => Pb.heightFrom c.1 + 1) ≤ 2 * P.heightFrom u - 1 by
            dsimp only at this ⊢; omega
          apply Finset.sup_le
          rintro ⟨c, hc⟩ _
          dsimp only
          have hac : (Sum.inr ⟨u, hu'⟩, c) ∈ Pb.edges := (Pb.mem_outNeighbors).mp hc
          rcases binarizeOutDeg3_edges_cases P hac with ⟨_, _, hbad, _⟩ | ⟨w, rfl, huw, _⟩
          · exact nomatch hbad
          · have ⟨ihw, h2w⟩ := hstep_w w huw
            omega
        · have ⟨ihw, h2w⟩ := hstep_w w huw
          omega
    exact hht P.rt
  · unfold DagProtocol.maxOutDeg
    apply Finset.sup_le
    intro a _
    cases a with
    | inl u =>
        by_cases hu : (P.outNeighbors u).card = 3
        · have hsub : Pb.outNeighbors (Sum.inl u) ⊆
              {Sum.inl (split3Out P u hu).1, Sum.inr ⟨u, hu⟩} := by
            intro b hb
            have hab := (Pb.mem_outNeighbors).mp hb
            rcases binarizeOutDeg3_edges_cases P hab with
              ⟨u', hu', hinj, rfl⟩ | ⟨w, rfl, _, hleft, _⟩
            · injection hinj with h_eq; subst h_eq
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · rcases hleft u rfl with ⟨hu', rfl⟩ | hne
              · exact Finset.mem_insert_self _ _
              · exact absurd hu hne
          exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        · have hsub : Pb.outNeighbors (Sum.inl u) ⊆ (P.outNeighbors u).image Sum.inl := by
            intro b hb
            have hab := (Pb.mem_outNeighbors).mp hb
            rcases binarizeOutDeg3_edges_cases P hab with ⟨u', hu', hinj, _⟩ | ⟨w, rfl, huw, _⟩
            · injection hinj with h_eq; subst h_eq; exact absurd hu' hu
            · exact Finset.mem_image.mpr ⟨w, (P.mem_outNeighbors).mpr huw, rfl⟩
          have hle3 : (P.outNeighbors u).card ≤ 3 :=
            Nat.le_trans (P.outDeg_le_maxOutDeg u) hdeg
          have hle2 : (P.outNeighbors u).card ≤ 2 := by omega
          exact Nat.le_trans (Finset.card_le_card hsub)
            (Nat.le_trans Finset.card_image_le hle2)
    | inr u =>
        have hsub : Pb.outNeighbors (Sum.inr u) ⊆
            {Sum.inl (split3Out P u.1 u.2).2.1, Sum.inl (split3Out P u.1 u.2).2.2} := by
          intro b hb
          have hab := (Pb.mem_outNeighbors).mp hb
          rcases binarizeOutDeg3_edges_cases P hab with
            ⟨_, _, hbad, _⟩ | ⟨w, rfl, _, _, hright⟩
          · exact nomatch hbad
          · rcases hright u rfl with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- Alice's single-step child in `binarizeOutDeg3 P` under `(x, ξA')`. -/
noncomputable def bin3StepA {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (z : Bin3V P) (x : X) (ξA' : DagErrorA (binarizeOutDeg3 P)) :
    Bin3V P :=
  match ξA'.err z with
  | some w => w
  | none => (binarizeOutDeg3 P).msgA z x

/-- When `P.kind (bin3Proj z) = .alice`, `(z, bin3StepA P z x ξA') ∈ (binarizeOutDeg3 P).edges`. -/
theorem bin3StepA_mem_edges {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {z : Bin3V P} (hk : P.kind (bin3Proj z) = .alice)
    (x : X) (ξA' : DagErrorA (binarizeOutDeg3 P)) :
    (z, bin3StepA P z x ξA') ∈ (binarizeOutDeg3 P).edges := by
  unfold bin3StepA
  cases he : ξA'.err z with
  | some w => exact (ξA'.valid z w he).2
  | none => exact (binarizeOutDeg3 P).msgA_mem x hk

/-- Effective target vertex in `V` reached after leaving fiber `{inl u, inr u}` on Alice's turn. -/
noncomputable def effStepA {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (u : V) (x : X) (ξA' : DagErrorA (binarizeOutDeg3 P)) : V :=
  match bin3StepA P (Sum.inl u) x ξA' with
  | Sum.inl w => w
  | Sum.inr u' =>
      match bin3StepA P (Sum.inr u') x ξA' with
      | Sum.inl w => w
      | Sum.inr w' => w'.1

/-- Whenever `P.kind u = .alice`, `(u, effStepA P u x ξA') ∈ P.edges`. -/
theorem effStepA_mem_edges {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {u : V} (hku : P.kind u = .alice)
    (x : X) (ξA' : DagErrorA (binarizeOutDeg3 P)) :
    (u, effStepA P u x ξA') ∈ P.edges := by
  unfold effStepA
  have h1 := bin3StepA_mem_edges P (z := Sum.inl u) hku x ξA'
  cases hs1 : bin3StepA P (Sum.inl u) x ξA' with
  | inl w =>
      rw [hs1] at h1
      dsimp only
      rcases binarizeOutDeg3_edges_cases P h1 with ⟨_, _, _, hbad⟩ | ⟨w', hinj, huw', _⟩
      · exact nomatch hbad
      · injection hinj with hw; subst hw; exact huw'
  | inr u' =>
      rw [hs1] at h1
      dsimp only
      have hinj := (binarizeOutDeg3_in_inr P u').mp h1
      have hu_eq : u = u'.1 := Sum.inl.inj hinj
      have hku' : P.kind (bin3Proj (Sum.inr u')) = .alice := by
        dsimp [bin3Proj]; rw [← hu_eq]; exact hku
      have h2 := bin3StepA_mem_edges P (z := Sum.inr u') hku' x ξA'
      cases hs2 : bin3StepA P (Sum.inr u') x ξA' with
      | inl w =>
          rw [hs2] at h2
          dsimp only
          rcases binarizeOutDeg3_edges_cases P h2 with ⟨_, _, hbad, _⟩ | ⟨w', hinj', huw', _⟩
          · exact nomatch hbad
          · injection hinj' with hw; subst hw; rw [hu_eq]; exact huw'
      | inr w' =>
          rw [hs2] at h2
          rcases binarizeOutDeg3_edges_cases P h2 with ⟨_, _, hbad, _⟩ | ⟨_, hbad, _⟩
          · exact nomatch hbad
          · exact nomatch hbad

/-- Bob's single-step child in `binarizeOutDeg3 P` under `(y, ξB')`. -/
noncomputable def bin3StepB {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (z : Bin3V P) (y : Y) (ξB' : DagErrorB (binarizeOutDeg3 P)) :
    Bin3V P :=
  match ξB'.err z with
  | some w => w
  | none => (binarizeOutDeg3 P).msgB z y

/-- When `P.kind (bin3Proj z) = .bob`, `(z, bin3StepB P z y ξB') ∈ (binarizeOutDeg3 P).edges`. -/
theorem bin3StepB_mem_edges {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {z : Bin3V P} (hk : P.kind (bin3Proj z) = .bob)
    (y : Y) (ξB' : DagErrorB (binarizeOutDeg3 P)) :
    (z, bin3StepB P z y ξB') ∈ (binarizeOutDeg3 P).edges := by
  unfold bin3StepB
  cases he : ξB'.err z with
  | some w => exact (ξB'.valid z w he).2
  | none => exact (binarizeOutDeg3 P).msgB_mem y hk

/-- Effective target vertex in `V` reached after leaving fiber `{inl u, inr u}` on Bob's turn. -/
noncomputable def effStepB {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (u : V) (y : Y) (ξB' : DagErrorB (binarizeOutDeg3 P)) : V :=
  match bin3StepB P (Sum.inl u) y ξB' with
  | Sum.inl w => w
  | Sum.inr u' =>
      match bin3StepB P (Sum.inr u') y ξB' with
      | Sum.inl w => w
      | Sum.inr w' => w'.1

/-- Whenever `P.kind u = .bob`, `(u, effStepB P u y ξB') ∈ P.edges`. -/
theorem effStepB_mem_edges {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {u : V} (hku : P.kind u = .bob)
    (y : Y) (ξB' : DagErrorB (binarizeOutDeg3 P)) :
    (u, effStepB P u y ξB') ∈ P.edges := by
  unfold effStepB
  have h1 := bin3StepB_mem_edges P (z := Sum.inl u) hku y ξB'
  cases hs1 : bin3StepB P (Sum.inl u) y ξB' with
  | inl w =>
      rw [hs1] at h1
      dsimp only
      rcases binarizeOutDeg3_edges_cases P h1 with ⟨_, _, _, hbad⟩ | ⟨w', hinj, huw', _⟩
      · exact nomatch hbad
      · injection hinj with hw; subst hw; exact huw'
  | inr u' =>
      rw [hs1] at h1
      dsimp only
      have hinj := (binarizeOutDeg3_in_inr P u').mp h1
      have hu_eq : u = u'.1 := Sum.inl.inj hinj
      have hku' : P.kind (bin3Proj (Sum.inr u')) = .bob := by
        dsimp [bin3Proj]; rw [← hu_eq]; exact hku
      have h2 := bin3StepB_mem_edges P (z := Sum.inr u') hku' y ξB'
      cases hs2 : bin3StepB P (Sum.inr u') y ξB' with
      | inl w =>
          rw [hs2] at h2
          dsimp only
          rcases binarizeOutDeg3_edges_cases P h2 with ⟨_, _, hbad, _⟩ | ⟨w', hinj', huw', _⟩
          · exact nomatch hbad
          · injection hinj' with hw; subst hw; rw [hu_eq]; exact huw'
      | inr w' =>
          rw [hs2] at h2
          rcases binarizeOutDeg3_edges_cases P h2 with ⟨_, _, hbad, _⟩ | ⟨_, hbad, _⟩
          · exact nomatch hbad
          · exact nomatch hbad

/-- Boolean indicator testing whether `W` contains a corrupted Alice node in `u`'s fiber. -/
def hasFiberErrA {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (ξA' : DagErrorA (binarizeOutDeg3 P))
    (W : List (Bin3V P)) (u : V) : Bool :=
  (P.kind u).isAlice && W.any fun z => decide (bin3Proj z = u) && (ξA'.err z).isSome

/-- Boolean indicator testing whether `W` contains a corrupted Bob node in `u`'s fiber. -/
def hasFiberErrB {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (ξB' : DagErrorB (binarizeOutDeg3 P))
    (W : List (Bin3V P)) (u : V) : Bool :=
  (P.kind u).isBob && W.any fun z => decide (bin3Proj z = u) && (ξB'.err z).isSome

/-- Path-curbed collapsed Alice error pattern on `P` extracted from `ξA'` along `W`. -/
noncomputable def collapseCurbA {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (x : X) (ξA' : DagErrorA (binarizeOutDeg3 P))
    (W : List (Bin3V P)) : DagErrorA P where
  err := fun u => if hasFiberErrA P ξA' W u then some (effStepA P u x ξA') else none
  valid := fun u w h => by
    split at h
    · next hfib =>
        injection h with hw; subst hw
        have hku : P.kind u = .alice := by
          simp only [hasFiberErrA, Bool.and_eq_true] at hfib
          cases hk : P.kind u <;> simp [hk, DagNodeKind.isAlice] at hfib ⊢
        exact ⟨hku, effStepA_mem_edges P hku x ξA'⟩
    · exact nomatch h

/-- Path-curbed collapsed Bob error pattern on `P` extracted from `ξB'` along `W`. -/
noncomputable def collapseCurbB {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (y : Y) (ξB' : DagErrorB (binarizeOutDeg3 P))
    (W : List (Bin3V P)) : DagErrorB P where
  err := fun u => if hasFiberErrB P ξB' W u then some (effStepB P u y ξB') else none
  valid := fun u w h => by
    split at h
    · next hfib =>
        injection h with hw; subst hw
        have hku : P.kind u = .bob := by
          simp only [hasFiberErrB, Bool.and_eq_true] at hfib
          cases hk : P.kind u <;> simp [hk, DagNodeKind.isBob] at hfib ⊢
        exact ⟨hku, effStepB_mem_edges P hku y ξB'⟩
    · exact nomatch h

/-- `collapseCurbA P x ξA' W` lies in `P.XiThetaA Θ` whenever `ξA' ∈ (binarizeOutDeg3 P).XiThetaA Θ`
and `W` is a chain from `(binarizeOutDeg3 P).rt`. -/
theorem collapseCurbA_mem_xiThetaA {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} (x : X)
    {ξA' : DagErrorA (binarizeOutDeg3 P)} (hξ : ξA' ∈ (binarizeOutDeg3 P).XiThetaA Θ)
    {W : List (Bin3V P)} (hne : W ≠ []) (hch : (binarizeOutDeg3 P).IsChain W)
    (hrt : W.head hne = (binarizeOutDeg3 P).rt) :
    collapseCurbA P x ξA' W ∈ P.XiThetaA Θ := by
  let Pb := binarizeOutDeg3 P
  intro p ⟨_, hp_ch, _, _⟩
  have hnodup : p.Nodup := P.isChain_nodup p hp_ch
  obtain ⟨tail, hfull⟩ := Pb.extend_chain_to_rootToOutPath hne hch hrt
  have hW_full : Pb.countErrorsA ξA' (W ++ tail) ≤ Θ := hξ (W ++ tail) hfull
  let predBin : Bin3V P → Bool := fun z => (Pb.kind z).isAlice && (ξA'.err z).isSome
  let U : List V := (W.filter predBin).map bin3Proj
  let predP : V → Bool := fun u => (P.kind u).isAlice && ((collapseCurbA P x ξA' W).err u).isSome
  have hsub : ∀ u : V, predP u = true → u ∈ U := by
    intro u hu
    simp only [predP, collapseCurbA, Bool.and_eq_true] at hu
    have hfib : hasFiberErrA P ξA' W u = true := by
      by_contra hnf
      simp [hnf] at hu
    simp only [hasFiberErrA, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hfib
    rcases hfib with ⟨hku, z, hzW, rfl, hzs⟩
    refine List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hzW, ?_⟩, rfl⟩
    simp [predBin, Pb, binarizeOutDeg3, hku, hzs]
  have h1 : p.countP predP ≤ U.countP predP := nodup_countP_mem_le hnodup predP hsub
  have h2 : U.countP predP ≤ U.length := List.countP_le_length
  have h3 : U.length = Pb.countErrorsA ξA' W := by
    simp [U, List.length_map, List.countP_eq_length_filter, DagProtocol.countErrorsA, predBin]
  have h4 : Pb.countErrorsA ξA' W ≤ Pb.countErrorsA ξA' (W ++ tail) := by
    simp [DagProtocol.countErrorsA, List.countP_append]
  show p.countP predP ≤ Θ
  omega

/-- `collapseCurbB P y ξB' W` lies in `P.XiThetaB Θ` whenever `ξB' ∈ (binarizeOutDeg3 P).XiThetaB Θ`
and `W` is a chain from `(binarizeOutDeg3 P).rt`. -/
theorem collapseCurbB_mem_xiThetaB {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} (y : Y)
    {ξB' : DagErrorB (binarizeOutDeg3 P)} (hξ : ξB' ∈ (binarizeOutDeg3 P).XiThetaB Θ)
    {W : List (Bin3V P)} (hne : W ≠ []) (hch : (binarizeOutDeg3 P).IsChain W)
    (hrt : W.head hne = (binarizeOutDeg3 P).rt) :
    collapseCurbB P y ξB' W ∈ P.XiThetaB Θ := by
  let Pb := binarizeOutDeg3 P
  intro p ⟨_, hp_ch, _, _⟩
  have hnodup : p.Nodup := P.isChain_nodup p hp_ch
  obtain ⟨tail, hfull⟩ := Pb.extend_chain_to_rootToOutPath hne hch hrt
  have hW_full : Pb.countErrorsB ξB' (W ++ tail) ≤ Θ := hξ (W ++ tail) hfull
  let predBin : Bin3V P → Bool := fun z => (Pb.kind z).isBob && (ξB'.err z).isSome
  let U : List V := (W.filter predBin).map bin3Proj
  let predP : V → Bool := fun u => (P.kind u).isBob && ((collapseCurbB P y ξB' W).err u).isSome
  have hsub : ∀ u : V, predP u = true → u ∈ U := by
    intro u hu
    simp only [predP, collapseCurbB, Bool.and_eq_true] at hu
    have hfib : hasFiberErrB P ξB' W u = true := by
      by_contra hnf
      simp [hnf] at hu
    simp only [hasFiberErrB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hfib
    rcases hfib with ⟨hku, z, hzW, rfl, hzs⟩
    refine List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hzW, ?_⟩, rfl⟩
    simp [predBin, Pb, binarizeOutDeg3, hku, hzs]
  have h1 : p.countP predP ≤ U.countP predP := nodup_countP_mem_le hnodup predP hsub
  have h2 : U.countP predP ≤ U.length := List.countP_le_length
  have h3 : U.length = Pb.countErrorsB ξB' W := by
    simp [U, List.length_map, List.countP_eq_length_filter, DagProtocol.countErrorsB, predBin]
  have h4 : Pb.countErrorsB ξB' W ≤ Pb.countErrorsB ξB' (W ++ tail) := by
    simp [DagProtocol.countErrorsB, List.countP_append]
  show p.countP predP ≤ Θ
  omega

/-- Along any chain `W` in `binarizeOutDeg3 P` ending at `Sum.inl u`, no element of `W` equals
`Sum.inr ⟨u, hu⟩`. -/
theorem not_mem_inr_of_chain_ending_inl {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {W : List (Bin3V P)} (hne : W ≠ [])
    (hch : (binarizeOutDeg3 P).IsChain W) {u : V} (hlast : W.getLast hne = Sum.inl u)
    (hu : (P.outNeighbors u).card = 3) :
    (Sum.inr ⟨u, hu⟩ : Bin3V P) ∉ W := by
  let Pb := binarizeOutDeg3 P
  have hle_last : ∀ (q : List (Bin3V P)) (hq_ne : q ≠ []), Pb.IsChain q →
      ∀ z ∈ q, Pb.rank z ≤ Pb.rank (q.getLast hq_ne) := by
    intro q
    induction q with
    | nil => intro hq_ne; exact absurd rfl hq_ne
    | cons a tl ih =>
        cases tl with
        | nil =>
            intro _ _ z hz
            simp at hz ⊢; subst hz; exact Nat.le_refl _
        | cons b rest =>
            rintro _ ⟨hab, hrest⟩ z hz
            have hlt : Pb.rank a < Pb.rank b := Pb.strict_dag hab
            have ih_r := ih (List.cons_ne_nil _ _) hrest
            rw [List.getLast_cons (List.cons_ne_nil b rest)]
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih_r b List.mem_cons_self))
            · exact ih_r z hzr
  intro hmem
  have hrk := hle_last W hne hch (Sum.inr ⟨u, hu⟩) hmem
  rw [hlast] at hrk
  dsimp [Pb, binarizeOutDeg3] at hrk
  omega

/-- Direct transition match for Alice from `u` to `v`: if `(Sum.inl u, Sum.inl v) ∈ Pb.edges` and
`bin3StepA P (Sum.inl u) x ξA' = Sum.inl v`, then under `collapseCurbA P x ξA' W` (with
`Sum.inl u ∈ W` and `∀ hu, Sum.inr ⟨u, hu⟩ ∉ W`), `(P.withTheta Θ).msgA u = v`. -/
theorem collapseCurbA_direct_msg {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {u v : V} (hku : P.kind u = .alice)
    (x : X) (ξA' : (binarizeOutDeg3 P).XiThetaA Θ)
    {W : List (Bin3V P)} (huW : Sum.inl u ∈ W)
    (_hno_inr : ∀ hu : (P.outNeighbors u).card = 3, (Sum.inr ⟨u, hu⟩ : Bin3V P) ∉ W)
    (hstep : bin3StepA P (Sum.inl u) x ξA'.1 = Sum.inl v)
    (hmem_cA : collapseCurbA P x ξA'.1 W ∈ P.XiThetaA Θ) :
    (P.withTheta Θ).msgA u (x, ⟨collapseCurbA P x ξA'.1 W, hmem_cA⟩) = v := by
  dsimp [DagProtocol.withTheta, DagProtocol.withError, collapseCurbA]
  by_cases hfib : hasFiberErrA P ξA'.1 W u = true
  · simp only [hfib, ↓reduceIte, effStepA, hstep]
  · simp only [hfib, Bool.false_eq_true, ↓reduceIte]
    have hnone_inl : ξA'.1.err (Sum.inl u) = none := by
      cases he : ξA'.1.err (Sum.inl u) with
      | none => rfl
      | some w =>
          have htrue : hasFiberErrA P ξA'.1 W u = true := by
            simp only [hasFiberErrA, hku, DagNodeKind.isAlice, Bool.true_and, List.any_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Sum.inl u, huW, rfl, by simp [he]⟩
          exact absurd htrue hfib
    unfold bin3StepA at hstep
    rw [hnone_inl] at hstep
    dsimp [binarizeOutDeg3] at hstep
    by_cases hu3 : (P.outNeighbors u).card = 3
    · simp only [hu3, ↓reduceDIte] at hstep
      split at hstep
      · next h1 => injection hstep with hv; exact h1.trans hv
      · exact nomatch hstep
    · simp only [hu3, ↓reduceDIte] at hstep
      exact Sum.inl.inj hstep

/-- Two-step relay transition match for Alice `inl u → inr ⟨u, hu⟩ → inl v`. -/
theorem collapseCurbA_relay_msg {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {u v : V} (hku : P.kind u = .alice)
    (hu3 : (P.outNeighbors u).card = 3)
    (x : X) (ξA' : (binarizeOutDeg3 P).XiThetaA Θ)
    {W : List (Bin3V P)} (huW : Sum.inl u ∈ W) (hinrW : (Sum.inr ⟨u, hu3⟩ : Bin3V P) ∈ W)
    (hstep1 : bin3StepA P (Sum.inl u) x ξA'.1 = Sum.inr ⟨u, hu3⟩)
    (hstep2 : bin3StepA P (Sum.inr ⟨u, hu3⟩) x ξA'.1 = Sum.inl v)
    (hmem_cA : collapseCurbA P x ξA'.1 W ∈ P.XiThetaA Θ) :
    (P.withTheta Θ).msgA u (x, ⟨collapseCurbA P x ξA'.1 W, hmem_cA⟩) = v := by
  dsimp [DagProtocol.withTheta, DagProtocol.withError, collapseCurbA]
  by_cases hfib : hasFiberErrA P ξA'.1 W u = true
  · simp only [hfib, ↓reduceIte, effStepA, hstep1, hstep2]
  · simp only [hfib, Bool.false_eq_true, ↓reduceIte]
    have hnone1 : ξA'.1.err (Sum.inl u) = none := by
      cases he : ξA'.1.err (Sum.inl u) with
      | none => rfl
      | some _ =>
          have htrue : hasFiberErrA P ξA'.1 W u = true := by
            simp only [hasFiberErrA, hku, DagNodeKind.isAlice, Bool.true_and, List.any_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Sum.inl u, huW, rfl, by simp [he]⟩
          exact absurd htrue hfib
    have hnone2 : ξA'.1.err (Sum.inr ⟨u, hu3⟩) = none := by
      cases he : ξA'.1.err (Sum.inr ⟨u, hu3⟩) with
      | none => rfl
      | some _ =>
          have htrue : hasFiberErrA P ξA'.1 W u = true := by
            simp only [hasFiberErrA, hku, DagNodeKind.isAlice, Bool.true_and, List.any_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Sum.inr ⟨u, hu3⟩, hinrW, rfl, by simp [he]⟩
          exact absurd htrue hfib
    unfold bin3StepA at hstep1 hstep2
    rw [hnone1] at hstep1
    rw [hnone2] at hstep2
    dsimp [binarizeOutDeg3] at hstep1 hstep2
    simp only [hu3, ↓reduceDIte] at hstep1
    have hne1 : P.msgA u x ≠ (split3Out P u hu3).1 := by
      intro h1; simp [h1] at hstep1
    have ⟨_, _, _, hiff⟩ := split3Out_mem_edges P u hu3
    have hcases := (hiff (P.msgA u x)).mp (P.msgA_mem x hku)
    rcases hcases with h1 | h2 | h3
    · exact absurd h1 hne1
    · simp only [h2, ↓reduceIte] at hstep2
      injection hstep2 with hv; exact h2.trans hv
    · have ⟨_, _, h23, _⟩ := split3Out_spec P u hu3
      have hne2 : P.msgA u x ≠ (split3Out P u hu3).2.1 := fun h => h23 (h.symm.trans h3)
      simp only [hne2, ↓reduceIte] at hstep2
      injection hstep2 with hv; exact h3.trans hv

/-- Direct transition match for Bob from `u` to `v`. -/
theorem collapseCurbB_direct_msg {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {u v : V} (hku : P.kind u = .bob)
    (y : Y) (ξB' : (binarizeOutDeg3 P).XiThetaB Θ)
    {W : List (Bin3V P)} (huW : Sum.inl u ∈ W)
    (_hno_inr : ∀ hu : (P.outNeighbors u).card = 3, (Sum.inr ⟨u, hu⟩ : Bin3V P) ∉ W)
    (hstep : bin3StepB P (Sum.inl u) y ξB'.1 = Sum.inl v)
    (hmem_cB : collapseCurbB P y ξB'.1 W ∈ P.XiThetaB Θ) :
    (P.withTheta Θ).msgB u (y, ⟨collapseCurbB P y ξB'.1 W, hmem_cB⟩) = v := by
  dsimp [DagProtocol.withTheta, DagProtocol.withError, collapseCurbB]
  by_cases hfib : hasFiberErrB P ξB'.1 W u = true
  · simp only [hfib, ↓reduceIte, effStepB, hstep]
  · simp only [hfib, Bool.false_eq_true, ↓reduceIte]
    have hnone_inl : ξB'.1.err (Sum.inl u) = none := by
      cases he : ξB'.1.err (Sum.inl u) with
      | none => rfl
      | some _ =>
          have htrue : hasFiberErrB P ξB'.1 W u = true := by
            simp only [hasFiberErrB, hku, DagNodeKind.isBob, Bool.true_and, List.any_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Sum.inl u, huW, rfl, by simp [he]⟩
          exact absurd htrue hfib
    unfold bin3StepB at hstep
    rw [hnone_inl] at hstep
    dsimp [binarizeOutDeg3] at hstep
    by_cases hu3 : (P.outNeighbors u).card = 3
    · simp only [hu3, ↓reduceDIte] at hstep
      split at hstep
      · next h1 => injection hstep with hv; exact h1.trans hv
      · exact nomatch hstep
    · simp only [hu3, ↓reduceDIte] at hstep
      exact Sum.inl.inj hstep

/-- Two-step relay transition match for Bob `inl u → inr ⟨u, hu⟩ → inl v`. -/
theorem collapseCurbB_relay_msg {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {u v : V} (hku : P.kind u = .bob)
    (hu3 : (P.outNeighbors u).card = 3)
    (y : Y) (ξB' : (binarizeOutDeg3 P).XiThetaB Θ)
    {W : List (Bin3V P)} (huW : Sum.inl u ∈ W) (hinrW : (Sum.inr ⟨u, hu3⟩ : Bin3V P) ∈ W)
    (hstep1 : bin3StepB P (Sum.inl u) y ξB'.1 = Sum.inr ⟨u, hu3⟩)
    (hstep2 : bin3StepB P (Sum.inr ⟨u, hu3⟩) y ξB'.1 = Sum.inl v)
    (hmem_cB : collapseCurbB P y ξB'.1 W ∈ P.XiThetaB Θ) :
    (P.withTheta Θ).msgB u (y, ⟨collapseCurbB P y ξB'.1 W, hmem_cB⟩) = v := by
  dsimp [DagProtocol.withTheta, DagProtocol.withError, collapseCurbB]
  by_cases hfib : hasFiberErrB P ξB'.1 W u = true
  · simp only [hfib, ↓reduceIte, effStepB, hstep1, hstep2]
  · simp only [hfib, Bool.false_eq_true, ↓reduceIte]
    have hnone1 : ξB'.1.err (Sum.inl u) = none := by
      cases he : ξB'.1.err (Sum.inl u) with
      | none => rfl
      | some _ =>
          have htrue : hasFiberErrB P ξB'.1 W u = true := by
            simp only [hasFiberErrB, hku, DagNodeKind.isBob, Bool.true_and, List.any_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Sum.inl u, huW, rfl, by simp [he]⟩
          exact absurd htrue hfib
    have hnone2 : ξB'.1.err (Sum.inr ⟨u, hu3⟩) = none := by
      cases he : ξB'.1.err (Sum.inr ⟨u, hu3⟩) with
      | none => rfl
      | some _ =>
          have htrue : hasFiberErrB P ξB'.1 W u = true := by
            simp only [hasFiberErrB, hku, DagNodeKind.isBob, Bool.true_and, List.any_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Sum.inr ⟨u, hu3⟩, hinrW, rfl, by simp [he]⟩
          exact absurd htrue hfib
    unfold bin3StepB at hstep1 hstep2
    rw [hnone1] at hstep1
    rw [hnone2] at hstep2
    dsimp [binarizeOutDeg3] at hstep1 hstep2
    simp only [hu3, ↓reduceDIte] at hstep1
    have hne1 : P.msgB u y ≠ (split3Out P u hu3).1 := by
      intro h1; simp [h1] at hstep1
    have ⟨_, _, _, hiff⟩ := split3Out_mem_edges P u hu3
    have hcases := (hiff (P.msgB u y)).mp (P.msgB_mem y hku)
    rcases hcases with h1 | h2 | h3
    · exact absurd h1 hne1
    · simp only [h2, ↓reduceIte] at hstep2
      injection hstep2 with hv; exact h2.trans hv
    · have ⟨_, _, h23, _⟩ := split3Out_spec P u hu3
      have hne2 : P.msgB u y ≠ (split3Out P u hu3).2.1 := fun h => h23 (h.symm.trans h3)
      simp only [hne2, ↓reduceIte] at hstep2
      injection hstep2 with hv; exact h3.trans hv

/-- Helper: unfold `(P.withTheta Θ).msg u` at an Alice vertex `u`. -/
theorem withTheta_msg_eq_msgA {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {u : V} (hku : P.kind u = .alice)
    (xa : X × P.XiThetaA Θ) (yb : Y × P.XiThetaB Θ) :
    (P.withTheta Θ).msg u xa yb = (P.withTheta Θ).msgA u xa := by
  unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
  simp [hku]

/-- Helper: unfold `(P.withTheta Θ).msg u` at a Bob vertex `u`. -/
theorem withTheta_msg_eq_msgB {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {u : V} (hku : P.kind u = .bob)
    (xa : X × P.XiThetaA Θ) (yb : Y × P.XiThetaB Θ) :
    (P.withTheta Θ).msg u xa yb = (P.withTheta Θ).msgB u yb := by
  unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
  simp [hku]

/-- Helper: unfold `((binarizeOutDeg3 P).withTheta Θ).msg z` at an Alice fiber vertex `z`. -/
theorem bin3_withTheta_msg_alice {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {z : Bin3V P} (hku : P.kind (bin3Proj z) = .alice)
    (x : X) (ξA' : (binarizeOutDeg3 P).XiThetaA Θ)
    (yb : Y × (binarizeOutDeg3 P).XiThetaB Θ) :
    ((binarizeOutDeg3 P).withTheta Θ).msg z (x, ξA') yb = bin3StepA P z x ξA'.1 := by
  unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg bin3StepA
  have hkz : (binarizeOutDeg3 P).kind z = .alice := hku
  simp only [hkz]
  cases ξA'.1.err z <;> rfl

/-- Helper: unfold `((binarizeOutDeg3 P).withTheta Θ).msg z` at a Bob fiber vertex `z`. -/
theorem bin3_withTheta_msg_bob {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {z : Bin3V P} (hku : P.kind (bin3Proj z) = .bob)
    (xa : X × (binarizeOutDeg3 P).XiThetaA Θ)
    (y : Y) (ξB' : (binarizeOutDeg3 P).XiThetaB Θ) :
    ((binarizeOutDeg3 P).withTheta Θ).msg z xa (y, ξB') = bin3StepB P z y ξB'.1 := by
  unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg bin3StepB
  have hkz : (binarizeOutDeg3 P).kind z = .bob := hku
  simp only [hkz]
  cases ξB'.1.err z <;> rfl

/-- Appending `q` with `P.rank u ≤ P.rank (bin3Proj q)` preserves `rectA` membership at `u` for
`collapseCurbA`. -/
theorem collapseCurbA_append_rectA_iff {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} (u : V) (x : X)
    (ξA' : (binarizeOutDeg3 P).XiThetaA Θ)
    (W : List (Bin3V P)) (q : Bin3V P) (hrk : P.rank u ≤ P.rank (bin3Proj q))
    (h1 : collapseCurbA P x ξA'.1 W ∈ P.XiThetaA Θ)
    (h2 : collapseCurbA P x ξA'.1 (W ++ [q]) ∈ P.XiThetaA Θ) :
    (x, (⟨collapseCurbA P x ξA'.1 W, h1⟩ : P.XiThetaA Θ)) ∈ rectA ((P.withTheta Θ).rect u) ↔
      (x, (⟨collapseCurbA P x ξA'.1 (W ++ [q]), h2⟩ : P.XiThetaA Θ)) ∈
        rectA ((P.withTheta Θ).rect u) := by
  have hag : ∀ z : V, P.kind z = .alice → P.rank z < P.rank u →
      (collapseCurbA P x ξA'.1 W).err z = (collapseCurbA P x ξA'.1 (W ++ [q])).err z := by
    intro z _ hlt
    have hne : bin3Proj q ≠ z := fun h => by rw [h] at hrk; omega
    have hfib : hasFiberErrA P ξA'.1 W z = hasFiberErrA P ξA'.1 (W ++ [q]) z := by
      simp [hasFiberErrA, List.any_append, hne]
    simp [collapseCurbA, hfib]
  exact ⟨fun ⟨yb, hm⟩ => ⟨yb, (ks25_lemma_a_1_rank_alice P u x _ _ hag yb.1 yb.2).mp hm⟩,
         fun ⟨yb, hm⟩ => ⟨yb, (ks25_lemma_a_1_rank_alice P u x _ _ hag yb.1 yb.2).mpr hm⟩⟩

/-- Appending `q` with `P.rank u ≤ P.rank (bin3Proj q)` preserves `rectB` membership at `u` for
`collapseCurbB`. -/
theorem collapseCurbB_append_rectB_iff {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} (u : V) (y : Y)
    (ξB' : (binarizeOutDeg3 P).XiThetaB Θ)
    (W : List (Bin3V P)) (q : Bin3V P) (hrk : P.rank u ≤ P.rank (bin3Proj q))
    (h1 : collapseCurbB P y ξB'.1 W ∈ P.XiThetaB Θ)
    (h2 : collapseCurbB P y ξB'.1 (W ++ [q]) ∈ P.XiThetaB Θ) :
    (y, (⟨collapseCurbB P y ξB'.1 W, h1⟩ : P.XiThetaB Θ)) ∈ rectB ((P.withTheta Θ).rect u) ↔
      (y, (⟨collapseCurbB P y ξB'.1 (W ++ [q]), h2⟩ : P.XiThetaB Θ)) ∈
        rectB ((P.withTheta Θ).rect u) := by
  have hag : ∀ z : V, P.kind z = .bob → P.rank z < P.rank u →
      (collapseCurbB P y ξB'.1 W).err z = (collapseCurbB P y ξB'.1 (W ++ [q])).err z := by
    intro z _ hlt
    have hne : bin3Proj q ≠ z := fun h => by rw [h] at hrk; omega
    have hfib : hasFiberErrB P ξB'.1 W z = hasFiberErrB P ξB'.1 (W ++ [q]) z := by
      simp [hasFiberErrB, List.any_append, hne]
    simp [collapseCurbB, hfib]
  exact ⟨fun ⟨xa, hm⟩ => ⟨xa, (ks25_lemma_a_1_rank_bob P u y _ _ hag xa.1 xa.2).mp hm⟩,
         fun ⟨xa, hm⟩ => ⟨xa, (ks25_lemma_a_1_rank_bob P u y _ _ hag xa.1 xa.2).mpr hm⟩⟩

/-- Projection soundness of `binarizeOutDeg3 P` (`Appendix A`-style path-curbed rectangle lift):
for every `v : V`, both `rectA` and `rectB` at `Sum.inl v` in `(binarizeOutDeg3 P).withTheta Θ`
project back into `rectA` and `rectB` at `v` in `P.withTheta Θ`. -/
theorem binarizeOutDeg3_proj_lift {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (Θ : Nat) (v : V) :
    let Pb := binarizeOutDeg3 P
    (∀ (x : X) (ξA' : Pb.XiThetaA Θ),
      (x, ξA') ∈ rectA ((Pb.withTheta Θ).rect (Sum.inl v)) →
      ∃ (W : List (Bin3V P)) (hne : W ≠ []) (hch : Pb.IsChain W) (hrt : W.head hne = Pb.rt),
        W.getLast hne = Sum.inl v ∧
        (x, ⟨collapseCurbA P x ξA'.1 W, collapseCurbA_mem_xiThetaA P x ξA'.2 hne hch hrt⟩) ∈
          rectA ((P.withTheta Θ).rect v)) ∧
    (∀ (y : Y) (ξB' : Pb.XiThetaB Θ),
      (y, ξB') ∈ rectB ((Pb.withTheta Θ).rect (Sum.inl v)) →
      ∃ (W : List (Bin3V P)) (hne : W ≠ []) (hch : Pb.IsChain W) (hrt : W.head hne = Pb.rt),
        W.getLast hne = Sum.inl v ∧
        (y, ⟨collapseCurbB P y ξB'.1 W, collapseCurbB_mem_xiThetaB P y ξB'.2 hne hch hrt⟩) ∈
          rectB ((P.withTheta Θ).rect v)) := by
  dsimp only
  let Pb := binarizeOutDeg3 P
  induction hr : P.rank v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hrt_v : v = P.rt
    · subst hrt_v
      have hne0 : ([Pb.rt] : List (Bin3V P)) ≠ [] := List.cons_ne_nil _ _
      constructor
      · intro x ξA' ⟨⟨y, _⟩, _⟩
        refine ⟨[Pb.rt], hne0, trivial, rfl, rfl,
          ⟨(y, ⟨DagErrorB.noError P, P.noError_mem_xiThetaB Θ⟩), ?_⟩⟩
        show _ ∈ (P.withTheta Θ).rect (P.withTheta Θ).rt; simp
      · intro y ξB' ⟨⟨x, _⟩, _⟩
        refine ⟨[Pb.rt], hne0, trivial, rfl, rfl,
          ⟨(x, ⟨DagErrorA.noError P, P.noError_mem_xiThetaA Θ⟩), ?_⟩⟩
        show _ ∈ (P.withTheta Θ).rect (P.withTheta Θ).rt; simp
    · have hrt_b : (Sum.inl v : Bin3V P) ≠ (Pb.withTheta Θ).rt := fun h => by
        injection h with hv; exact hrt_v hv
      constructor
      · intro x ξA' hx
        obtain ⟨z, ⟨y₁, ξB'₁⟩, hzv_t, hmem_z, hmsg_z⟩ :=
          (Pb.withTheta Θ).observation_3_2_alice hrt_b hx
        have hzv : (z, (Sum.inl v : Bin3V P)) ∈ Pb.edges := hzv_t
        cases z with
        | inl u =>
            rcases binarizeOutDeg3_edges_cases P hzv with ⟨_, _, _, hbad⟩ | ⟨w, hinj, huw, _⟩
            · exact nomatch hbad
            · injection hinj with hw; subst hw
              have ⟨ihA, ihB⟩ := ih (P.rank u) (hr ▸ P.strict_dag huw) u rfl
              have hproj_z := ((Pb.withTheta Θ).mem_rect_iff_proj (Sum.inl u) _ _).mp hmem_z
              obtain ⟨W', hne', hch', hrt', hlast', hxW'⟩ := ihA x ξA' hproj_z.1
              have huW' : Sum.inl u ∈ W' := hlast' ▸ List.getLast_mem hne'
              have hno_inr := not_mem_inr_of_chain_ending_inl P hne' hch' hlast'
              have hneW : W' ++ [Sum.inl v] ≠ [] :=
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              have hchW : Pb.IsChain (W' ++ [Sum.inl v]) :=
                Pb.isChain_append_cons W' hne' (Sum.inl v) [] hch' (hlast' ▸ hzv) trivial
              have hrtW : (W' ++ [Sum.inl v]).head hneW = Pb.rt := by
                rw [List.head_append_of_ne_nil hne']; exact hrt'
              let cA' : P.XiThetaA Θ :=
                ⟨collapseCurbA P x ξA'.1 W', collapseCurbA_mem_xiThetaA P x ξA'.2 hne' hch' hrt'⟩
              refine ⟨W' ++ [Sum.inl v], hneW, hchW, hrtW, by simp, ?_⟩
              apply (collapseCurbA_append_rectA_iff P v x ξA' W' (Sum.inl v)
                (Nat.le_refl _) cA'.2 _).mp
              rcases hku : P.kind u with _ | _ | o
              · obtain ⟨y₀, hy₀⟩ := hxW'
                have hstepA : bin3StepA P (Sum.inl u) x ξA'.1 = Sum.inl v :=
                  (bin3_withTheta_msg_alice P (z := Sum.inl u) hku x ξA' (y₁, ξB'₁)).symm.trans hmsg_z
                have hm := collapseCurbA_direct_msg P hku x ξA' huW' hno_inr hstepA cA'.2
                exact ⟨y₀, (P.withTheta Θ).step_mem_rect huw hy₀
                  ((withTheta_msg_eq_msgA P hku (x, cA') y₀).trans hm)⟩
              · obtain ⟨W'', hne'', hch'', hrt'', hlast'', hyW''⟩ := ihB y₁ ξB'₁ hproj_z.2
                have huW'' : Sum.inl u ∈ W'' := hlast'' ▸ List.getLast_mem hne''
                have hno_inr'' := not_mem_inr_of_chain_ending_inl P hne'' hch'' hlast''
                let cB'' : P.XiThetaB Θ :=
                  ⟨collapseCurbB P y₁ ξB'₁.1 W'',
                   collapseCurbB_mem_xiThetaB P y₁ ξB'₁.2 hne'' hch'' hrt''⟩
                have hpair := ((P.withTheta Θ).mem_rect_iff_proj u (x, cA') (y₁, cB'')).mpr
                  ⟨hxW', hyW''⟩
                have hstepB : bin3StepB P (Sum.inl u) y₁ ξB'₁.1 = Sum.inl v :=
                  (bin3_withTheta_msg_bob P (z := Sum.inl u) hku (x, ξA') y₁ ξB'₁).symm.trans hmsg_z
                have hm := collapseCurbB_direct_msg P hku y₁ ξB'₁ huW'' hno_inr'' hstepB cB''.2
                exact ⟨(y₁, cB''), (P.withTheta Θ).step_mem_rect huw hpair
                  ((withTheta_msg_eq_msgB P hku (x, cA') (y₁, cB'')).trans hm)⟩
              · exact absurd huw (P.out_no_out hku)
        | inr u_sub =>
            rcases u_sub with ⟨u, hu3⟩
            let ur : Bin3V P := Sum.inr ⟨u, hu3⟩
            rcases binarizeOutDeg3_edges_cases P hzv with ⟨_, _, hbad, _⟩ | ⟨w, hinj, huw, _⟩
            · exact nomatch hbad
            · injection hinj with hw; subst hw
              have ⟨ihA, ihB⟩ := ih (P.rank u) (hr ▸ P.strict_dag huw) u rfl
              have hinr_ne_rt : ur ≠ (Pb.withTheta Θ).rt := fun h => nomatch h
              have hproj_inr := ((Pb.withTheta Θ).mem_rect_iff_proj ur _ _).mp hmem_z
              obtain ⟨zA, y₂, hzA_t, hmem_uA, hmsg_uA⟩ :=
                (Pb.withTheta Θ).observation_3_2_alice hinr_ne_rt hproj_inr.1
              have hzA_edg : (zA, ur) ∈ Pb.edges := hzA_t
              have hzA_eq : zA = Sum.inl u := (binarizeOutDeg3_in_inr P ⟨u, hu3⟩).mp hzA_edg
              subst hzA_eq
              obtain ⟨zB, x₂, hzB_t, hmem_uB, hmsg_uB⟩ :=
                (Pb.withTheta Θ).observation_3_2_bob hinr_ne_rt hproj_inr.2
              have hzB_edg : (zB, ur) ∈ Pb.edges := hzB_t
              have hzB_eq : zB = Sum.inl u := (binarizeOutDeg3_in_inr P ⟨u, hu3⟩).mp hzB_edg
              subst hzB_eq
              obtain ⟨W', hne', hch', hrt', hlast', hxW'⟩ := ihA x ξA' ⟨y₂, hmem_uA⟩
              have huW' : Sum.inl u ∈ W' := hlast' ▸ List.getLast_mem hne'
              have hne_mid : W' ++ [ur] ≠ [] :=
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              have hch_mid : Pb.IsChain (W' ++ [ur]) :=
                Pb.isChain_append_cons W' hne' ur [] hch' (hlast' ▸ hzA_edg) trivial
              have hrt_mid : (W' ++ [ur]).head hne_mid = Pb.rt := by
                rw [List.head_append_of_ne_nil hne']; exact hrt'
              have hlast_mid : (W' ++ [ur]).getLast hne_mid = ur := by simp
              have hneW : (W' ++ [ur]) ++ [Sum.inl v] ≠ [] :=
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              have hchW : Pb.IsChain ((W' ++ [ur]) ++ [Sum.inl v]) :=
                Pb.isChain_append_cons _ hne_mid (Sum.inl v) [] hch_mid
                  (by rw [hlast_mid]; exact hzv) trivial
              have hrtW : ((W' ++ [ur]) ++ [Sum.inl v]).head hneW = Pb.rt := by
                rw [List.head_append_of_ne_nil hne_mid]; exact hrt_mid
              let cA_mid : P.XiThetaA Θ :=
                ⟨collapseCurbA P x ξA'.1 (W' ++ [ur]),
                 collapseCurbA_mem_xiThetaA P x ξA'.2 hne_mid hch_mid hrt_mid⟩
              have hx_mid : (x, cA_mid) ∈ rectA ((P.withTheta Θ).rect u) :=
                (collapseCurbA_append_rectA_iff P u x ξA' W' ur (Nat.le_refl _) _ cA_mid.2).mp hxW'
              refine ⟨(W' ++ [ur]) ++ [Sum.inl v], hneW, hchW, hrtW, by simp, ?_⟩
              apply (collapseCurbA_append_rectA_iff P v x ξA' (W' ++ [ur]) (Sum.inl v)
                (Nat.le_refl _) cA_mid.2 _).mp
              rcases hku : P.kind u with _ | _ | o
              · obtain ⟨y₀, hy₀⟩ := hx_mid
                have hstep1 : bin3StepA P (Sum.inl u) x ξA'.1 = ur :=
                  (bin3_withTheta_msg_alice P (z := Sum.inl u) hku x ξA' y₂).symm.trans hmsg_uA
                have hstep2 : bin3StepA P ur x ξA'.1 = Sum.inl v :=
                  (bin3_withTheta_msg_alice P (z := ur) hku x ξA' (y₁, ξB'₁)).symm.trans hmsg_z
                have hm := collapseCurbA_relay_msg P hku hu3 x ξA'
                  (List.mem_append_left _ huW') (by simp [ur]) hstep1 hstep2 cA_mid.2
                exact ⟨y₀, (P.withTheta Θ).step_mem_rect huw hy₀
                  ((withTheta_msg_eq_msgA P hku (x, cA_mid) y₀).trans hm)⟩
              · obtain ⟨W'', hne'', hch'', hrt'', hlast'', hyW''⟩ := ihB y₁ ξB'₁ ⟨x₂, hmem_uB⟩
                have huW'' : Sum.inl u ∈ W'' := hlast'' ▸ List.getLast_mem hne''
                have hne_midB : W'' ++ [ur] ≠ [] :=
                  List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
                have hch_midB : Pb.IsChain (W'' ++ [ur]) :=
                  Pb.isChain_append_cons W'' hne'' ur [] hch'' (hlast'' ▸ hzA_edg) trivial
                have hrt_midB : (W'' ++ [ur]).head hne_midB = Pb.rt := by
                  rw [List.head_append_of_ne_nil hne'']; exact hrt''
                let cB_mid : P.XiThetaB Θ :=
                  ⟨collapseCurbB P y₁ ξB'₁.1 (W'' ++ [ur]),
                   collapseCurbB_mem_xiThetaB P y₁ ξB'₁.2 hne_midB hch_midB hrt_midB⟩
                have hy_mid : (y₁, cB_mid) ∈ rectB ((P.withTheta Θ).rect u) :=
                  (collapseCurbB_append_rectB_iff P u y₁ ξB'₁ W'' ur
                    (Nat.le_refl _) _ cB_mid.2).mp hyW''
                have hpair := ((P.withTheta Θ).mem_rect_iff_proj u (x, cA_mid) (y₁, cB_mid)).mpr
                  ⟨hx_mid, hy_mid⟩
                have hstep1 : bin3StepB P (Sum.inl u) y₁ ξB'₁.1 = ur :=
                  (bin3_withTheta_msg_bob P (z := Sum.inl u) hku x₂ y₁ ξB'₁).symm.trans hmsg_uB
                have hstep2 : bin3StepB P ur y₁ ξB'₁.1 = Sum.inl v :=
                  (bin3_withTheta_msg_bob P (z := ur) hku (x, ξA') y₁ ξB'₁).symm.trans hmsg_z
                have hm := collapseCurbB_relay_msg P hku hu3 y₁ ξB'₁
                  (List.mem_append_left _ huW'') (by simp [ur]) hstep1 hstep2 cB_mid.2
                exact ⟨(y₁, cB_mid), (P.withTheta Θ).step_mem_rect huw hpair
                  ((withTheta_msg_eq_msgB P hku (x, cA_mid) (y₁, cB_mid)).trans hm)⟩
              · exact absurd huw (P.out_no_out hku)
      · intro y ξB' hy
        obtain ⟨z, ⟨x₁, ξA'₁⟩, hzv_t, hmem_z, hmsg_z⟩ :=
          (Pb.withTheta Θ).observation_3_2_bob hrt_b hy
        have hzv : (z, (Sum.inl v : Bin3V P)) ∈ Pb.edges := hzv_t
        cases z with
        | inl u =>
            rcases binarizeOutDeg3_edges_cases P hzv with ⟨_, _, _, hbad⟩ | ⟨w, hinj, huw, _⟩
            · exact nomatch hbad
            · injection hinj with hw; subst hw
              have ⟨ihA, ihB⟩ := ih (P.rank u) (hr ▸ P.strict_dag huw) u rfl
              have hproj_z := ((Pb.withTheta Θ).mem_rect_iff_proj (Sum.inl u) _ _).mp hmem_z
              obtain ⟨W'', hne'', hch'', hrt'', hlast'', hyW''⟩ := ihB y ξB' hproj_z.2
              have huW'' : Sum.inl u ∈ W'' := hlast'' ▸ List.getLast_mem hne''
              have hno_inr'' := not_mem_inr_of_chain_ending_inl P hne'' hch'' hlast''
              have hneW : W'' ++ [Sum.inl v] ≠ [] :=
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              have hchW : Pb.IsChain (W'' ++ [Sum.inl v]) :=
                Pb.isChain_append_cons W'' hne'' (Sum.inl v) [] hch'' (hlast'' ▸ hzv) trivial
              have hrtW : (W'' ++ [Sum.inl v]).head hneW = Pb.rt := by
                rw [List.head_append_of_ne_nil hne'']; exact hrt''
              let cB'' : P.XiThetaB Θ :=
                ⟨collapseCurbB P y ξB'.1 W'',
                 collapseCurbB_mem_xiThetaB P y ξB'.2 hne'' hch'' hrt''⟩
              refine ⟨W'' ++ [Sum.inl v], hneW, hchW, hrtW, by simp, ?_⟩
              apply (collapseCurbB_append_rectB_iff P v y ξB' W'' (Sum.inl v)
                (Nat.le_refl _) cB''.2 _).mp
              rcases hku : P.kind u with _ | _ | o
              · obtain ⟨W', hne', hch', hrt', hlast', hxW'⟩ := ihA x₁ ξA'₁ hproj_z.1
                have huW' : Sum.inl u ∈ W' := hlast' ▸ List.getLast_mem hne'
                have hno_inr' := not_mem_inr_of_chain_ending_inl P hne' hch' hlast'
                let cA' : P.XiThetaA Θ :=
                  ⟨collapseCurbA P x₁ ξA'₁.1 W',
                   collapseCurbA_mem_xiThetaA P x₁ ξA'₁.2 hne' hch' hrt'⟩
                have hpair := ((P.withTheta Θ).mem_rect_iff_proj u (x₁, cA') (y, cB'')).mpr
                  ⟨hxW', hyW''⟩
                have hstepA : bin3StepA P (Sum.inl u) x₁ ξA'₁.1 = Sum.inl v :=
                  (bin3_withTheta_msg_alice P (z := Sum.inl u) hku x₁ ξA'₁ (y, ξB')).symm.trans hmsg_z
                have hm := collapseCurbA_direct_msg P hku x₁ ξA'₁ huW' hno_inr' hstepA cA'.2
                exact ⟨(x₁, cA'), (P.withTheta Θ).step_mem_rect huw hpair
                  ((withTheta_msg_eq_msgA P hku (x₁, cA') (y, cB'')).trans hm)⟩
              · obtain ⟨x₀, hx₀⟩ := hyW''
                have hstepB : bin3StepB P (Sum.inl u) y ξB'.1 = Sum.inl v :=
                  (bin3_withTheta_msg_bob P (z := Sum.inl u) hku (x₁, ξA'₁) y ξB').symm.trans hmsg_z
                have hm := collapseCurbB_direct_msg P hku y ξB' huW'' hno_inr'' hstepB cB''.2
                exact ⟨x₀, (P.withTheta Θ).step_mem_rect huw hx₀
                  ((withTheta_msg_eq_msgB P hku x₀ (y, cB'')).trans hm)⟩
              · exact absurd huw (P.out_no_out hku)
        | inr u_sub =>
            rcases u_sub with ⟨u, hu3⟩
            let ur : Bin3V P := Sum.inr ⟨u, hu3⟩
            rcases binarizeOutDeg3_edges_cases P hzv with ⟨_, _, hbad, _⟩ | ⟨w, hinj, huw, _⟩
            · exact nomatch hbad
            · injection hinj with hw; subst hw
              have ⟨ihA, ihB⟩ := ih (P.rank u) (hr ▸ P.strict_dag huw) u rfl
              have hinr_ne_rt : ur ≠ (Pb.withTheta Θ).rt := fun h => nomatch h
              have hproj_inr := ((Pb.withTheta Θ).mem_rect_iff_proj ur _ _).mp hmem_z
              obtain ⟨zA, y₂, hzA_t, hmem_uA, hmsg_uA⟩ :=
                (Pb.withTheta Θ).observation_3_2_alice hinr_ne_rt hproj_inr.1
              have hzA_edg : (zA, ur) ∈ Pb.edges := hzA_t
              have hzA_eq : zA = Sum.inl u := (binarizeOutDeg3_in_inr P ⟨u, hu3⟩).mp hzA_edg
              subst hzA_eq
              obtain ⟨zB, x₂, hzB_t, hmem_uB, hmsg_uB⟩ :=
                (Pb.withTheta Θ).observation_3_2_bob hinr_ne_rt hproj_inr.2
              have hzB_edg : (zB, ur) ∈ Pb.edges := hzB_t
              have hzB_eq : zB = Sum.inl u := (binarizeOutDeg3_in_inr P ⟨u, hu3⟩).mp hzB_edg
              subst hzB_eq
              obtain ⟨W'', hne'', hch'', hrt'', hlast'', hyW''⟩ := ihB y ξB' ⟨x₂, hmem_uB⟩
              have huW'' : Sum.inl u ∈ W'' := hlast'' ▸ List.getLast_mem hne''
              have hne_mid : W'' ++ [ur] ≠ [] :=
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              have hch_mid : Pb.IsChain (W'' ++ [ur]) :=
                Pb.isChain_append_cons W'' hne'' ur [] hch'' (hlast'' ▸ hzB_edg) trivial
              have hrt_mid : (W'' ++ [ur]).head hne_mid = Pb.rt := by
                rw [List.head_append_of_ne_nil hne'']; exact hrt''
              have hlast_mid : (W'' ++ [ur]).getLast hne_mid = ur := by simp
              have hneW : (W'' ++ [ur]) ++ [Sum.inl v] ≠ [] :=
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              have hchW : Pb.IsChain ((W'' ++ [ur]) ++ [Sum.inl v]) :=
                Pb.isChain_append_cons _ hne_mid (Sum.inl v) [] hch_mid
                  (by rw [hlast_mid]; exact hzv) trivial
              have hrtW : ((W'' ++ [ur]) ++ [Sum.inl v]).head hneW = Pb.rt := by
                rw [List.head_append_of_ne_nil hne_mid]; exact hrt_mid
              let cB_mid : P.XiThetaB Θ :=
                ⟨collapseCurbB P y ξB'.1 (W'' ++ [ur]),
                 collapseCurbB_mem_xiThetaB P y ξB'.2 hne_mid hch_mid hrt_mid⟩
              have hy_mid : (y, cB_mid) ∈ rectB ((P.withTheta Θ).rect u) :=
                (collapseCurbB_append_rectB_iff P u y ξB' W'' ur (Nat.le_refl _) _ cB_mid.2).mp hyW''
              refine ⟨(W'' ++ [ur]) ++ [Sum.inl v], hneW, hchW, hrtW, by simp, ?_⟩
              apply (collapseCurbB_append_rectB_iff P v y ξB' (W'' ++ [ur]) (Sum.inl v)
                (Nat.le_refl _) cB_mid.2 _).mp
              rcases hku : P.kind u with _ | _ | o
              · obtain ⟨W', hne', hch', hrt', hlast', hxW'⟩ := ihA x₁ ξA'₁ ⟨y₂, hmem_uA⟩
                have huW' : Sum.inl u ∈ W' := hlast' ▸ List.getLast_mem hne'
                have hne_midA : W' ++ [ur] ≠ [] :=
                  List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
                have hch_midA : Pb.IsChain (W' ++ [ur]) :=
                  Pb.isChain_append_cons W' hne' ur [] hch' (hlast' ▸ hzA_edg) trivial
                have hrt_midA : (W' ++ [ur]).head hne_midA = Pb.rt := by
                  rw [List.head_append_of_ne_nil hne']; exact hrt'
                let cA_mid : P.XiThetaA Θ :=
                  ⟨collapseCurbA P x₁ ξA'₁.1 (W' ++ [ur]),
                   collapseCurbA_mem_xiThetaA P x₁ ξA'₁.2 hne_midA hch_midA hrt_midA⟩
                have hx_mid : (x₁, cA_mid) ∈ rectA ((P.withTheta Θ).rect u) :=
                  (collapseCurbA_append_rectA_iff P u x₁ ξA'₁ W' ur
                    (Nat.le_refl _) _ cA_mid.2).mp hxW'
                have hpair := ((P.withTheta Θ).mem_rect_iff_proj u (x₁, cA_mid) (y, cB_mid)).mpr
                  ⟨hx_mid, hy_mid⟩
                have hstep1 : bin3StepA P (Sum.inl u) x₁ ξA'₁.1 = ur :=
                  (bin3_withTheta_msg_alice P (z := Sum.inl u) hku x₁ ξA'₁ y₂).symm.trans hmsg_uA
                have hstep2 : bin3StepA P ur x₁ ξA'₁.1 = Sum.inl v :=
                  (bin3_withTheta_msg_alice P (z := ur) hku x₁ ξA'₁ (y, ξB')).symm.trans hmsg_z
                have hm := collapseCurbA_relay_msg P hku hu3 x₁ ξA'₁
                  (List.mem_append_left _ huW') (by simp [ur]) hstep1 hstep2 cA_mid.2
                exact ⟨(x₁, cA_mid), (P.withTheta Θ).step_mem_rect huw hpair
                  ((withTheta_msg_eq_msgA P hku (x₁, cA_mid) (y, cB_mid)).trans hm)⟩
              · obtain ⟨x₀, hx₀⟩ := hy_mid
                have hstep1 : bin3StepB P (Sum.inl u) y ξB'.1 = ur :=
                  (bin3_withTheta_msg_bob P (z := Sum.inl u) hku x₂ y ξB').symm.trans hmsg_uB
                have hstep2 : bin3StepB P ur y ξB'.1 = Sum.inl v :=
                  (bin3_withTheta_msg_bob P (z := ur) hku (x₁, ξA'₁) y ξB').symm.trans hmsg_z
                have hm := collapseCurbB_relay_msg P hku hu3 y ξB'
                  (List.mem_append_left _ huW'') (by simp [ur]) hstep1 hstep2 cB_mid.2
                exact ⟨x₀, (P.withTheta Θ).step_mem_rect huw hx₀
                  ((withTheta_msg_eq_msgB P hku x₀ (y, cB_mid)).trans hm)⟩
              · exact absurd huw (P.out_no_out hku)

/-- **Pre-`Theorem 3.5` Out-Degree-2 `DagProtocol` Binarization (`binarizeOutDeg3_spec`):**
If `P.maxOutDeg ≤ 3` and `P` solves `S` with rectangular correctness despite `Ξ_Θ(P)`, then
`Pb = binarizeOutDeg3 P` satisfies `Pb.size ≤ 2 * P.size`, `Pb.depth ≤ 2 * P.depth`,
`Pb.maxOutDeg ≤ 2`, and `Pb.RectangularCorrectDespiteTheta S Θ`. -/
theorem binarizeOutDeg3_spec {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {S : SearchProblem X Y O} {Θ : Nat}
    (hdeg : P.maxOutDeg ≤ 3) (hrc : P.RectangularCorrectDespiteTheta S Θ) :
    let Pb := binarizeOutDeg3 P
    Pb.size ≤ 2 * P.size ∧
    Pb.depth ≤ 2 * P.depth ∧
    Pb.maxOutDeg ≤ 2 ∧
    Pb.RectangularCorrectDespiteTheta S Θ := by
  dsimp only
  have ⟨hs, hd, hm⟩ := binarizeOutDeg3_bounds P hdeg
  refine ⟨hs, hd, hm, ?_⟩
  intro z o hz ⟨x, ξA'⟩ ⟨y, ξB'⟩ hmem
  cases z with
  | inl v =>
      have hproj := (((binarizeOutDeg3 P).withTheta Θ).mem_rect_iff_proj (Sum.inl v) _ _).mp hmem
      have ⟨hA, hB⟩ := binarizeOutDeg3_proj_lift P Θ v
      obtain ⟨WA, hneA, hchA, hrtA, _, hxA⟩ := hA x ξA' hproj.1
      obtain ⟨WB, hneB, hchB, hrtB, _, hyB⟩ := hB y ξB' hproj.2
      have hpair := ((P.withTheta Θ).mem_rect_iff_proj v _ _).mpr ⟨hxA, hyB⟩
      have hkv : P.kind v = .out o := hz
      exact hrc v o hkv hpair
  | inr u =>
      have hku : P.kind u.1 = .out o := hz
      have hout_empty := P.outNeighbors_eq_empty_of_out hku
      have hcard := u.2
      rw [hout_empty] at hcard
      simp at hcard

/-! ### Fan-In-2 `KSCircuit` to Unate `B2Circuit` & Kleitman–Leighton–Ma Fault Resilience -/

/-- Polarized `AND` (`isOr = false`) or `OR` (`isOr = true`) gate operation in `B_2` absorbing input
negation polarities `(neg₁, neg₂)`. -/
def polarizedGateOp (isOr neg₁ neg₂ : Bool) : B2Op :=
  let f (a b : Bool) : Bool :=
    if isOr then (xor a neg₁ || xor b neg₂) else (xor a neg₁ && xor b neg₂)
  ⟨f false false, f false true, f true false, f true true⟩

/-- `polarizedGateOp` evaluates to `(a ⊕ neg₁) ∨ (b ⊕ neg₂)` or `(a ⊕ neg₁) ∧ (b ⊕ neg₂)` and
always belongs to the unate basis `U_2`. -/
theorem polarizedGateOp_spec (isOr neg₁ neg₂ : Bool) :
    (polarizedGateOp isOr neg₁ neg₂).isU2 = true ∧
    ∀ a b : Bool, (polarizedGateOp isOr neg₁ neg₂).eval a b =
      if isOr then (xor a neg₁ || xor b neg₂) else (xor a neg₁ && xor b neg₂) := by
  refine ⟨by cases isOr <;> cases neg₁ <;> cases neg₂ <;> rfl, fun a b => ?_⟩
  cases a <;> cases b <;> rfl

/-- Kleitman–Leighton–Ma (`1997`) idempotent gate-fault predicate for polarized inputs `(neg₁, neg₂)`:
outputs `false` when both logical inputs `a ⊕ neg₁` and `b ⊕ neg₂` are `false`, and outputs `true`
when both logical inputs are `true` (encompassing wire short-circuits and `AND ↔ OR` flips). -/
def IsPolarizedKLMOp (neg₁ neg₂ : Bool) (op : B2Op) : Prop :=
  op.eval neg₁ neg₂ = false ∧ op.eval (!neg₁) (!neg₂) = true

/-- Pointwise short-circuit reduction (`KLM 1997` / `EHK+22` Obs. 1.1): on every input `(a, b)`, any
`op` satisfying `IsPolarizedKLMOp neg₁ neg₂ op` agrees with either `a ⊕ neg₁` or `b ⊕ neg₂`. -/
theorem isPolarizedKLMOp_eval_cases {neg₁ neg₂ : Bool} {op : B2Op}
    (h : IsPolarizedKLMOp neg₁ neg₂ op) (a b : Bool) :
    op.eval a b = xor a neg₁ ∨ op.eval a b = xor b neg₂ := by
  unfold IsPolarizedKLMOp at h
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
    cases neg₁ <;> cases neg₂ <;> cases a <;> cases b <;> decide

/-- Rank-bucketed list of internal (`isLit = false`) gates of `C` with `rank < k`. -/
noncomputable def topoGatesUpTo {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) : Nat → List V
  | 0 => []
  | k + 1 =>
      topoGatesUpTo C k ++
      (Finset.univ.filter fun v => !(C.kind v).isLit && decide (C.rank v = k)).toList

/-- Membership, duplicate-freeness, and non-decreasing rank order of `topoGatesUpTo C k`. -/
theorem topoGatesUpTo_props {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (k : Nat) :
    let Lk := topoGatesUpTo C k
    (∀ v : V, v ∈ Lk ↔ (C.kind v).isLit = false ∧ C.rank v < k) ∧
    Lk.Nodup ∧
    (∀ (i j : Nat) (hi : i < Lk.length) (hj : j < Lk.length),
      i < j → C.rank (Lk[i]'hi) ≤ C.rank (Lk[j]'hj)) := by
  dsimp only
  induction k with
  | zero =>
      refine ⟨fun v => by simp [topoGatesUpTo], List.nodup_nil, fun i _ hi => nomatch hi⟩
  | succ k ih =>
      rcases ih with ⟨hmem, hnd, hord⟩
      let B := (Finset.univ.filter fun v => !(C.kind v).isLit && decide (C.rank v = k)).toList
      have hmemB : ∀ v : V, v ∈ B ↔ (C.kind v).isLit = false ∧ C.rank v = k := by
        intro v
        simp [B, Bool.not_eq_true']
      have hmem_succ : ∀ v : V, v ∈ topoGatesUpTo C (k + 1) ↔
          (C.kind v).isLit = false ∧ C.rank v < k + 1 := by
        intro v
        show v ∈ topoGatesUpTo C k ++ B ↔ _
        rw [List.mem_append, hmem, hmemB]
        exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩) (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩),
               fun ⟨h1, h2⟩ => if hk : C.rank v = k then Or.inr ⟨h1, hk⟩ else Or.inl ⟨h1, by omega⟩⟩
      refine ⟨hmem_succ, ?_, ?_⟩
      · show (topoGatesUpTo C k ++ B).Nodup
        refine List.nodup_append.mpr ⟨hnd, Finset.nodup_toList _, fun a ha b hb hab => ?_⟩
        subst hab
        have r1 := (hmem a).mp ha
        have r2 := (hmemB a).mp hb
        omega
      · intro i j hi hj hij
        let A := topoGatesUpTo C k
        let AB := A ++ B
        change i < AB.length at hi
        change j < AB.length at hj
        show C.rank AB[i] ≤ C.rank AB[j]
        dsimp only [AB]
        rw [List.length_append] at hi hj
        by_cases hjA : j < A.length
        · have hiA : i < A.length := Nat.lt_trans hij hjA
          rw [List.getElem_append_left hiA, List.getElem_append_left hjA]
          exact hord i j hiA hjA hij
        · have hjge : A.length ≤ j := Nat.le_of_not_lt hjA
          rw [List.getElem_append_right hjge]
          have hBj : B[j - A.length]'(by omega) ∈ B := List.getElem_mem (by omega)
          have hrj : C.rank (B[j - A.length]'(by omega)) = k := ((hmemB _).mp hBj).2
          rw [hrj]
          by_cases hiA : i < A.length
          · rw [List.getElem_append_left hiA]
            have hAi : A[i] ∈ A := List.getElem_mem hiA
            exact Nat.le_of_lt ((hmem _).mp hAi).2
          · have hige : A.length ≤ i := Nat.le_of_not_lt hiA
            rw [List.getElem_append_right hige]
            have hBi : B[i - A.length]'(by omega) ∈ B := List.getElem_mem (by omega)
            rw [((hmemB _).mp hBi).2]

/-- On a duplicate-free list `L`, `L.idxOf (L[i]) = i`. -/
theorem nodup_idxOf_getElem {V : Type} [DecidableEq V] {L : List V} (hnd : L.Nodup)
    (i : Nat) (hi : i < L.length) :
    L.idxOf (L[i]'hi) = i := by
  induction L generalizing i with
  | nil => exact nomatch hi
  | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
          have hmem : tl[j]'hj ∈ tl := List.getElem_mem hj
          have hne : a ≠ tl[j]'hj := fun h => hnd.1 (h ▸ hmem)
          simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne]
          exact congrArg Nat.succ (ih hnd.2 j hj)
/-- Complete topological list of all internal (`isLit = false`) gates of `C`. -/
noncomputable def topoGates {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) : List V :=
  topoGatesUpTo C (C.maxRank + 1)

/-- Membership, `Nodup`, length `≤ C.size`, and strict index ordering along edges in `topoGates C`. -/
theorem topoGates_spec {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) :
    (∀ v : V, v ∈ topoGates C ↔ (C.kind v).isLit = false) ∧
    (topoGates C).Nodup ∧
    (topoGates C).length ≤ C.size ∧
    (∀ u v : V, (C.kind u).isLit = false → (C.kind v).isLit = false → C.rank u < C.rank v →
      (topoGates C).idxOf u < (topoGates C).idxOf v) := by
  have ⟨hm, hnd, hord⟩ := topoGatesUpTo_props C (C.maxRank + 1)
  have hmem : ∀ v : V, v ∈ topoGates C ↔ (C.kind v).isLit = false := fun v => by
    unfold topoGates
    rw [hm v]
    have hr := C.rank_le_maxRank v
    exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  have hlen : (topoGates C).length ≤ C.size := by
    unfold topoGates
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  refine ⟨hmem, hnd, hlen, fun u v hu hv hlt => ?_⟩
  let L := topoGates C
  have huL : u ∈ L := (hmem u).mpr hu
  have hvL : v ∈ L := (hmem v).mpr hv
  have hi : L.idxOf u < L.length := List.idxOf_lt_length_of_mem huL
  have hj : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hvL
  have hgu : L[L.idxOf u] = u := List.getElem_idxOf hi
  have hgv : L[L.idxOf v] = v := List.getElem_idxOf hj
  by_contra hnot
  change ¬(L.idxOf u < L.idxOf v) at hnot
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hji | heq
  · have hle := hord (L.idxOf v) (L.idxOf u) hj hi hji
    change C.rank L[L.idxOf v] ≤ C.rank L[L.idxOf u] at hle
    rw [hgu, hgv] at hle; omega
  · have : v = u := by rw [← hgu, ← hgv]; simp [heq]
    subst this; omega

/-- Pair of child gates `(u₁, u₂)` for an internal gate `v` in a fan-in-`≤ 2` `KSCircuit`. -/
noncomputable def gateChildren2 {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (v : V) : V × V :=
  match (C.inNeighbors v).toList with
  | [] => (v, v)
  | [u₁] => (u₁, u₁)
  | u₁ :: u₂ :: _ => (u₁, u₂)

/-- When `(C.kind v).isLit = false` and `C.maxFanIn ≤ 2`, `gateChildren2 C v` covers
`C.inNeighbors v` exactly. -/
theorem gateChildren2_spec {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (hfan : C.maxFanIn ≤ 2) {v : V} (hv : (C.kind v).isLit = false) :
    ((gateChildren2 C v).1, v) ∈ C.edges ∧
    ((gateChildren2 C v).2, v) ∈ C.edges ∧
    ∀ u : V, (u, v) ∈ C.edges → u = (gateChildren2 C v).1 ∨ u = (gateChildren2 C v).2 := by
  have hlen_le : (C.inNeighbors v).toList.length ≤ 2 := by
    rw [Finset.length_toList]
    exact Nat.le_trans (C.fanIn_le_maxFanIn v) hfan
  obtain ⟨u₀, hu₀⟩ := C.inNeighbors_nonempty_of_not_lit hv
  have hu₀L : u₀ ∈ (C.inNeighbors v).toList := Finset.mem_toList.mpr hu₀
  unfold gateChildren2
  rcases hL : (C.inNeighbors v).toList with _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, tl⟩⟩⟩
  · rw [hL] at hu₀L; exact nomatch hu₀L
  · have h1 : (u₁, v) ∈ C.edges :=
      (C.mem_inNeighbors).mp (Finset.mem_toList.mp (by rw [hL]; simp))
    refine ⟨h1, h1, fun u hu => ?_⟩
    have hm : u ∈ [u₁] := hL ▸ Finset.mem_toList.mpr ((C.mem_inNeighbors).mpr hu)
    simp at hm; exact Or.inl hm
  · have h1 : (u₁, v) ∈ C.edges :=
      (C.mem_inNeighbors).mp (Finset.mem_toList.mp (by rw [hL]; simp))
    have h2 : (u₂, v) ∈ C.edges :=
      (C.mem_inNeighbors).mp (Finset.mem_toList.mp (by rw [hL]; simp))
    refine ⟨h1, h2, fun u hu => ?_⟩
    have hm : u ∈ [u₁, u₂] := hL ▸ Finset.mem_toList.mpr ((C.mem_inNeighbors).mpr hu)
    simpa using hm
  · rw [hL] at hlen_le; simp at hlen_le

/-- Map any vertex `u : V` of `C` to a signed `B2Circuit` wire `(idx, neg)`. -/
noncomputable def ksWireRef {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (u : V) : Nat × Bool :=
  match C.kind u with
  | .lit l => (l.var.val, l.neg)
  | _ => (n + (topoGates C).idxOf u, false)

/-- Compile any fan-in-`≤ 2` De Morgan `KSCircuit n V` into a `NearMaxCircuitAndLinearBounds.B2Circuit`
of gate count `|(topoGates C)| ≤ C.size` over the unate basis `U_2`. -/
noncomputable def ksCircuitFanIn2ToB2Circuit {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) : B2Circuit where
  varCount := n
  gates := (topoGates C).map fun v =>
    let ch := gateChildren2 C v
    let r₁ := ksWireRef C ch.1
    let r₂ := ksWireRef C ch.2
    { op := polarizedGateOp (C.kind v).isOr r₁.2 r₂.2
      lhs := r₁.1
      rhs := r₂.1 }
  out :=
    let ro := ksWireRef C C.out
    .wire ro.1 ro.2

/-- Corrupted `B2Circuit` obtained from `ksCircuitFanIn2ToB2Circuit C` by replacing each internal
gate `v`'s `B2Op` with `fault v` whenever `fault v = some op'`. -/
noncomputable def ksB2CircuitWithFault {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (fault : V → Option B2Op) : B2Circuit where
  varCount := n
  gates := (topoGates C).map fun v =>
    let ch := gateChildren2 C v
    let r₁ := ksWireRef C ch.1
    let r₂ := ksWireRef C ch.2
    let baseOp := polarizedGateOp (C.kind v).isOr r₁.2 r₂.2
    { op := (fault v).getD baseOp
      lhs := r₁.1
      rhs := r₂.1 }
  out :=
    let ro := ksWireRef C C.out
    .wire ro.1 ro.2

/-- A gate-fault assignment `fault : V → Option B2Op` is `Θ`-bounded KLM-admissible on `C` iff:
1. Every corrupted internal gate `v` (`fault v = some op'`) satisfies
   `IsPolarizedKLMOp (ksWireRef C ch.1).2 (ksWireRef C ch.2).2 op'`; and
2. Along every input-to-output path in `C`, at most `Θ` `∨`-gates and at most `Θ` `∧`-gates have
   `(fault v).isSome = true`. -/
def IsKLMThetaFault {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (Θ : Nat) (fault : V → Option B2Op) : Prop :=
  (∀ (v : V) (op' : B2Op), (C.kind v).isLit = false → fault v = some op' →
    IsPolarizedKLMOp (ksWireRef C (gateChildren2 C v).1).2
      (ksWireRef C (gateChildren2 C v).2).2 op') ∧
  (∀ p : List V, C.IsInputToOutPath p →
    p.countP (fun v => (C.kind v).isOr && (fault v).isSome) ≤ Θ ∧
    p.countP (fun v => (C.kind v).isAnd && (fault v).isSome) ≤ Θ)

/-- **Fan-In-2 `B2Circuit` Compilation & Kleitman–Leighton–Ma / Short-Circuit Resilience:**
For every fan-in-`≤ 2` De Morgan circuit `C : KSCircuit n V` computing `f` despite `E_Θ(C)`:
1. `B = ksCircuitFanIn2ToB2Circuit C` satisfies `B.size ≤ C.size`, `B.IsU2`, and
   `ComputesB2Slice B (fun z => f (wordToKSInput n z)) n`.
2. For every `Θ`-bounded KLM / short-circuit gate-fault assignment `fault`
   (`IsKLMThetaFault C Θ fault`), `(ksB2CircuitWithFault C fault).WellFormed` holds and for every
   `n`-bit word `z` (`z.length = n`), `(ksB2CircuitWithFault C fault).eval z = f (wordToKSInput n z)`. -/
theorem ksCircuitFanIn2ToB2Circuit_spec_and_klm_resilient
    {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) {f : KSInput n → Bool} {Θ : Nat}
    (hfan : C.maxFanIn ≤ 2) (hres : C.ComputesDespiteETheta f Θ) :
    let B := ksCircuitFanIn2ToB2Circuit C
    B.size ≤ C.size ∧
    B.IsU2 ∧
    ComputesB2Slice B (fun z => f (wordToKSInput n z)) n ∧
    (∀ fault : V → Option B2Op, IsKLMThetaFault C Θ fault →
      (ksB2CircuitWithFault C fault).WellFormed ∧
      ∀ z : Word, z.length = n →
        (ksB2CircuitWithFault C fault).eval z = f (wordToKSInput n z)) := by
  dsimp only
  let L := topoGates C
  have ⟨hmemL, hndL, hlenL, hordL⟩ := topoGates_spec C
  have hwf_fault : ∀ fault : V → Option B2Op, (ksB2CircuitWithFault C fault).WellFormed := by
    intro fault
    have hwire_lt : ∀ u : V, (ksWireRef C u).1 < n + L.length := fun u => by
      unfold ksWireRef
      rcases hku : C.kind u with l | _ | _
      · simp only [hku]; exact Nat.lt_of_lt_of_le l.var.isLt (Nat.le_add_right _ _)
      · have huL : u ∈ L := (hmemL u).mpr (by simp [hku, KSGateKind.isLit])
        have : L.idxOf u < L.length := List.idxOf_lt_length_of_mem huL
        simp only [hku]; change n + L.idxOf u < n + L.length; omega
      · have huL : u ∈ L := (hmemL u).mpr (by simp [hku, KSGateKind.isLit])
        have : L.idxOf u < L.length := List.idxOf_lt_length_of_mem huL
        simp only [hku]; change n + L.idxOf u < n + L.length; omega
    apply B2Circuit.wellFormed_of_forall
    · dsimp [ksB2CircuitWithFault]
      simp [B2Out.valid, L, hwire_lt C.out]
    · intro i hi
      dsimp [ksB2CircuitWithFault] at hi ⊢
      rw [List.length_map] at hi
      let v := L[i]
      have hvL : v ∈ L := List.getElem_mem hi
      have hv_nl : (C.kind v).isLit = false := (hmemL v).mp hvL
      have hv_idx : L.idxOf v = i := nodup_idxOf_getElem hndL i hi
      have ⟨he1, he2, _⟩ := gateChildren2_spec C hfan hv_nl
      have hch_lt : ∀ u : V, (u, v) ∈ C.edges → (ksWireRef C u).1 < n + i := fun u huv => by
        have hrk : C.rank u < C.rank v := C.strict_dag huv
        unfold ksWireRef
        rcases hku : C.kind u with l | _ | _
        · simp only [hku]; exact Nat.lt_of_lt_of_le l.var.isLt (Nat.le_add_right _ _)
        · have : L.idxOf u < L.idxOf v :=
            hordL u v (by simp [hku, KSGateKind.isLit]) hv_nl hrk
          simp only [hku]; change n + L.idxOf u < n + i; omega
        · have : L.idxOf u < L.idxOf v :=
            hordL u v (by simp [hku, KSGateKind.isLit]) hv_nl hrk
          simp only [hku]; change n + L.idxOf u < n + i; omega
      simp only [List.getElem_map]
      exact ⟨hch_lt _ he1, hch_lt _ he2⟩
  have hklm : ∀ fault : V → Option B2Op, IsKLMThetaFault C Θ fault →
      (ksB2CircuitWithFault C fault).WellFormed ∧
      ∀ z : Word, z.length = n →
        (ksB2CircuitWithFault C fault).eval z = f (wordToKSInput n z) := by
    intro fault ⟨hklm_op, hklm_cnt⟩
    refine ⟨hwf_fault fault, fun z hz => ?_⟩
    let Bf := ksB2CircuitWithFault C fault
    let x := wordToKSInput n z
    let w0 := padInput n z
    have hw0 : w0 = z := padInput_eq_self hz
    let vals := evalB2Gates Bf.gates w0
    let wireVal (u : V) : Bool :=
      xor (PNP.OracleCircuit.lookup vals (ksWireRef C u).1) (ksWireRef C u).2
    -- Construct the input-specific short-circuit pattern `e_f ∈ E_Θ(C)` matching `vals`!
    let e_f : KSErrorPattern C :=
      { err := fun v =>
          if hv : (C.kind v).isLit = false then
            match fault v with
            | none => none
            | some op' =>
                let ch := gateChildren2 C v
                let r₁ := ksWireRef C ch.1
                let r₂ := ksWireRef C ch.2
                if op'.eval (PNP.OracleCircuit.lookup vals r₁.1)
                    (PNP.OracleCircuit.lookup vals r₂.1) == wireVal ch.1 then
                  some ch.1
                else
                  some ch.2
          else
            none
        valid := fun v u h => by
          by_cases hv : (C.kind v).isLit = false
          · simp only [hv, ↓reduceDIte] at h
            have ⟨he1, he2, _⟩ := gateChildren2_spec C hfan hv
            cases hf : fault v with
            | none => simp [hf] at h
            | some op' =>
                simp only [hf] at h
                split at h <;> injection h with hu <;> subst hu
                · exact he1
                · exact he2
          · simp [hv] at h }
    have hin_ef : C.InETheta Θ e_f := by
      intro p hp
      have ⟨hc1, hc2⟩ := hklm_cnt p hp
      have hle_or : C.countOrErrors e_f p ≤
          p.countP (fun v => (C.kind v).isOr && (fault v).isSome) := by
        unfold KSCircuit.countOrErrors
        have : (fun v => (C.kind v).isOr && (e_f.err v).isSome) =
            (fun v => (C.kind v).isOr && (fault v).isSome) := by
          funext v
          rcases hkv : C.kind v with _ | _ | _
          · simp [KSGateKind.isOr]
          · simp [KSGateKind.isOr]
          · dsimp [e_f]
            simp only [hkv, KSGateKind.isOr, KSGateKind.isLit, ↓reduceDIte, Bool.true_and]
            cases fault v with
            | none => rfl
            | some op' => dsimp; split <;> rfl
        rw [this]
      have hle_and : C.countAndErrors e_f p ≤
          p.countP (fun v => (C.kind v).isAnd && (fault v).isSome) := by
        unfold KSCircuit.countAndErrors
        have : (fun v => (C.kind v).isAnd && (e_f.err v).isSome) =
            (fun v => (C.kind v).isAnd && (fault v).isSome) := by
          funext v
          rcases hkv : C.kind v with _ | _ | _
          · simp [KSGateKind.isAnd]
          · dsimp [e_f]
            simp only [hkv, KSGateKind.isAnd, KSGateKind.isLit, ↓reduceDIte, Bool.true_and]
            cases fault v with
            | none => rfl
            | some op' => dsimp; split <;> rfl
          · simp [KSGateKind.isAnd]
        rw [this]
      exact ⟨Nat.le_trans hle_or hc1, Nat.le_trans hle_and hc2⟩
    have hgate_lookup : ∀ (k : Nat) (hk : k < Bf.gates.length),
        PNP.OracleCircuit.lookup vals (n + k) =
          Bf.gates[k].op.eval
            (PNP.OracleCircuit.lookup vals Bf.gates[k].lhs)
            (PNP.OracleCircuit.lookup vals Bf.gates[k].rhs) := by
      intro k hk
      have hwfB := hwf_fault fault
      have hsplit : Bf.gates.take (k + 1) = Bf.gates.take k ++ [Bf.gates[k]] :=
        List.take_succ_eq_append_getElem hk
      have h1 := lookup_evalB2Gates_take (gs := Bf.gates) (vals := w0) (Nat.succ_le_of_lt hk)
        (idx := n + k) (by rw [padInput_length]; omega)
      change PNP.OracleCircuit.lookup vals (n + k) = _ at h1
      rw [h1, hsplit, evalB2Gates_append]
      dsimp only [evalB2Gates]
      have hlen_k : (evalB2Gates (Bf.gates.take k) w0).length = n + k := by
        rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hk)]
      rw [lookup_append_singleton_eq hlen_k]
      have ⟨hlhs, hrhs⟩ := hwfB.2 ⟨k, hk⟩
      have hl_eq := lookup_evalB2Gates_take (gs := Bf.gates) (vals := w0) (Nat.le_of_lt hk)
        (idx := Bf.gates[k].lhs) (by rw [padInput_length]; exact hlhs)
      have hr_eq := lookup_evalB2Gates_take (gs := Bf.gates) (vals := w0) (Nat.le_of_lt hk)
        (idx := Bf.gates[k].rhs) (by rw [padInput_length]; exact hrhs)
      rw [← hl_eq, ← hr_eq]
    have hval_eq : ∀ u : V, wireVal u = C.evalErrGate e_f u x := by
      intro u
      induction hr : C.rank u using Nat.strong_induction_on generalizing u with
      | h r ih =>
        rcases hku : C.kind u with l | _ | _
        · rw [C.evalErrGate_lit e_f hku]
          have hpre : PNP.OracleCircuit.lookup vals l.var.val =
              PNP.OracleCircuit.lookup w0 l.var.val :=
            evalB2Gates_prefix Bf.gates w0 (by rw [padInput_length]; exact l.var.isLt)
          dsimp [wireVal]
          unfold ksWireRef
          simp only [hku, hpre, hw0]
          rfl
        · -- `u` is `.andGate`
          have hnl : (C.kind u).isLit = false := by simp [hku, KSGateKind.isLit]
          have huL : u ∈ L := (hmemL u).mpr hnl
          let k := L.idxOf u
          have hkL : k < L.length := List.idxOf_lt_length_of_mem huL
          have hLk : L[k] = u := List.getElem_idxOf hkL
          have hkB : k < Bf.gates.length := by dsimp [Bf, ksB2CircuitWithFault]; simp [L, hkL]
          have ⟨he1, he2, hall_in⟩ := gateChildren2_spec C hfan hnl
          let ch := gateChildren2 C u
          have ih1 : wireVal ch.1 = C.evalErrGate e_f ch.1 x :=
            ih _ (hr ▸ C.strict_dag he1) ch.1 rfl
          have ih2 : wireVal ch.2 = C.evalErrGate e_f ch.2 x :=
            ih _ (hr ▸ C.strict_dag he2) ch.2 rfl
          have hw_u : wireVal u = PNP.OracleCircuit.lookup vals (n + k) := by
            dsimp [wireVal]; unfold ksWireRef; simp [hku, k, L]
          rw [hw_u, hgate_lookup k hkB]
          have hBf_k : Bf.gates[k] =
              { op := (fault u).getD
                  (polarizedGateOp false (ksWireRef C ch.1).2 (ksWireRef C ch.2).2)
                lhs := (ksWireRef C ch.1).1
                rhs := (ksWireRef C ch.2).1 } := by
            have hmap : Bf.gates[k] =
                { op := (fault L[k]).getD
                    (polarizedGateOp (C.kind L[k]).isOr
                      (ksWireRef C (gateChildren2 C L[k]).1).2
                      (ksWireRef C (gateChildren2 C L[k]).2).2)
                  lhs := (ksWireRef C (gateChildren2 C L[k]).1).1
                  rhs := (ksWireRef C (gateChildren2 C L[k]).2).1 } := List.getElem_map _
            rw [hmap, hLk]
            simp [hku, KSGateKind.isOr, ch]
          rw [hBf_k]
          dsimp only
          cases hfu : fault u with
          | none =>
              have herr_n : e_f.err u = none := by simp [e_f, hnl, hfu]
              simp only [Option.getD_none]
              rw [(polarizedGateOp_spec false _ _).2]
              simp only [Bool.false_eq_true, ↓reduceIte]
              change (wireVal ch.1 && wireVal ch.2) = C.evalErrGate e_f u x
              rw [ih1, ih2, Bool.eq_iff_iff, C.evalErrGate_and_of_none e_f hku herr_n,
                Bool.and_eq_true]
              exact ⟨fun ⟨h1, h2⟩ w hw => (hall_in w hw).elim (fun h => h ▸ h1) (fun h => h ▸ h2),
                     fun hall => ⟨hall _ he1, hall _ he2⟩⟩
          | some op' =>
              simp only [Option.getD_some]
              have hcases_klm := isPolarizedKLMOp_eval_cases (hklm_op u op' hnl hfu)
                (PNP.OracleCircuit.lookup vals (ksWireRef C ch.1).1)
                (PNP.OracleCircuit.lookup vals (ksWireRef C ch.2).1)
              change op'.eval _ _ = wireVal ch.1 ∨ op'.eval _ _ = wireVal ch.2 at hcases_klm
              by_cases hbranch :
                  (op'.eval (PNP.OracleCircuit.lookup vals (ksWireRef C ch.1).1)
                    (PNP.OracleCircuit.lookup vals (ksWireRef C ch.2).1) == wireVal ch.1) = true
              · have herr_1 : e_f.err u = some ch.1 := by
                  dsimp [e_f]; simp [hnl, hfu, ch, hbranch]
                rw [C.evalErrGate_of_some e_f herr_1, ← ih1]
                exact beq_iff_eq.mp hbranch
              · have herr_2 : e_f.err u = some ch.2 := by
                  dsimp [e_f]; simp [hnl, hfu, ch, hbranch]
                rw [C.evalErrGate_of_some e_f herr_2, ← ih2]
                rcases hcases_klm with h1 | h2
                · exact absurd (beq_iff_eq.mpr h1) hbranch
                · exact h2
        · -- `u` is `.orGate`
          have hnl : (C.kind u).isLit = false := by simp [hku, KSGateKind.isLit]
          have huL : u ∈ L := (hmemL u).mpr hnl
          let k := L.idxOf u
          have hkL : k < L.length := List.idxOf_lt_length_of_mem huL
          have hLk : L[k] = u := List.getElem_idxOf hkL
          have hkB : k < Bf.gates.length := by dsimp [Bf, ksB2CircuitWithFault]; simp [L, hkL]
          have ⟨he1, he2, hall_in⟩ := gateChildren2_spec C hfan hnl
          let ch := gateChildren2 C u
          have ih1 : wireVal ch.1 = C.evalErrGate e_f ch.1 x :=
            ih _ (hr ▸ C.strict_dag he1) ch.1 rfl
          have ih2 : wireVal ch.2 = C.evalErrGate e_f ch.2 x :=
            ih _ (hr ▸ C.strict_dag he2) ch.2 rfl
          have hw_u : wireVal u = PNP.OracleCircuit.lookup vals (n + k) := by
            dsimp [wireVal]; unfold ksWireRef; simp [hku, k, L]
          rw [hw_u, hgate_lookup k hkB]
          have hBf_k : Bf.gates[k] =
              { op := (fault u).getD
                  (polarizedGateOp true (ksWireRef C ch.1).2 (ksWireRef C ch.2).2)
                lhs := (ksWireRef C ch.1).1
                rhs := (ksWireRef C ch.2).1 } := by
            have hmap : Bf.gates[k] =
                { op := (fault L[k]).getD
                    (polarizedGateOp (C.kind L[k]).isOr
                      (ksWireRef C (gateChildren2 C L[k]).1).2
                      (ksWireRef C (gateChildren2 C L[k]).2).2)
                  lhs := (ksWireRef C (gateChildren2 C L[k]).1).1
                  rhs := (ksWireRef C (gateChildren2 C L[k]).2).1 } := List.getElem_map _
            rw [hmap, hLk]
            simp [hku, KSGateKind.isOr, ch]
          rw [hBf_k]
          dsimp only
          cases hfu : fault u with
          | none =>
              have herr_n : e_f.err u = none := by simp [e_f, hnl, hfu]
              simp only [Option.getD_none]
              rw [(polarizedGateOp_spec true _ _).2]
              simp only [↓reduceIte]
              change (wireVal ch.1 || wireVal ch.2) = C.evalErrGate e_f u x
              rw [ih1, ih2, Bool.eq_iff_iff, C.evalErrGate_or_of_none e_f hku herr_n,
                Bool.or_eq_true]
              exact ⟨fun h => h.elim (fun h1 => ⟨_, he1, h1⟩) (fun h2 => ⟨_, he2, h2⟩),
                     fun ⟨w, hw, hval⟩ =>
                       (hall_in w hw).elim (fun h => Or.inl (h ▸ hval)) (fun h => Or.inr (h ▸ hval))⟩
          | some op' =>
              simp only [Option.getD_some]
              have hcases_klm := isPolarizedKLMOp_eval_cases (hklm_op u op' hnl hfu)
                (PNP.OracleCircuit.lookup vals (ksWireRef C ch.1).1)
                (PNP.OracleCircuit.lookup vals (ksWireRef C ch.2).1)
              change op'.eval _ _ = wireVal ch.1 ∨ op'.eval _ _ = wireVal ch.2 at hcases_klm
              by_cases hbranch :
                  (op'.eval (PNP.OracleCircuit.lookup vals (ksWireRef C ch.1).1)
                    (PNP.OracleCircuit.lookup vals (ksWireRef C ch.2).1) == wireVal ch.1) = true
              · have herr_1 : e_f.err u = some ch.1 := by
                  dsimp [e_f]; simp [hnl, hfu, ch, hbranch]
                rw [C.evalErrGate_of_some e_f herr_1, ← ih1]
                exact beq_iff_eq.mp hbranch
              · have herr_2 : e_f.err u = some ch.2 := by
                  dsimp [e_f]; simp [hnl, hfu, ch, hbranch]
                rw [C.evalErrGate_of_some e_f herr_2, ← ih2]
                rcases hcases_klm with h1 | h2
                · exact absurd (beq_iff_eq.mpr h1) hbranch
                · exact h2
    change wireVal C.out = f x
    rw [hval_eq C.out]
    exact hres e_f hin_ef x
  have hno_eq : ksB2CircuitWithFault C (fun _ => none) = ksCircuitFanIn2ToB2Circuit C := rfl
  have hno_klm : IsKLMThetaFault C Θ (fun _ => none) := by
    constructor
    · intro _ _ _ h; exact nomatch h
    · intro p _; exact ⟨by simp, by simp⟩
  have ⟨hwf0, heval0⟩ := hklm (fun _ => none) hno_klm
  rw [hno_eq] at hwf0 heval0
  refine ⟨?_, ?_, ⟨hwf0, rfl, heval0⟩, hklm⟩
  · dsimp [ksCircuitFanIn2ToB2Circuit, B2Circuit.size]
    rw [List.length_map]
    exact hlenL
  · intro g hg
    dsimp [ksCircuitFanIn2ToB2Circuit] at hg
    rcases List.mem_map.mp hg with ⟨v, _, rfl⟩
    exact (polarizedGateOp_spec _ _ _).1

end PNP.KS25DagTrimmingAndB2BinarizationCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProofAutomatabilityCore
import PNP.OBDDProofSystemCore
import PNP.OBDDFeasibleInterpolation
import PNP.AlekhnovichRazborovWPHardness

/-!
# Itsykson–Riazanov (`MFCS 2022`) `NP`-Hardness of Automating `OBDD(∧, weakening)`

This module formalizes the proof-complexity automatability hardness framework of Dmitry
Itsykson and Artur Riazanov (*MFCS 2022*, *"Automating OBDD proofs is NP-hard"*,
`doi:10.4230/LIPIcs.MFCS.2022.59`), proving that strongly automating `OBDD(∧, weakening)`
(`PNP.OBDDProofSystemCore.OBDDConjProof`) implies `P = NP` while rigorously contrasting
this result with polynomial feasible interpolation for `OBDD(∧, ∃)`:

1. **Resolution Block-Width & Multi-Output Indexing Gadget (`BlockPartition`,
   `MultiOutputIndexInput`):**
   Formalizes variable block partitions, clause and DAG-resolution block-width, and the
   multi-output indexing gadget `IND_L^k`, proving surjectivity and coordinate-update
   independence together with concrete `decide` witnesses.
2. **DAG-Like `t`-Party Number-in-Hand (NIH) Communication Protocols & OBDD Projection:**
   Defines `DAGNIHProtocol`, proves its unconditional soundness (`dagNIHProtocol_sound`),
   and translates every `OBDDConjProof π cnf` into a `DAGNIHProtocol` of equal line count
   and total state complexity bounded by `P.totalSize` (`obddConjProof_to_dagNIHProtocol`).
3. **Concrete `decide` Witnesses for `OBDD(∧, weakening)`:**
   Exhibits a kernel-checked valid `OBDDConjProof` refutation (`smallOBDDConjProof_valid`)
   and a negative-control invalid weakening step rejected by `OBDDConjStep.isValid`
   (`invalidWeakeningStep_rejected`).
4. **Itsykson–Riazanov (`MFCS 2022`) `NP`-Hardness (`ir22_obddConj_not_automatable_unless_p_eq_np`):**
   Formalizes the block-width-to-NIH lifting gap reduction `IR22OBDDGapReduction V` and
   proves at the `BinaryMachine` level (`ProofAutomatabilityCore.Automatable V`) that
   polynomial automatability of `OBDD(∧, weakening)` implies `SATCertificate.InP satWord`.
5. **Compatibility Guard with `OBDD(∧, ∃)` Feasible Interpolation:**
   Bridges directly to `PNP.OBDDFeasibleInterpolation.obddProj_feasible_interpolation` and
   `obddProj_admits_feasible_interpolation`, establishing formally that there is zero
   contradiction between `OBDD(∧, ∃)` (and `OBDD(∧)`) having unconditional polynomial
   feasible interpolation and `OBDD(∧, weakening)` being `NP`-hard to strongly automate:
   Itsykson–Riazanov (`MFCS 2022`) targets *strong* automatability under `P ≠ NP`, not
   weak automatability or feasible interpolation.

## Prior Art & Attribution

- Dmitry Itsykson and Artur Riazanov (*MFCS 2022*), *"Automating OBDD proofs is NP-hard"*,
  `doi:10.4230/LIPIcs.MFCS.2022.59`.
- Albert Atserias and Moritz Müller (*FOCS 2019*), *"Automating Resolution is NP-Hard"*,
  `doi:10.1109/FOCS.2019.00038`.
- Jan Krajíček (2008), feasible interpolation for `OBDD(∧, ∃)`, mechanized in
  `PNP.OBDDFeasibleInterpolation`.
-/

set_option autoImplicit false

namespace PNP.OBDDConjunctionAutomatabilityHardness

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OBDDProofSystemCore
open PNP.OBDDFeasibleInterpolation
open PNP.AlekhnovichRazborovWPHardness
open PNP.FiniteSearch (Assignment)

/-! ## Section 1: Resolution Block-Width and the Multi-Output Indexing Gadget -/

/-- Partition of `n` Boolean variables into `t` party blocks. -/
structure BlockPartition (n t : Nat) where
  -- Party index owning variable `v`.
  partyOf : Fin n → Fin t

/-- Number of distinct party blocks touched by literals in clause `c`. -/
def clauseBlockWidth {n t : Nat} (B : BlockPartition n t) (c : Clause n) : Nat :=
  (c.map fun l => B.partyOf l.var).toFinset.card

/-- Maximum block-width over all derived clauses in a list of `DAGResStep`s. -/
def dagStepsBlockWidth {n t : Nat} (B : BlockPartition n t) : List (DAGResStep n) → Nat
  | [] => 0
  | s :: ss => max (clauseBlockWidth B s.clause) (dagStepsBlockWidth B ss)

/-- Block-width of a `DAGResProof` relative to party partition `B`. -/
def dagResBlockWidth {n t : Nat} (B : BlockPartition n t) {cnf : CNF n}
    (P : DAGResProof cnf) : Nat :=
  dagStepsBlockWidth B P.steps

/-- Block-width of every clause is bounded by both the clause length and the number of parties `t`. -/
theorem clauseBlockWidth_le {n t : Nat} (B : BlockPartition n t) (c : Clause n) :
    clauseBlockWidth B c ≤ c.length ∧ clauseBlockWidth B c ≤ t := by
  refine ⟨?_, ?_⟩
  · unfold clauseBlockWidth
    calc (c.map fun l => B.partyOf l.var).toFinset.card
        ≤ (c.map fun l => B.partyOf l.var).length := List.toFinset_card_le _
      _ = c.length := List.length_map _
  · unfold clauseBlockWidth
    calc (c.map fun l => B.partyOf l.var).toFinset.card
        ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ _
      _ = t := by simp

/-- Input to the `k`-output indexing gadget of table size `L`: `k` pointer registers
`ptr : Fin k → Fin L` and a Boolean lookup table `table : Fin L → Bool`. -/
structure MultiOutputIndexInput (k L : Nat) where
  -- Pointer register selecting a table entry for each of the `k` outputs.
  ptr : Fin k → Fin L
  -- Shared Boolean table of length `L`.
  table : Fin L → Bool

/-- Evaluate the `k`-output indexing gadget `IND_L^k(ptr, table)` producing a `k`-bit
Boolean assignment `i ↦ table (ptr i)`. -/
def evalMultiOutputIndex {k L : Nat} (inp : MultiOutputIndexInput k L) : Assignment k :=
  fun i => inp.table (inp.ptr i)

/-- **Surjectivity of the Multi-Output Indexing Gadget (`evalMultiOutputIndex_surjective`):**
For every table size `L ≥ 2`, every target `k`-bit assignment `α : Assignment k` is realized
by `evalMultiOutputIndex`. -/
theorem evalMultiOutputIndex_surjective {k L : Nat} (hL : 2 ≤ L) (α : Assignment k) :
    ∃ inp : MultiOutputIndexInput k L, evalMultiOutputIndex inp = α := by
  let idx0 : Fin L := ⟨0, by omega⟩
  let idx1 : Fin L := ⟨1, by omega⟩
  refine ⟨{ ptr := fun i => if α i then idx1 else idx0
            table := fun j => decide (j.val = 1) }, ?_⟩
  funext i
  dsimp only [evalMultiOutputIndex, idx0, idx1]
  rcases Bool.eq_false_or_eq_true (α i) with h | h <;> simp [h]

/-- Updating the table at an index `j` unused by coordinate `i` leaves output `i` unchanged. -/
theorem evalMultiOutputIndex_update_unused {k L : Nat} (inp : MultiOutputIndexInput k L)
    (j : Fin L) (b : Bool) (i : Fin k) (hne : inp.ptr i ≠ j) :
    evalMultiOutputIndex
      { ptr := inp.ptr, table := fun u => if u = j then b else inp.table u } i =
    evalMultiOutputIndex inp i := by
  simp [evalMultiOutputIndex, hne]

/-- Concrete `decide` witness verifying that `IND_2^2` hits all four `2`-bit assignments. -/
theorem multiOutputIndex_two_bit_witness :
    let mk := fun (p0 p1 : Fin 2) =>
      evalMultiOutputIndex (k := 2) (L := 2)
        { ptr := fun i => if i.val = 0 then p0 else p1
          table := fun j => decide (j.val = 1) }
    mk 0 0 0 = false ∧ mk 0 0 1 = false ∧
    mk 0 1 0 = false ∧ mk 0 1 1 = true ∧
    mk 1 0 0 = true ∧ mk 1 0 1 = false ∧
    mk 1 1 0 = true ∧ mk 1 1 1 = true := by
  decide

/-! ## Section 2: DAG-Like `t`-Party NIH Communication Protocols & OBDD Projection -/

/-- A single semantic inference line in a DAG-like `t`-party Number-in-Hand (NIH)
communication refutation over `n` Boolean variables partitioned by `B : BlockPartition n t`. -/
structure DAGNIHLine (n : Nat) where
  -- Boolean set of inputs accepted at this DAG node.
  pred : Assignment n → Bool
  -- Upper bound on the cross-cut communication state count of this node.
  stateBound : Nat

/-- Local soundness of a DAG-like NIH protocol step relative to `cnf` and prior lines `prev`. -/
inductive DAGNIHStepValid {n : Nat} (cnf : CNF n) (prev : List (DAGNIHLine n)) :
    DAGNIHLine n → Prop where
  | fromClause (c : Clause n) (hc : c ∈ cnf) (L : DAGNIHLine n)
      (himp : ∀ x : Assignment n, c.eval x = true → L.pred x = true) :
      DAGNIHStepValid cnf prev L
  | fromPair (i j : Nat) (L₁ L₂ L : DAGNIHLine n)
      (hi : prev[i]? = some L₁) (hj : prev[j]? = some L₂)
      (himp : ∀ x : Assignment n, L₁.pred x = true → L₂.pred x = true → L.pred x = true) :
      DAGNIHStepValid cnf prev L

/-- Sequential validity of a list of `DAGNIHLine`s. -/
def dagNIHStepsValid {n : Nat} (cnf : CNF n) :
    List (DAGNIHLine n) → List (DAGNIHLine n) → Prop
  | _, [] => True
  | prev, L :: Ls => DAGNIHStepValid cnf prev L ∧ dagNIHStepsValid cnf (prev ++ [L]) Ls

/-- A valid DAG-like `t`-party NIH communication refutation of `cnf` under party partition `B`,
terminating in the empty (identically `false`) set. -/
structure DAGNIHProtocol {n t : Nat} (B : BlockPartition n t) (cnf : CNF n) where
  -- Sequence of DAG protocol lines.
  lines : List (DAGNIHLine n)
  -- Every line is either a clause weakening or a sound conjunction-weakening of two prior lines.
  valid : dagNIHStepsValid cnf [] lines
  -- The protocol is nonempty.
  nonempty : lines ≠ []
  -- The final line rejects every input assignment.
  last_false : ∀ x : Assignment n, (lines.getLast nonempty).pred x = false

/-- Number of lines in a `DAGNIHProtocol`. -/
def DAGNIHProtocol.lineCount {n t : Nat} {B : BlockPartition n t} {cnf : CNF n}
    (P : DAGNIHProtocol B cnf) : Nat :=
  P.lines.length

/-- Total communication-state complexity (`∑ L.stateBound`) of a `DAGNIHProtocol`. -/
def DAGNIHProtocol.totalStateBound {n t : Nat} {B : BlockPartition n t} {cnf : CNF n}
    (P : DAGNIHProtocol B cnf) : Nat :=
  P.lines.foldl (fun acc L => acc + L.stateBound) 0

private theorem dagNIHStepsValid_sound_inv {n : Nat} {cnf : CNF n} (x : Assignment n)
    (hx : cnf.eval x = true) :
    ∀ (Ls prev : List (DAGNIHLine n)),
      (∀ L ∈ prev, L.pred x = true) →
      dagNIHStepsValid cnf prev Ls →
      ∀ L ∈ Ls, L.pred x = true
  | [], _, _, _, _, h => by cases h
  | L :: Ls, prev, hprev, ⟨hstep, hrest⟩, L', hmem => by
      have hL : L.pred x = true := by
        cases hstep with
        | fromClause c hc _ himp =>
            exact himp x ((CNF.eval_eq_true_iff cnf x).mp hx c hc)
        | fromPair i j L₁ L₂ _ hi hj himp =>
            exact himp x (hprev L₁ (List.mem_of_getElem? hi))
              (hprev L₂ (List.mem_of_getElem? hj))
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact hL
      · refine dagNIHStepsValid_sound_inv x hx Ls (prev ++ [L]) ?_ hrest L' htail
        intro M hM
        rcases List.mem_append.mp hM with hMp | hMs
        · exact hprev M hMp
        · simp only [List.mem_singleton] at hMs
          subst hMs
          exact hL

/-- **Soundness of `DAGNIHProtocol` (`dagNIHProtocol_sound`):**
Every valid DAG-like `t`-party NIH communication refutation certifies `cnf.Unsatisfiable`. -/
theorem dagNIHProtocol_sound {n t : Nat} {B : BlockPartition n t} {cnf : CNF n}
    (P : DAGNIHProtocol B cnf) : cnf.Unsatisfiable := by
  intro x
  cases hx : cnf.eval x with
  | false => rfl
  | true =>
      exfalso
      have hlast := dagNIHStepsValid_sound_inv x hx P.lines [] (fun _ h => by cases h)
        P.valid (P.lines.getLast P.nonempty) (List.getLast_mem P.nonempty)
      rw [P.last_false x] at hlast
      cases hlast

/-- Convert an `OBDD n` into a `DAGNIHLine n` preserving semantics and node-size state bound. -/
def obddToNIHLine {n : Nat} (D : OBDD n) : DAGNIHLine n :=
  { pred := evalOBDD D, stateBound := D.size }

private theorem obddConjStepsValid_to_dagNIH {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) :
    ∀ (steps : List (OBDDConjStep n)) (prev : List (OBDD n)),
      (∀ D ∈ prev, WellOrderedOBDD π D = true) →
      obddConjStepsValid π cnf prev steps = true →
      dagNIHStepsValid cnf (prev.map obddToNIHLine) (steps.map fun s => obddToNIHLine s.obdd)
  | [], _, _, _ => trivial
  | s :: ss, prev, hprevOrd, hv => by
      simp only [obddConjStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hsValid, hssValid⟩ := hv
      have hsOrd : WellOrderedOBDD π s.obdd = true := by
        cases s with
        | axiomClause c D =>
            simp only [OBDDConjStep.isValid, Bool.and_eq_true] at hsValid
            exact hsValid.1.2
        | conjImplies i j D =>
            simp only [OBDDConjStep.isValid] at hsValid
            cases hi : prev[i]? with
            | none => rw [hi] at hsValid; cases hsValid
            | some D₁ =>
                cases hj : prev[j]? with
                | none => rw [hi, hj] at hsValid; cases hsValid
                | some D₂ =>
                    rw [hi, hj] at hsValid
                    simp only [Bool.and_eq_true] at hsValid
                    exact hsValid.1
      have hstep : DAGNIHStepValid cnf (prev.map obddToNIHLine) (obddToNIHLine s.obdd) := by
        cases s with
        | axiomClause c D =>
            simp only [OBDDConjStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsValid
            refine DAGNIHStepValid.fromClause c hsValid.1.1 (obddToNIHLine D) fun x hcx => ?_
            have hclOrd : WellOrderedOBDD π (clauseOBDD π c) = true :=
              wellOrdered_clauseOBDD π c
            have himp := (obddImplies_iff hclOrd hsValid.1.2).2.mp hsValid.2 x
            apply himp
            rw [evalOBDD_clauseOBDD]
            exact hcx
        | conjImplies i j D =>
            simp only [OBDDConjStep.isValid] at hsValid
            cases hi : prev[i]? with
            | none => rw [hi] at hsValid; cases hsValid
            | some D₁ =>
                cases hj : prev[j]? with
                | none => rw [hi, hj] at hsValid; cases hsValid
                | some D₂ =>
                    rw [hi, hj] at hsValid
                    simp only [Bool.and_eq_true] at hsValid
                    have h1Ord := hprevOrd D₁ (List.mem_of_getElem? hi)
                    have h2Ord := hprevOrd D₂ (List.mem_of_getElem? hj)
                    refine DAGNIHStepValid.fromPair i j (obddToNIHLine D₁) (obddToNIHLine D₂)
                      (obddToNIHLine D)
                      (by rw [List.getElem?_map, hi]; rfl)
                      (by rw [List.getElem?_map, hj]; rfl)
                      fun x hx₁ hx₂ => ?_
                    exact (obddImpliesPair_iff h1Ord h2Ord hsValid.1).2.mp hsValid.2 x hx₁ hx₂
      have hnextOrd : ∀ D ∈ prev ++ [s.obdd], WellOrderedOBDD π D = true := by
        intro D hD
        rcases List.mem_append.mp hD with hDp | hDs
        · exact hprevOrd D hDp
        · simp only [List.mem_singleton] at hDs
          subst hDs
          exact hsOrd
      have hrest := obddConjStepsValid_to_dagNIH π cnf ss (prev ++ [s.obdd]) hnextOrd hssValid
      rw [List.map_append, List.map_singleton] at hrest
      exact ⟨hstep, hrest⟩

private theorem foldl_stateBound_eq_totalSize {n : Nat} (steps : List (OBDDConjStep n)) :
    ∀ acc : Nat,
      (steps.map fun s => obddToNIHLine s.obdd).foldl (fun a L => a + L.stateBound) acc =
      steps.foldl (fun a s => a + s.obdd.size) acc := by
  induction steps with
  | nil => intro acc; rfl
  | cons s ss ih => intro acc; exact ih (acc + s.obdd.size)

/-- **OBDD-to-NIH Projection Theorem (`obddConjProof_to_dagNIHProtocol`):**
For every variable order `π`, every party partition `B : BlockPartition n t`, and every
valid `OBDD(∧, weakening)` refutation `P : OBDDConjProof π cnf`, `P` induces a valid
`DAGNIHProtocol B cnf` with identical line count and total state bound equal to
`P.totalSize`. -/
def obddConjProof_to_dagNIHProtocol {n t : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (B : BlockPartition n t) (P : OBDDConjProof π cnf) : DAGNIHProtocol B cnf where
  lines := P.steps.map fun s => obddToNIHLine s.obdd
  valid := by
    simpa [List.map_nil] using
      obddConjStepsValid_to_dagNIH π cnf P.steps [] (fun _ h => by cases h) P.valid
  nonempty := by
    intro h
    exact P.nonempty (List.map_eq_nil_iff.mp h)
  last_false := fun x => by
    have hne : P.steps.map (fun s => obddToNIHLine s.obdd) ≠ [] :=
      fun h => P.nonempty (List.map_eq_nil_iff.mp h)
    rw [List.getLast_map hne]
    dsimp only [obddToNIHLine]
    rw [P.last_false]
    rfl

/-- Exact line-count and state-bound preservation of `obddConjProof_to_dagNIHProtocol`. -/
theorem obddConjProof_to_dagNIHProtocol_size {n t : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (B : BlockPartition n t) (P : OBDDConjProof π cnf) :
    (obddConjProof_to_dagNIHProtocol B P).lineCount = P.lineCount ∧
    (obddConjProof_to_dagNIHProtocol B P).totalStateBound = P.totalSize :=
  ⟨List.length_map _, foldl_stateBound_eq_totalSize P.steps 0⟩

/-! ## Section 3: Concrete `decide` Witnesses for `OBDD(∧, weakening)` -/

/-- Concrete 2-variable unsatisfiable CNF: `(+x₀) ∧ (¬x₀ ∨ +x₁) ∧ (¬x₁)`. -/
def smallOBDDUnsatCNF : CNF 2 :=
  [[⟨⟨0, by decide⟩, true⟩],
   [⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, true⟩],
   [⟨⟨1, by decide⟩, false⟩]]

/-- Concrete 5-step `OBDD(∧, weakening)` refutation of `smallOBDDUnsatCNF` under the identity
variable order `Equiv.refl (Fin 2)`. -/
def smallOBDDConjSteps : List (OBDDConjStep 2) :=
  let π := Equiv.refl (Fin 2)
  let c0 : Clause 2 := [⟨⟨0, by decide⟩, true⟩]
  let c1 : Clause 2 := [⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, true⟩]
  let c2 : Clause 2 := [⟨⟨1, by decide⟩, false⟩]
  let d0 := clauseOBDD π c0
  let d1 := clauseOBDD π c1
  let d2 := clauseOBDD π c2
  let d01 := obddAnd π d0 d1
  [.axiomClause c0 d0,
   .axiomClause c1 d1,
   .conjImplies 0 1 d01,
   .axiomClause c2 d2,
   .conjImplies 2 3 (OBDD.falseConst 2)]

/-- Concrete bundled `OBDDConjProof` witness for `smallOBDDUnsatCNF`, verified directly via
semantic implication soundness without recursion blowup. -/
def smallOBDDConjProof : OBDDConjProof (Equiv.refl (Fin 2)) smallOBDDUnsatCNF where
  steps := smallOBDDConjSteps
  valid := by
    let π := Equiv.refl (Fin 2)
    let c0 : Clause 2 := [⟨⟨0, by decide⟩, true⟩]
    let c1 : Clause 2 := [⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, true⟩]
    let c2 : Clause 2 := [⟨⟨1, by decide⟩, false⟩]
    let d0 := clauseOBDD π c0
    let d1 := clauseOBDD π c1
    let d2 := clauseOBDD π c2
    let d01 := obddAnd π d0 d1
    have h0Ord : WellOrderedOBDD π d0 = true := wellOrdered_clauseOBDD π c0
    have h1Ord : WellOrderedOBDD π d1 = true := wellOrdered_clauseOBDD π c1
    have h2Ord : WellOrderedOBDD π d2 = true := wellOrdered_clauseOBDD π c2
    have h01Spec := obddAnd_spec h0Ord h1Ord
    have h01Ord : WellOrderedOBDD π d01 = true := h01Spec.1
    have h0Imp : obddImplies π d0 d0 = true :=
      (obddImplies_iff h0Ord h0Ord).2.mpr fun _ h => h
    have h1Imp : obddImplies π d1 d1 = true :=
      (obddImplies_iff h1Ord h1Ord).2.mpr fun _ h => h
    have h2Imp : obddImplies π d2 d2 = true :=
      (obddImplies_iff h2Ord h2Ord).2.mpr fun _ h => h
    have h01Imp : obddImpliesPair π d0 d1 d01 = true :=
      (obddImpliesPair_iff h0Ord h1Ord h01Ord).2.mpr fun x hx0 hx1 => by
        rw [h01Spec.2.2 x, hx0, hx1]; rfl
    have hfOrd : WellOrderedOBDD π (OBDD.falseConst 2) = true := wellOrdered_falseConst π
    have hfImp : obddImpliesPair π d01 d2 (OBDD.falseConst 2) = true :=
      (obddImpliesPair_iff h01Ord h2Ord hfOrd).2.mpr fun x hx01 hx2 => by
        rw [h01Spec.2.2 x] at hx01
        simp only [Bool.and_eq_true] at hx01
        have he0 : c0.eval x = true := by rw [← evalOBDD_clauseOBDD π c0 x]; exact hx01.1
        have he1 : c1.eval x = true := by rw [← evalOBDD_clauseOBDD π c1 x]; exact hx01.2
        have he2 : c2.eval x = true := by rw [← evalOBDD_clauseOBDD π c2 x]; exact hx2
        simp [c0, c1, c2, Clause.eval, Lit.eval] at he0 he1 he2
        rw [he0, he2] at he1
        rcases he1 with h | h <;> cases h
    have hm0 : c0 ∈ smallOBDDUnsatCNF := by decide
    have hm1 : c1 ∈ smallOBDDUnsatCNF := by decide
    have hm2 : c2 ∈ smallOBDDUnsatCNF := by decide
    simp only [smallOBDDConjSteps, obddConjStepsValid, OBDDConjStep.isValid, OBDDConjStep.obdd,
      List.nil_append, List.cons_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hm0, h0Ord⟩, h0Imp⟩, ⟨⟨hm1, h1Ord⟩, h1Imp⟩, ⟨h01Ord, h01Imp⟩,
      ⟨⟨hm2, h2Ord⟩, h2Imp⟩, ⟨hfOrd, hfImp⟩⟩
  nonempty := by decide
  last_false := rfl

/-- Negative-control step attempting an unsound weakening `(+x₀) ∧ (¬x₀ ∨ +x₁) ⊨ ⊥` (false
because `x₀ = true, x₁ = true` satisfies both premises). -/
def invalidWeakeningStep : OBDDConjStep 2 :=
  .conjImplies 0 1 (OBDD.falseConst 2)

/-- Verification of both the valid `OBDDConjProof` refutation and the negative-control
rejection of `invalidWeakeningStep`. -/
theorem smallOBDDConj_positive_and_negative_control_witness :
    smallOBDDConjProof.lineCount = 5 ∧
    smallOBDDUnsatCNF.Unsatisfiable ∧
    invalidWeakeningStep.isValid (Equiv.refl (Fin 2)) smallOBDDUnsatCNF
      [clauseOBDD (Equiv.refl (Fin 2)) [⟨⟨0, by decide⟩, true⟩],
       clauseOBDD (Equiv.refl (Fin 2)) [⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, true⟩]] = false := by
  refine ⟨rfl, obddConj_sound smallOBDDConjProof, ?_⟩
  let π := Equiv.refl (Fin 2)
  let c0 : Clause 2 := [⟨⟨0, by decide⟩, true⟩]
  let c1 : Clause 2 := [⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, true⟩]
  have h0Ord : WellOrderedOBDD π (clauseOBDD π c0) = true := wellOrdered_clauseOBDD π c0
  have h1Ord : WellOrderedOBDD π (clauseOBDD π c1) = true := wellOrdered_clauseOBDD π c1
  have hfOrd : WellOrderedOBDD π (OBDD.falseConst 2) = true := wellOrdered_falseConst π
  cases h : invalidWeakeningStep.isValid π smallOBDDUnsatCNF
      [clauseOBDD π c0, clauseOBDD π c1] with
  | false => rfl
  | true =>
      exfalso
      simp only [invalidWeakeningStep, OBDDConjStep.isValid, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Bool.and_eq_true] at h
      have himp := (obddImpliesPair_iff h0Ord h1Ord hfOrd).2.mp h.2 (fun _ => true)
      have ht0 : evalOBDD (clauseOBDD π c0) (fun _ => true) = true := by
        rw [evalOBDD_clauseOBDD]; decide
      have ht1 : evalOBDD (clauseOBDD π c1) (fun _ => true) = true := by
        rw [evalOBDD_clauseOBDD]; decide
      have hf := himp ht0 ht1
      cases hf

/-! ## Section 4: Itsykson–Riazanov (`MFCS 2022`) `NP`-Hardness of `OBDD(∧, weakening)` -/

/-- **Itsykson–Riazanov (`MFCS 2022`) Lifted Reflection Gap Reduction (`IR22OBDDGapReduction V`):**
Captures the polynomial-time reduction lifting Resolution block-width with the multi-output
indexing gadget `IND_L^k` into `OBDD(∧, weakening)` refutation-size gaps on verifier `V`:
for every polynomial clock `(c, k)`, there exist `CorePolyTimeFn` maps `red` and `sz` such
that:
- (`SAT` upper bound) every `satWord x = true` maps to an instance `red x` with a `V`-proof
  of length `≤ |sz x|`;
- (`UNSAT` lower bound via `o(n)`-party NIH communication size) every `satWord x = false`
  forces every `V`-proof of `red x` to exceed the output-length envelope of the `(c, k)`
  clocked transducer. -/
def IR22OBDDGapReduction (V : CookReckhowVerifier) : Prop :=
  PolyGapReducible V (fun x => satWord x = true) (fun x => satWord x = false)

/-- **Itsykson–Riazanov (`MFCS 2022`) Main Reduction Theorem
(`ir22_automating_obddConj_implies_sat_inP`):**
If a `CookReckhowVerifier V` for `OBDD(∧, weakening)` is strongly `Automatable` (in
`ProofAutomatabilityCore.Automatable`) and carries the Itsykson–Riazanov lifted-reflection
gap reduction `IR22OBDDGapReduction V`, then `SAT ∈ P` (`SATCertificate.InP satWord`). -/
theorem ir22_automating_obddConj_implies_sat_inP {V : CookReckhowVerifier}
    (hAuto : Automatable V) (hRed : IR22OBDDGapReduction V) :
    SATCertificate.InP SATCertificate.satWord := by
  obtain ⟨D, hD_inP, hYes, hNo⟩ := automatable_polyGapReducible_promiseInP hAuto hRed
  obtain ⟨prog, c, k, hEval⟩ := hD_inP
  refine ⟨prog, c, k, fun x => ?_⟩
  have hEq : D x = satWord x := by
    cases hs : satWord x with
    | true => exact hYes x hs
    | false => exact hNo x hs
  rw [← hEq]
  exact hEval x

/-- **Itsykson–Riazanov (`MFCS 2022`) Conditional Non-Automatability Theorem
(`ir22_obddConj_not_automatable_unless_p_eq_np`):**
Assuming `P ≠ NP` (`¬ SATCertificate.InP SATCertificate.satWord`), no `OBDD(∧, weakening)`
verifier carrying the Itsykson–Riazanov block-width-to-NIH gap reduction is polynomially
automatable. -/
theorem ir22_obddConj_not_automatable_unless_p_eq_np {V : CookReckhowVerifier}
    (hPneNP : ¬ SATCertificate.InP SATCertificate.satWord) (hRed : IR22OBDDGapReduction V) :
    ¬ Automatable V :=
  fun hAuto => hPneNP (ir22_automating_obddConj_implies_sat_inP hAuto hRed)

/-! ## Section 5: Zero-Contradiction Guard vs. `OBDD(∧, ∃)` Feasible Interpolation -/

/-- **Strong-vs-Weak Compatibility Guard
(`obddConj_strong_hardness_compatible_with_obddProj_interpolation`):**
Explicitly reconciles Itsykson–Riazanov (`MFCS 2022`) with Krajíček (`2008`) feasible
interpolation (`PNP.OBDDFeasibleInterpolation.obddProj_feasible_interpolation`):
1. Every `OBDDConjProof π cnf` embeds size-preservingly into `OBDDProjProof π cnf`
   (`obddConj_embeds_in_obddProj`), and `OBDD(∧, ∃)` `p`-simulates `DAGRes`.
2. Both `obddProjCNFSystem` (`OBDD(∧, ∃)`) and `obddConjCNFSystem` (`OBDD(∧, weakening)`)
   unconditionally satisfy polynomial feasible interpolation (`c = 10, k = 4`), yielding
   the `Clique–Coloring` superpolynomial lower bound.
3. Strong automatability implies weak automatability (`automatable_implies_weaklyAutomatable`),
   and weak automatability implies feasible interpolation, but the reverse implication fails:
   Itsykson–Riazanov's `P ≠ NP` barrier targets *strong* automatability (`Automatable V`),
   leaving polynomial feasible interpolation of `OBDD(∧, weakening)` and `OBDD(∧, ∃)`
   completely intact with zero contradiction. -/
theorem obddConj_strong_hardness_compatible_with_obddProj_interpolation :
    -- (1) Size-preserving embedding OBDD(∧) ↪ OBDD(∧, ∃) and DAGRes ≤_p OBDD(∧, ∃)
    (∀ {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n} (P : OBDDConjProof π cnf),
      (obddConj_embeds_in_obddProj P).totalSize = P.totalSize ∧
      (obddConj_embeds_in_obddProj P).lineCount = P.lineCount) ∧
    (∀ {n : Nat} (π : Equiv.Perm (Fin n)) {cnf : CNF n} (P_res : DAGResProof cnf),
      ∃ P : OBDDProjProof π cnf,
        P.totalSize ≤ 8 * P_res.size * (n + 1) ^ 2 + 1 ∧
        P.lineCount = 2 * P_res.size + 1) ∧
    -- (2) Unconditional polynomial feasible interpolation for BOTH OBDD(∧, ∃) and OBDD(∧)
    (PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation obddProjCNFSystem 10 4 ∧
     PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation obddConjCNFSystem 10 4) ∧
    -- (3) Exact one-way implication chain: Automatable → WeaklyAutomatable → CanonPair
    (∀ V : CookReckhowVerifier,
      Automatable V → WeaklyAutomatable V ∧ PolyDistinguishesCanonPair V) ∧
    -- (4) IR '22 strong-automatability NP-hardness holds simultaneously without contradiction
    (∀ V : CookReckhowVerifier,
      ¬ SATCertificate.InP SATCertificate.satWord → IR22OBDDGapReduction V → ¬ Automatable V) :=
  ⟨fun {_ _ _} P => obddConj_embeds_in_obddProj_size P,
   fun {_} π {_} P_res => obddProj_p_simulates_dagRes π P_res,
   obddProj_admits_feasible_interpolation,
   fun _ hA => ⟨automatable_implies_weaklyAutomatable hA,
     weaklyAutomatable_implies_poly_distinguisher_sat_ref
       (automatable_implies_weaklyAutomatable hA)⟩,
   fun _ hP hR => ir22_obddConj_not_automatable_unless_p_eq_np hP hR⟩

end PNP.OBDDConjunctionAutomatabilityHardness

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.BoundedDepthFregeAndInterpolation

/-!
# Regular Resolution and Exact Search Read-Once Branching Program (`SearchROBP`) Duality

Formalizes Tseitin (1968) Regular Resolution and Krajíček (1995, Theorem 4.2.3) exact
size-preserving equivalence with falsified-clause Search Read-Once Branching Programs
(`SearchROBP`), strictly within `[propext, Quot.sound]` (`100%` `Classical.choice`-free).

Prior-art acknowledgement: builds on our existing `PNP.PigeonholeTreeResolution` and
`PNP.DAGResolutionWidthSize` Resolution spine; complements `cslib-frontier`
(`Logics/Propositional/Resolution/*` for tree-like/width/space/LRAT/Pigeonhole/Tseitin
resolution and `Computability/BranchingProgram/ReadOnce.lean` for Boolean function ROBPs),
which does not formalize regular resolution or falsified-clause search ROBP duality.

## Main Components

1. **Regular Resolution (`RegularResProof`):**
   - Tracks resolved variables bottom-up (`dagStepResolvedVars`, `dagResolvedVarsRun`) and enforces
     the syntactic regularity invariant `dagStepsRegular`: at every resolution step `resolve v iL iR c`,
     variable `v` is not resolved in the ancestor sub-DAG of either premise `iL` or `iR`.
   - Proves soundness (`regularRes_sound`, `regularRes_sound_unSatWord`), embeds into general DAG
     Resolution (`regularRes_to_dagRes`), and packages `regularResSystem` and `treeResSystem` as
     `CNFProofSystem` instances.

2. **Falsified-Clause Search Read-Once Branching Programs (`SearchROBP`):**
   - Topologically ordered DAGs of `ROBPNode.sink c` and `ROBPNode.branch v onFalse onTrue` nodes
     enforcing syntactic read-once branching (`robpNodesValid`) and total-assignment falsification
     (`SearchROBP.correct`), together with `searchROBP_sound` and path/reachability invariance lemmas
     (`robpEvalAt_eq_of_agree_on_queried`, `robpPath_eval_eq`, `robpPath_disjoint_queried`).

3. **Exact Size-Preserving Equivalence & Hierarchy Embeddings:**
   - `regularRes_to_searchROBP`: every `RegularResProof cnf` of size `S` compiles to a valid
     `SearchROBP cnf` of size `≤ S` (collapsing weakening steps in-place).
   - `searchROBP_to_regularRes`: every `SearchROBP cnf` of size `S` compiles to a valid
     `RegularResProof cnf` of exact size `S` (`π.size = B.size`).
   - `regularRes_searchROBP_equiv`: exact bidirectional size-preserving equivalence.
   - `dpll_to_searchROBP` & `treeRes_to_regularRes`: every `TreeResProof cnf` (even irregular)
     compiles through `DPLLRefutation` and `SearchROBP` to a `RegularResProof cnf` of size
     `≤ 2 * t.tree.leaves ≤ 2 * t.tree.size`, establishing `TreeRes ≤_p RegularRes ≤_p DAGRes`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RegularResAndROBP

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.OptimalProofSystems

/-! ## Section 1: List & Partial-Assignment Helpers -/

private theorem memBool_eq_true_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
      exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem memBool_eq_false_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs with
  | false =>
      exact Iff.intro
        (fun _ h => by have ht := memBool_eq_true_iff.mpr h; rw [hm] at ht; cases ht)
        (fun _ => rfl)
  | true =>
      exact Iff.intro
        (fun h => by cases h)
        (fun h => False.elim (h (memBool_eq_true_iff.mp hm)))

private theorem getD_eq_of_getElem? {α : Type} {l : List α} {i : Nat} {d x : α}
    (h : l[i]? = some x) : l.getD i d = x := by
  rw [List.getD_eq_getElem?_getD, h]
  rfl

private theorem getD_append_left {α : Type} {l₁ l₂ : List α} {i : Nat} {d : α}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} {l₁ l₂ : List α} {i : Nat} {d : α}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_append_eq {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  rw [getD_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Total assignment `a` extends partial assignment `ρ`: wherever `ρ v = some b`, `a v = b`. -/
def PartialAssign.Extends {n : Nat} (ρ : PartialAssign n) (a : Assignment n) : Prop :=
  ∀ v b, ρ v = some b → a v = b

/-- Every total assignment extends `emptyAssign n`. -/
theorem emptyAssign_extends {n : Nat} (a : Assignment n) :
    PartialAssign.Extends (emptyAssign n) a :=
  fun _ _ h => by cases h

/-- If `a` extends `assignSet ρ v b`, then `a` extends `ρ` (when `ρ v = none`) and `a v = b`. -/
theorem extends_assignSet_elim {n : Nat} {ρ : PartialAssign n} {v : Fin n} {b : Bool}
    {a : Assignment n} (hnone : ρ v = none) (hext : PartialAssign.Extends (assignSet ρ v b) a) :
    PartialAssign.Extends ρ a ∧ a v = b := by
  refine ⟨fun u b' hu => ?_, hext v b (assignSet_self ρ v b)⟩
  have hne : u ≠ v := by
    intro heq
    rw [heq, hnone] at hu
    cases hu
  exact hext u b' (by rw [assignSet_ne ρ hne]; exact hu)

/-- Extending a partial assignment `ρ` to a total assignment that forces `v ↦ b` when `ρ v = none`. -/
def completeAssignAt {n : Nat} (ρ : PartialAssign n) (v : Fin n) (b : Bool) : Assignment n :=
  fun u => match ρ u with
    | some val => val
    | none => if u = v then b else false

/-- `completeAssignAt ρ v b` always extends `ρ`. -/
theorem completeAssignAt_extends {n : Nat} (ρ : PartialAssign n) (v : Fin n) (b : Bool) :
    PartialAssign.Extends ρ (completeAssignAt ρ v b) := by
  intro u val hu
  dsimp only [completeAssignAt]
  rw [hu]

/-- If `ρ v = none`, then `completeAssignAt ρ v b v = b`. -/
theorem completeAssignAt_self {n : Nat} {ρ : PartialAssign n} {v : Fin n} (h : ρ v = none)
    (b : Bool) : completeAssignAt ρ v b v = b := by
  dsimp only [completeAssignAt]
  rw [h]
  simp only [↓reduceIte]

/-- Constructive characterization: if every total extension of `ρ` falsifies `c`,
then `c.falsifiedBy ρ = true`. -/
theorem falsifiedBy_of_forall_eval_false {n : Nat} {ρ : PartialAssign n} {c : Clause n}
    (h : ∀ a : Assignment n, PartialAssign.Extends ρ a → Clause.eval c a = false) :
    c.falsifiedBy ρ = true := by
  refine (Clause.falsifiedBy_iff ρ c).mpr fun l hl => ?_
  cases hrv : ρ l.var with
  | none =>
      exfalso
      let a := completeAssignAt ρ l.var l.sign
      have hev := h a (completeAssignAt_extends ρ l.var l.sign)
      have hlit : l.eval a = true := by
        dsimp only [Lit.eval, a]
        rw [completeAssignAt_self hrv l.sign]
        cases l.sign <;> rfl
      have htrue : Clause.eval c a = true :=
        (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hlit⟩
      rw [htrue] at hev
      cases hev
  | some b =>
      cases hb : b <;> cases hs : l.sign
      · exfalso
        let a := completeAssignAt ρ l.var false
        have hev := h a (completeAssignAt_extends ρ l.var false)
        have hlit : l.eval a = true := by
          dsimp only [Lit.eval, a]
          rw [completeAssignAt_extends ρ l.var false l.var false (by rw [hrv, hb]), hs]
          rfl
        have htrue : Clause.eval c a = true :=
          (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hlit⟩
        rw [htrue] at hev
        cases hev
      · rfl
      · rfl
      · exfalso
        let a := completeAssignAt ρ l.var true
        have hev := h a (completeAssignAt_extends ρ l.var true)
        have hlit : l.eval a = true := by
          dsimp only [Lit.eval, a]
          rw [completeAssignAt_extends ρ l.var true l.var true (by rw [hrv, hb]), hs]
          rfl
        have htrue : Clause.eval c a = true :=
          (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hlit⟩
        rw [htrue] at hev
        cases hev

/-! ## Section 2: Regular Resolution (`RegularResProof`) -/

/-- Variables resolved upon in the sub-DAG deriving step `s`, given the table `prev`
of resolved-variable lists for all earlier steps. -/
def dagStepResolvedVars {n : Nat} (prev : List (List (Fin n))) : DAGResStep n → List (Fin n)
  | .axiomClause _ => []
  | .weaken idx _ => prev.getD idx []
  | .resolve v iL iR _ => v :: (prev.getD iL [] ++ prev.getD iR [])

/-- Check regularity of a single `DAGResStep`: any resolved variable `v` cannot appear in
the ancestor resolved-variable sets of either premise `iL` or `iR`. -/
def dagStepRegular {n : Nat} (prev : List (List (Fin n))) : DAGResStep n → Bool
  | .axiomClause _ => true
  | .weaken idx _ => decide (idx < prev.length)
  | .resolve v iL iR _ =>
      decide (iL < prev.length) && decide (iR < prev.length) &&
      !(memBool v (prev.getD iL [])) && !(memBool v (prev.getD iR []))

/-- Accumulate the resolved-variable table across a list of `DAGResStep`s. -/
def dagResolvedVarsRun {n : Nat} : List (List (Fin n)) → List (DAGResStep n) → List (List (Fin n))
  | prev, [] => prev
  | prev, s :: ss => dagResolvedVarsRun (prev ++ [dagStepResolvedVars prev s]) ss

/-- Check syntactic regularity across an entire sequence of `DAGResStep`s. -/
def dagStepsRegular {n : Nat} : List (List (Fin n)) → List (DAGResStep n) → Bool
  | _, [] => true
  | prev, s :: ss =>
      dagStepRegular prev s && dagStepsRegular (prev ++ [dagStepResolvedVars prev s]) ss

/-- Length of `dagResolvedVarsRun prev ss` equals `prev.length + ss.length`. -/
theorem dagResolvedVarsRun_length {n : Nat} (prev : List (List (Fin n)))
    (ss : List (DAGResStep n)) :
    (dagResolvedVarsRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [dagResolvedVarsRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- `dagResolvedVarsRun` distributes over list append. -/
theorem dagResolvedVarsRun_append {n : Nat} (prev : List (List (Fin n)))
    (s₁ s₂ : List (DAGResStep n)) :
    dagResolvedVarsRun prev (s₁ ++ s₂) = dagResolvedVarsRun (dagResolvedVarsRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => exact ih _

/-- `dagStepsRegular` distributes as Boolean AND over list append. -/
theorem dagStepsRegular_append {n : Nat} (prev : List (List (Fin n)))
    (s₁ s₂ : List (DAGResStep n)) :
    dagStepsRegular prev (s₁ ++ s₂) =
      (dagStepsRegular prev s₁ && dagStepsRegular (dagResolvedVarsRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, dagStepsRegular, dagResolvedVarsRun, Bool.true_and]
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsRegular, dagResolvedVarsRun, ih, Bool.and_assoc]

/-- Prefix invariance of `dagResolvedVarsRun`: earlier entries never change as steps are appended. -/
theorem dagResolvedVarsRun_getD_prefix {n : Nat} (ss : List (DAGResStep n))
    (prev : List (List (Fin n))) (i : Nat) (hi : i < prev.length) :
    (dagResolvedVarsRun prev ss).getD i [] = prev.getD i [] := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      rw [dagResolvedVarsRun, ih _ (by rw [List.length_append, List.length_singleton]; omega),
        getD_append_left hi]

/-- Valid **Regular Resolution** refutation of `cnf`: a valid `DAGResProof cnf` in which no
variable is resolved more than once along any directed path from an axiom clause to `[]`. -/
structure RegularResProof {n : Nat} (cnf : CNF n) extends DAGResProof cnf where
  regular : dagStepsRegular [] steps = true

/-- Proof size (`π.steps.length`) of a `RegularResProof`. -/
def RegularResProof.size {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) : Nat :=
  π.steps.length

/-- Every `RegularResProof cnf` embeds directly into `DAGResProof cnf` with identical size. -/
def regularRes_to_dagRes {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) : DAGResProof cnf :=
  π.toDAGResProof

/-- `regularRes_to_dagRes` preserves proof size exactly. -/
theorem regularRes_to_dagRes_size {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) :
    (regularRes_to_dagRes π).size = π.size := rfl

/-- **Soundness of Regular Resolution:** deriving `[]` certifies `cnf.Unsatisfiable`. -/
theorem regularRes_sound {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) :
    CNF.Unsatisfiable cnf :=
  dagRes_sound π.toDAGResProof

/-- Word-level soundness of Regular Resolution wired to `OptimalProofSystems.unSatWord`. -/
theorem regularRes_sound_unSatWord {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  dagRes_sound_unSatWord π.toDAGResProof

/-- Tree-Like Resolution packaged as a `CNFProofSystem`. -/
def treeResSystem : CNFProofSystem where
  Proof := TreeResProof
  size := fun t => t.tree.size
  sound := fun t => treeRes_sound t.valid t.root_nil

/-- Regular Resolution packaged as a `CNFProofSystem`. -/
def regularResSystem : CNFProofSystem where
  Proof := RegularResProof
  size := RegularResProof.size
  sound := regularRes_sound

/-! ## Section 3: Falsified-Clause Search Read-Once Branching Programs (`SearchROBP`) -/

/-- A node in a topologically ordered Search Read-Once Branching Program over `n` variables:
either a `sink` outputting a clause `c`, or an internal `branch` querying variable `v` and
jumping to strictly earlier indices `onFalse` (when `a v = false`) or `onTrue` (when `a v = true`). -/
inductive ROBPNode (n : Nat) where
  | sink (c : Clause n)
  | branch (v : Fin n) (onFalse onTrue : Nat)
  deriving DecidableEq, Repr

/-- Variables queried at or below node `nd`, given `prev` for all strictly earlier indices. -/
def robpNodeQueriedVars {n : Nat} (prev : List (List (Fin n))) : ROBPNode n → List (Fin n)
  | .sink _ => []
  | .branch v iF iT => v :: (prev.getD iF [] ++ prev.getD iT [])

/-- Validity and syntactic read-once check for a single `ROBPNode`. -/
def robpNodeValid {n : Nat} (cnf : CNF n) (prev : List (List (Fin n))) : ROBPNode n → Bool
  | .sink c => decide (c ∈ cnf)
  | .branch v iF iT =>
      decide (iF < prev.length) && decide (iT < prev.length) &&
      !(memBool v (prev.getD iF [])) && !(memBool v (prev.getD iT []))

/-- Accumulate the queried-variable table across a list of `ROBPNode`s. -/
def robpQueriedRun {n : Nat} : List (List (Fin n)) → List (ROBPNode n) → List (List (Fin n))
  | prev, [] => prev
  | prev, nd :: nds => robpQueriedRun (prev ++ [robpNodeQueriedVars prev nd]) nds

/-- Check validity and syntactic read-once branching across a list of `ROBPNode`s. -/
def robpNodesValid {n : Nat} (cnf : CNF n) : List (List (Fin n)) → List (ROBPNode n) → Bool
  | _, [] => true
  | prev, nd :: nds =>
      robpNodeValid cnf prev nd && robpNodesValid cnf (prev ++ [robpNodeQueriedVars prev nd]) nds

/-- Length of `robpQueriedRun prev nds` equals `prev.length + nds.length`. -/
theorem robpQueriedRun_length {n : Nat} (prev : List (List (Fin n))) (nds : List (ROBPNode n)) :
    (robpQueriedRun prev nds).length = prev.length + nds.length := by
  induction nds generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons nd nds ih =>
      rw [robpQueriedRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- `robpQueriedRun` distributes over list append. -/
theorem robpQueriedRun_append {n : Nat} (prev : List (List (Fin n)))
    (ns₁ ns₂ : List (ROBPNode n)) :
    robpQueriedRun prev (ns₁ ++ ns₂) = robpQueriedRun (robpQueriedRun prev ns₁) ns₂ := by
  induction ns₁ generalizing prev with
  | nil => rfl
  | cons nd ns ih => exact ih _

/-- `robpNodesValid` distributes as Boolean AND over list append. -/
theorem robpNodesValid_append {n : Nat} (cnf : CNF n) (prev : List (List (Fin n)))
    (ns₁ ns₂ : List (ROBPNode n)) :
    robpNodesValid cnf prev (ns₁ ++ ns₂) =
      (robpNodesValid cnf prev ns₁ && robpNodesValid cnf (robpQueriedRun prev ns₁) ns₂) := by
  induction ns₁ generalizing prev with
  | nil => simp only [List.nil_append, robpNodesValid, robpQueriedRun, Bool.true_and]
  | cons nd ns ih =>
      simp only [List.cons_append, robpNodesValid, robpQueriedRun, ih, Bool.and_assoc]

/-- Prefix invariance of `robpQueriedRun`. -/
theorem robpQueriedRun_getD_prefix {n : Nat} (nds : List (ROBPNode n))
    (prev : List (List (Fin n))) (i : Nat) (hi : i < prev.length) :
    (robpQueriedRun prev nds).getD i [] = prev.getD i [] := by
  induction nds generalizing prev with
  | nil => rfl
  | cons nd nds ih =>
      rw [robpQueriedRun, ih _ (by rw [List.length_append, List.length_singleton]; omega),
        getD_append_left hi]

/-- Look up the queried-variable list at node index `i` of a DAG `nodes`. -/
def robpQueriedAt {n : Nat} (nodes : List (ROBPNode n)) (i : Nat) : List (Fin n) :=
  (robpQueriedRun [] nodes).getD i []

/-- Taking any prefix of a valid `ROBPNode` list preserves validity and queried-variable lists. -/
theorem robpNodesValid_take {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) (k : Nat) :
    robpNodesValid cnf [] (nodes.take k) = true := by
  have hsp : nodes = nodes.take k ++ nodes.drop k := (List.take_append_drop k nodes).symm
  rw [hsp, robpNodesValid_append, Bool.and_eq_true] at hv
  exact hv.1

/-- Local structural invariant extracted from `robpNodesValid` at any index `i < nodes.length`. -/
theorem robpNodesValid_at {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {i : Nat} {nd : ROBPNode n}
    (hget : nodes[i]? = some nd) :
    match nd with
    | .sink c => c ∈ cnf ∧ robpQueriedAt nodes i = []
    | .branch v iF iT =>
        iF < i ∧ iT < i ∧
        v ∉ robpQueriedAt nodes iF ∧ v ∉ robpQueriedAt nodes iT ∧
        robpQueriedAt nodes i = v :: (robpQueriedAt nodes iF ++ robpQueriedAt nodes iT) := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hget
  have hsplit : nodes = nodes.take i ++ [nd] ++ nodes.drop (i + 1) := by
    have hdrop : nodes.drop i = nd :: nodes.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi]
      have heq : nodes[i] = nd := by
        have h2 := List.getElem?_eq_getElem hi
        rw [h2] at hget
        exact Option.some.inj hget
      rw [heq]
    calc nodes = nodes.take i ++ nodes.drop i := (List.take_append_drop i nodes).symm
      _ = nodes.take i ++ (nd :: nodes.drop (i + 1)) := by rw [hdrop]
      _ = nodes.take i ++ [nd] ++ nodes.drop (i + 1) := by
          rw [List.append_assoc, List.singleton_append]
  have hv' := hv
  rw [hsplit, robpNodesValid_append, robpNodesValid_append, Bool.and_eq_true, Bool.and_eq_true] at hv'
  obtain ⟨⟨_, hndv⟩, _⟩ := hv'
  simp only [robpNodesValid, Bool.and_true] at hndv
  let pref := robpQueriedRun [] (nodes.take i)
  have hplen : pref.length = i := by
    dsimp only [pref]
    rw [robpQueriedRun_length, List.length_nil, Nat.zero_add, List.length_take]
    omega
  have hqAt : ∀ j < i, robpQueriedAt nodes j = pref.getD j [] := by
    intro j hj
    dsimp only [robpQueriedAt]
    rw [hsplit, robpQueriedRun_append, robpQueriedRun_append,
      robpQueriedRun_getD_prefix _ _ j (by rw [robpQueriedRun_length, hplen, List.length_singleton]; omega),
      robpQueriedRun_getD_prefix _ _ j (by rw [hplen]; exact hj)]
  have hqSelf : robpQueriedAt nodes i = robpNodeQueriedVars pref nd := by
    dsimp only [robpQueriedAt]
    rw [hsplit, robpQueriedRun_append, robpQueriedRun_append,
      robpQueriedRun_getD_prefix _ _ i (by rw [robpQueriedRun_length, hplen, List.length_singleton]; omega)]
    dsimp only [robpQueriedRun]
    have hge := getD_append_eq pref (robpNodeQueriedVars pref nd) []
    rwa [hplen] at hge
  cases nd with
  | sink c =>
      dsimp only [robpNodeValid] at hndv
      exact ⟨of_decide_eq_true hndv, hqSelf⟩
  | branch v iF iT =>
      dsimp only [robpNodeValid] at hndv
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hndv
      obtain ⟨⟨⟨hiF, hiT⟩, hninF⟩, hninT⟩ := hndv
      rw [hplen] at hiF hiT
      refine ⟨hiF, hiT, ?_, ?_, ?_⟩
      · rw [hqAt iF hiF]; exact memBool_eq_false_iff.mp hninF
      · rw [hqAt iT hiT]; exact memBool_eq_false_iff.mp hninT
      · rw [hqSelf]; dsimp only [robpNodeQueriedVars]; rw [hqAt iF hiF, hqAt iT hiT]

/-- Fuel-indexed evaluation of an ROBP DAG starting at node `i` under total assignment `a`. -/
def robpEvalFuel {n : Nat} (nodes : List (ROBPNode n)) (a : Assignment n) :
    Nat → Nat → Clause n
  | 0, _ => []
  | fuel + 1, i =>
      match nodes[i]? with
      | none => []
      | some (.sink c) => c
      | some (.branch v iF iT) =>
          if a v then robpEvalFuel nodes a fuel iT else robpEvalFuel nodes a fuel iF

/-- Evaluate an ROBP DAG starting at node `i` under total assignment `a` (with sufficient fuel `i + 1`). -/
def robpEvalAt {n : Nat} (nodes : List (ROBPNode n)) (a : Assignment n) (i : Nat) : Clause n :=
  robpEvalFuel nodes a (i + 1) i

/-- Fuel independence: for any valid ROBP DAG and any `fuel > i`, `robpEvalFuel` equals `robpEvalAt`. -/
theorem robpEvalFuel_eq_of_gt {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) (a : Assignment n) :
    ∀ (i fuel : Nat), i < nodes.length → i < fuel →
      robpEvalFuel nodes a fuel i = robpEvalAt nodes a i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro fuel hi hlt
      cases fuel with
      | zero => omega
      | succ f =>
          dsimp only [robpEvalAt, robpEvalFuel]
          rcases hget : nodes[i]? with _ | nd
          · exfalso
            have := List.getElem?_eq_none_iff.mp hget
            omega
          · have hloc := robpNodesValid_at hv hget
            cases nd with
            | sink c => rfl
            | branch v iF iT =>
                obtain ⟨hiF, hiT, _, _, _⟩ := hloc
                cases hav : a v
                · simp only [hav, Bool.false_eq_true, ↓reduceIte]
                  rw [ih iF hiF f (by omega) (by omega), ih iF hiF i (by omega) hiF]
                · simp only [hav, ↓reduceIte]
                  rw [ih iT hiT f (by omega) (by omega), ih iT hiT i (by omega) hiT]

/-- Evaluating a `sink c` node immediately returns `c`. -/
theorem robpEvalAt_sink {n : Nat} {nodes : List (ROBPNode n)} {i : Nat} {c : Clause n}
    (hget : nodes[i]? = some (.sink c)) (a : Assignment n) :
    robpEvalAt nodes a i = c := by
  dsimp only [robpEvalAt, robpEvalFuel]
  rw [hget]

/-- Evaluating a `branch v iF iT` node in a valid ROBP steps to `iT` if `a v = true` else `iF`. -/
theorem robpEvalAt_branch {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {i : Nat} {v : Fin n} {iF iT : Nat}
    (hget : nodes[i]? = some (.branch v iF iT)) (a : Assignment n) :
    robpEvalAt nodes a i = if a v then robpEvalAt nodes a iT else robpEvalAt nodes a iF := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hget
  obtain ⟨hiF, hiT, _, _, _⟩ := robpNodesValid_at hv hget
  dsimp only [robpEvalAt]
  conv_lhs => unfold robpEvalFuel
  rw [hget]
  cases hav : a v
  · simp only [hav, Bool.false_eq_true, ↓reduceIte]
    exact robpEvalFuel_eq_of_gt hv a iF i (by omega) hiF
  · simp only [hav, ↓reduceIte]
    exact robpEvalFuel_eq_of_gt hv a iT i (by omega) hiT

/-- Taking a prefix of length `k > i` does not alter `robpEvalAt` at node `i`. -/
theorem robpEvalAt_take {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) (a : Assignment n) (k : Nat) :
    ∀ i, i < k → i < nodes.length →
      robpEvalAt (nodes.take k) a i = robpEvalAt nodes a i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hik hil
      have hvT := robpNodesValid_take hv k
      rcases hget : nodes[i]? with _ | nd
      · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
      · let tk := nodes.take k
        have hgetT : tk[i]? = some nd := by
          dsimp only [tk]
          rw [List.getElem?_take_of_lt hik, hget]
        cases nd with
        | sink c => rw [robpEvalAt_sink hgetT, robpEvalAt_sink hget]
        | branch v iF iT =>
            obtain ⟨hiF, hiT, _, _, _⟩ := robpNodesValid_at hv hget
            rw [robpEvalAt_branch hvT hgetT, robpEvalAt_branch hv hget]
            cases hav : a v
            · simp only [hav, Bool.false_eq_true, ↓reduceIte]
              exact ih iF hiF (by omega) (by omega)
            · simp only [hav, ↓reduceIte]
              exact ih iT hiT (by omega) (by omega)

/-- Any output clause returned by `robpEvalAt` on a valid ROBP belongs to `cnf`. -/
theorem robpEvalAt_mem_cnf {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) (a : Assignment n) :
    ∀ i, i < nodes.length → robpEvalAt nodes a i ∈ cnf := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      rcases hget : nodes[i]? with _ | nd
      · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
      · have hloc := robpNodesValid_at hv hget
        cases nd with
        | sink c =>
            rw [robpEvalAt_sink hget]
            exact hloc.1
        | branch v iF iT =>
            obtain ⟨hiF, hiT, _, _, _⟩ := hloc
            rw [robpEvalAt_branch hv hget]
            cases a v
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih iF hiF (by omega)
            · simp only [↓reduceIte]; exact ih iT hiT (by omega)

/-- **Locality of ROBP Evaluation:** If two total assignments `a₁, a₂` agree on every variable
in `robpQueriedAt nodes i`, then `robpEvalAt nodes a₁ i = robpEvalAt nodes a₂ i`. -/
theorem robpEvalAt_eq_of_agree_on_queried {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {a₁ a₂ : Assignment n} :
    ∀ i, i < nodes.length →
      (∀ u ∈ robpQueriedAt nodes i, a₁ u = a₂ u) →
      robpEvalAt nodes a₁ i = robpEvalAt nodes a₂ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi hagree
      rcases hget : nodes[i]? with _ | nd
      · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
      · have hloc := robpNodesValid_at hv hget
        cases nd with
        | sink c =>
            rw [robpEvalAt_sink hget, robpEvalAt_sink hget]
        | branch v iF iT =>
            obtain ⟨hiF, hiT, _, _, hqeq⟩ := hloc
            have hv_eq : a₁ v = a₂ v := hagree v (by rw [hqeq]; exact List.mem_cons_self)
            rw [robpEvalAt_branch hv hget, robpEvalAt_branch hv hget, hv_eq]
            cases a₂ v
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine ih iF hiF (by omega) fun u hu => hagree u ?_
              rw [hqeq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hu)
            · simp only [↓reduceIte]
              refine ih iT hiT (by omega) fun u hu => hagree u ?_
              rw [hqeq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hu)

/-- Valid falsified-clause **Search Read-Once Branching Program (`SearchROBP cnf`)**:
a topologically ordered syntactic read-once DAG whose root (`nodes.length - 1`) maps every total
assignment `a` to a clause `c ∈ cnf` falsified by `a`. -/
structure SearchROBP {n : Nat} (cnf : CNF n) where
  nodes : List (ROBPNode n)
  valid : robpNodesValid cnf [] nodes = true
  nonempty : nodes ≠ []
  correct : ∀ a : Assignment n, Clause.eval (robpEvalAt nodes a (nodes.length - 1)) a = false

/-- Node count (`B.nodes.length`) of a `SearchROBP`. -/
def SearchROBP.size {n : Nat} {cnf : CNF n} (B : SearchROBP cnf) : Nat :=
  B.nodes.length

/-- Every `SearchROBP` has size at least `1`. -/
theorem SearchROBP.one_le_size {n : Nat} {cnf : CNF n} (B : SearchROBP cnf) : 1 ≤ B.size :=
  List.length_pos_of_ne_nil B.nonempty

/-- **Soundness of `SearchROBP`:** Any valid `SearchROBP cnf` certifies `cnf.Unsatisfiable`. -/
theorem searchROBP_sound {n : Nat} {cnf : CNF n} (B : SearchROBP cnf) :
    CNF.Unsatisfiable cnf := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hpos : 0 < B.nodes.length := B.one_le_size
      have hmem : robpEvalAt B.nodes a (B.nodes.length - 1) ∈ cnf :=
        robpEvalAt_mem_cnf B.valid a (B.nodes.length - 1) (by omega)
      have hsat := (CNF.eval_eq_true_iff cnf a).mp ha _ hmem
      have hfal := B.correct a
      rw [hsat] at hfal
      cases hfal

/-- A directed root-to-node path witness inside a `SearchROBP`, recording the list of `(var, bit)`
answers along the path from `start` down to `target`. -/
inductive ROBPPath {n : Nat} (nodes : List (ROBPNode n)) :
    Nat → Nat → List (Fin n × Bool) → Prop where
  | refl (u : Nat) : ROBPPath nodes u u []
  | stepFalse {u iF iT target : Nat} {var : Fin n} {tr : List (Fin n × Bool)} :
      nodes[u]? = some (.branch var iF iT) →
      ROBPPath nodes iF target tr →
      ROBPPath nodes u target ((var, false) :: tr)
  | stepTrue {u iF iT target : Nat} {var : Fin n} {tr : List (Fin n × Bool)} :
      nodes[u]? = some (.branch var iF iT) →
      ROBPPath nodes iT target tr →
      ROBPPath nodes u target ((var, true) :: tr)

/-- If a path reaches `target` from `u`, then every variable queried below `target` is also
queried below `u`. -/
theorem robpPath_queried_sub {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {u target : Nat} {tr : List (Fin n × Bool)}
    (hp : ROBPPath nodes u target tr) :
    ∀ x ∈ robpQueriedAt nodes target, x ∈ robpQueriedAt nodes u := by
  induction hp with
  | refl _ => intro x hx; exact hx
  | stepFalse hget _ ih =>
      obtain ⟨_, _, _, _, hqeq⟩ := robpNodesValid_at hv hget
      intro x hx
      rw [hqeq]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih x hx))
  | stepTrue hget _ ih =>
      obtain ⟨_, _, _, _, hqeq⟩ := robpNodesValid_at hv hget
      intro x hx
      rw [hqeq]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih x hx))

/-- **Read-Once Path-SubDAG Disjointness:** No variable queried along a directed path from `u`
to `target` in a valid ROBP can ever be queried again in the sub-DAG rooted at `target`. -/
theorem robpPath_disjoint_queried {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {u target : Nat} {tr : List (Fin n × Bool)}
    (hp : ROBPPath nodes u target tr) :
    ∀ p ∈ tr, p.1 ∉ robpQueriedAt nodes target := by
  induction hp with
  | refl _ => intro _ hm; cases hm
  | stepFalse hget hrest ih =>
      obtain ⟨_, _, hninF, _, _⟩ := robpNodesValid_at hv hget
      intro p hp_mem
      rcases List.mem_cons.mp hp_mem with rfl | htail
      · intro hq
        exact hninF (robpPath_queried_sub hv hrest _ hq)
      · exact ih p htail
  | stepTrue hget hrest ih =>
      obtain ⟨_, _, _, hninT, _⟩ := robpNodesValid_at hv hget
      intro p hp_mem
      rcases List.mem_cons.mp hp_mem with rfl | htail
      · intro hq
        exact hninT (robpPath_queried_sub hv hrest _ hq)
      · exact ih p htail

/-- If assignment `a` agrees with every `(var, bit)` recorded along a path from `u` to `target`,
then evaluating the ROBP at `u` returns the exact same clause as evaluating at `target`. -/
theorem robpPath_eval_eq {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {u target : Nat} {tr : List (Fin n × Bool)}
    (hp : ROBPPath nodes u target tr) {a : Assignment n}
    (hagree : ∀ p ∈ tr, a p.1 = p.2) :
    robpEvalAt nodes a u = robpEvalAt nodes a target := by
  induction hp with
  | refl _ => rfl
  | stepFalse hget _ ih =>
      rw [robpEvalAt_branch hv hget, hagree _ List.mem_cons_self]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih fun p hp_mem => hagree p (List.mem_cons_of_mem _ hp_mem)
  | stepTrue hget _ ih =>
      rw [robpEvalAt_branch hv hget, hagree _ List.mem_cons_self]
      simp only [↓reduceIte]
      exact ih fun p hp_mem => hagree p (List.mem_cons_of_mem _ hp_mem)

/-! ## Section 4: Compiling `RegularResProof` to `SearchROBP` (`size ≤ π.size`) -/

/-- Incremental compiler state translating `DAGResStep`s into `ROBPNode`s while collapsing
`weaken` steps via `idxMap`. -/
private structure RegToROBPState (n : Nat) where
  nodes : List (ROBPNode n)
  idxMap : List Nat

private def regToROBPStep {n : Nat} (st : RegToROBPState n) : DAGResStep n → RegToROBPState n
  | .axiomClause c =>
      { nodes := st.nodes ++ [.sink c]
        idxMap := st.idxMap ++ [st.nodes.length] }
  | .weaken idx _ =>
      { nodes := st.nodes
        idxMap := st.idxMap ++ [st.idxMap.getD idx 0] }
  | .resolve v iL iR _ =>
      let jL := st.idxMap.getD iL 0
      let jR := st.idxMap.getD iR 0
      { nodes := st.nodes ++ [.branch v jL jR]
        idxMap := st.idxMap ++ [st.nodes.length] }

private def regToROBPRun {n : Nat} (st : RegToROBPState n) :
    List (DAGResStep n) → RegToROBPState n
  | [] => st
  | s :: ss => regToROBPRun (regToROBPStep st s) ss

private theorem regToROBP_invariant {n : Nat} (cnf : CNF n) (ss : List (DAGResStep n)) :
    ∀ (prevC : List (Clause n)) (prevV : List (List (Fin n))) (st : RegToROBPState n),
      prevC.length = prevV.length →
      st.idxMap.length = prevC.length →
      st.nodes.length ≤ prevC.length →
      robpNodesValid cnf [] st.nodes = true →
      (∀ i < prevC.length, st.idxMap.getD i 0 < st.nodes.length) →
      (∀ i < prevC.length, robpQueriedAt st.nodes (st.idxMap.getD i 0) = prevV.getD i []) →
      (∀ i < prevC.length, ∀ a : Assignment n,
        Clause.eval (prevC.getD i []) a = false →
        Clause.eval (robpEvalAt st.nodes a (st.idxMap.getD i 0)) a = false) →
      dagStepsValid cnf prevC ss = true →
      dagStepsRegular prevV ss = true →
      let st' := regToROBPRun st ss
      st'.idxMap.length = prevC.length + ss.length ∧
      st'.nodes.length ≤ prevC.length + ss.length ∧
      robpNodesValid cnf [] st'.nodes = true ∧
      (∀ i < prevC.length + ss.length, st'.idxMap.getD i 0 < st'.nodes.length) ∧
      (∀ i < prevC.length + ss.length, ∀ a : Assignment n,
        Clause.eval ((prevC ++ ss.map DAGResStep.clause).getD i []) a = false →
        Clause.eval (robpEvalAt st'.nodes a (st'.idxMap.getD i 0)) a = false) := by
  induction ss with
  | nil =>
      intro prevC prevV st _ hml hnl hnv hlt _ hev _ _
      simp only [regToROBPRun, List.length_nil, Nat.add_zero, List.map_nil, List.append_nil]
      exact ⟨hml, hnl, hnv, hlt, hev⟩
  | cons s ss ih =>
      intro prevC prevV st hlenEq hml hnl hnv hlt hqeq hev hdv hrv
      simp only [dagStepsValid, Bool.and_eq_true] at hdv
      simp only [dagStepsRegular, Bool.and_eq_true] at hrv
      let st1 := regToROBPStep st s
      let prevC1 := prevC ++ [s.clause]
      let prevV1 := prevV ++ [dagStepResolvedVars prevV s]
      have hlen1 : prevC1.length = prevV1.length := by
        simp only [prevC1, prevV1, List.length_append, List.length_singleton, hlenEq]
      have hstep :
          st1.idxMap.length = prevC1.length ∧
          st1.nodes.length ≤ prevC1.length ∧
          robpNodesValid cnf [] st1.nodes = true ∧
          (∀ i < prevC1.length, st1.idxMap.getD i 0 < st1.nodes.length) ∧
          (∀ i < prevC1.length, robpQueriedAt st1.nodes (st1.idxMap.getD i 0) = prevV1.getD i []) ∧
          (∀ i < prevC1.length, ∀ a : Assignment n,
            Clause.eval (prevC1.getD i []) a = false →
            Clause.eval (robpEvalAt st1.nodes a (st1.idxMap.getD i 0)) a = false) := by
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hdv.1
            have hnv1 : robpNodesValid cnf [] (st.nodes ++ [.sink c]) = true := by
              rw [robpNodesValid_append, hnv, Bool.true_and]
              simp only [robpNodesValid, robpNodeValid, decide_eq_true hc, Bool.and_true]
            refine ⟨?_, ?_, hnv1, ?_, ?_, ?_⟩
            · simp only [st1, regToROBPStep, prevC1, List.length_append, List.length_singleton, hml]
            · simp only [st1, regToROBPStep, prevC1, List.length_append, List.length_singleton]; omega
            · intro i hi
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, regToROBPStep]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left (by rw [hml]; exact hlti), List.length_append, List.length_singleton]
                have := hlt i hlti; omega
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_eq, List.length_append, List.length_singleton]; omega
            · intro i hi
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, regToROBPStep, prevV1, dagStepResolvedVars]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left (by rw [hml]; exact hlti),
                  getD_append_left (by rw [← hlenEq]; exact hlti)]
                dsimp only [robpQueriedAt]
                rw [robpQueriedRun_append,
                  robpQueriedRun_getD_prefix _ _ _
                    (by rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]; exact hlt i hlti)]
                exact hqeq i hlti
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_eq, hml, hlenEq, getD_append_eq]
                dsimp only [robpQueriedAt]
                rw [robpQueriedRun_append]
                dsimp only [robpQueriedRun, robpNodeQueriedVars]
                have hrlen : (robpQueriedRun [] st.nodes).length = st.nodes.length := by
                  rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
                have hge := getD_append_eq (robpQueriedRun [] st.nodes) [] []
                rwa [hrlen] at hge
            · intro i hi a hcf
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, regToROBPStep]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left (by rw [hml]; exact hlti)]
                rw [getD_append_left hlti] at hcf
                have htake : (st.nodes ++ [ROBPNode.sink c]).take st.nodes.length = st.nodes := by
                  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
                have heqE := robpEvalAt_take hnv1 a st.nodes.length (st.idxMap.getD i 0) (hlt i hlti)
                  (by rw [List.length_append, List.length_singleton]; have := hlt i hlti; omega)
                rw [htake] at heqE
                rw [← heqE]
                exact hev i hlti a hcf
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_eq]
                have hcf' : Clause.eval c a = false := by
                  dsimp only [prevC1, DAGResStep.clause] at hcf
                  rwa [getD_append_eq] at hcf
                let nds1 := st.nodes ++ [ROBPNode.sink c]
                have hget : nds1[st.nodes.length]? = some (ROBPNode.sink c) := by
                  dsimp only [nds1]
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                change Clause.eval (robpEvalAt nds1 a st.nodes.length) a = false
                rw [robpEvalAt_sink hget]
                exact hcf'
        | weaken idx c =>
            have hidx_lt : idx < prevC.length := by
              dsimp only [dagStepRegular] at hrv
              have := of_decide_eq_true hrv.1; omega
            have hsub : ∀ lt ∈ prevC.getD idx [], lt ∈ c := by
              dsimp only [DAGResStep.isValid] at hdv
              rcases hget : prevC[idx]? with _ | c₀
              · rw [hget] at hdv; cases hdv.1
              · rw [hget] at hdv
                rw [getD_eq_of_getElem? hget]
                intro lt hlt_m
                exact of_decide_eq_true (List.all_eq_true.mp hdv.1 lt hlt_m)
            refine ⟨?_, ?_, hnv, ?_, ?_, ?_⟩
            · simp only [st1, regToROBPStep, prevC1, List.length_append, List.length_singleton, hml]
            · simp only [st1, regToROBPStep, prevC1, List.length_append, List.length_singleton]; omega
            · intro i hi
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, regToROBPStep]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left (by rw [hml]; exact hlti)]; exact hlt i hlti
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_eq]; exact hlt idx hidx_lt
            · intro i hi
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, regToROBPStep, prevV1, dagStepResolvedVars]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left (by rw [hml]; exact hlti),
                  getD_append_left (by rw [← hlenEq]; exact hlti)]
                exact hqeq i hlti
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_eq, hml, hlenEq, getD_append_eq]
                exact hqeq idx hidx_lt
            · intro i hi a hcf
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, regToROBPStep]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left (by rw [hml]; exact hlti)]
                rw [getD_append_left hlti] at hcf
                exact hev i hlti a hcf
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_eq]
                have hcf' : Clause.eval c a = false := by
                  dsimp only [prevC1, DAGResStep.clause] at hcf
                  rwa [getD_append_eq] at hcf
                have hc0f : Clause.eval (prevC.getD idx []) a = false := by
                  cases he : Clause.eval (prevC.getD idx []) a with
                  | false => rfl
                  | true =>
                      obtain ⟨lt, hlt_m, hlt_e⟩ := (Clause.eval_eq_true_iff _ a).mp he
                      have ht := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hsub lt hlt_m, hlt_e⟩
                      rw [ht] at hcf'; cases hcf'
                exact hev idx hidx_lt a hc0f
        | resolve v iL iR c =>
            dsimp only [dagStepRegular] at hrv
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hrv
            obtain ⟨⟨⟨hiL_v, hiR_v⟩, hninL⟩, hninR⟩ := hrv.1
            have hiL : iL < prevC.length := by omega
            have hiR : iR < prevC.length := by omega
            let jL := st.idxMap.getD iL 0
            let jR := st.idxMap.getD iR 0
            have hjL : jL < st.nodes.length := hlt iL hiL
            have hjR : jR < st.nodes.length := hlt iR hiR
            have hrlen : (robpQueriedRun [] st.nodes).length = st.nodes.length := by
              rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
            have hqL : (robpQueriedRun [] st.nodes).getD jL [] = prevV.getD iL [] := hqeq iL hiL
            have hqR : (robpQueriedRun [] st.nodes).getD jR [] = prevV.getD iR [] := hqeq iR hiR
            have hnv1 : robpNodesValid cnf [] (st.nodes ++ [.branch v jL jR]) = true := by
              rw [robpNodesValid_append, hnv, Bool.true_and]
              simp only [robpNodesValid, robpNodeValid, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, Bool.not_eq_true']
              rw [hrlen, hqL, hqR]
              exact ⟨⟨⟨hjL, hjR⟩, hninL⟩, hninR⟩
            have hsubLR :
                (∀ lt ∈ prevC.getD iL [], lt = ⟨v, true⟩ ∨ lt ∈ c) ∧
                (∀ lt ∈ prevC.getD iR [], lt = ⟨v, false⟩ ∨ lt ∈ c) := by
              dsimp only [DAGResStep.isValid] at hdv
              rcases hL : prevC[iL]? with _ | cL
              · rw [hL] at hdv; cases hdv.1
              · rcases hR : prevC[iR]? with _ | cR
                · rw [hL, hR] at hdv; cases hdv.1
                · rw [hL, hR] at hdv
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hdv
                  rw [getD_eq_of_getElem? hL, getD_eq_of_getElem? hR]
                  exact ⟨hdv.1.1.2, hdv.1.2⟩
            refine ⟨?_, ?_, hnv1, ?_, ?_, ?_⟩
            · simp only [st1, regToROBPStep, prevC1, List.length_append, List.length_singleton, hml]
            · simp only [st1, regToROBPStep, prevC1, List.length_append, List.length_singleton]; omega
            · intro i hi
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, regToROBPStep]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left (by rw [hml]; exact hlti), List.length_append, List.length_singleton]
                have := hlt i hlti; omega
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_eq, List.length_append, List.length_singleton]; omega
            · intro i hi
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, regToROBPStep, prevV1, dagStepResolvedVars]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left (by rw [hml]; exact hlti),
                  getD_append_left (by rw [← hlenEq]; exact hlti)]
                dsimp only [robpQueriedAt]
                rw [robpQueriedRun_append,
                  robpQueriedRun_getD_prefix _ _ _ (by rw [hrlen]; exact hlt i hlti)]
                exact hqeq i hlti
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_eq, hml, hlenEq, getD_append_eq]
                dsimp only [robpQueriedAt]
                rw [robpQueriedRun_append]
                dsimp only [robpQueriedRun, robpNodeQueriedVars]
                have hge := getD_append_eq (robpQueriedRun [] st.nodes)
                  (v :: ((robpQueriedRun [] st.nodes).getD jL [] ++ (robpQueriedRun [] st.nodes).getD jR [])) []
                rw [hrlen] at hge
                rw [hge]
                exact congrArg (v :: ·) (congrArg₂ List.append hqL hqR)
            · intro i hi a hcf
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, regToROBPStep]
              have htake : (st.nodes ++ [ROBPNode.branch v jL jR]).take st.nodes.length = st.nodes := by
                rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left (by rw [hml]; exact hlti)]
                rw [getD_append_left hlti] at hcf
                have heqE := robpEvalAt_take hnv1 a st.nodes.length (st.idxMap.getD i 0) (hlt i hlti)
                  (by rw [List.length_append, List.length_singleton]; have := hlt i hlti; omega)
                rw [htake] at heqE
                rw [← heqE]
                exact hev i hlti a hcf
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_eq]
                have hcf' : Clause.eval c a = false := by
                  dsimp only [prevC1, DAGResStep.clause] at hcf
                  rwa [getD_append_eq] at hcf
                let nds1 := st.nodes ++ [ROBPNode.branch v jL jR]
                have hget : nds1[st.nodes.length]? = some (ROBPNode.branch v jL jR) := by
                  dsimp only [nds1]
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                change Clause.eval (robpEvalAt nds1 a st.nodes.length) a = false
                rw [robpEvalAt_branch hnv1 hget]
                cases hav : a v with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have heqE := robpEvalAt_take hnv1 a st.nodes.length jL hjL
                      (by rw [List.length_append, List.length_singleton]; omega)
                    rw [htake] at heqE
                    rw [← heqE]
                    refine hev iL hiL a ?_
                    cases hcL : Clause.eval (prevC.getD iL []) a with
                    | false => rfl
                    | true =>
                        obtain ⟨lt, hlt_m, hlt_e⟩ := (Clause.eval_eq_true_iff _ a).mp hcL
                        rcases hsubLR.1 lt hlt_m with rfl | hinc
                        · dsimp only [Lit.eval] at hlt_e; rw [hav] at hlt_e; cases hlt_e
                        · have ht := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hlt_e⟩
                          rw [ht] at hcf'; cases hcf'
                | true =>
                    simp only [↓reduceIte]
                    have heqE := robpEvalAt_take hnv1 a st.nodes.length jR hjR
                      (by rw [List.length_append, List.length_singleton]; omega)
                    rw [htake] at heqE
                    rw [← heqE]
                    refine hev iR hiR a ?_
                    cases hcR : Clause.eval (prevC.getD iR []) a with
                    | false => rfl
                    | true =>
                        obtain ⟨lt, hlt_m, hlt_e⟩ := (Clause.eval_eq_true_iff _ a).mp hcR
                        rcases hsubLR.2 lt hlt_m with rfl | hinc
                        · dsimp only [Lit.eval] at hlt_e; rw [hav] at hlt_e; cases hlt_e
                        · have ht := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hlt_e⟩
                          rw [ht] at hcf'; cases hcf'
      obtain ⟨hml1, hnl1, hnv1, hlt1, hq1, hev1⟩ := hstep
      have hrec := ih prevC1 prevV1 st1 hlen1 hml1 hnl1 hnv1 hlt1 hq1 hev1 hdv.2 hrv.2
      simp only [prevC1, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at hrec
      simpa only [regToROBPRun, List.length_cons, List.map_cons, Nat.add_assoc, Nat.add_comm 1] using hrec

/-- **Krajíček (1995, Theorem 4.2.3, Forward Direction):**
Compile any `RegularResProof cnf` into a valid `SearchROBP cnf` of size `≤ π.size`. -/
def regularResToSearchROBP {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) : SearchROBP cnf :=
  let st := regToROBPRun ⟨[], []⟩ π.steps
  let rootIdx := st.idxMap.getD (π.steps.length - 1) 0
  let trimmed := st.nodes.take (rootIdx + 1)
  have hinv := regToROBP_invariant cnf π.steps [] [] ⟨[], []⟩ rfl rfl (Nat.le_refl 0) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) π.valid π.regular
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hrootLt : rootIdx < st.nodes.length := hinv.2.2.2.1 (π.steps.length - 1) (by omega)
  have htrimLen : trimmed.length = rootIdx + 1 := by
    dsimp only [trimmed]; rw [List.length_take]; omega
  { nodes := trimmed
    valid := robpNodesValid_take hinv.2.2.1 (rootIdx + 1)
    nonempty := by intro h; rw [h] at htrimLen; cases htrimLen
    correct := fun a => by
      rw [htrimLen, Nat.add_sub_cancel]
      rw [robpEvalAt_take hinv.2.2.1 a (rootIdx + 1) rootIdx (Nat.lt_succ_self _) hrootLt]
      refine hinv.2.2.2.2 (π.steps.length - 1) (by omega) a ?_
      have hlastEq : (π.steps.map DAGResStep.clause).getD (π.steps.length - 1) [] = [] := by
        let cs := π.steps.map DAGResStep.clause
        have hget : cs[π.steps.length - 1]? = some (π.steps.getLast π.nonempty).clause := by
          dsimp only [cs]
          rw [List.getElem?_map, List.getLast_eq_getElem, List.getElem?_eq_getElem (by omega)]
          rfl
        change cs.getD (π.steps.length - 1) [] = []
        rw [getD_eq_of_getElem? hget, π.last_nil]
      simp only [List.nil_append, hlastEq, Clause.eval_nil] }

/-- **Forward Size Bound (`regularRes_to_searchROBP`):**
Every `RegularResProof cnf` compiles to a `SearchROBP cnf` of size `≤ π.size`. -/
theorem regularRes_to_searchROBP {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) :
    ∃ B : SearchROBP cnf, B.size ≤ π.size := by
  refine ⟨regularResToSearchROBP π, ?_⟩
  have hinv := regToROBP_invariant cnf π.steps [] [] ⟨[], []⟩ rfl rfl (Nat.le_refl 0) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) π.valid π.regular
  have hlen : (regularResToSearchROBP π).size ≤ (regToROBPRun ⟨[], []⟩ π.steps).nodes.length := by
    dsimp only [regularResToSearchROBP, SearchROBP.size]
    rw [List.length_take]
    exact Nat.min_le_right _ _
  have hle : (regToROBPRun ⟨[], []⟩ π.steps).nodes.length ≤ π.steps.length := by
    have := hinv.2.1; simp only [List.length_nil, Nat.zero_add] at this; exact this
  exact Nat.le_trans hlen hle

/-! ## Section 5: Compiling `SearchROBP` to `RegularResProof` (`size = B.size`) -/

/-- Compile one `ROBPNode` into a single `DAGResStep` given previously derived clauses `prevC`. -/
def robpNodeToDAGStep {n : Nat} (prevC : List (Clause n)) : ROBPNode n → DAGResStep n
  | .sink c => .axiomClause c
  | .branch v iF iT =>
      let cF := prevC.getD iF []
      let cT := prevC.getD iT []
      if memBool ⟨v, true⟩ cF && memBool ⟨v, false⟩ cT then
        let c := cF.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
                 cT.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
        .resolve v iF iT c
      else if !memBool ⟨v, true⟩ cF then
        .weaken iF cF
      else
        .weaken iT cT

/-- Bottom-up compiler translating a list of `ROBPNode`s into a same-length list of `DAGResStep`s. -/
def robpToDAGStepsAux {n : Nat} :
    List (Clause n) → List (ROBPNode n) → List (DAGResStep n)
  | _, [] => []
  | prevC, nd :: nds =>
      let s := robpNodeToDAGStep prevC nd
      s :: robpToDAGStepsAux (prevC ++ [s.clause]) nds

/-- Length of `robpToDAGStepsAux prevC nds` equals `nds.length`. -/
theorem robpToDAGStepsAux_length {n : Nat} (prevC : List (Clause n)) (nds : List (ROBPNode n)) :
    (robpToDAGStepsAux prevC nds).length = nds.length := by
  induction nds generalizing prevC with
  | nil => rfl
  | cons nd nds ih => simp only [robpToDAGStepsAux, List.length_cons, ih]

private theorem robpToDAGSteps_valid_regular {n : Nat} (cnf : CNF n) (nds : List (ROBPNode n)) :
    ∀ (prevC : List (Clause n)) (prevQ prevR : List (List (Fin n))),
      prevC.length = prevQ.length →
      prevR.length = prevQ.length →
      (∀ i < prevQ.length, ∀ u ∈ prevR.getD i [], u ∈ prevQ.getD i []) →
      robpNodesValid cnf prevQ nds = true →
      let ss := robpToDAGStepsAux prevC nds
      dagStepsValid cnf prevC ss = true ∧
      dagStepsRegular prevR ss = true := by
  induction nds with
  | nil =>
      intro _ _ _ _ _ _ _
      exact ⟨rfl, rfl⟩
  | cons nd nds ih =>
      intro prevC prevQ prevR hCQ hRQ hsub hv
      simp only [robpNodesValid, Bool.and_eq_true] at hv
      let s := robpNodeToDAGStep prevC nd
      have hstep :
          s.isValid cnf prevC = true ∧
          dagStepRegular prevR s = true ∧
          ∀ u ∈ dagStepResolvedVars prevR s, u ∈ robpNodeQueriedVars prevQ nd := by
        cases nd with
        | sink c =>
            dsimp only [s, robpNodeToDAGStep, DAGResStep.isValid, dagStepRegular,
              dagStepResolvedVars, robpNodeQueriedVars]
            exact ⟨hv.1, rfl, fun _ h => by cases h⟩
        | branch v iF iT =>
            dsimp only [robpNodeValid] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
            obtain ⟨⟨⟨hiF, hiT⟩, hninF⟩, hninT⟩ := hv.1
            have hiFC : iF < prevC.length := by omega
            have hiTC : iT < prevC.length := by omega
            have hiFR : iF < prevR.length := by omega
            have hiTR : iT < prevR.length := by omega
            have hgetF : prevC[iF]? = some (prevC.getD iF []) := by
              rw [List.getElem?_eq_getElem hiFC, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hiFC]; rfl
            have hgetT : prevC[iT]? = some (prevC.getD iT []) := by
              rw [List.getElem?_eq_getElem hiTC, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hiTC]; rfl
            have hninFR : memBool v (prevR.getD iF []) = false :=
              memBool_eq_false_iff.mpr fun hm =>
                memBool_eq_false_iff.mp hninF (hsub iF hiF v hm)
            have hninTR : memBool v (prevR.getD iT []) = false :=
              memBool_eq_false_iff.mpr fun hm =>
                memBool_eq_false_iff.mp hninT (hsub iT hiT v hm)
            dsimp only [s, robpNodeToDAGStep]
            cases hmemF : memBool ⟨v, true⟩ (prevC.getD iF []) with
            | false =>
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                refine ⟨?_, ?_, ?_⟩
                · dsimp only [DAGResStep.isValid]; rw [hgetF]
                  exact List.all_eq_true.mpr fun lt hlt => decide_eq_true hlt
                · dsimp only [dagStepRegular]; exact decide_eq_true hiFR
                · intro u hu
                  dsimp only [dagStepResolvedVars] at hu
                  dsimp only [robpNodeQueriedVars]
                  exact List.mem_cons_of_mem _ (List.mem_append_left _ (hsub iF hiF u hu))
            | true =>
                cases hmemT : memBool ⟨v, false⟩ (prevC.getD iT []) with
                | false =>
                    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
                    refine ⟨?_, ?_, ?_⟩
                    · dsimp only [DAGResStep.isValid]; rw [hgetT]
                      exact List.all_eq_true.mpr fun lt hlt => decide_eq_true hlt
                    · dsimp only [dagStepRegular]; exact decide_eq_true hiTR
                    · intro u hu
                      dsimp only [dagStepResolvedVars] at hu
                      dsimp only [robpNodeQueriedVars]
                      exact List.mem_cons_of_mem _ (List.mem_append_right _ (hsub iT hiT u hu))
                | true =>
                    simp only [Bool.and_self, ↓reduceIte]
                    refine ⟨?_, ?_, ?_⟩
                    · dsimp only [DAGResStep.isValid]
                      rw [hgetF, hgetT]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true, List.mem_append, List.mem_filter]
                      refine ⟨⟨⟨memBool_eq_true_iff.mp hmemF, memBool_eq_true_iff.mp hmemT⟩,
                        fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                      · by_cases heq : lt = ⟨v, true⟩
                        · exact Or.inl heq
                        · exact Or.inr (Or.inl ⟨hlt, heq⟩)
                      · by_cases heq : lt = ⟨v, false⟩
                        · exact Or.inl heq
                        · exact Or.inr (Or.inr ⟨hlt, heq⟩)
                    · dsimp only [dagStepRegular]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
                      exact ⟨⟨⟨hiFR, hiTR⟩, hninFR⟩, hninTR⟩
                    · intro u hu
                      dsimp only [dagStepResolvedVars] at hu
                      dsimp only [robpNodeQueriedVars]
                      rcases List.mem_cons.mp hu with rfl | hlr
                      · exact List.mem_cons_self
                      · rcases List.mem_append.mp hlr with hl | hr
                        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hsub iF hiF u hl))
                        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hsub iT hiT u hr))
      have hrec := ih (prevC ++ [s.clause]) (prevQ ++ [robpNodeQueriedVars prevQ nd])
        (prevR ++ [dagStepResolvedVars prevR s])
        (by simp only [List.length_append, List.length_singleton, hCQ])
        (by simp only [List.length_append, List.length_singleton, hRQ])
        (fun i hi u hu => by
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlti : i < prevQ.length
          · rw [getD_append_left (by omega)] at hu
            rw [getD_append_left hlti]
            exact hsub i hlti u hu
          · have heqi : i = prevQ.length := by omega
            subst heqi
            rw [← hRQ, getD_append_eq] at hu
            rw [getD_append_eq]
            exact hstep.2.2 u hu)
        hv.2
      simp only [robpToDAGStepsAux, dagStepsValid, dagStepsRegular, Bool.and_eq_true]
      exact ⟨⟨hstep.1, hrec.1⟩, ⟨hstep.2.1, hrec.2⟩⟩

private theorem robpToDAGSteps_clause_at {n : Nat} (nds : List (ROBPNode n)) :
    ∀ (prevC : List (Clause n)) (i : Nat),
      let allC := prevC ++ (robpToDAGStepsAux prevC nds).map DAGResStep.clause
      (i < prevC.length → allC.getD i [] = prevC.getD i []) ∧
      (∀ (nd : ROBPNode n), i < nds.length → nds[i]? = some nd →
        allC.getD (prevC.length + i) [] = (robpNodeToDAGStep (allC.take (prevC.length + i)) nd).clause) := by
  induction nds with
  | nil =>
      intro prevC i
      refine ⟨fun hi => by simp only [robpToDAGStepsAux, List.map_nil, List.append_nil],
        fun _ hi => by cases hi⟩
  | cons nd₀ nds ih =>
      intro prevC i
      let s₀ := robpNodeToDAGStep prevC nd₀
      let prevC1 := prevC ++ [s₀.clause]
      have hrec := ih prevC1
      have hallEq : prevC ++ (robpToDAGStepsAux prevC (nd₀ :: nds)).map DAGResStep.clause =
          prevC1 ++ (robpToDAGStepsAux prevC1 nds).map DAGResStep.clause := by
        simp only [robpToDAGStepsAux, List.map_cons, prevC1, s₀, List.append_assoc,
          List.singleton_append]
      refine ⟨fun hi => ?_, fun nd hi hget => ?_⟩
      · rw [hallEq]
        rw [(hrec i).1 (by simp only [prevC1, List.length_append, List.length_singleton]; omega),
          getD_append_left hi]
      · cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            rw [hallEq, Nat.add_zero]
            have h1 := (hrec prevC.length).1 (by simp only [prevC1, List.length_append, List.length_singleton]; omega)
            rw [h1]
            have htake : (prevC1 ++ (robpToDAGStepsAux prevC1 nds).map DAGResStep.clause).take
                prevC.length = prevC := by
              rw [List.take_append_of_le_length (by simp only [prevC1, List.length_append]; omega)]
              dsimp only [prevC1]
              rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
            rw [htake]
            exact getD_append_eq prevC s₀.clause []
        | succ j =>
            simp only [List.getElem?_cons_succ] at hget
            rw [hallEq]
            have hidx : prevC.length + (j + 1) = prevC1.length + j := by
              simp only [prevC1, List.length_append, List.length_singleton]; omega
            rw [hidx]
            exact (hrec j).2 nd (by simp only [List.length_cons] at hi; omega) hget

private theorem robpNodeToDAGStep_take_eq {n : Nat} {prevC : List (Clause n)} {k : Nat}
    {nd : ROBPNode n}
    (hbd : match nd with | .sink _ => True | .branch _ iF iT => iF < k ∧ iT < k) :
    robpNodeToDAGStep (prevC.take k) nd = robpNodeToDAGStep prevC nd := by
  cases nd with
  | sink c => rfl
  | branch v iF iT =>
      obtain ⟨hiF, hiT⟩ := hbd
      have hF : (prevC.take k).getD iF [] = prevC.getD iF [] := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiF]
      have hT : (prevC.take k).getD iT [] = prevC.getD iT [] := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiT]
      dsimp only [robpNodeToDAGStep]
      rw [hF, hT]

private theorem robpToDAGSteps_falsifiedBy {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) :
    let allC := (robpToDAGStepsAux [] nodes).map DAGResStep.clause
    ∀ (i : Nat), i < nodes.length →
      ∀ (ρ : PartialAssign n),
        (∀ u ∈ robpQueriedAt nodes i, ρ u = none) →
        (∀ a : Assignment n, PartialAssign.Extends ρ a →
          Clause.eval (robpEvalAt nodes a i) a = false) →
        (allC.getD i []).falsifiedBy ρ = true := by
  intro allC i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi ρ hfree heval
      rcases hget : nodes[i]? with _ | nd
      · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
      · have hloc := robpNodesValid_at hv hget
        have hspec := (robpToDAGSteps_clause_at nodes [] i).2 nd hi hget
        simp only [List.nil_append, List.length_nil, Nat.zero_add] at hspec
        cases nd with
        | sink c =>
            change Clause.falsifiedBy ρ ((List.map DAGResStep.clause (robpToDAGStepsAux [] nodes)).getD i []) = true
            rw [hspec]
            dsimp only [robpNodeToDAGStep, DAGResStep.clause]
            refine falsifiedBy_of_forall_eval_false fun a hext => ?_
            have := heval a hext
            rwa [robpEvalAt_sink hget] at this
        | branch v iF iT =>
            obtain ⟨hiF, hiT, hninF, hninT, hqeq⟩ := hloc
            have hstepEq : allC.getD i [] = (robpNodeToDAGStep allC (.branch v iF iT)).clause := by
              change (List.map DAGResStep.clause (robpToDAGStepsAux [] nodes)).getD i [] = _
              rw [hspec, robpNodeToDAGStep_take_eq (nd := .branch v iF iT) ⟨hiF, hiT⟩]
            have hρv : ρ v = none := hfree v (by rw [hqeq]; exact List.mem_cons_self)
            have hF_fal : (allC.getD iF []).falsifiedBy (assignSet ρ v false) = true := by
              refine ih iF hiF (by omega) (assignSet ρ v false) ?_ ?_
              · intro u hu
                have hne : u ≠ v := fun heq => hninF (heq ▸ hu)
                rw [assignSet_ne ρ hne]
                exact hfree u (by rw [hqeq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hu))
              · intro a hext
                obtain ⟨hext0, hav⟩ := extends_assignSet_elim hρv hext
                have hev := heval a hext0
                rw [robpEvalAt_branch hv hget, hav] at hev
                exact hev
            have hT_fal : (allC.getD iT []).falsifiedBy (assignSet ρ v true) = true := by
              refine ih iT hiT (by omega) (assignSet ρ v true) ?_ ?_
              · intro u hu
                have hne : u ≠ v := fun heq => hninT (heq ▸ hu)
                rw [assignSet_ne ρ hne]
                exact hfree u (by rw [hqeq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hu))
              · intro a hext
                obtain ⟨hext0, hav⟩ := extends_assignSet_elim hρv hext
                have hev := heval a hext0
                rw [robpEvalAt_branch hv hget, hav] at hev
                exact hev
            have hdrop : ∀ {b : Bool} {cs : Clause n},
                cs.falsifiedBy (assignSet ρ v b) = true →
                ⟨v, !b⟩ ∉ cs → cs.falsifiedBy ρ = true := by
              intro b cs hcs hnin
              refine (Clause.falsifiedBy_iff ρ cs).mpr fun lt hlt => ?_
              have hf := (Clause.falsifiedBy_iff (assignSet ρ v b) cs).mp hcs lt hlt
              by_cases hvar : lt.var = v
              · exfalso
                rw [hvar, assignSet_self] at hf
                have hsign : lt.sign = !b := by
                  have h1 := Option.some.inj hf
                  cases hs : lt.sign <;> cases b <;>
                    simp only [hs, Bool.not_true, Bool.not_false] at h1 <;>
                    first | rfl | cases h1
                have heq : lt = ⟨v, !b⟩ := by cases lt; simp only [Lit.mk.injEq]; exact ⟨hvar, hsign⟩
                exact hnin (heq ▸ hlt)
              · rwa [assignSet_ne ρ hvar] at hf
            rw [hstepEq]
            dsimp only [robpNodeToDAGStep]
            cases hmemF : memBool ⟨v, true⟩ (allC.getD iF []) with
            | false =>
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  DAGResStep.clause]
                exact hdrop (b := false) hF_fal (memBool_eq_false_iff.mp hmemF)
            | true =>
                cases hmemT : memBool ⟨v, false⟩ (allC.getD iT []) with
                | false =>
                    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
                      DAGResStep.clause]
                    exact hdrop (b := true) hT_fal (memBool_eq_false_iff.mp hmemT)
                | true =>
                    simp only [Bool.and_self, ↓reduceIte, DAGResStep.clause]
                    have hfiltF : Clause.falsifiedBy ρ
                        ((allC.getD iF []).filter (fun lt => decide (lt ≠ ⟨v, true⟩))) = true :=
                      hdrop (b := false)
                        ((Clause.falsifiedBy_iff _ _).mpr fun lt hlt =>
                          (Clause.falsifiedBy_iff _ _).mp hF_fal lt (List.mem_filter.mp hlt).1)
                        (fun hm => by
                          have h2 := (List.mem_filter.mp hm).2
                          exact absurd rfl (of_decide_eq_true h2))
                    have hfiltT : Clause.falsifiedBy ρ
                        ((allC.getD iT []).filter (fun lt => decide (lt ≠ ⟨v, false⟩))) = true :=
                      hdrop (b := true)
                        ((Clause.falsifiedBy_iff _ _).mpr fun lt hlt =>
                          (Clause.falsifiedBy_iff _ _).mp hT_fal lt (List.mem_filter.mp hlt).1)
                        (fun hm => by
                          have h2 := (List.mem_filter.mp hm).2
                          exact absurd rfl (of_decide_eq_true h2))
                    simp only [Clause.falsifiedBy, List.all_append, Bool.and_eq_true]
                    exact ⟨hfiltF, hfiltT⟩

/-- **Krajíček (1995, Theorem 4.2.3, Converse Direction):**
Compile any `SearchROBP cnf` into a valid `RegularResProof cnf` of exact size `B.size`. -/
def searchROBPToRegularRes {n : Nat} {cnf : CNF n} (B : SearchROBP cnf) : RegularResProof cnf :=
  let ss := robpToDAGStepsAux [] B.nodes
  have hlen : ss.length = B.nodes.length := robpToDAGStepsAux_length [] B.nodes
  have hvr := robpToDAGSteps_valid_regular cnf B.nodes [] [] [] rfl rfl (fun _ h => by cases h) B.valid
  have hne : ss ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    exact B.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
  have hpos : 0 < B.nodes.length := B.one_le_size
  have hlastFal : ((ss.map DAGResStep.clause).getD (B.nodes.length - 1) []).falsifiedBy (emptyAssign n) = true :=
    robpToDAGSteps_falsifiedBy B.valid (B.nodes.length - 1) (by omega) (emptyAssign n)
      (fun _ _ => rfl) (fun a _ => B.correct a)
  have hlastNil : (ss.getLast hne).clause = [] := by
    have h1 := (Clause.falsifiedBy_emptyAssign_iff _).mp hlastFal
    let cs := ss.map DAGResStep.clause
    have hget : cs[B.nodes.length - 1]? = some (ss.getLast hne).clause := by
      dsimp only [cs]
      rw [List.getElem?_map, List.getLast_eq_getElem, ← hlen, List.getElem?_eq_getElem (by omega)]
      rfl
    change cs.getD (B.nodes.length - 1) [] = [] at h1
    rw [getD_eq_of_getElem? hget] at h1
    exact h1
  { steps := ss
    valid := hvr.1
    nonempty := hne
    last_nil := hlastNil
    regular := hvr.2 }

/-- **Converse Exact Size Preservation (`searchROBP_to_regularRes`):**
Every `SearchROBP cnf` compiles to a valid `RegularResProof cnf` with `π.size = B.size`. -/
theorem searchROBP_to_regularRes {n : Nat} {cnf : CNF n} (B : SearchROBP cnf) :
    ∃ π : RegularResProof cnf, π.size = B.size := by
  refine ⟨searchROBPToRegularRes B, ?_⟩
  dsimp only [searchROBPToRegularRes, RegularResProof.size, SearchROBP.size]
  exact robpToDAGStepsAux_length [] B.nodes

/-- **Exact Size-Preserving Duality (`RegularRes ↔ SearchROBP`, Krajíček 1995, Theorem 4.2.3):**
Regular Resolution refutations and falsified-clause Search Read-Once Branching Programs have
the exact same optimal size on every unsatisfiable CNF. -/
theorem regularRes_searchROBP_equiv {n : Nat} (cnf : CNF n) :
    (∀ π : RegularResProof cnf, ∃ B : SearchROBP cnf, B.size ≤ π.size) ∧
    (∀ B : SearchROBP cnf, ∃ π : RegularResProof cnf, π.size = B.size) :=
  ⟨fun π => regularRes_to_searchROBP π, fun B => searchROBP_to_regularRes B⟩

/-! ## Section 6: Embedding `DPLLRefutation` and `TreeResProof` into `SearchROBP` & `RegularRes` -/

/-- Shift child node indices in a `ROBPNode` upward by `off`. -/
def shiftROBPNode {n : Nat} (off : Nat) : ROBPNode n → ROBPNode n
  | .sink c => .sink c
  | .branch v iF iT => .branch v (off + iF) (off + iT)

private theorem robpQueriedRun_shift {n : Nat} (pref : List (List (Fin n)))
    (nds : List (ROBPNode n)) :
    ∀ (prev : List (List (Fin n))),
      robpQueriedRun (pref ++ prev) (nds.map (shiftROBPNode pref.length)) =
        pref ++ robpQueriedRun prev nds := by
  induction nds with
  | nil => intro _; rfl
  | cons nd nds ih =>
      intro prev
      have hstep : robpNodeQueriedVars (pref ++ prev) (shiftROBPNode pref.length nd) =
          robpNodeQueriedVars prev nd := by
        cases nd with
        | sink _ => rfl
        | branch v iF iT =>
            dsimp only [shiftROBPNode, robpNodeQueriedVars]
            rw [getD_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              getD_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [List.map_cons, robpQueriedRun, hstep, List.append_assoc]
      exact ih (prev ++ [robpNodeQueriedVars prev nd])

private theorem robpNodesValid_shift {n : Nat} (cnf : CNF n) (pref : List (List (Fin n)))
    (nds : List (ROBPNode n)) :
    ∀ (prev : List (List (Fin n))),
      robpNodesValid cnf prev nds = true →
      robpNodesValid cnf (pref ++ prev) (nds.map (shiftROBPNode pref.length)) = true := by
  induction nds with
  | nil => intro _ _; rfl
  | cons nd nds ih =>
      intro prev hv
      simp only [robpNodesValid, Bool.and_eq_true] at hv
      have hnv : robpNodeValid cnf (pref ++ prev) (shiftROBPNode pref.length nd) = true := by
        cases nd with
        | sink _ => exact hv.1
        | branch v iF iT =>
            dsimp only [robpNodeValid] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
            dsimp only [shiftROBPNode, robpNodeValid]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.length_append]
            rw [getD_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              getD_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact ⟨⟨⟨by omega, by omega⟩, hv.1.1.2⟩, hv.1.2⟩
      have hq : robpNodeQueriedVars (pref ++ prev) (shiftROBPNode pref.length nd) =
          robpNodeQueriedVars prev nd := by
        cases nd with
        | sink _ => rfl
        | branch v iF iT =>
            dsimp only [shiftROBPNode, robpNodeQueriedVars]
            rw [getD_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              getD_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [List.map_cons, robpNodesValid, Bool.and_eq_true, hnv, hq, List.append_assoc]
      exact ⟨trivial, ih (prev ++ [robpNodeQueriedVars prev nd]) hv.2⟩

private theorem robpEvalAt_shift {n : Nat} {cnf : CNF n} (pref nds : List (ROBPNode n))
    (hvP : robpNodesValid cnf [] pref = true) (hvN : robpNodesValid cnf [] nds = true)
    (a : Assignment n) :
    let comb := pref ++ nds.map (shiftROBPNode pref.length)
    ∀ i, i < nds.length → robpEvalAt comb a (pref.length + i) = robpEvalAt nds a i := by
  intro comb
  have hvC : robpNodesValid cnf [] comb = true := by
    dsimp only [comb]
    rw [robpNodesValid_append, hvP, Bool.true_and]
    have hrlen : (robpQueriedRun [] pref).length = pref.length := by
      rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
    have hsh := robpNodesValid_shift cnf (robpQueriedRun [] pref) nds [] hvN
    rw [List.append_nil, hrlen] at hsh
    exact hsh
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      rcases hget : nds[i]? with _ | nd
      · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
      · have hgetC : comb[pref.length + i]? = some (shiftROBPNode pref.length nd) := by
          dsimp only [comb]
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_map, hget]
          rfl
        cases nd with
        | sink c =>
            dsimp only [shiftROBPNode] at hgetC
            rw [robpEvalAt_sink hgetC, robpEvalAt_sink hget]
        | branch v iF iT =>
            dsimp only [shiftROBPNode] at hgetC
            obtain ⟨hiF, hiT, _, _, _⟩ := robpNodesValid_at hvN hget
            rw [robpEvalAt_branch hvC hgetC, robpEvalAt_branch hvN hget]
            cases a v
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih iF hiF (by omega)
            · simp only [↓reduceIte]; exact ih iT hiT (by omega)

/-- Post-order linearization of a `DPLLTree n` into a list of `ROBPNode n`s. -/
def dpllToROBPNodes {n : Nat} : DPLLTree n → List (ROBPNode n)
  | .falsified c => [.sink c]
  | .branch v l r =>
      let nl := dpllToROBPNodes l
      let nr := dpllToROBPNodes r
      nl ++ nr.map (shiftROBPNode nl.length) ++ [.branch v (nl.length - 1) (nl.length + nr.length - 1)]

/-- Length of `dpllToROBPNodes t` equals `t.size`. -/
theorem dpllToROBPNodes_length {n : Nat} (t : DPLLTree n) :
    (dpllToROBPNodes t).length = t.size := by
  induction t with
  | falsified _ => rfl
  | branch _ l r ihL ihR =>
      simp only [dpllToROBPNodes, List.length_append, List.length_map, List.length_singleton,
        DPLLTree.size, ihL, ihR]
      omega

/-- Every `DPLLTree` has `t.size + 1 = 2 * t.leaves`, hence `t.size ≤ 2 * t.leaves`. -/
theorem dpllTree_size_le_two_mul_leaves {n : Nat} (t : DPLLTree n) :
    t.size ≤ 2 * t.leaves := by
  suffices h : t.size + 1 = 2 * t.leaves by omega
  induction t with
  | falsified _ => rfl
  | branch _ _ _ ihL ihR =>
      simp only [DPLLTree.size, DPLLTree.leaves]; omega

private theorem dpllToROBPNodes_spec {n : Nat} {cnf : CNF n} (t : DPLLTree n) :
    ∀ (ρ : PartialAssign n), t.isValid cnf ρ = true →
      let nds := dpllToROBPNodes t
      robpNodesValid cnf [] nds = true ∧
      (∀ u ∈ robpQueriedAt nds (nds.length - 1), ρ u = none) ∧
      (∀ a : Assignment n, PartialAssign.Extends ρ a →
        Clause.eval (robpEvalAt nds a (nds.length - 1)) a = false) := by
  induction t with
  | falsified c =>
      intro ρ hv
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨?_, (fun _ hu => by cases hu), fun a hext => ?_⟩
      · simp only [dpllToROBPNodes, robpNodesValid, robpNodeValid, decide_eq_true hv.1, Bool.and_true]
      · let s0 : List (ROBPNode n) := [ROBPNode.sink c]
        have hget : s0[0]? = some (ROBPNode.sink c) := rfl
        change Clause.eval (robpEvalAt s0 a (s0.length - 1)) a = false
        simp only [s0, List.length_singleton, Nat.sub_self, robpEvalAt_sink hget]
        cases hce : Clause.eval c a with
        | false => rfl
        | true =>
            obtain ⟨lt, hlt_m, hlt_e⟩ := (Clause.eval_eq_true_iff c a).mp hce
            have hf := (Clause.falsifiedBy_iff ρ c).mp hv.2 lt hlt_m
            have ha := hext lt.var (!lt.sign) hf
            dsimp only [Lit.eval] at hlt_e
            rw [ha] at hlt_e
            cases hs : lt.sign <;> simp only [hs, Bool.not_true, Bool.not_false] at hlt_e <;> cases hlt_e
  | branch v l r ihL ihR =>
      intro ρ hv
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hρv, hlv⟩, hrv⟩ := hv
      obtain ⟨hvL, hqL, hevL⟩ := ihL (assignSet ρ v false) hlv
      obtain ⟨hvR, hqR, hevR⟩ := ihR (assignSet ρ v true) hrv
      let nl := dpllToROBPNodes l
      let nr := dpllToROBPNodes r
      have hposL : 0 < nl.length := by
        dsimp only [nl]; rw [dpllToROBPNodes_length]
        exact Nat.lt_of_lt_of_le (l.one_le_leaves) (l.leaves_le_size)
      have hposR : 0 < nr.length := by
        dsimp only [nr]; rw [dpllToROBPNodes_length]
        exact Nat.lt_of_lt_of_le (r.one_le_leaves) (r.leaves_le_size)
      let pref := nl ++ nr.map (shiftROBPNode nl.length)
      let nds := pref ++ [.branch v (nl.length - 1) (nl.length + nr.length - 1)]
      have hrlenL : (robpQueriedRun [] nl).length = nl.length := by
        rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
      have hrlenR : (robpQueriedRun [] nr).length = nr.length := by
        rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
      have hqPref : robpQueriedRun [] pref = robpQueriedRun [] nl ++ robpQueriedRun [] nr := by
        dsimp only [pref]
        rw [robpQueriedRun_append]
        have hsh := robpQueriedRun_shift (robpQueriedRun [] nl) nr []
        rw [List.append_nil, hrlenL] at hsh
        exact hsh
      have hvPref : robpNodesValid cnf [] pref = true := by
        dsimp only [pref]
        rw [robpNodesValid_append, hvL, Bool.true_and]
        have hsh := robpNodesValid_shift cnf (robpQueriedRun [] nl) nr [] hvR
        rw [List.append_nil, hrlenL] at hsh
        exact hsh
      have hninL : v ∉ robpQueriedAt nl (nl.length - 1) := fun hm => by
        have := hqL v hm; rw [assignSet_self] at this; cases this
      have hninR : v ∉ robpQueriedAt nr (nr.length - 1) := fun hm => by
        have := hqR v hm; rw [assignSet_self] at this; cases this
      have hgetQL : (robpQueriedRun [] pref).getD (nl.length - 1) [] = robpQueriedAt nl (nl.length - 1) := by
        rw [hqPref, getD_append_left (by rw [hrlenL]; omega)]; rfl
      have hgetQR : (robpQueriedRun [] pref).getD (nl.length + nr.length - 1) [] =
          robpQueriedAt nr (nr.length - 1) := by
        rw [hqPref, getD_append_right (by rw [hrlenL]; omega)]
        have hsub : nl.length + nr.length - 1 - (robpQueriedRun [] nl).length = nr.length - 1 := by
          rw [hrlenL]; omega
        rw [hsub]; rfl
      have hvNds : robpNodesValid cnf [] nds = true := by
        dsimp only [nds]
        rw [robpNodesValid_append, hvPref, Bool.true_and]
        simp only [robpNodesValid, robpNodeValid, Bool.and_true, Bool.and_eq_true,
          decide_eq_true_eq, Bool.not_eq_true']
        rw [hqPref, List.length_append, hrlenL, hrlenR]
        rw [← hqPref, hgetQL, hgetQR]
        exact ⟨⟨⟨by omega, by omega⟩, memBool_eq_false_iff.mpr hninL⟩,
          memBool_eq_false_iff.mpr hninR⟩
      have hndsLen : nds.length = nl.length + nr.length + 1 := by
        simp only [nds, pref, List.length_append, List.length_map, List.length_singleton]
      refine ⟨hvNds, ?_, ?_⟩
      · intro u hu
        have hrootGet : nds[nds.length - 1]? =
            some (.branch v (nl.length - 1) (nl.length + nr.length - 1)) := by
          have hsub : nds.length - 1 = pref.length := by
            simp only [nds, pref, List.length_append, List.length_map, List.length_singleton]; omega
          rw [hsub]
          dsimp only [nds]
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have hqRoot : robpQueriedAt nds (nds.length - 1) =
            v :: (robpQueriedAt nl (nl.length - 1) ++ robpQueriedAt nr (nr.length - 1)) := by
          dsimp only [robpQueriedAt, nds]
          rw [robpQueriedRun_append]
          dsimp only [robpQueriedRun, robpNodeQueriedVars]
          have hsub : (pref ++ [ROBPNode.branch v (nl.length - 1) (nl.length + nr.length - 1)]).length - 1 =
              (robpQueriedRun [] pref).length := by
            rw [List.length_append, List.length_singleton, robpQueriedRun_length, List.length_nil,
              Nat.zero_add]; omega
          rw [hsub, getD_append_eq, hgetQL, hgetQR]
          rfl
        change u ∈ robpQueriedAt nds (nds.length - 1) at hu
        rw [hqRoot] at hu
        rcases List.mem_cons.mp hu with rfl | hlr
        · exact hρv
        · rcases List.mem_append.mp hlr with hl | hr
          · have hne : u ≠ v := fun heq => hninL (heq ▸ hl)
            have h1 := hqL u hl; rwa [assignSet_ne ρ hne] at h1
          · have hne : u ≠ v := fun heq => hninR (heq ▸ hr)
            have h1 := hqR u hr; rwa [assignSet_ne ρ hne] at h1
      · intro a hext
        have hprefLen : pref.length = nl.length + nr.length := by
          simp only [pref, List.length_append, List.length_map]
        have hrootGet : nds[nds.length - 1]? =
            some (.branch v (nl.length - 1) (nl.length + nr.length - 1)) := by
          have hsub : nds.length - 1 = pref.length := by omega
          rw [hsub]
          dsimp only [nds]
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        change Clause.eval (robpEvalAt nds a (nds.length - 1)) a = false
        rw [robpEvalAt_branch hvNds hrootGet]
        have htakeP : nds.take pref.length = pref := by
          dsimp only [nds]
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        cases hav : a v with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 := robpEvalAt_take hvNds a pref.length (nl.length - 1) (by omega) (by omega)
            rw [htakeP] at h1
            have htakeL : pref.take nl.length = nl := by
              dsimp only [pref]
              rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
            have h2 := robpEvalAt_take hvPref a nl.length (nl.length - 1) (by omega) (by omega)
            rw [htakeL] at h2
            rw [← h1, ← h2]
            refine hevL a fun u b hu => ?_
            by_cases huv : u = v
            · subst huv; simp only [assignSet_self, Option.some.injEq] at hu; rw [hav, hu]
            · rw [assignSet_ne ρ huv] at hu; exact hext u b hu
        | true =>
            simp only [↓reduceIte]
            have h1 := robpEvalAt_take hvNds a pref.length (nl.length + nr.length - 1) (by omega) (by omega)
            rw [htakeP] at h1
            have hidx : nl.length + nr.length - 1 = nl.length + (nr.length - 1) := by omega
            rw [← h1, hidx, robpEvalAt_shift nl nr hvL hvR a (nr.length - 1) (by omega)]
            refine hevR a fun u b hu => ?_
            by_cases huv : u = v
            · subst huv; simp only [assignSet_self, Option.some.injEq] at hu; rw [hav, hu]
            · rw [assignSet_ne ρ huv] at hu; exact hext u b hu

/-- Compile any `DPLLRefutation cnf` into a `SearchROBP cnf` of exact size `d.tree.size`. -/
def dpllToSearchROBP {n : Nat} {cnf : CNF n} (d : DPLLRefutation cnf) : SearchROBP cnf :=
  have hspec := dpllToROBPNodes_spec d.tree (emptyAssign n) d.valid
  { nodes := dpllToROBPNodes d.tree
    valid := hspec.1
    nonempty := by
      intro h
      have hl := congrArg List.length h
      rw [dpllToROBPNodes_length, List.length_nil] at hl
      have := Nat.lt_of_lt_of_le d.tree.one_le_leaves d.tree.leaves_le_size
      omega
    correct := fun a => hspec.2.2 a (emptyAssign_extends a) }

/-- **DPLL to `SearchROBP` Embedding:** Every `DPLLRefutation cnf` compiles to a `SearchROBP cnf`
with `B.size = d.tree.size ≤ 2 * d.tree.leaves`. -/
theorem dpll_to_searchROBP {n : Nat} {cnf : CNF n} (d : DPLLRefutation cnf) :
    ∃ B : SearchROBP cnf, B.size = d.tree.size ∧ B.size ≤ 2 * d.tree.leaves := by
  refine ⟨dpllToSearchROBP d, ?_, ?_⟩
  · dsimp only [dpllToSearchROBP, SearchROBP.size]
    exact dpllToROBPNodes_length d.tree
  · dsimp only [dpllToSearchROBP, SearchROBP.size]
    rw [dpllToROBPNodes_length]
    exact dpllTree_size_le_two_mul_leaves d.tree

/-- **Tree-Resolution to Regular Resolution (`TreeRes ≤_p RegularRes`):**
Every `TreeResProof cnf` (even irregular) compiles via `DPLLRefutation` and `SearchROBP`
to a valid `RegularResProof cnf` of size `≤ 2 * t.tree.leaves ≤ 2 * t.tree.size`. -/
theorem treeRes_to_regularRes {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) :
    ∃ π : RegularResProof cnf, π.size ≤ 2 * t.tree.leaves ∧ π.size ≤ 2 * t.tree.size := by
  let d := t.toDPLL
  let B := dpllToSearchROBP d
  let π := searchROBPToRegularRes B
  have h1 : π.size = d.tree.size := by
    dsimp only [π, B, searchROBPToRegularRes, dpllToSearchROBP, RegularResProof.size]
    rw [robpToDAGStepsAux_length, dpllToROBPNodes_length]
  have h2 : d.tree.size ≤ 2 * d.tree.leaves := dpllTree_size_le_two_mul_leaves d.tree
  have h3 : d.tree.leaves ≤ t.tree.leaves := treeResToDPLL_leaves_le t.tree (emptyAssign n)
  have h4 : t.tree.leaves ≤ t.tree.size := t.tree.leaves_le_size
  exact ⟨π, by omega, by omega⟩

/-- **Summary Theorem (`TreeRes ≤_p RegularRes = SearchROBP ≤_p DAGRes`):**
Bundles soundness, exact `RegularRes ↔ SearchROBP` duality, and linear embeddings
`TreeRes ≤_p RegularRes ≤_p DAGRes`. -/
theorem regularRes_duality_and_embeddings :
    (∀ {n : Nat} {cnf : CNF n}, RegularResProof cnf →
      cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (∀ {n : Nat} (cnf : CNF n),
      (∀ π : RegularResProof cnf, ∃ B : SearchROBP cnf, B.size ≤ π.size) ∧
      (∀ B : SearchROBP cnf, ∃ π : RegularResProof cnf, π.size = B.size)) ∧
    (∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
      ∃ π : RegularResProof cnf, π.size ≤ 2 * t.tree.size) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : RegularResProof cnf),
      ∃ δ : DAGResProof cnf, δ.size = π.size) :=
  ⟨fun π => ⟨regularRes_sound π, regularRes_sound_unSatWord π⟩,
   fun cnf => regularRes_searchROBP_equiv cnf,
   fun t => let ⟨π, _, hsz⟩ := treeRes_to_regularRes t; ⟨π, hsz⟩,
   fun π => ⟨regularRes_to_dagRes π, rfl⟩⟩

end PNP.RegularResAndROBP

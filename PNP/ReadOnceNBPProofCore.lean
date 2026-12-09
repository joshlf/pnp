/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OBDDProofSystemCore
import PNP.BussFregePHPPolyProof

/-!
# Read-Once Nondeterministic Branching Program (`1-NBP(∧)`) & Projection-Free `OBDD(∧, reorder)` Core

Formalizes the weakening-free, projection-free dynamic OBDD proof systems `OBDD(∧)` and
`OBDD(∧, reorder)` together with semantic read-once branching program systems `1-BP(∧)` and
`1-NBP(∧)` from Itsykson, Knop, Romashchenko, & Sokolov (2020, `doi:10.1017/jsl.2019.53`),
extending `PNP.OBDDProofSystemCore` without weakening (`w`) or existential projection (`∃`):

1. **Exact-Conjunction `OBDD(∧)` and `OBDD(∧, reorder)` (`OBDDConjExactProof`,
   `OBDDReorderConjProof`):**
   - Unlike weakening-enabled `OBDDConjProof` (`D₁ ∧ D₂ ⊨ D`), exact conjunction requires
     `obddEquivSameOrder` (`D = D₁ ∧ D₂`), and adjacent-swap reordering requires
     `checkAdjSwapEquiv` (`D' = D`).
   - Proves exact line-by-line clause-subset provenance (`evalOBDD L_k.obdd x = S_k.eval x`),
     constructive `O(n^2)` adjacent-swap transport (`reorderConjFamily_along_adjSwapChain`),
     size-preserving embeddings into `OBDDProofSystemCore`, and `CNFProofSystem` packaging.

2. **Syntactic Read-Once Branching Programs (`OneNBP`, `1-BP(∧)`, `1-NBP(∧)`):**
   - Topologically ordered DAGs over `falseSink`, `trueSink`, `branch var lo hi`, and
     `orNode iL iR` enforcing syntactic read-once branching (`WellFormedOneNBP`) and
     determinism predicate `OneNBP.isDet`.
   - Exact size-preserving compiler `obddToOneNBP` from `WellOrderedOBDD` to deterministic
     `OneNBP`, embeddings `OBDD(∧) ≤_p OBDD(∧, reorder) ≤_p 1-BP(∧) ≤_p 1-NBP(∧)`, and
     completeness of all four exact proof systems via `truthTableOBDD`.

3. **Path Decomposition, Rectangle Cover, & Extension-Axiom Invariance:**
   - Top-down accepting traces `OneNBPTrace` and prefixes `OneNBPPrefix`, proving path
     read-once `Nodup` and weight-threshold splitting (`splitTraceAtCount`).
   - `oneNBP_rectangle_cover_of_split`: splitting accepting traces at any node `mid` covers the
     bucket by a combinatorial rectangle `A_mid × B_mid ⊆ N^{-1}(true)` over disjoint variable sets.
   - `oneNBP_extension_invariance`: any `1-NBP(∧)` (hence `OBDD(∧, reorder)`) refutation of
     `F ∧ Ext` for any satisfiable extension axioms `Ext` projects every line `N` to a pair
     `(S_F, S_Ext)` preserving forced essential-block queries and `F`-satisfying rectangles.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.ReadOnceNBPProofCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (PSimulates cnfSize treeResSystem exp_dominates_poly)
open PNP.OptimalProofSystems (unSatWord)
open PNP.OBDDProofSystemCore

local macro "dcases " h:Lean.binderIdent " : " p:term : tactic =>
  `(tactic| refine if $h : $p then ?_ else ?_)

/-! ## Section 1: Exact-Conjunction `OBDD(∧)` and `OBDD(∧, reorder)` -/

/-- Inference step in weakening-free fixed-order `OBDD(∧)` (`OBDDConjExactProof`). -/
inductive OBDDConjExactStep (n : Nat) where
  | axiomClause (c : Clause n) (obdd : OBDD n)
  | conjEquiv (i j : Nat) (obdd : OBDD n)
  deriving DecidableEq, Repr

/-- Extract the derived `OBDD n` line of an `OBDDConjExactStep`. -/
def OBDDConjExactStep.obdd {n : Nat} : OBDDConjExactStep n → OBDD n
  | .axiomClause _ D => D
  | .conjEquiv _ _ D => D

/-- Polynomial-time step verifier for exact fixed-order `OBDD(∧)` without weakening. -/
def OBDDConjExactStep.isValid {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n)
    (prev : List (OBDD n)) : OBDDConjExactStep n → Bool
  | .axiomClause c D =>
      decide (c ∈ cnf) && WellOrderedOBDD π D &&
        obddEquivSameOrder π (clauseOBDD π c) D
  | .conjEquiv i j D =>
      match prev[i]?, prev[j]? with
      | some D₁, some D₂ =>
          WellOrderedOBDD π D && obddEquivSameOrder π (obddAnd π D₁ D₂) D
      | _, _ => false

/-- Sequential step verifier for weakening-free fixed-order `OBDD(∧)`. -/
def obddConjExactStepsValid {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n)
    (prev : List (OBDD n)) : List (OBDDConjExactStep n) → Bool
  | [] => true
  | s :: ss =>
      s.isValid π cnf prev && obddConjExactStepsValid π cnf (prev ++ [s.obdd]) ss

/-- Valid weakening-free fixed-order `OBDD(∧)` refutation of `cnf` ending in
`OBDD.falseConst n`. -/
structure OBDDConjExactProof {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) where
  steps : List (OBDDConjExactStep n)
  valid : obddConjExactStepsValid π cnf [] steps = true
  nonempty : steps ≠ []
  last_false : (steps.getLast nonempty).obdd = OBDD.falseConst n

/-- Total OBDD node count across all lines of an `OBDDConjExactProof`. -/
def OBDDConjExactProof.totalSize {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDConjExactProof π cnf) : Nat :=
  P.steps.foldl (fun acc s => acc + s.obdd.size) 0

/-- Number of proof lines in an `OBDDConjExactProof`. -/
def OBDDConjExactProof.lineCount {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDConjExactProof π cnf) : Nat :=
  P.steps.length

/-- Inference step in projection-free, weakening-free dynamic `OBDD(∧, reorder)`. -/
inductive OBDDReorderConjStep (n : Nat) where
  | axiomClause (ord : Equiv.Perm (Fin n)) (c : Clause n) (obdd : OBDD n)
  | conjEquiv (ord : Equiv.Perm (Fin n)) (i j : Nat) (obdd : OBDD n)
  | reorderAdj (i : Nat) (pos : Nat) (ord : Equiv.Perm (Fin n)) (obdd : OBDD n)

/-- Extract the derived `OrderedOBDD n` line of an `OBDDReorderConjStep`. -/
def OBDDReorderConjStep.line {n : Nat} : OBDDReorderConjStep n → OrderedOBDD n
  | .axiomClause ord _ D => ⟨ord, D⟩
  | .conjEquiv ord _ _ D => ⟨ord, D⟩
  | .reorderAdj _ _ ord D => ⟨ord, D⟩

/-- Extract the underlying `OBDD n` of an `OBDDReorderConjStep`. -/
def OBDDReorderConjStep.obdd {n : Nat} (s : OBDDReorderConjStep n) : OBDD n :=
  s.line.obdd

/-- Polynomial-time step verifier for `OBDD(∧, reorder)` enforcing exact conjunction
and adjacent-swap semantic equivalence without weakening or projection. -/
def OBDDReorderConjStep.isValid {n : Nat} (cnf : CNF n) (prev : List (OrderedOBDD n)) :
    OBDDReorderConjStep n → Bool
  | .axiomClause ord c D =>
      decide (c ∈ cnf) && WellOrderedOBDD ord D &&
        obddEquivSameOrder ord (clauseOBDD ord c) D
  | .conjEquiv ord i j D =>
      match prev[i]?, prev[j]? with
      | some L₁, some L₂ =>
          permEqBool L₁.ord ord && permEqBool L₂.ord ord &&
          WellOrderedOBDD ord D &&
          obddEquivSameOrder ord (obddAnd ord L₁.obdd L₂.obdd) D
      | _, _ => false
  | .reorderAdj i pos ord D =>
      if hpos : pos + 1 < n then
        match prev[i]? with
        | some L₁ =>
            permEqBool ord (swapAdjOrder L₁.ord pos hpos) &&
            WellOrderedOBDD ord D &&
            checkAdjSwapEquiv L₁.ord pos hpos L₁.obdd D
        | none => false
      else
        false

/-- Sequential step verifier for `OBDD(∧, reorder)`. -/
def obddReorderConjStepsValid {n : Nat} (cnf : CNF n) (prev : List (OrderedOBDD n)) :
    List (OBDDReorderConjStep n) → Bool
  | [] => true
  | s :: ss =>
      s.isValid cnf prev && obddReorderConjStepsValid cnf (prev ++ [s.line]) ss

/-- Valid `OBDD(∧, reorder)` refutation of `cnf` ending in `OBDD.falseConst n`. -/
structure OBDDReorderConjProof {n : Nat} (cnf : CNF n) where
  steps : List (OBDDReorderConjStep n)
  valid : obddReorderConjStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_false : (steps.getLast nonempty).obdd = OBDD.falseConst n

/-- Total OBDD node count across all lines of an `OBDDReorderConjProof`. -/
def OBDDReorderConjProof.totalSize {n : Nat} {cnf : CNF n}
    (P : OBDDReorderConjProof cnf) : Nat :=
  P.steps.foldl (fun acc s => acc + s.obdd.size) 0

/-- Number of proof lines in an `OBDDReorderConjProof`. -/
def OBDDReorderConjProof.lineCount {n : Nat} {cnf : CNF n}
    (P : OBDDReorderConjProof cnf) : Nat :=
  P.steps.length

/-- Lift an exact `OBDDConjExactStep` into weakening-enabled `OBDDConjStep`. -/
def OBDDConjExactStep.toOBDDConj {n : Nat} : OBDDConjExactStep n → OBDDConjStep n
  | .axiomClause c D => .axiomClause c D
  | .conjEquiv i j D => .conjImplies i j D

/-- Lift an exact `OBDDConjExactStep` under order `π` into `OBDDReorderConjStep`. -/
def OBDDConjExactStep.toReorderConj {n : Nat} (π : Equiv.Perm (Fin n)) :
    OBDDConjExactStep n → OBDDReorderConjStep n
  | .axiomClause c D => .axiomClause π c D
  | .conjEquiv i j D => .conjEquiv π i j D

/-- Lift an `OBDDReorderConjStep` into `OBDDReorderStep` (adding `w` and `∃`). -/
def OBDDReorderConjStep.toOBDDReorder {n : Nat} :
    OBDDReorderConjStep n → OBDDReorderStep n
  | .axiomClause ord c D => .axiomClause ord c D
  | .conjEquiv ord i j D => .conjImplies ord i j D
  | .reorderAdj i pos ord D => .reorderAdj i pos ord D

private theorem obddEquivSameOrder_imp_obddImplies {n : Nat} {π : Equiv.Perm (Fin n)}
    {D₁ D₂ : OBDD n} (h₁ : WellOrderedOBDD π D₁ = true) (h₂ : WellOrderedOBDD π D₂ = true)
    (heq : obddEquivSameOrder π D₁ D₂ = true) : obddImplies π D₁ D₂ = true := by
  rw [(obddImplies_iff h₁ h₂).2]
  intro x hx
  rw [← (obddEquivSameOrder_iff h₁ h₂).mp heq x, hx]

private theorem obddEquivSameOrder_and_imp_obddImpliesPair {n : Nat} {π : Equiv.Perm (Fin n)}
    {D₁ D₂ D : OBDD n} (h₁ : WellOrderedOBDD π D₁ = true) (h₂ : WellOrderedOBDD π D₂ = true)
    (hD : WellOrderedOBDD π D = true)
    (heq : obddEquivSameOrder π (obddAnd π D₁ D₂) D = true) :
    obddImpliesPair π D₁ D₂ D = true := by
  obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec h₁ h₂
  rw [(obddImpliesPair_iff h₁ h₂ hD).2]
  intro x hx₁ hx₂
  have h12 : evalOBDD (obddAnd π D₁ D₂) x = true := by
    rw [hand_ev x, hx₁, hx₂]; rfl
  rw [← (obddEquivSameOrder_iff hand_ord hD).mp heq x, h12]

private theorem obddConjExactStepsValid_toOBDDConj {n : Nat} (π : Equiv.Perm (Fin n))
    (cnf : CNF n) :
    ∀ (ss : List (OBDDConjExactStep n)) (prev : List (OBDD n)),
      (∀ D ∈ prev, WellOrderedOBDD π D = true) →
      obddConjExactStepsValid π cnf prev ss = true →
      obddConjStepsValid π cnf prev (ss.map OBDDConjExactStep.toOBDDConj) = true
  | [], _, _, _ => rfl
  | s :: ss, prev, hprev, hv => by
      simp only [obddConjExactStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, obddConjStepsValid, Bool.and_eq_true]
      have hord_s : WellOrderedOBDD π s.obdd = true := by
        cases s with
        | axiomClause c D =>
            simp only [OBDDConjExactStep.isValid, Bool.and_eq_true] at hv
            exact hv.1.1.2
        | conjEquiv i j D =>
            dsimp only [OBDDConjExactStep.isValid] at hv
            rcases hi : prev[i]? with _ | D₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev[j]? with _ | D₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv
                exact (Bool.and_eq_true _ _).mp hv.1 |>.1
      have h1 : s.toOBDDConj.isValid π cnf prev = true := by
        cases s with
        | axiomClause c D =>
            simp only [OBDDConjExactStep.isValid, Bool.and_eq_true] at hv
            simp only [OBDDConjExactStep.toOBDDConj, OBDDConjStep.isValid, Bool.and_eq_true]
            refine ⟨hv.1.1, obddEquivSameOrder_imp_obddImplies
              (wellOrdered_clauseOBDD π c) hv.1.1.2 hv.1.2⟩
        | conjEquiv i j D =>
            dsimp only [OBDDConjExactStep.isValid] at hv
            dsimp only [OBDDConjExactStep.toOBDDConj, OBDDConjStep.isValid]
            rcases hi : prev[i]? with _ | D₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev[j]? with _ | D₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv
                have h₁ := hprev D₁ (List.mem_of_getElem? hi)
                have h₂ := hprev D₂ (List.mem_of_getElem? hj)
                obtain ⟨hD, heq⟩ := Bool.and_eq_true _ _ |>.mp hv.1
                exact Bool.and_eq_true _ _ |>.mpr
                  ⟨hD, obddEquivSameOrder_and_imp_obddImpliesPair h₁ h₂ hD heq⟩
      have hobdd : s.toOBDDConj.obdd = s.obdd := by cases s <;> rfl
      rw [hobdd]
      refine ⟨h1, obddConjExactStepsValid_toOBDDConj π cnf ss (prev ++ [s.obdd]) ?_ hv.2⟩
      intro D hD
      rcases List.mem_append.mp hD with h | h
      · exact hprev D h
      · obtain rfl := List.mem_singleton.mp h; exact hord_s

/-- Exact size-preserving embedding of weakening-free `OBDD(∧)` into weakening-enabled
`OBDDConjProof` (`PNP.OBDDProofSystemCore`). -/
def obddConjExact_embeds_in_obddConj {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDConjExactProof π cnf) : OBDDConjProof π cnf where
  steps := P.steps.map OBDDConjExactStep.toOBDDConj
  valid := obddConjExactStepsValid_toOBDDConj π cnf P.steps [] (fun _ h => by cases h) P.valid
  nonempty := by intro h; exact P.nonempty (List.map_eq_nil_iff.mp h)
  last_false := by
    rw [List.getLast_map]
    have hobdd : (P.steps.getLast P.nonempty).toOBDDConj.obdd =
        (P.steps.getLast P.nonempty).obdd := by
      cases P.steps.getLast P.nonempty <;> rfl
    rw [hobdd, P.last_false]

/-- `obddConjExact_embeds_in_obddConj` preserves exact `totalSize` and `lineCount`. -/
@[simp] theorem obddConjExact_embeds_in_obddConj_size {n : Nat} {π : Equiv.Perm (Fin n)}
    {cnf : CNF n} (P : OBDDConjExactProof π cnf) :
    (obddConjExact_embeds_in_obddConj P).totalSize = P.totalSize ∧
    (obddConjExact_embeds_in_obddConj P).lineCount = P.lineCount := by
  refine ⟨?_, List.length_map _⟩
  dsimp only [OBDDConjProof.totalSize, OBDDConjExactProof.totalSize,
    obddConjExact_embeds_in_obddConj]
  rw [foldl_size_map]
  congr 1; funext acc s; cases s <;> rfl

private theorem obddConjExactStepsValid_toReorderConj {n : Nat} (π : Equiv.Perm (Fin n))
    (cnf : CNF n) :
    ∀ (ss : List (OBDDConjExactStep n)) (prev : List (OBDD n)),
      obddConjExactStepsValid π cnf prev ss = true →
      obddReorderConjStepsValid cnf (prev.map fun D => ⟨π, D⟩)
        (ss.map (OBDDConjExactStep.toReorderConj π)) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [obddConjExactStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, obddReorderConjStepsValid, Bool.and_eq_true]
      have h1 : (s.toReorderConj π).isValid cnf (prev.map fun D => ⟨π, D⟩) = true := by
        cases s with
        | axiomClause c D => exact hv.1
        | conjEquiv i j D =>
            dsimp only [OBDDConjExactStep.isValid] at hv
            dsimp only [OBDDConjExactStep.toReorderConj, OBDDReorderConjStep.isValid]
            simp only [List.getElem?_map]
            rcases hi : prev[i]? with _ | D₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev[j]? with _ | D₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv
                simp only [Option.map_some, (permEqBool_iff π π).mpr rfl, Bool.true_and]
                exact hv.1
      have hline : (s.toReorderConj π).line = ⟨π, s.obdd⟩ := by cases s <;> rfl
      rw [hline, ← List.map_singleton (f := fun D => (⟨π, D⟩ : OrderedOBDD n)),
        ← List.map_append]
      exact ⟨h1, obddConjExactStepsValid_toReorderConj π cnf ss _ hv.2⟩

/-- Exact size-preserving embedding of `OBDD(∧)` into `OBDD(∧, reorder)`. -/
def obddConjExact_embeds_in_obddReorderConj {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDConjExactProof π cnf) : OBDDReorderConjProof cnf where
  steps := P.steps.map (OBDDConjExactStep.toReorderConj π)
  valid := obddConjExactStepsValid_toReorderConj π cnf P.steps [] P.valid
  nonempty := by intro h; exact P.nonempty (List.map_eq_nil_iff.mp h)
  last_false := by
    rw [List.getLast_map]
    have hobdd : ((P.steps.getLast P.nonempty).toReorderConj π).obdd =
        (P.steps.getLast P.nonempty).obdd := by
      cases P.steps.getLast P.nonempty <;> rfl
    rw [hobdd, P.last_false]

/-- `obddConjExact_embeds_in_obddReorderConj` preserves exact `totalSize` and `lineCount`. -/
@[simp] theorem obddConjExact_embeds_in_obddReorderConj_size {n : Nat}
    {π : Equiv.Perm (Fin n)} {cnf : CNF n} (P : OBDDConjExactProof π cnf) :
    (obddConjExact_embeds_in_obddReorderConj P).totalSize = P.totalSize ∧
    (obddConjExact_embeds_in_obddReorderConj P).lineCount = P.lineCount := by
  refine ⟨?_, List.length_map _⟩
  dsimp only [OBDDReorderConjProof.totalSize, OBDDConjExactProof.totalSize,
    obddConjExact_embeds_in_obddReorderConj]
  rw [foldl_size_map]
  congr 1; funext acc s; cases s <;> rfl

private theorem obddReorderConjStepsValid_toOBDDReorder {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (OBDDReorderConjStep n)) (prev : List (OrderedOBDD n)),
      (∀ L ∈ prev, WellOrderedOBDD L.ord L.obdd = true) →
      obddReorderConjStepsValid cnf prev ss = true →
      obddReorderStepsValid cnf prev (ss.map OBDDReorderConjStep.toOBDDReorder) = true
  | [], _, _, _ => rfl
  | s :: ss, prev, hprev, hv => by
      simp only [obddReorderConjStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, obddReorderStepsValid, Bool.and_eq_true]
      have hord_s : WellOrderedOBDD s.line.ord s.line.obdd = true := by
        cases s with
        | axiomClause ord c D =>
            simp only [OBDDReorderConjStep.isValid, Bool.and_eq_true] at hv
            exact hv.1.1.2
        | conjEquiv ord i j D =>
            dsimp only [OBDDReorderConjStep.isValid] at hv
            rcases hi : prev[i]? with _ | L₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev[j]? with _ | L₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv
                simp only [Bool.and_eq_true] at hv
                exact hv.1.1.2
        | reorderAdj i pos ord D =>
            dsimp only [OBDDReorderConjStep.isValid] at hv
            dcases hpos : pos + 1 < n
            · simp only [hpos, ↓reduceDIte] at hv
              rcases hi : prev[i]? with _ | L₁
              · rw [hi] at hv; cases hv.1
              · rw [hi] at hv
                simp only [Bool.and_eq_true] at hv
                exact hv.1.1.2
            · simp only [hpos, ↓reduceDIte] at hv; cases hv.1
      have h1 : s.toOBDDReorder.isValid cnf prev = true := by
        cases s with
        | axiomClause ord c D =>
            simp only [OBDDReorderConjStep.isValid, Bool.and_eq_true] at hv
            simp only [OBDDReorderConjStep.toOBDDReorder, OBDDReorderStep.isValid,
              Bool.and_eq_true]
            exact ⟨hv.1.1, obddEquivSameOrder_imp_obddImplies
              (wellOrdered_clauseOBDD ord c) hv.1.1.2 hv.1.2⟩
        | conjEquiv ord i j D =>
            dsimp only [OBDDReorderConjStep.isValid] at hv
            dsimp only [OBDDReorderConjStep.toOBDDReorder, OBDDReorderStep.isValid]
            rcases hi : prev[i]? with _ | L₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev[j]? with _ | L₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv
                simp only [Bool.and_eq_true] at hv ⊢
                obtain ⟨⟨⟨hp₁, hp₂⟩, hD⟩, heq⟩ := hv.1
                have hL₁ := (permEqBool_iff _ _).mp hp₁ ▸ hprev L₁ (List.mem_of_getElem? hi)
                have hL₂ := (permEqBool_iff _ _).mp hp₂ ▸ hprev L₂ (List.mem_of_getElem? hj)
                exact ⟨⟨⟨hp₁, hp₂⟩, hD⟩,
                  obddEquivSameOrder_and_imp_obddImpliesPair hL₁ hL₂ hD heq⟩
        | reorderAdj i pos ord D => exact hv.1
      have hline : s.toOBDDReorder.line = s.line := by cases s <;> rfl
      rw [hline]
      refine ⟨h1, obddReorderConjStepsValid_toOBDDReorder cnf ss (prev ++ [s.line]) ?_ hv.2⟩
      intro L hL
      rcases List.mem_append.mp hL with h | h
      · exact hprev L h
      · obtain rfl := List.mem_singleton.mp h; exact hord_s

/-- Exact size-preserving embedding of projection-free `OBDD(∧, reorder)` into
`OBDDReorderProof` (`OBDD(∧, ∃, reorder)`). -/
def obddReorderConj_embeds_in_obddReorder {n : Nat} {cnf : CNF n}
    (P : OBDDReorderConjProof cnf) : OBDDReorderProof cnf where
  steps := P.steps.map OBDDReorderConjStep.toOBDDReorder
  valid := obddReorderConjStepsValid_toOBDDReorder cnf P.steps []
    (fun _ h => by cases h) P.valid
  nonempty := by intro h; exact P.nonempty (List.map_eq_nil_iff.mp h)
  last_false := by
    rw [List.getLast_map]
    have hobdd : (P.steps.getLast P.nonempty).toOBDDReorder.obdd =
        (P.steps.getLast P.nonempty).obdd := by
      cases P.steps.getLast P.nonempty <;> rfl
    rw [hobdd, P.last_false]

/-- `obddReorderConj_embeds_in_obddReorder` preserves exact `totalSize` and `lineCount`. -/
@[simp] theorem obddReorderConj_embeds_in_obddReorder_size {n : Nat} {cnf : CNF n}
    (P : OBDDReorderConjProof cnf) :
    (obddReorderConj_embeds_in_obddReorder P).totalSize = P.totalSize ∧
    (obddReorderConj_embeds_in_obddReorder P).lineCount = P.lineCount := by
  refine ⟨?_, List.length_map _⟩
  dsimp only [OBDDReorderProof.totalSize, OBDDReorderConjProof.totalSize,
    obddReorderConj_embeds_in_obddReorder]
  rw [foldl_size_map]
  congr 1; funext acc s; cases s <;> rfl

/-- **Unconditional Soundness of `OBDD(∧, reorder)` (`100%` `[propext, Quot.sound]`):**
Every valid `OBDDReorderConjProof cnf` certifies `cnf.Unsatisfiable`. -/
theorem obddReorderConj_sound {n : Nat} {cnf : CNF n} (P : OBDDReorderConjProof cnf) :
    cnf.Unsatisfiable :=
  obddReorder_sound (obddReorderConj_embeds_in_obddReorder P)

/-- **Unconditional Soundness of Exact Fixed-Order `OBDD(∧)` (`100%` `[propext, Quot.sound]`):**
Every valid `OBDDConjExactProof π cnf` certifies `cnf.Unsatisfiable`. -/
theorem obddConjExact_sound {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDConjExactProof π cnf) : cnf.Unsatisfiable :=
  obddConj_sound (obddConjExact_embeds_in_obddConj P)

/-- Canonical `CNFProofSystem` packaging of weakening-free fixed-order `OBDD(∧)`. -/
def obddConjExactSystem : CNFProofSystem where
  Proof cnf := OBDDConjExactProof (Equiv.refl _) cnf
  size P := P.totalSize
  sound P := obddConjExact_sound P

/-- Canonical `CNFProofSystem` packaging of projection-free, weakening-free `OBDD(∧, reorder)`. -/
def obddReorderConjSystem : CNFProofSystem where
  Proof cnf := OBDDReorderConjProof cnf
  size P := P.totalSize
  sound P := obddReorderConj_sound P

/-- Clause-subset provenance for a single `OBDDReorderConjStep`, given prior ancestor
clause lists `prev`. -/
def reorderConjStepClauses {n : Nat} (prev : List (CNF n)) :
    OBDDReorderConjStep n → CNF n
  | .axiomClause _ c _ => [c]
  | .conjEquiv _ i j _ => prev.getD i [] ++ prev.getD j []
  | .reorderAdj i _ _ _ => prev.getD i []

/-- Accumulate the ancestor clause subsets across a sequence of `OBDDReorderConjStep`s. -/
def reorderConjAncClausesRun {n : Nat} :
    List (CNF n) → List (OBDDReorderConjStep n) → List (CNF n)
  | prev, [] => prev
  | prev, s :: ss => reorderConjAncClausesRun (prev ++ [reorderConjStepClauses prev s]) ss

private theorem cnf_eval_append {n : Nat} (A B : CNF n) (x : Assignment n) :
    (A ++ B).eval x = (A.eval x && B.eval x) := by
  simp only [CNF.eval, List.all_append]

private theorem obddReorderConjStepsValid_ancClauses_inv {n : Nat} {cnf : CNF n} :
    ∀ (ss : List (OBDDReorderConjStep n)) (prevL : List (OrderedOBDD n))
      (prevC : List (CNF n)),
      prevC.length = prevL.length →
      (∀ k : Nat, (hk : k < prevL.length) →
        let L := prevL[k]
        let S := prevC.getD k []
        (∀ c ∈ S, c ∈ cnf) ∧
        WellOrderedOBDD L.ord L.obdd = true ∧
        ∀ x : Assignment n, evalOBDD L.obdd x = S.eval x) →
      obddReorderConjStepsValid cnf prevL ss = true →
      ∀ k : Nat, (hk : k < (prevL ++ ss.map OBDDReorderConjStep.line).length) →
        let Ls := prevL ++ ss.map OBDDReorderConjStep.line
        let L := Ls[k]
        let S := (reorderConjAncClausesRun prevC ss).getD k []
        (∀ c ∈ S, c ∈ cnf) ∧
        WellOrderedOBDD L.ord L.obdd = true ∧
        ∀ x : Assignment n, evalOBDD L.obdd x = S.eval x := by
  intro ss
  induction ss with
  | nil =>
      intro prevL prevC _ hinv _ k hk
      simp only [List.map_nil, List.append_nil, reorderConjAncClausesRun] at hk ⊢
      exact hinv k hk
  | cons s ss ih =>
      intro prevL prevC hlen hinv hv k hk
      simp only [obddReorderConjStepsValid, Bool.and_eq_true] at hv
      let S_s := reorderConjStepClauses prevC s
      have hs_spec : (∀ c ∈ S_s, c ∈ cnf) ∧
          WellOrderedOBDD s.line.ord s.line.obdd = true ∧
          ∀ x : Assignment n, evalOBDD s.line.obdd x = S_s.eval x := by
        cases s with
        | axiomClause ord c D =>
            have hs_v := hv.1
            simp only [OBDDReorderConjStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_v
            dsimp only [OBDDReorderConjStep.line]
            refine ⟨fun c' hc' => ?_, hs_v.1.2, fun x => ?_⟩
            · obtain rfl := List.mem_singleton.mp hc'; exact hs_v.1.1
            · rw [← (obddEquivSameOrder_iff (wellOrdered_clauseOBDD ord c) hs_v.1.2).mp hs_v.2 x,
                evalOBDD_clauseOBDD]
              simp [S_s, reorderConjStepClauses, CNF.eval]
        | conjEquiv ord i j D =>
            have hs_v := hv.1
            dsimp only [OBDDReorderConjStep.isValid] at hs_v
            rcases hi : prevL[i]? with _ | L₁
            · rw [hi] at hs_v; cases hs_v
            · rcases hj : prevL[j]? with _ | L₂
              · rw [hi, hj] at hs_v; cases hs_v
              · rw [hi, hj] at hs_v
                simp only [Bool.and_eq_true] at hs_v
                obtain ⟨⟨⟨hp₁, hp₂⟩, hD⟩, heq⟩ := hs_v
                have hi_lt : i < prevL.length := (List.getElem?_eq_some_iff.mp hi).1
                have hj_lt : j < prevL.length := (List.getElem?_eq_some_iff.mp hj).1
                have hL₁_eq : prevL[i] = L₁ := (List.getElem?_eq_some_iff.mp hi).2
                have hL₂_eq : prevL[j] = L₂ := (List.getElem?_eq_some_iff.mp hj).2
                obtain ⟨hs₁_mem, hord₁, hev₁⟩ := hinv i hi_lt
                obtain ⟨hs₂_mem, hord₂, hev₂⟩ := hinv j hj_lt
                rw [hL₁_eq, (permEqBool_iff _ _).mp hp₁] at hord₁
                rw [hL₁_eq] at hev₁
                rw [hL₂_eq, (permEqBool_iff _ _).mp hp₂] at hord₂
                rw [hL₂_eq] at hev₂
                obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec hord₁ hord₂
                dsimp only [OBDDReorderConjStep.line]
                refine ⟨fun c hc => ?_, hD, fun x => ?_⟩
                · rcases List.mem_append.mp hc with h | h
                  · exact hs₁_mem c h
                  · exact hs₂_mem c h
                · rw [← (obddEquivSameOrder_iff hand_ord hD).mp heq x, hand_ev x,
                    hev₁ x, hev₂ x]
                  simp [S_s, reorderConjStepClauses, cnf_eval_append]
        | reorderAdj i pos ord D =>
            have hs_v := hv.1
            dsimp only [OBDDReorderConjStep.isValid] at hs_v
            dcases hpos : pos + 1 < n
            · simp only [hpos, ↓reduceDIte] at hs_v
              rcases hi : prevL[i]? with _ | L₁
              · rw [hi] at hs_v; cases hs_v
              · rw [hi] at hs_v
                simp only [Bool.and_eq_true] at hs_v
                obtain ⟨⟨hp, hD⟩, heq⟩ := hs_v
                have hi_lt : i < prevL.length := (List.getElem?_eq_some_iff.mp hi).1
                have hL₁_eq : prevL[i] = L₁ := (List.getElem?_eq_some_iff.mp hi).2
                obtain ⟨hs₁_mem, hord₁, hev₁⟩ := hinv i hi_lt
                rw [hL₁_eq] at hord₁ hev₁
                have hD_sw : WellOrderedOBDD (swapAdjOrder L₁.ord pos hpos) D = true :=
                  ((permEqBool_iff _ _).mp hp) ▸ hD
                have hev_sw := (checkAdjSwapEquiv_iff pos hpos hord₁ hD_sw).mp heq
                dsimp only [OBDDReorderConjStep.line]
                refine ⟨hs₁_mem, hD, fun x => ?_⟩
                rw [← hev_sw x, hev₁ x]; rfl
            · simp only [hpos, ↓reduceDIte] at hs_v; cases hs_v
      let Ls' := prevL ++ [s.line]
      have hlen' : (prevC ++ [S_s]).length = Ls'.length := by
        simp [Ls', List.length_append, hlen]
      have hinv' : ∀ k' : Nat, (hk' : k' < Ls'.length) →
          let L := Ls'[k']
          let S := (prevC ++ [S_s]).getD k' []
          (∀ c ∈ S, c ∈ cnf) ∧
          WellOrderedOBDD L.ord L.obdd = true ∧
          ∀ x : Assignment n, evalOBDD L.obdd x = S.eval x := by
        intro k' hk'
        rw [show Ls'.length = prevL.length + 1 from by simp [Ls', List.length_append]] at hk'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
        · have hL : Ls'[k'] = prevL[k'] := List.getElem_append_left hlt
          have hS : (prevC ++ [S_s]).getD k' [] = prevC.getD k' [] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hlt)]
          dsimp only; rw [hL, hS]; exact hinv k' hlt
        · have hL : Ls'[prevL.length] = s.line := by
            dsimp only [Ls']; simp
          have hS : (prevC ++ [S_s]).getD prevL.length [] = S_s := by
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          dsimp only; rw [hL, hS]; exact hs_spec
      simpa only [List.map_cons, List.append_assoc, List.singleton_append,
        reorderConjAncClausesRun] using ih (prevL ++ [s.line]) (prevC ++ [S_s]) hlen' hinv' hv.2 k
          (by simpa [List.append_assoc] using hk)

/-- **Exact Clause-Subset Provenance for `OBDD(∧, reorder)`:**
Every line `k` of a valid `OBDDReorderConjProof cnf` evaluates identically to the conjunction
`S_k.eval x` of a syntactic clause subset `S_k ⊆ cnf`, and the final subset `S_{last}` is
unsatisfiable. -/
theorem obddReorderConj_ancClauses_spec {n : Nat} {cnf : CNF n}
    (P : OBDDReorderConjProof cnf) :
    (reorderConjAncClausesRun [] P.steps).length = P.steps.length ∧
    ∀ k : Nat, (hk : k < P.steps.length) →
      let L := (P.steps[k]).line
      let S := (reorderConjAncClausesRun [] P.steps).getD k []
      (∀ c ∈ S, c ∈ cnf) ∧
      WellOrderedOBDD L.ord L.obdd = true ∧
      ∀ x : Assignment n, evalOBDD L.obdd x = S.eval x := by
  have hlen : ∀ (ss : List (OBDDReorderConjStep n)) (prevC : List (CNF n)),
      (reorderConjAncClausesRun prevC ss).length = prevC.length + ss.length := by
    intro ss
    induction ss with
    | nil => intro prevC; exact (Nat.add_zero _).symm
    | cons s ss ih =>
        intro prevC
        simp only [reorderConjAncClausesRun]
        rw [ih, List.length_append, List.length_singleton, List.length_cons]
        omega
  refine ⟨by simpa using hlen P.steps [], fun k hk => ?_⟩
  have h := obddReorderConjStepsValid_ancClauses_inv P.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) P.valid k (by simpa using hk)
  simpa using h

/-- Construct a chain of `OBDDReorderConjStep.reorderAdj` steps transporting an
order-indexed OBDD family along adjacent swaps `swaps`. -/
def buildReorderConjSwapSteps {n : Nat} (F : Equiv.Perm (Fin n) → OBDD n) :
    Equiv.Perm (Fin n) → Nat → List Nat → List (OBDDReorderConjStep n)
  | _, _, [] => []
  | curOrd, idx, pos :: rest =>
      if hpos : pos + 1 < n then
        let nextOrd := swapAdjOrder curOrd pos hpos
        .reorderAdj idx pos nextOrd (F nextOrd) ::
          buildReorderConjSwapSteps F nextOrd (idx + 1) rest
      else
        []

/-- **Constructive `OBDD(∧, reorder)` Reordering Chain Lemma:**
Transports any `OBDDReorderConjStep` line `idx` equivalent to `F ord₁` along
`adjSwapChain ord₁ ord₂` to `⟨ord₂, F ord₂⟩` in `≤ 2 * n ^ 2 + 1` steps and total added OBDD
node count `≤ (2 * n ^ 2 + 1) * B`. -/
theorem reorderConjFamily_along_adjSwapChain {n : Nat} (cnf : CNF n)
    (F : Equiv.Perm (Fin n) → OBDD n) (B : Nat)
    (hF_ord : ∀ ord, WellOrderedOBDD ord (F ord) = true)
    (hF_size : ∀ ord, (F ord).size ≤ B)
    (hF_eq : ∀ ord₁ ord₂ x, evalOBDD (F ord₁) x = evalOBDD (F ord₂) x)
    (ord₁ ord₂ : Equiv.Perm (Fin n)) (prev : List (OrderedOBDD n)) (idx : Nat) (D₁ : OBDD n)
    (hget : prev[idx]? = some ⟨ord₁, D₁⟩)
    (hD₁_ord : WellOrderedOBDD ord₁ D₁ = true)
    (hD₁_eq : ∀ x, evalOBDD D₁ x = evalOBDD (F ord₁) x) :
    ∃ (ext : List (OBDDReorderConjStep n)),
      ext ≠ [] ∧
      obddReorderConjStepsValid cnf prev ext = true ∧
      (prev ++ ext.map OBDDReorderConjStep.line).getLast? = some ⟨ord₂, F ord₂⟩ ∧
      ext.length ≤ 2 * n ^ 2 + 1 ∧
      ext.foldl (fun acc s => acc + s.obdd.size) 0 ≤ (2 * n ^ 2 + 1) * B := by
  let step0 : OBDDReorderConjStep n := .conjEquiv ord₁ idx idx (F ord₁)
  have hstep0_ok : step0.isValid cnf prev = true := by
    dsimp only [step0, OBDDReorderConjStep.isValid]
    rw [hget]
    simp only [(permEqBool_iff ord₁ ord₁).mpr rfl, hF_ord ord₁, Bool.true_and]
    obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec hD₁_ord hD₁_ord
    rw [(obddEquivSameOrder_iff hand_ord (hF_ord ord₁)).2]
    intro x
    rw [hand_ev x, hD₁_eq x]
    cases evalOBDD (F ord₁) x <;> rfl
  have hwalk : ∀ (swaps : List Nat) (curOrd : Equiv.Perm (Fin n))
      (curPrev : List (OrderedOBDD n)),
      ValidAdjSwapPath curOrd swaps ord₂ →
      curPrev.getLast? = some ⟨curOrd, F curOrd⟩ →
      let tail := buildReorderConjSwapSteps F curOrd (curPrev.length - 1) swaps
      obddReorderConjStepsValid cnf curPrev tail = true ∧
      (curPrev ++ tail.map OBDDReorderConjStep.line).getLast? = some ⟨ord₂, F ord₂⟩ ∧
      tail.length = swaps.length ∧
      tail.foldl (fun acc s => acc + s.obdd.size) 0 ≤ swaps.length * B := by
    intro swaps
    induction swaps with
    | nil =>
        intro curOrd curPrev hpath hlast
        subst hpath
        simp [buildReorderConjSwapSteps, obddReorderConjStepsValid, hlast]
    | cons pos rest ih =>
        intro curOrd curPrev ⟨hpos, hrest⟩ hlast
        have hne : curPrev ≠ [] := by intro h; rw [h] at hlast; cases hlast
        have hlen_pos : 0 < curPrev.length := List.length_pos_of_ne_nil hne
        have hidx : curPrev[curPrev.length - 1]? = some ⟨curOrd, F curOrd⟩ := by
          rw [List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem hne]
          simpa [List.getLast?_eq_getLast_of_ne_nil hne] using hlast
        let nextOrd := swapAdjOrder curOrd pos hpos
        let s : OBDDReorderConjStep n :=
          .reorderAdj (curPrev.length - 1) pos nextOrd (F nextOrd)
        have hs_ok : s.isValid cnf curPrev = true := by
          dsimp only [s, nextOrd, OBDDReorderConjStep.isValid]
          simp only [hpos, ↓reduceDIte, hidx,
            (permEqBool_iff (swapAdjOrder curOrd pos hpos)
              (swapAdjOrder curOrd pos hpos)).mpr rfl,
            hF_ord (swapAdjOrder curOrd pos hpos), Bool.true_and]
          exact (checkAdjSwapEquiv_iff pos hpos (hF_ord curOrd)
            (hF_ord (swapAdjOrder curOrd pos hpos))).mpr
            (hF_eq curOrd (swapAdjOrder curOrd pos hpos))
        have hnext_len : (curPrev ++ [s.line]).length - 1 = curPrev.length - 1 + 1 := by
          rw [List.length_append, List.length_singleton]; omega
        have hnext_last : (curPrev ++ [s.line]).getLast? = some ⟨nextOrd, F nextOrd⟩ := by
          simp [s, OBDDReorderConjStep.line]
        obtain ⟨hv_r, hl_r, hlen_r, hsz_r⟩ :=
          ih nextOrd (curPrev ++ [s.line]) hrest hnext_last
        dsimp only [buildReorderConjSwapSteps]
        simp only [hpos, ↓reduceDIte]
        change obddReorderConjStepsValid cnf curPrev
            (s :: buildReorderConjSwapSteps F nextOrd (curPrev.length - 1 + 1) rest) = true ∧
          (curPrev ++ (s :: buildReorderConjSwapSteps F nextOrd
            (curPrev.length - 1 + 1) rest).map OBDDReorderConjStep.line).getLast? =
              some ⟨ord₂, F ord₂⟩ ∧
          (s :: buildReorderConjSwapSteps F nextOrd (curPrev.length - 1 + 1) rest).length =
            (pos :: rest).length ∧
          (s :: buildReorderConjSwapSteps F nextOrd (curPrev.length - 1 + 1) rest).foldl
            (fun acc st => acc + st.obdd.size) 0 ≤ (pos :: rest).length * B
        rw [← hnext_len]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [obddReorderConjStepsValid, Bool.and_eq_true]
          exact ⟨hs_ok, hv_r⟩
        · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hl_r
        · simp only [List.length_cons, hlen_r]
        · simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_size_add_init (fun st : OBDDReorderConjStep n => st.obdd.size) _
              s.obdd.size, List.length_cons, Nat.succ_mul, Nat.add_comm _ B]
          exact Nat.add_le_add (hF_size nextOrd) hsz_r
  obtain ⟨hpath, hchain_len⟩ := adjSwapChain_spec ord₁ ord₂
  let curPrev0 := prev ++ [step0.line]
  have hlast0 : curPrev0.getLast? = some ⟨ord₁, F ord₁⟩ := by
    simp [curPrev0, step0, OBDDReorderConjStep.line]
  obtain ⟨hv_w, hl_w, hlen_w, hsz_w⟩ :=
    hwalk (adjSwapChain ord₁ ord₂) ord₁ curPrev0 hpath hlast0
  let tail := buildReorderConjSwapSteps F ord₁ (curPrev0.length - 1) (adjSwapChain ord₁ ord₂)
  let ext := step0 :: tail
  refine ⟨ext, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
  · simp only [ext, obddReorderConjStepsValid, Bool.and_eq_true]; exact ⟨hstep0_ok, hv_w⟩
  · simpa only [ext, curPrev0, List.map_cons, List.append_assoc, List.singleton_append] using hl_w
  · dsimp only [ext, tail, List.length_cons]; rw [hlen_w]; exact Nat.succ_le_succ hchain_len
  · simp only [ext, List.foldl_cons, Nat.zero_add]
    rw [foldl_size_add_init (fun st : OBDDReorderConjStep n => st.obdd.size) tail
        step0.obdd.size, Nat.succ_mul, Nat.add_comm _ B]
    exact Nat.add_le_add (hF_size ord₁)
      (Nat.le_trans hsz_w (Nat.mul_le_mul_right B hchain_len))

/-! ## Section 2: Read-Once Nondeterministic & Deterministic Branching Programs (`1-NBP` / `1-BP`) -/

/-- Node in a bottom-up read-once nondeterministic branching program (`OneNBP n`).
Deterministic programs (`1-BP`) omit `orNode` transitions. -/
inductive OneNBPNode (n : Nat) where
  | falseSink
  | trueSink
  | branch (var : Fin n) (lo hi : Nat)
  | orNode (iL iR : Nat)
  deriving DecidableEq, Repr

/-- Bottom-up topological DAG representation of a read-once nondeterministic branching
program over `n` variables. -/
structure OneNBP (n : Nat) where
  nodes : List (OneNBPNode n)
  root : Nat
  deriving DecidableEq, Repr

/-- Syntactic node count of a `OneNBP n`. -/
def OneNBP.size {n : Nat} (N : OneNBP n) : Nat :=
  N.nodes.length

/-- Canonical `1`-node constant-`false` `OneNBP n`. -/
def OneNBP.falseConst (n : Nat) : OneNBP n :=
  { nodes := [.falseSink], root := 0 }

/-- Canonical `1`-node constant-`true` `OneNBP n`. -/
def OneNBP.trueConst (n : Nat) : OneNBP n :=
  { nodes := [.trueSink], root := 0 }

/-- Predicate checking that a `OneNBPNode` has no nondeterministic `orNode` choice. -/
def OneNBPNode.isDet {n : Nat} : OneNBPNode n → Bool
  | .orNode _ _ => false
  | _ => true

/-- Predicate checking that a `OneNBP` is deterministic (`1-BP`). -/
def OneNBP.isDet {n : Nat} (N : OneNBP n) : Bool :=
  N.nodes.all OneNBPNode.isDet

/-- `OneNBP.falseConst n` has size `1` and is deterministic. -/
@[simp] theorem OneNBP.size_falseConst (n : Nat) : (OneNBP.falseConst n).size = 1 := rfl

/-- `OneNBP.falseConst n` is deterministic. -/
@[simp] theorem OneNBP.isDet_falseConst (n : Nat) : (OneNBP.falseConst n).isDet = true := rfl

private def memVar {n : Nat} (v : Fin n) (vs : List (Fin n)) : Bool :=
  vs.any fun w => decide (w = v)

private theorem memVar_eq_true_iff {n : Nat} {v : Fin n} {vs : List (Fin n)} :
    memVar v vs = true ↔ v ∈ vs := by
  simp only [memVar, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩

private theorem memVar_eq_false_iff {n : Nat} {v : Fin n} {vs : List (Fin n)} :
    memVar v vs = false ↔ v ∉ vs := by
  cases hm : memVar v vs with
  | false =>
      constructor
      · intro _ h; have ht := memVar_eq_true_iff.mpr h; rw [hm] at ht; cases ht
      · intro _; rfl
  | true =>
      constructor
      · intro h; cases h
      · intro h; exact False.elim (h (memVar_eq_true_iff.mp hm))

/-- Cumulative set of queried variables reachable in the sub-DAG rooted at a `OneNBPNode`. -/
def oneNBPNodeVars {n : Nat} (prevVars : List (List (Fin n))) : OneNBPNode n → List (Fin n)
  | .falseSink => []
  | .trueSink => []
  | .branch v lo hi => v :: (prevVars.getD lo [] ++ prevVars.getD hi [])
  | .orNode iL iR => prevVars.getD iL [] ++ prevVars.getD iR []

/-- Syntactic read-once and topological acyclicity check for a single `OneNBPNode` against
the table `prevVars` of earlier nodes. -/
def oneNBPNodeValid {n : Nat} (prevVars : List (List (Fin n))) : OneNBPNode n → Bool
  | .falseSink => true
  | .trueSink => true
  | .branch v lo hi =>
      decide (lo < prevVars.length) && decide (hi < prevVars.length) &&
      !(memVar v (prevVars.getD lo [])) && !(memVar v (prevVars.getD hi []))
  | .orNode iL iR =>
      decide (iL < prevVars.length) && decide (iR < prevVars.length)

/-- Accumulate the reachable-variable table across a list of `OneNBPNode`s. -/
def oneNBPQueriedRun {n : Nat} :
    List (List (Fin n)) → List (OneNBPNode n) → List (List (Fin n))
  | prev, [] => prev
  | prev, nd :: rest => oneNBPQueriedRun (prev ++ [oneNBPNodeVars prev nd]) rest

/-- Sequential syntactic read-once validity check for a list of `OneNBPNode`s. -/
def oneNBPNodesValid {n : Nat} : List (List (Fin n)) → List (OneNBPNode n) → Bool
  | _, [] => true
  | prev, nd :: rest =>
      oneNBPNodeValid prev nd && oneNBPNodesValid (prev ++ [oneNBPNodeVars prev nd]) rest

/-- Decidable check that `N : OneNBP n` is topologically ordered (`N.root < N.size`),
acyclic, and syntactically read-once along every root-to-sink path. -/
def WellFormedOneNBP {n : Nat} (N : OneNBP n) : Bool :=
  decide (N.root < N.nodes.length) && oneNBPNodesValid [] N.nodes

/-- `OneNBP.falseConst n` is `WellFormedOneNBP`. -/
@[simp] theorem wellFormed_oneNBP_falseConst (n : Nat) :
    WellFormedOneNBP (OneNBP.falseConst n) = true := rfl

/-- `OneNBP.trueConst n` is `WellFormedOneNBP`. -/
@[simp] theorem wellFormed_oneNBP_trueConst (n : Nat) :
    WellFormedOneNBP (OneNBP.trueConst n) = true := rfl

/-- Bottom-up single-node evaluation step for `OneNBPNode`. -/
def OneNBPNode.evalStep {n : Nat} (x : Assignment n) (vals : List Bool) :
    OneNBPNode n → Bool
  | .falseSink => false
  | .trueSink => true
  | .branch v lo hi => if x v then vals.getD hi false else vals.getD lo false
  | .orNode iL iR => vals.getD iL false || vals.getD iR false

/-- Bottom-up evaluation of a list of `OneNBPNode`s starting from accumulator `acc`. -/
def evalOneNBPNodes {n : Nat} (x : Assignment n) (nodes : List (OneNBPNode n))
    (acc : List Bool) : List Bool :=
  nodes.foldl (fun vals nd => vals ++ [nd.evalStep x vals]) acc

/-- Total Boolean evaluation of `N : OneNBP n` on assignment `x`. -/
def evalOneNBP {n : Nat} (N : OneNBP n) (x : Assignment n) : Bool :=
  (evalOneNBPNodes x N.nodes []).getD N.root false

/-- `OneNBP.falseConst n` evaluates to `false` on every assignment. -/
@[simp] theorem evalOneNBP_falseConst {n : Nat} (x : Assignment n) :
    evalOneNBP (OneNBP.falseConst n) x = false := rfl

/-- `OneNBP.trueConst n` evaluates to `true` on every assignment. -/
@[simp] theorem evalOneNBP_trueConst {n : Nat} (x : Assignment n) :
    evalOneNBP (OneNBP.trueConst n) x = true := rfl

private theorem evalOneNBPNodes_append {n : Nat} (x : Assignment n)
    (ns₁ ns₂ : List (OneNBPNode n)) (acc : List Bool) :
    evalOneNBPNodes x (ns₁ ++ ns₂) acc = evalOneNBPNodes x ns₂ (evalOneNBPNodes x ns₁ acc) :=
  List.foldl_append

private theorem evalOneNBPNodes_length {n : Nat} (x : Assignment n)
    (ns : List (OneNBPNode n)) (acc : List Bool) :
    (evalOneNBPNodes x ns acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [evalOneNBPNodes, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalOneNBPNodes_getElem?_prefix {n : Nat} (x : Assignment n)
    (ns : List (OneNBPNode n)) (acc : List Bool) {i : Nat} (hi : i < acc.length) :
    let res := evalOneNBPNodes x ns acc
    res[i]? = acc[i]? := by
  induction ns generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (acc ++ [nd.evalStep x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalOneNBPNodes, List.foldl_cons] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

private theorem evalOneNBPNodes_getD_prefix {n : Nat} (x : Assignment n)
    (ns₁ ns₂ : List (OneNBPNode n)) {i : Nat} (hi : i < ns₁.length) :
    (evalOneNBPNodes x (ns₁ ++ ns₂) []).getD i false =
      (evalOneNBPNodes x ns₁ []).getD i false := by
  rw [evalOneNBPNodes_append]
  have hlen : i < (evalOneNBPNodes x ns₁ []).length := by
    rw [evalOneNBPNodes_length, List.length_nil, Nat.zero_add]; exact hi
  simp only [List.getD_eq_getElem?_getD]
  rw [evalOneNBPNodes_getElem?_prefix x ns₂ _ hlen]

private theorem oneNBPQueriedRun_length {n : Nat} (prev : List (List (Fin n)))
    (ns : List (OneNBPNode n)) :
    (oneNBPQueriedRun prev ns).length = prev.length + ns.length := by
  induction ns generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [oneNBPQueriedRun]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem oneNBPQueriedRun_getElem?_prefix {n : Nat} (prev : List (List (Fin n)))
    (ns : List (OneNBPNode n)) {i : Nat} (hi : i < prev.length) :
    let res := oneNBPQueriedRun prev ns
    res[i]? = prev[i]? := by
  induction ns generalizing prev with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (prev ++ [oneNBPNodeVars prev nd]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [oneNBPQueriedRun] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

private theorem oneNBPQueriedRun_append {n : Nat} (prev : List (List (Fin n)))
    (ns₁ ns₂ : List (OneNBPNode n)) :
    oneNBPQueriedRun prev (ns₁ ++ ns₂) = oneNBPQueriedRun (oneNBPQueriedRun prev ns₁) ns₂ := by
  induction ns₁ generalizing prev with
  | nil => rfl
  | cons nd ns ih => exact ih _

private theorem oneNBPQueriedRun_getD_step {n : Nat} (nodes : List (OneNBPNode n))
    {i : Nat} (hi : i < nodes.length) :
    (oneNBPQueriedRun [] nodes).getD i [] =
      oneNBPNodeVars (oneNBPQueriedRun [] (nodes.take i)) (nodes.getD i .falseSink) ∧
    (oneNBPQueriedRun [] (nodes.take i)).length = i ∧
    ∀ j, j < i → (oneNBPQueriedRun [] (nodes.take i)).getD j [] =
      (oneNBPQueriedRun [] nodes).getD j [] := by
  have hsplit : nodes = nodes.take i ++ (nodes.getD i .falseSink :: nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i nodes).symm
    have hdrop : nodes.drop i = nodes[i] :: nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : nodes.getD i .falseSink = nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  have htake_len : (nodes.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hpre_len : (oneNBPQueriedRun [] (nodes.take i)).length = i := by
    rw [oneNBPQueriedRun_length, List.length_nil, Nat.zero_add, htake_len]
  refine ⟨?_, hpre_len, fun j hj => ?_⟩
  · conv_lhs => rw [hsplit]
    rw [oneNBPQueriedRun_append, show oneNBPQueriedRun (oneNBPQueriedRun [] (nodes.take i))
        (nodes.getD i .falseSink :: nodes.drop (i + 1)) =
      oneNBPQueriedRun (oneNBPQueriedRun [] (nodes.take i) ++
        [oneNBPNodeVars (oneNBPQueriedRun [] (nodes.take i)) (nodes.getD i .falseSink)])
        (nodes.drop (i + 1)) from rfl]
    rw [List.getD_eq_getElem?_getD]
    rw [oneNBPQueriedRun_getElem?_prefix _ (nodes.drop (i + 1))
      (by rw [List.length_append, List.length_singleton, hpre_len]; exact Nat.lt_succ_self i),
      List.getElem?_append_right (Nat.le_of_eq hpre_len), hpre_len, Nat.sub_self,
      List.getElem?_cons_zero]
    rfl
  · conv_rhs => rw [hsplit]
    rw [oneNBPQueriedRun_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [oneNBPQueriedRun_getElem?_prefix _ (nodes.getD i .falseSink :: nodes.drop (i + 1))
      (hpre_len.symm ▸ hj)]

/-- Unpack `WellFormedOneNBP N = true` into root validity, topological acyclicity, and
syntactic read-once invariants at every node index `i < N.nodes.length`. -/
theorem wellFormedOneNBP_iff {n : Nat} {N : OneNBP n} :
    WellFormedOneNBP N = true ↔
      N.root < N.nodes.length ∧
      ∀ i : Nat, i < N.nodes.length →
        match N.nodes.getD i .falseSink with
        | .falseSink => True
        | .trueSink => True
        | .branch v lo hi =>
            lo < i ∧ hi < i ∧
            v ∉ (oneNBPQueriedRun [] N.nodes).getD lo [] ∧
            v ∉ (oneNBPQueriedRun [] N.nodes).getD hi []
        | .orNode iL iR => iL < i ∧ iR < i := by
  have haux : ∀ (ns suf : List (OneNBPNode n)) (prev : List (List (Fin n))),
      oneNBPNodesValid prev (ns ++ suf) = true →
      oneNBPNodesValid prev ns = true ∧
      oneNBPNodesValid (oneNBPQueriedRun prev ns) suf = true := by
    intro ns
    induction ns with
    | nil => intro suf prev h; exact ⟨rfl, h⟩
    | cons nd ns ih =>
        intro suf prev h
        rw [List.cons_append] at h
        simp only [oneNBPNodesValid, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := ih suf _ h.2
        exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨h.1, h1⟩, h2⟩
  dsimp only [WellFormedOneNBP]
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hroot, hvalid⟩
    refine ⟨hroot, fun i hi => ?_⟩
    have hsplit : N.nodes = N.nodes.take i ++ (N.nodes.getD i .falseSink :: N.nodes.drop (i + 1)) := by
      have h1 := (List.take_append_drop i N.nodes).symm
      have hdrop : N.nodes.drop i = N.nodes[i] :: N.nodes.drop (i + 1) :=
        List.drop_eq_getElem_cons hi
      have hget : N.nodes.getD i .falseSink = N.nodes[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hget, ← hdrop]; exact h1
    have hvalid' := hvalid
    rw [hsplit] at hvalid'
    have hnd_v : oneNBPNodeValid (oneNBPQueriedRun [] (N.nodes.take i))
        (N.nodes.getD i .falseSink) = true := by
      have hs := (haux (N.nodes.take i) _ [] hvalid').2
      exact (Bool.and_eq_true _ _).mp hs |>.1
    obtain ⟨_, hpre_len, hpre_get⟩ := oneNBPQueriedRun_getD_step N.nodes hi
    rcases hnd : N.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨iL, iR⟩
    · trivial
    · trivial
    · rw [hnd] at hnd_v
      simp only [oneNBPNodeValid, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hnd_v
      rw [hpre_len] at hnd_v
      obtain ⟨⟨⟨hlo, hhi⟩, hmlo⟩, hmhi⟩ := hnd_v
      rw [hpre_get lo hlo, memVar_eq_false_iff] at hmlo
      rw [hpre_get hi_c hhi, memVar_eq_false_iff] at hmhi
      exact ⟨hlo, hhi, hmlo, hmhi⟩
    · rw [hnd] at hnd_v
      simp only [oneNBPNodeValid, Bool.and_eq_true, decide_eq_true_eq] at hnd_v
      rw [hpre_len] at hnd_v
      exact hnd_v
  · rintro ⟨hroot, hall⟩
    refine ⟨hroot, ?_⟩
    have htail : ∀ (k : Nat) (hk : k ≤ N.nodes.length),
        oneNBPNodesValid (oneNBPQueriedRun [] (N.nodes.take k)) (N.nodes.drop k) = true := by
      intro k
      suffices hrem : ∀ (rem : Nat) (hk : k + rem = N.nodes.length),
          oneNBPNodesValid (oneNBPQueriedRun [] (N.nodes.take k)) (N.nodes.drop k) = true by
        intro hk; exact hrem (N.nodes.length - k) (Nat.add_sub_of_le hk)
      intro rem
      induction rem generalizing k with
      | zero =>
          intro hk
          have hk_eq : k = N.nodes.length := by omega
          rw [hk_eq, List.drop_length]; rfl
      | succ rem ih =>
          intro hk
          have hk_lt : k < N.nodes.length := by omega
          have hdrop : N.nodes.drop k = N.nodes[k] :: N.nodes.drop (k + 1) :=
            List.drop_eq_getElem_cons hk_lt
          have hget : N.nodes.getD k .falseSink = N.nodes[k] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
          rw [hdrop, oneNBPNodesValid, Bool.and_eq_true]
          obtain ⟨_, hpre_len, hpre_get⟩ := oneNBPQueriedRun_getD_step N.nodes hk_lt
          have hstep : oneNBPNodeValid (oneNBPQueriedRun [] (N.nodes.take k))
              (N.nodes.getD k .falseSink) = true := by
            have ha := hall k hk_lt
            rcases hnd : N.nodes.getD k .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨iL, iR⟩
            · rfl
            · rfl
            · rw [hnd] at ha
              obtain ⟨hlo, hhi, hvlo, hvhi⟩ := ha
              simp only [oneNBPNodeValid, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true', hpre_len, hpre_get lo hlo, hpre_get hi_c hhi]
              exact ⟨⟨⟨hlo, hhi⟩, memVar_eq_false_iff.mpr hvlo⟩,
                memVar_eq_false_iff.mpr hvhi⟩
            · rw [hnd] at ha
              simp only [oneNBPNodeValid, Bool.and_eq_true, decide_eq_true_eq, hpre_len]
              exact ha
          have htake_succ : oneNBPQueriedRun [] (N.nodes.take k) ++
              [oneNBPNodeVars (oneNBPQueriedRun [] (N.nodes.take k)) N.nodes[k]] =
              oneNBPQueriedRun [] (N.nodes.take (k + 1)) := by
            have htk : ∀ {α : Type} (xs : List α) (m : Nat) (hm : m < xs.length),
                xs.take (m + 1) = xs.take m ++ [xs[m]] := by
              intro α xs
              induction xs with
              | nil => intro m hm; cases hm
              | cons y ys ihy =>
                  intro m hm
                  cases m with
                  | zero => rfl
                  | succ m' =>
                      simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
                      congr 1
                      exact ihy m' (Nat.lt_of_succ_lt_succ hm)
            rw [htk N.nodes k hk_lt, oneNBPQueriedRun_append]; rfl
          rw [← hget]
          refine ⟨hstep, ?_⟩
          rw [hget, htake_succ]
          exact ih (k + 1) (by omega)
    simpa [oneNBPQueriedRun] using htail 0 (Nat.zero_le _)

/-- Exact single-step evaluation identity at index `i < N.nodes.length` of a
`WellFormedOneNBP N`. -/
theorem evalOneNBPNodes_getD_step {n : Nat} (x : Assignment n) {N : OneNBP n}
    (hwf : WellFormedOneNBP N = true) {i : Nat} (hi : i < N.nodes.length) :
    (evalOneNBPNodes x N.nodes []).getD i false =
      (N.nodes.getD i .falseSink).evalStep x (evalOneNBPNodes x N.nodes []) := by
  have hsplit : N.nodes = N.nodes.take i ++ (N.nodes.getD i .falseSink :: N.nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i N.nodes).symm
    have hdrop : N.nodes.drop i = N.nodes[i] :: N.nodes.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    have hget : N.nodes.getD i .falseSink = N.nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  have htake_len : (N.nodes.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  let pre := N.nodes.take i
  let nd := N.nodes.getD i .falseSink
  let suf := N.nodes.drop (i + 1)
  have hpre_i : (evalOneNBPNodes x (pre ++ [nd]) []).getD i false =
      nd.evalStep x (evalOneNBPNodes x pre []) := by
    rw [evalOneNBPNodes_append]
    have h1 : evalOneNBPNodes x [nd] (evalOneNBPNodes x pre []) =
        evalOneNBPNodes x pre [] ++ [nd.evalStep x (evalOneNBPNodes x pre [])] := rfl
    rw [h1]
    have hlen : (evalOneNBPNodes x pre []).length = i := by
      rw [evalOneNBPNodes_length, List.length_nil, Nat.zero_add, htake_len]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
      hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hall_i : (evalOneNBPNodes x N.nodes []).getD i false =
      (evalOneNBPNodes x (pre ++ [nd]) []).getD i false := by
    conv_lhs => rw [hsplit]
    have hassoc : pre ++ (nd :: suf) = (pre ++ [nd]) ++ suf := by simp
    rw [hassoc]
    exact evalOneNBPNodes_getD_prefix x (pre ++ [nd]) suf
      (by rw [List.length_append, htake_len, List.length_singleton]; exact Nat.lt_succ_self i)
  rw [hall_i, hpre_i]
  dsimp only [nd]
  have ha := (wellFormedOneNBP_iff.mp hwf).2 i hi
  rcases hnd : N.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨iL, iR⟩
  · rfl
  · rfl
  · rw [hnd] at ha
    obtain ⟨hlo, hhi, _, _⟩ := ha
    dsimp only [OneNBPNode.evalStep]
    have hlo_eq : (evalOneNBPNodes x N.nodes []).getD lo false =
        (evalOneNBPNodes x pre []).getD lo false := by
      conv_lhs => rw [hsplit]
      exact evalOneNBPNodes_getD_prefix x pre (nd :: suf) (htake_len.symm ▸ hlo)
    have hhi_eq : (evalOneNBPNodes x N.nodes []).getD hi_c false =
        (evalOneNBPNodes x pre []).getD hi_c false := by
      conv_lhs => rw [hsplit]
      exact evalOneNBPNodes_getD_prefix x pre (nd :: suf) (htake_len.symm ▸ hhi)
    rw [hlo_eq, hhi_eq]
  · rw [hnd] at ha
    dsimp only [OneNBPNode.evalStep]
    have hL_eq : (evalOneNBPNodes x N.nodes []).getD iL false =
        (evalOneNBPNodes x pre []).getD iL false := by
      conv_lhs => rw [hsplit]
      exact evalOneNBPNodes_getD_prefix x pre (nd :: suf) (htake_len.symm ▸ ha.1)
    have hR_eq : (evalOneNBPNodes x N.nodes []).getD iR false =
        (evalOneNBPNodes x pre []).getD iR false := by
      conv_lhs => rw [hsplit]
      exact evalOneNBPNodes_getD_prefix x pre (nd :: suf) (htake_len.symm ▸ ha.2)
    rw [hL_eq, hR_eq]

/-- Translate an `OBDDNode n` syntactically into a deterministic `OneNBPNode n`. -/
def obddNodeToOneNBPNode {n : Nat} : OBDDNode n → OneNBPNode n
  | .falseSink => .falseSink
  | .trueSink => .trueSink
  | .branch v lo hi => .branch v lo hi

/-- Compile any `OBDD n` into a deterministic `OneNBP n` of the exact same node count. -/
def obddToOneNBP {n : Nat} (D : OBDD n) : OneNBP n where
  nodes := D.nodes.map obddNodeToOneNBPNode
  root := D.root

/-- **Exact OBDD-to-`1-BP` Compiler Theorem (`obddToOneNBP_spec`):**
Every `WellOrderedOBDD π D` compiles to a deterministic `WellFormedOneNBP (obddToOneNBP D)`
of identical node count `D.size` and identical truth function on every assignment `x`. -/
theorem obddToOneNBP_spec {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (hord : WellOrderedOBDD π D = true) :
    (obddToOneNBP D).size = D.size ∧
    (obddToOneNBP D).isDet = true ∧
    WellFormedOneNBP (obddToOneNBP D) = true ∧
    ∀ x : Assignment n, evalOneNBP (obddToOneNBP D) x = evalOBDD D x := by
  obtain ⟨hroot, hnodes⟩ := wellOrderedOBDD_iff.mp hord
  have hwfD := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwfD
  let N := obddToOneNBP D
  have hlen : N.nodes.length = D.nodes.length := List.length_map _
  have hgetN : ∀ i : Nat, i < D.nodes.length →
      N.nodes.getD i .falseSink = obddNodeToOneNBPNode (D.nodes.getD i .falseSink) := by
    intro i hi
    simp only [N, obddToOneNBP, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem hi]
    rfl
  have hq_rank : ∀ i : Nat, i < D.nodes.length →
      ∀ w ∈ (oneNBPQueriedRun [] N.nodes).getD i [],
        nodeRank π (D.nodes.getD i .falseSink) ≤ (π.symm w).val := by
    refine nat_strong_ind fun i ih hi w hw => ?_
    obtain ⟨hq_eq, _, hpre_get⟩ := oneNBPQueriedRun_getD_step N.nodes (hlen.symm ▸ hi)
    rw [hq_eq, hgetN i hi] at hw
    have ho := hnodes i hi
    rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
    · rw [hnd] at hw; cases hw
    · rw [hnd] at hw; cases hw
    · rw [hnd] at ho hw
      simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
      dsimp only [obddNodeToOneNBPNode, oneNBPNodeVars, nodeRank] at hw ⊢
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact Nat.le_refl _
      · rcases List.mem_append.mp hmem with hlo | hhi
        · rw [hpre_get lo ho.1.1.1] at hlo
          have hrk := ih lo ho.1.1.1 (Nat.lt_trans ho.1.1.1 hi) w hlo
          exact Nat.le_of_lt (Nat.lt_of_lt_of_le ho.1.2 hrk)
        · rw [hpre_get hi_c ho.1.1.2] at hhi
          have hrk := ih hi_c ho.1.1.2 (Nat.lt_trans ho.1.1.2 hi) w hhi
          exact Nat.le_of_lt (Nat.lt_of_lt_of_le ho.2 hrk)
  have hwfN : WellFormedOneNBP N = true := by
    rw [wellFormedOneNBP_iff]
    refine ⟨hlen.symm ▸ hroot, fun i hi => ?_⟩
    have hiD : i < D.nodes.length := hlen ▸ hi
    rw [hgetN i hiD]
    have ho := hnodes i hiD
    rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
    · trivial
    · trivial
    · rw [hnd] at ho
      simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
      refine ⟨ho.1.1.1, ho.1.1.2, ?_, ?_⟩
      · intro hmem
        have hrk := hq_rank lo (Nat.lt_trans ho.1.1.1 hiD) v hmem
        omega
      · intro hmem
        have hrk := hq_rank hi_c (Nat.lt_trans ho.1.1.2 hiD) v hmem
        omega
  have hdetN : N.isDet = true := by
    simp only [N, obddToOneNBP, OneNBP.isDet, List.all_map, List.all_eq_true]
    intro nd _
    cases nd <;> rfl
  have hevN : ∀ x : Assignment n, evalOneNBP N x = evalOBDD D x := by
    intro x
    suffices h : ∀ i : Nat, i < D.nodes.length →
        (evalOneNBPNodes x N.nodes []).getD i false =
          (evalOBDDNodes x D.nodes []).getD i false from
      h D.root hroot
    refine nat_strong_ind fun i ih hi => ?_
    rw [evalOneNBPNodes_getD_step x hwfN (hlen.symm ▸ hi),
      evalOBDDNodes_getD_step x D.nodes hi (hwfD.2 i hi), hgetN i hi]
    have ho := hnodes i hi
    rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
    · rfl
    · rfl
    · rw [hnd] at ho
      simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
      dsimp only [obddNodeToOneNBPNode, OneNBPNode.evalStep, OBDDNode.evalStep]
      rw [ih lo ho.1.1.1 (Nat.lt_trans ho.1.1.1 hi),
        ih hi_c ho.1.1.2 (Nat.lt_trans ho.1.1.2 hi)]
  exact ⟨hlen, hdetN, hwfN, hevN⟩

/-! ## Section 3: `1-NBP(∧)` and `1-BP(∧)` Proof Systems, Embeddings, & Completeness -/

/-- Inference step in semantic read-once branching program proof systems `1-NBP(∧)` and
`1-BP(∧)` without weakening or projection. -/
inductive OneNBPConjStep (n : Nat) where
  | axiomClause (c : Clause n) (prog : OneNBP n)
  | conjEquiv (i j : Nat) (prog : OneNBP n)
  deriving DecidableEq, Repr

/-- Extract the derived `OneNBP n` line of a `OneNBPConjStep`. -/
def OneNBPConjStep.prog {n : Nat} : OneNBPConjStep n → OneNBP n
  | .axiomClause _ N => N
  | .conjEquiv _ _ N => N

/-- Semantic step validity predicate for `OneNBPConjStep` against `cnf` and prior lines `prev`. -/
def OneNBPConjStep.Valid {n : Nat} (cnf : CNF n) (prev : List (OneNBP n)) :
    OneNBPConjStep n → Prop
  | .axiomClause c N =>
      c ∈ cnf ∧ WellFormedOneNBP N = true ∧ ∀ x : Assignment n, evalOneNBP N x = c.eval x
  | .conjEquiv i j N =>
      ∃ N₁ N₂ : OneNBP n, prev[i]? = some N₁ ∧ prev[j]? = some N₂ ∧
        WellFormedOneNBP N = true ∧
        ∀ x : Assignment n, evalOneNBP N x = (evalOneNBP N₁ x && evalOneNBP N₂ x)

/-- Sequential step validity predicate for `OneNBPConjStep`. -/
def oneNBPConjStepsValid {n : Nat} (cnf : CNF n) :
    List (OneNBP n) → List (OneNBPConjStep n) → Prop
  | _, [] => True
  | prev, s :: ss => s.Valid cnf prev ∧ oneNBPConjStepsValid cnf (prev ++ [s.prog]) ss

/-- Valid `1-NBP(∧)` refutation of `cnf` ending in `OneNBP.falseConst n`. -/
structure OneNBPConjProof {n : Nat} (cnf : CNF n) where
  steps : List (OneNBPConjStep n)
  valid : oneNBPConjStepsValid cnf [] steps
  nonempty : steps ≠ []
  last_false : (steps.getLast nonempty).prog = OneNBP.falseConst n

/-- Total branching-program node count across all lines of a `OneNBPConjProof`. -/
def OneNBPConjProof.totalSize {n : Nat} {cnf : CNF n} (P : OneNBPConjProof cnf) : Nat :=
  P.steps.foldl (fun acc s => acc + s.prog.size) 0

/-- Number of proof lines in a `OneNBPConjProof`. -/
def OneNBPConjProof.lineCount {n : Nat} {cnf : CNF n} (P : OneNBPConjProof cnf) : Nat :=
  P.steps.length

/-- Valid deterministic `1-BP(∧)` refutation of `cnf`: every line is a `1-BP`
(`s.prog.isDet = true`). -/
structure OneBPConjProof {n : Nat} (cnf : CNF n) where
  proof : OneNBPConjProof cnf
  allDet : ∀ s ∈ proof.steps, s.prog.isDet = true

/-- Total branching-program node count across all lines of a `OneBPConjProof`. -/
def OneBPConjProof.totalSize {n : Nat} {cnf : CNF n} (P : OneBPConjProof cnf) : Nat :=
  P.proof.totalSize

/-- Number of proof lines in a `OneBPConjProof`. -/
def OneBPConjProof.lineCount {n : Nat} {cnf : CNF n} (P : OneBPConjProof cnf) : Nat :=
  P.proof.lineCount

/-- Exact size-preserving embedding of deterministic `1-BP(∧)` into `1-NBP(∧)`. -/
def oneBPConj_embeds_in_oneNBPConj {n : Nat} {cnf : CNF n} (P : OneBPConjProof cnf) :
    OneNBPConjProof cnf :=
  P.proof

/-- Lift a single `OBDDReorderConjStep` into a deterministic `OneNBPConjStep`. -/
def OBDDReorderConjStep.toOneNBP {n : Nat} :
    OBDDReorderConjStep n → OneNBPConjStep n
  | .axiomClause _ c D => .axiomClause c (obddToOneNBP D)
  | .conjEquiv _ i j D => .conjEquiv i j (obddToOneNBP D)
  | .reorderAdj i _ _ D => .conjEquiv i i (obddToOneNBP D)

private theorem obddReorderConjStepsValid_toOneNBP {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (OBDDReorderConjStep n)) (prev : List (OrderedOBDD n)),
      (∀ L ∈ prev, WellOrderedOBDD L.ord L.obdd = true) →
      obddReorderConjStepsValid cnf prev ss = true →
      oneNBPConjStepsValid cnf (prev.map fun L => obddToOneNBP L.obdd)
        (ss.map OBDDReorderConjStep.toOneNBP) ∧
      ∀ s ∈ ss.map OBDDReorderConjStep.toOneNBP, s.prog.isDet = true
  | [], _, _, _ => ⟨trivial, fun _ h => by cases h⟩
  | s :: ss, prev, hprev, hv => by
      simp only [obddReorderConjStepsValid, Bool.and_eq_true] at hv
      have hord_s : WellOrderedOBDD s.line.ord s.line.obdd = true := by
        cases s with
        | axiomClause ord c D =>
            simp only [OBDDReorderConjStep.isValid, Bool.and_eq_true] at hv
            exact hv.1.1.2
        | conjEquiv ord i j D =>
            dsimp only [OBDDReorderConjStep.isValid] at hv
            rcases hi : prev[i]? with _ | L₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev[j]? with _ | L₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv
                simp only [Bool.and_eq_true] at hv
                exact hv.1.1.2
        | reorderAdj i pos ord D =>
            dsimp only [OBDDReorderConjStep.isValid] at hv
            dcases hpos : pos + 1 < n
            · simp only [hpos, ↓reduceDIte] at hv
              rcases hi : prev[i]? with _ | L₁
              · rw [hi] at hv; cases hv.1
              · rw [hi] at hv
                simp only [Bool.and_eq_true] at hv
                exact hv.1.1.2
            · simp only [hpos, ↓reduceDIte] at hv; cases hv.1
      have hsp := obddToOneNBP_spec hord_s
      have hsp' : ∀ x : Assignment n, evalOneNBP (obddToOneNBP s.line.obdd) x =
          evalOBDD s.line.obdd x := hsp.2.2.2
      have hs_valid : s.toOneNBP.Valid cnf (prev.map fun L => obddToOneNBP L.obdd) := by
        cases s with
        | axiomClause ord c D =>
            have hs_v := hv.1
            simp only [OBDDReorderConjStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_v
            refine ⟨hs_v.1.1, hsp.2.2.1, fun x => ?_⟩
            have hD_ev : evalOneNBP (obddToOneNBP D) x = evalOBDD D x := hsp' x
            rw [hD_ev,
              ← (obddEquivSameOrder_iff (wellOrdered_clauseOBDD ord c) hs_v.1.2).mp hs_v.2 x,
              evalOBDD_clauseOBDD]
        | conjEquiv ord i j D =>
            have hs_v := hv.1
            dsimp only [OBDDReorderConjStep.isValid] at hs_v
            rcases hi : prev[i]? with _ | L₁
            · rw [hi] at hs_v; cases hs_v
            · rcases hj : prev[j]? with _ | L₂
              · rw [hi, hj] at hs_v; cases hs_v
              · rw [hi, hj] at hs_v
                simp only [Bool.and_eq_true] at hs_v
                obtain ⟨⟨⟨hp₁, hp₂⟩, hD⟩, heq⟩ := hs_v
                have h₁ := (permEqBool_iff _ _).mp hp₁ ▸ hprev L₁ (List.mem_of_getElem? hi)
                have h₂ := (permEqBool_iff _ _).mp hp₂ ▸ hprev L₂ (List.mem_of_getElem? hj)
                have hsp₁ := obddToOneNBP_spec h₁
                have hsp₂ := obddToOneNBP_spec h₂
                obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec h₁ h₂
                refine ⟨obddToOneNBP L₁.obdd, obddToOneNBP L₂.obdd, ?_, ?_, hsp.2.2.1, fun x => ?_⟩
                · simp [List.getElem?_map, hi]
                · simp [List.getElem?_map, hj]
                · have hD_ev : evalOneNBP (obddToOneNBP D) x = evalOBDD D x := hsp' x
                  rw [hD_ev, hsp₁.2.2.2 x, hsp₂.2.2.2 x,
                    ← (obddEquivSameOrder_iff hand_ord hD).mp heq x, hand_ev x]
        | reorderAdj i pos ord D =>
            have hs_v := hv.1
            dsimp only [OBDDReorderConjStep.isValid] at hs_v
            dcases hpos : pos + 1 < n
            · simp only [hpos, ↓reduceDIte] at hs_v
              rcases hi : prev[i]? with _ | L₁
              · rw [hi] at hs_v; cases hs_v
              · rw [hi] at hs_v
                simp only [Bool.and_eq_true] at hs_v
                obtain ⟨⟨hp, hD⟩, heq⟩ := hs_v
                have h₁ := hprev L₁ (List.mem_of_getElem? hi)
                have hsp₁ := obddToOneNBP_spec h₁
                have hD_sw : WellOrderedOBDD (swapAdjOrder L₁.ord pos hpos) D = true :=
                  ((permEqBool_iff _ _).mp hp) ▸ hD
                have hev_sw := (checkAdjSwapEquiv_iff pos hpos h₁ hD_sw).mp heq
                refine ⟨obddToOneNBP L₁.obdd, obddToOneNBP L₁.obdd, ?_, ?_, hsp.2.2.1, fun x => ?_⟩
                · simp [List.getElem?_map, hi]
                · simp [List.getElem?_map, hi]
                · have hD_ev : evalOneNBP (obddToOneNBP D) x = evalOBDD D x := hsp' x
                  rw [hD_ev, hsp₁.2.2.2 x, ← hev_sw x]
                  cases evalOBDD L₁.obdd x <;> rfl
            · simp only [hpos, ↓reduceDIte] at hs_v; cases hs_v
      have hprog : s.toOneNBP.prog = obddToOneNBP s.line.obdd := by cases s <;> rfl
      have hdet_s : s.toOneNBP.prog.isDet = true := by rw [hprog]; exact hsp.2.1
      have hprev' : ∀ L ∈ prev ++ [s.line], WellOrderedOBDD L.ord L.obdd = true := by
        intro L hL
        rcases List.mem_append.mp hL with h | h
        · exact hprev L h
        · obtain rfl := List.mem_singleton.mp h; exact hord_s
      obtain ⟨hrest_v, hrest_d⟩ :=
        obddReorderConjStepsValid_toOneNBP cnf ss (prev ++ [s.line]) hprev' hv.2
      simp only [List.map_cons, oneNBPConjStepsValid]
      refine ⟨⟨hs_valid, ?_⟩, fun s' hs' => ?_⟩
      · simpa only [hprog, List.map_append, List.map_singleton] using hrest_v
      · rcases List.mem_cons.mp hs' with rfl | hm
        · exact hdet_s
        · exact hrest_d s' hm

/-- Exact size-preserving embedding of `OBDD(∧, reorder)` into deterministic `1-BP(∧)`. -/
def obddReorderConj_embeds_in_oneBPConj {n : Nat} {cnf : CNF n}
    (P : OBDDReorderConjProof cnf) : OneBPConjProof cnf :=
  have hrun := obddReorderConjStepsValid_toOneNBP cnf P.steps [] (fun _ h => by cases h) P.valid
  { proof :=
      { steps := P.steps.map OBDDReorderConjStep.toOneNBP
        valid := hrun.1
        nonempty := by intro h; exact P.nonempty (List.map_eq_nil_iff.mp h)
        last_false := by
          rw [List.getLast_map]
          have hp : (P.steps.getLast P.nonempty).toOneNBP.prog =
              obddToOneNBP (P.steps.getLast P.nonempty).obdd := by
            cases P.steps.getLast P.nonempty <;> rfl
          rw [hp, P.last_false]
          rfl }
    allDet := hrun.2 }

/-- `obddReorderConj_embeds_in_oneBPConj` preserves exact `totalSize` and `lineCount`. -/
@[simp] theorem obddReorderConj_embeds_in_oneBPConj_size {n : Nat} {cnf : CNF n}
    (P : OBDDReorderConjProof cnf) :
    (obddReorderConj_embeds_in_oneBPConj P).totalSize = P.totalSize ∧
    (obddReorderConj_embeds_in_oneBPConj P).lineCount = P.lineCount := by
  refine ⟨?_, List.length_map _⟩
  dsimp only [OneBPConjProof.totalSize, OneNBPConjProof.totalSize,
    OBDDReorderConjProof.totalSize, obddReorderConj_embeds_in_oneBPConj]
  rw [foldl_size_map]
  congr 1; funext acc s
  have hp : s.toOneNBP.prog = obddToOneNBP s.obdd := by cases s <;> rfl
  have hsz : (obddToOneNBP s.obdd).size = s.obdd.size := List.length_map _
  rw [hp, hsz]

/-- Clause-subset provenance for a single `OneNBPConjStep` given prior ancestor clause lists. -/
def oneNBPStepClauses {n : Nat} (prev : List (CNF n)) : OneNBPConjStep n → CNF n
  | .axiomClause c _ => [c]
  | .conjEquiv i j _ => prev.getD i [] ++ prev.getD j []

/-- Accumulate ancestor clause subsets across a list of `OneNBPConjStep`s. -/
def oneNBPAncClausesRun {n : Nat} : List (CNF n) → List (OneNBPConjStep n) → List (CNF n)
  | prev, [] => prev
  | prev, s :: ss => oneNBPAncClausesRun (prev ++ [oneNBPStepClauses prev s]) ss

private theorem oneNBPConjStepsValid_ancClauses_inv {n : Nat} {cnf : CNF n} :
    ∀ (ss : List (OneNBPConjStep n)) (prevN : List (OneNBP n)) (prevC : List (CNF n)),
      prevC.length = prevN.length →
      (∀ k : Nat, (hk : k < prevN.length) →
        let N := prevN[k]
        let S := prevC.getD k []
        (∀ c ∈ S, c ∈ cnf) ∧
        WellFormedOneNBP N = true ∧
        ∀ x : Assignment n, evalOneNBP N x = S.eval x) →
      oneNBPConjStepsValid cnf prevN ss →
      ∀ k : Nat, (hk : k < (prevN ++ ss.map OneNBPConjStep.prog).length) →
        let Ns := prevN ++ ss.map OneNBPConjStep.prog
        let N := Ns[k]
        let S := (oneNBPAncClausesRun prevC ss).getD k []
        (∀ c ∈ S, c ∈ cnf) ∧
        WellFormedOneNBP N = true ∧
        ∀ x : Assignment n, evalOneNBP N x = S.eval x := by
  intro ss
  induction ss with
  | nil =>
      intro prevN prevC _ hinv _ k hk
      simp only [List.map_nil, List.append_nil, oneNBPAncClausesRun] at hk ⊢
      exact hinv k hk
  | cons s ss ih =>
      intro prevN prevC hlen hinv hv k hk
      rcases hv with ⟨hs_v, hss_v⟩
      let S_s := oneNBPStepClauses prevC s
      have hs_spec : (∀ c ∈ S_s, c ∈ cnf) ∧
          WellFormedOneNBP s.prog = true ∧
          ∀ x : Assignment n, evalOneNBP s.prog x = S_s.eval x := by
        cases s with
        | axiomClause c N =>
            obtain ⟨hc, hwf, hev⟩ := hs_v
            dsimp only [OneNBPConjStep.prog]
            refine ⟨fun c' hc' => ?_, hwf, fun x => ?_⟩
            · obtain rfl := List.mem_singleton.mp hc'; exact hc
            · rw [hev x]; simp [S_s, oneNBPStepClauses, CNF.eval]
        | conjEquiv i j N =>
            obtain ⟨N₁, N₂, hi, hj, hwf, hev⟩ := hs_v
            have hi_lt : i < prevN.length := (List.getElem?_eq_some_iff.mp hi).1
            have hj_lt : j < prevN.length := (List.getElem?_eq_some_iff.mp hj).1
            have hN₁ : prevN[i] = N₁ := (List.getElem?_eq_some_iff.mp hi).2
            have hN₂ : prevN[j] = N₂ := (List.getElem?_eq_some_iff.mp hj).2
            obtain ⟨hs₁_mem, _, hev₁⟩ := hinv i hi_lt
            obtain ⟨hs₂_mem, _, hev₂⟩ := hinv j hj_lt
            rw [hN₁] at hev₁
            rw [hN₂] at hev₂
            dsimp only [OneNBPConjStep.prog]
            refine ⟨fun c hc => ?_, hwf, fun x => ?_⟩
            · rcases List.mem_append.mp hc with h | h
              · exact hs₁_mem c h
              · exact hs₂_mem c h
            · rw [hev x, hev₁ x, hev₂ x]
              simp [S_s, oneNBPStepClauses, cnf_eval_append]
      let Ns' := prevN ++ [s.prog]
      have hlen' : (prevC ++ [S_s]).length = Ns'.length := by
        simp [Ns', List.length_append, hlen]
      have hinv' : ∀ k' : Nat, (hk' : k' < Ns'.length) →
          let N := Ns'[k']
          let S := (prevC ++ [S_s]).getD k' []
          (∀ c ∈ S, c ∈ cnf) ∧
          WellFormedOneNBP N = true ∧
          ∀ x : Assignment n, evalOneNBP N x = S.eval x := by
        intro k' hk'
        rw [show Ns'.length = prevN.length + 1 from by simp [Ns', List.length_append]] at hk'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
        · have hN : Ns'[k'] = prevN[k'] := List.getElem_append_left hlt
          have hS : (prevC ++ [S_s]).getD k' [] = prevC.getD k' [] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hlt)]
          dsimp only; rw [hN, hS]; exact hinv k' hlt
        · have hN : Ns'[prevN.length] = s.prog := by
            dsimp only [Ns']; simp
          have hS : (prevC ++ [S_s]).getD prevN.length [] = S_s := by
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          dsimp only; rw [hN, hS]; exact hs_spec
      simpa only [List.map_cons, List.append_assoc, List.singleton_append,
        oneNBPAncClausesRun] using ih (prevN ++ [s.prog]) (prevC ++ [S_s]) hlen' hinv' hss_v k
          (by simpa [List.append_assoc] using hk)

/-- **Exact Clause-Subset Provenance for `1-NBP(∧)` (`oneNBPConj_ancClauses_spec`):**
Every line `k` of a valid `OneNBPConjProof cnf` evaluates identically to `S_k.eval x` for a
syntactic clause subset `S_k ⊆ cnf`, and `S_k` preserves syntactic `WellFormedOneNBP`. -/
theorem oneNBPConj_ancClauses_spec {n : Nat} {cnf : CNF n} (P : OneNBPConjProof cnf) :
    (oneNBPAncClausesRun [] P.steps).length = P.steps.length ∧
    ∀ k : Nat, (hk : k < P.steps.length) →
      let N := (P.steps[k]).prog
      let S := (oneNBPAncClausesRun [] P.steps).getD k []
      (∀ c ∈ S, c ∈ cnf) ∧
      WellFormedOneNBP N = true ∧
      ∀ x : Assignment n, evalOneNBP N x = S.eval x := by
  have hlen : ∀ (ss : List (OneNBPConjStep n)) (prevC : List (CNF n)),
      (oneNBPAncClausesRun prevC ss).length = prevC.length + ss.length := by
    intro ss
    induction ss with
    | nil => intro prevC; exact (Nat.add_zero _).symm
    | cons s ss ih =>
        intro prevC
        simp only [oneNBPAncClausesRun]
        rw [ih, List.length_append, List.length_singleton, List.length_cons]
        omega
  refine ⟨by simpa using hlen P.steps [], fun k hk => ?_⟩
  have h := oneNBPConjStepsValid_ancClauses_inv P.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) P.valid k (by simpa using hk)
  simpa using h

/-- **Unconditional Soundness of `1-NBP(∧)` (`100%` `[propext, Quot.sound]`):**
Every valid `OneNBPConjProof cnf` certifies `cnf.Unsatisfiable`. -/
theorem oneNBPConj_sound {n : Nat} {cnf : CNF n} (P : OneNBPConjProof cnf) :
    cnf.Unsatisfiable := by
  intro x
  cases hx : cnf.eval x with
  | false => rfl
  | true =>
      exfalso
      let lastIdx := P.steps.length - 1
      have hlast_lt : lastIdx < P.steps.length :=
        Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos
      have hspec := (oneNBPConj_ancClauses_spec P).2 lastIdx hlast_lt
      have hget : P.steps[lastIdx] = P.steps.getLast P.nonempty :=
        (List.getLast_eq_getElem P.nonempty).symm
      have hev_f : evalOneNBP (P.steps[lastIdx]).prog x = false := by
        rw [hget, P.last_false, evalOneNBP_falseConst]
      rw [hspec.2.2 x] at hev_f
      have hsat : ((oneNBPAncClausesRun [] P.steps).getD lastIdx []).eval x = true :=
        (CNF.eval_eq_true_iff _ x).mpr fun c hc =>
          (CNF.eval_eq_true_iff cnf x).mp hx c (hspec.1 c hc)
      rw [hsat] at hev_f
      cases hev_f

/-- **Unconditional Soundness of Deterministic `1-BP(∧)` (`100%` `[propext, Quot.sound]`):**
Every valid `OneBPConjProof cnf` certifies `cnf.Unsatisfiable`. -/
theorem oneBPConj_sound {n : Nat} {cnf : CNF n} (P : OneBPConjProof cnf) :
    cnf.Unsatisfiable :=
  oneNBPConj_sound P.proof

/-- Canonical `CNFProofSystem` packaging of `1-NBP(∧)`. -/
def oneNBPConjSystem : CNFProofSystem where
  Proof cnf := OneNBPConjProof cnf
  size P := P.totalSize
  sound P := oneNBPConj_sound P

/-- Canonical `CNFProofSystem` packaging of deterministic `1-BP(∧)`. -/
def oneBPConjSystem : CNFProofSystem where
  Proof cnf := OneBPConjProof cnf
  size P := P.totalSize
  sound P := oneBPConj_sound P

private def ttGetBit : Nat → Nat → Bool
  | m, 0 => m % 2 == 1
  | m, j + 1 => ttGetBit (m / 2) j

private theorem ttGetBit_zero : ∀ j : Nat, ttGetBit 0 j = false
  | 0 => rfl
  | j + 1 => ttGetBit_zero j

private def ttSetBitTrue : ∀ (d : Nat), Fin (2 ^ d) → Fin d → Fin (2 ^ d)
  | 0, _, j => Fin.elim0 j
  | d + 1, ⟨m, hm⟩, ⟨0, _⟩ =>
      ⟨2 * (m / 2) + 1, by
        have hlt : m < 2 ^ d * 2 := by simpa [Nat.pow_succ] using hm
        have hd : m / 2 < 2 ^ d := Nat.div_lt_of_lt_mul (by omega)
        rw [Nat.pow_succ]; omega⟩
  | d + 1, ⟨m, hm⟩, ⟨j + 1, hj⟩ =>
      let sub := ttSetBitTrue d ⟨m / 2, by
        have hlt : m < 2 ^ d * 2 := by simpa [Nat.pow_succ] using hm
        exact Nat.div_lt_of_lt_mul (by omega)⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      ⟨2 * sub.val + m % 2, by
        have hs := sub.isLt; have hmod := Nat.mod_lt m Nat.two_pos
        rw [Nat.pow_succ]; omega⟩

private theorem ttGetBit_setBitTrue :
    ∀ (d : Nat) (st : Fin (2 ^ d)) (j : Fin d) (k : Nat),
      ttGetBit (ttSetBitTrue d st j).val k =
        if k = j.val then true else ttGetBit st.val k
  | 0, _, j, _ => Fin.elim0 j
  | d + 1, ⟨m, hm⟩, ⟨0, _⟩, 0 => by
      dsimp only [ttSetBitTrue, ttGetBit]
      have hmod : (2 * (m / 2) + 1) % 2 = 1 := by omega
      simp [hmod]
  | d + 1, ⟨m, hm⟩, ⟨0, _⟩, k + 1 => by
      dsimp only [ttSetBitTrue, ttGetBit]
      have hdiv : (2 * (m / 2) + 1) / 2 = m / 2 := by omega
      simp [hdiv]
  | d + 1, ⟨m, hm⟩, ⟨j + 1, hj⟩, 0 => by
      dsimp only [ttSetBitTrue, ttGetBit]
      let m2 : Fin (2 ^ d) := ⟨m / 2, by
        have hlt : m < 2 ^ d * 2 := by simpa [Nat.pow_succ] using hm
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let j0 : Fin d := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hmod : (2 * (ttSetBitTrue d m2 j0).val + m % 2) % 2 = m % 2 := by omega
      change ((2 * (ttSetBitTrue d m2 j0).val + m % 2) % 2 == 1) = _
      simp [hmod]
  | d + 1, ⟨m, hm⟩, ⟨j + 1, hj⟩, k + 1 => by
      dsimp only [ttSetBitTrue, ttGetBit]
      let m2 : Fin (2 ^ d) := ⟨m / 2, by
        have hlt : m < 2 ^ d * 2 := by simpa [Nat.pow_succ] using hm
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let j0 : Fin d := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hdiv : (2 * (ttSetBitTrue d m2 j0).val + m % 2) / 2 =
          (ttSetBitTrue d m2 j0).val := by omega
      change ttGetBit ((2 * (ttSetBitTrue d m2 j0).val + m % 2) / 2) k = _
      rw [hdiv, ttGetBit_setBitTrue d m2 j0 k]
      dcases hkj : k = j <;> simp [m2, j0, hkj]

private def ttDFAStep {n : Nat} (π : Equiv.Perm (Fin n)) (lvl : Fin n)
    (st : Fin (2 ^ n)) (b : Bool) : Fin (2 ^ n) :=
  if b then ttSetBitTrue n st (π lvl) else st

private def ttAssign (n : Nat) (st : Fin (2 ^ n)) : Assignment n :=
  fun v => ttGetBit st.val v.val

/-- Compile an arbitrary Boolean function `P : Assignment n → Bool` into a canonical
`WellOrderedOBDD π` truth-table OBDD of size `(n + 1) * 2 ^ n`. -/
def truthTableOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (P : Assignment n → Bool) : OBDD n :=
  dfaToOBDD π (2 ^ n) (Nat.two_pow_pos n) ⟨0, Nat.two_pow_pos n⟩
    (fun st => P (ttAssign n st)) (ttDFAStep π)

/-- Exact correctness of `truthTableOBDD π P`: size `(n + 1) * 2 ^ n`, `WellOrderedOBDD π`,
and exact evaluation `P x` on every assignment `x`. -/
theorem truthTableOBDD_spec {n : Nat} (π : Equiv.Perm (Fin n)) (P : Assignment n → Bool) :
    (truthTableOBDD π P).size = (n + 1) * 2 ^ n ∧
    WellOrderedOBDD π (truthTableOBDD π P) = true ∧
    ∀ x : Assignment n, evalOBDD (truthTableOBDD π P) x = P x := by
  refine ⟨dfaToOBDD_size π (2 ^ n) (Nat.two_pow_pos n) _ _ _,
    wellOrdered_dfaToOBDD π (2 ^ n) (Nat.two_pow_pos n) _ _ _, fun x => ?_⟩
  dsimp only [truthTableOBDD]
  rw [evalOBDD_dfaToOBDD]
  have hfold : ∀ (ls : List (Fin n)) (st : Fin (2 ^ n)) (v : Fin n),
      ttGetBit (ls.foldl (fun s lvl => ttDFAStep π lvl s (x (π lvl))) st).val v.val =
        (ttGetBit st.val v.val || (ls.any (fun lvl => decide (π lvl = v)) && x v)) := by
    intro ls
    induction ls with
    | nil => intro st v; simp
    | cons lvl ls ih =>
        intro st v
        rw [List.foldl_cons, ih]
        have hstep : ttGetBit (ttDFAStep π lvl st (x (π lvl))).val v.val =
            (ttGetBit st.val v.val || (decide (π lvl = v) && x (π lvl))) := by
          dsimp only [ttDFAStep]
          cases hx : x (π lvl) with
          | false => simp
          | true =>
              simp only [↓reduceIte, Bool.and_true]
              rw [ttGetBit_setBitTrue]
              dcases hv : v = π lvl
              · subst hv; simp [Fin.val_inj]
              · have hne : v.val ≠ (π lvl).val := fun h => hv (Fin.ext h)
                have hne' : decide (π lvl = v) = false :=
                  decide_eq_false (fun h => hv h.symm)
                simp [hne, hne']
        have hx_eq : (decide (π lvl = v) && x (π lvl)) = (decide (π lvl = v) && x v) := by
          dcases h : π lvl = v
          · rw [h, decide_eq_true rfl]
          · rw [decide_eq_false h, Bool.false_and, Bool.false_and]
        rw [hstep, hx_eq, List.any_cons]
        cases ttGetBit st.val v.val <;> cases decide (π lvl = v) <;>
          cases ls.any (fun l => decide (π l = v)) <;> cases x v <;> rfl
  congr 1
  funext v
  dsimp only [ttAssign]
  rw [hfold (List.finRange n) ⟨0, Nat.two_pow_pos n⟩ v, ttGetBit_zero, Bool.false_or]
  have hany : (List.finRange n).any (fun lvl => decide (π lvl = v)) = true :=
    List.any_eq_true.mpr ⟨π.symm v, List.mem_finRange _, decide_eq_true (π.apply_symm_apply v)⟩
  rw [hany, Bool.true_and]

/-- **Completeness of Exact Fixed-Order `OBDD(∧)` (`obddConjExact_complete`):**
For every `π : Equiv.Perm (Fin n)`, every unsatisfiable `cnf : CNF n` admits a valid
`OBDDConjExactProof π cnf`. -/
theorem obddConjExact_complete {n : Nat} (π : Equiv.Perm (Fin n)) {cnf : CNF n}
    (hunsat : cnf.Unsatisfiable) : Nonempty (OBDDConjExactProof π cnf) := by
  have hne : cnf ≠ [] := by
    intro heq
    have hs : cnf.eval (fun _ => false) = true := by rw [heq]; rfl
    have hu := hunsat (fun _ => false)
    rw [hs] at hu; cases hu
  have hbuild : ∀ (rem acc : CNF n) (prev : List (OBDD n)),
      rem ≠ [] →
      (∀ c ∈ rem, c ∈ cnf) →
      ((prev = [] ∧ acc = []) ∨ prev.getLast? = some (truthTableOBDD π acc.eval)) →
      (∀ x : Assignment n, (acc.eval x && rem.eval x) = false) →
      ∃ ext : List (OBDDConjExactStep n),
        ∃ hne_ext : ext ≠ [],
        obddConjExactStepsValid π cnf prev ext = true ∧
        (ext.getLast hne_ext).obdd = OBDD.falseConst n := by
    intro rem
    induction rem with
    | nil => intros _ _ hr; exact False.elim (hr rfl)
    | cons c rest ih =>
        intro acc prev _ hmem hprev huns
        have hc_in : c ∈ cnf := hmem c List.mem_cons_self
        have hD_c_ord := wellOrdered_clauseOBDD π c
        cases rest with
        | nil =>
            cases prev with
            | nil =>
                have hc_f : ∀ x, c.eval x = false := fun x => by
                  have hx := huns x
                  rcases hprev with ⟨_, rfl⟩ | hgl
                  · simp only [CNF.eval, List.all_nil, Bool.true_and,
                      List.all_cons, Bool.and_true] at hx
                    exact hx
                  · cases hgl
                let sc : OBDDConjExactStep n := .axiomClause c (OBDD.falseConst n)
                have hsc_v : sc.isValid π cnf [] = true := by
                  dsimp only [sc, OBDDConjExactStep.isValid]
                  rw [decide_eq_true hc_in, wellOrdered_falseConst π, Bool.true_and,
                    Bool.true_and,
                    (obddEquivSameOrder_iff hD_c_ord (wellOrdered_falseConst π)).2]
                  intro x; rw [evalOBDD_clauseOBDD, evalOBDD_falseConst, hc_f x]
                refine ⟨[sc], List.cons_ne_nil _ _, ?_, rfl⟩
                simp only [obddConjExactStepsValid, hsc_v, Bool.and_self]
            | cons p₀ ps =>
                rcases hprev with ⟨hnil, _⟩ | hlast
                · cases hnil
                · let pList := p₀ :: ps
                  have hne_p : pList ≠ [] := List.cons_ne_nil _ _
                  have hidx : pList[pList.length - 1]? =
                      some (truthTableOBDD π acc.eval) := by
                    rw [List.getElem?_eq_getElem (by simp [pList]),
                      ← List.getLast_eq_getElem hne_p,
                      ← List.getLast?_eq_getLast_of_ne_nil hne_p]
                    exact hlast
                  let s1 : OBDDConjExactStep n := .axiomClause c (clauseOBDD π c)
                  let s2 : OBDDConjExactStep n :=
                    .conjEquiv (pList.length - 1) pList.length (OBDD.falseConst n)
                  have hs1_ok : s1.isValid π cnf pList = true := by
                    dsimp only [s1, OBDDConjExactStep.isValid]
                    rw [decide_eq_true hc_in, hD_c_ord, Bool.true_and, Bool.true_and,
                      (obddEquivSameOrder_iff hD_c_ord hD_c_ord).2]
                    exact fun _ => rfl
                  have hs2_ok : s2.isValid π cnf (pList ++ [clauseOBDD π c]) = true := by
                    let pPlus := pList ++ [clauseOBDD π c]
                    have hi1 : pPlus[pList.length - 1]? =
                        some (truthTableOBDD π acc.eval) := by
                      dsimp only [pPlus]
                      rw [List.getElem?_append_left (by simp [pList]), hidx]
                    have hi2 : pPlus[pList.length]? = some (clauseOBDD π c) := by
                      dsimp only [pPlus]
                      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                    dsimp only [s2, OBDDConjExactStep.isValid]
                    change (match pPlus[pList.length - 1]?, pPlus[pList.length]? with | _, _ => _) = true
                    rw [hi1, hi2]
                    dsimp only
                    rw [wellOrdered_falseConst π, Bool.true_and]
                    have htt := truthTableOBDD_spec π acc.eval
                    obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec htt.2.1 hD_c_ord
                    rw [(obddEquivSameOrder_iff hand_ord (wellOrdered_falseConst π)).2]
                    intro x
                    rw [hand_ev x, htt.2.2 x, evalOBDD_clauseOBDD, evalOBDD_falseConst]
                    simpa [CNF.eval, List.all_cons, Bool.and_true] using huns x
                  refine ⟨[s1, s2], List.cons_ne_nil _ _, ?_, rfl⟩
                  simp only [obddConjExactStepsValid]
                  rw [hs1_ok, Bool.true_and]
                  exact (Bool.and_eq_true _ _).mpr ⟨hs2_ok, rfl⟩
        | cons c' rest' =>
            let acc' := acc ++ [c]
            let D' := truthTableOBDD π acc'.eval
            have htt' := truthTableOBDD_spec π acc'.eval
            have huns' : ∀ x, (acc'.eval x && CNF.eval (c' :: rest') x) = false := by
              intro x
              have hx := huns x
              simp only [acc', CNF.eval, List.all_append, List.all_cons, List.all_nil,
                Bool.and_true, Bool.and_assoc] at hx ⊢
              exact hx
            cases prev with
            | nil =>
                rcases hprev with ⟨_, rfl⟩ | hgl
                · let s0 : OBDDConjExactStep n := .axiomClause c D'
                  have hs0_ok : s0.isValid π cnf [] = true := by
                    dsimp only [s0, OBDDConjExactStep.isValid]
                    rw [decide_eq_true hc_in, htt'.2.1, Bool.true_and, Bool.true_and,
                      (obddEquivSameOrder_iff hD_c_ord htt'.2.1).2]
                    intro x
                    rw [evalOBDD_clauseOBDD, htt'.2.2 x]
                    simp [acc', CNF.eval]
                  obtain ⟨ext, hne_ext, hv_ext, hl_ext⟩ :=
                    ih acc' [D'] (List.cons_ne_nil _ _)
                      (fun d hd => hmem d (List.mem_cons_of_mem _ hd))
                      (Or.inr rfl) huns'
                  refine ⟨s0 :: ext, List.cons_ne_nil _ _, ?_, ?_⟩
                  · simp only [obddConjExactStepsValid, Bool.and_eq_true]
                    exact ⟨hs0_ok, hv_ext⟩
                  · rw [List.getLast_cons hne_ext]; exact hl_ext
                · cases hgl
            | cons p₀ ps =>
                rcases hprev with ⟨hnil, _⟩ | hlast
                · cases hnil
                · let pList := p₀ :: ps
                  have hne_p : pList ≠ [] := List.cons_ne_nil _ _
                  have hidx : pList[pList.length - 1]? =
                      some (truthTableOBDD π acc.eval) := by
                    rw [List.getElem?_eq_getElem (by simp [pList]),
                      ← List.getLast_eq_getElem hne_p,
                      ← List.getLast?_eq_getLast_of_ne_nil hne_p]
                    exact hlast
                  let s1 : OBDDConjExactStep n := .axiomClause c (clauseOBDD π c)
                  let s2 : OBDDConjExactStep n :=
                    .conjEquiv (pList.length - 1) pList.length D'
                  have hs1_ok : s1.isValid π cnf pList = true := by
                    dsimp only [s1, OBDDConjExactStep.isValid]
                    rw [decide_eq_true hc_in, hD_c_ord, Bool.true_and, Bool.true_and,
                      (obddEquivSameOrder_iff hD_c_ord hD_c_ord).2]
                    exact fun _ => rfl
                  have hs2_ok : s2.isValid π cnf (pList ++ [clauseOBDD π c]) = true := by
                    let pPlus := pList ++ [clauseOBDD π c]
                    have hi1 : pPlus[pList.length - 1]? =
                        some (truthTableOBDD π acc.eval) := by
                      dsimp only [pPlus]
                      rw [List.getElem?_append_left (by simp [pList]), hidx]
                    have hi2 : pPlus[pList.length]? = some (clauseOBDD π c) := by
                      dsimp only [pPlus]
                      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                    dsimp only [s2, OBDDConjExactStep.isValid]
                    change (match pPlus[pList.length - 1]?, pPlus[pList.length]? with | _, _ => _) = true
                    rw [hi1, hi2]
                    dsimp only
                    rw [htt'.2.1, Bool.true_and]
                    have htt := truthTableOBDD_spec π acc.eval
                    obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec htt.2.1 hD_c_ord
                    rw [(obddEquivSameOrder_iff hand_ord htt'.2.1).2]
                    intro x
                    rw [hand_ev x, htt.2.2 x, evalOBDD_clauseOBDD, htt'.2.2 x]
                    simp [acc', cnf_eval_append, CNF.eval]
                  let nextPrev := pList ++ [clauseOBDD π c, D']
                  have hnext_last : nextPrev.getLast? = some D' := by simp [nextPrev]
                  obtain ⟨ext, hne_ext, hv_ext, hl_ext⟩ :=
                    ih acc' nextPrev (List.cons_ne_nil _ _)
                      (fun d hd => hmem d (List.mem_cons_of_mem _ hd))
                      (Or.inr hnext_last) huns'
                  refine ⟨s1 :: s2 :: ext, List.cons_ne_nil _ _, ?_, ?_⟩
                  · simp only [obddConjExactStepsValid, Bool.and_eq_true]
                    refine ⟨hs1_ok, hs2_ok, ?_⟩
                    simpa [nextPrev, pList, s1, s2, OBDDConjExactStep.obdd,
                      List.append_assoc] using hv_ext
                  · rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hne_ext]
                    exact hl_ext
  obtain ⟨steps, hne_s, hv_s, hlast_s⟩ := hbuild cnf [] [] hne (fun _ h => h)
    (Or.inl ⟨rfl, rfl⟩) (fun x => by simpa [CNF.eval] using hunsat x)
  exact ⟨{ steps := steps, valid := hv_s, nonempty := hne_s, last_false := hlast_s }⟩

/-- **Completeness of `OBDD(∧, reorder)` (`obddReorderConj_complete`):**
Every unsatisfiable `cnf : CNF n` admits a valid `OBDDReorderConjProof cnf`. -/
theorem obddReorderConj_complete {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable) :
    Nonempty (OBDDReorderConjProof cnf) :=
  let ⟨P⟩ := obddConjExact_complete (Equiv.refl (Fin n)) hunsat
  ⟨obddConjExact_embeds_in_obddReorderConj P⟩

/-- **Completeness of `1-BP(∧)` (`oneBPConj_complete`):**
Every unsatisfiable `cnf : CNF n` admits a valid deterministic `OneBPConjProof cnf`. -/
theorem oneBPConj_complete {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable) :
    Nonempty (OneBPConjProof cnf) :=
  let ⟨P⟩ := obddReorderConj_complete hunsat
  ⟨obddReorderConj_embeds_in_oneBPConj P⟩

/-- **Completeness of `1-NBP(∧)` (`oneNBPConj_complete`):**
Every unsatisfiable `cnf : CNF n` admits a valid `OneNBPConjProof cnf`. -/
theorem oneNBPConj_complete {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable) :
    Nonempty (OneNBPConjProof cnf) :=
  let ⟨P⟩ := oneBPConj_complete hunsat
  ⟨oneBPConj_embeds_in_oneNBPConj P⟩

/-! ## Section 4: `1-NBP` Path Decomposition, Rectangle Cover, & Extension-Axiom Invariance -/

/-- Explicit top-down accepting trace in `N : OneNBP n` from node `u` to a `trueSink`,
recording the exact sequence `qs` of branched variables along the path. -/
inductive OneNBPTrace {n : Nat} (N : OneNBP n) : Nat → List (Fin n) → Type where
  | trueLeaf (u : Nat) (hu : u < N.nodes.length)
      (htrue : N.nodes.getD u .falseSink = .trueSink) :
      OneNBPTrace N u []
  | branchFalse (u : Nat) (hu : u < N.nodes.length) (v : Fin n) (lo hi : Nat)
      (hbr : N.nodes.getD u .falseSink = .branch v lo hi)
      (qs : List (Fin n)) (sub : OneNBPTrace N lo qs) :
      OneNBPTrace N u (v :: qs)
  | branchTrue (u : Nat) (hu : u < N.nodes.length) (v : Fin n) (lo hi : Nat)
      (hbr : N.nodes.getD u .falseSink = .branch v lo hi)
      (qs : List (Fin n)) (sub : OneNBPTrace N hi qs) :
      OneNBPTrace N u (v :: qs)
  | orLeft (u : Nat) (hu : u < N.nodes.length) (iL iR : Nat)
      (hor : N.nodes.getD u .falseSink = .orNode iL iR)
      (qs : List (Fin n)) (sub : OneNBPTrace N iL qs) :
      OneNBPTrace N u qs
  | orRight (u : Nat) (hu : u < N.nodes.length) (iL iR : Nat)
      (hor : N.nodes.getD u .falseSink = .orNode iL iR)
      (qs : List (Fin n)) (sub : OneNBPTrace N iR qs) :
      OneNBPTrace N u qs

/-- Boolean check that assignment `x` follows every branch decision along `tr`. -/
def OneNBPTrace.accepts {n : Nat} {N : OneNBP n} :
    ∀ {u qs}, OneNBPTrace N u qs → Assignment n → Bool
  | _, _, .trueLeaf _ _ _, _ => true
  | _, _, .branchFalse _ _ v _ _ _ _ sub, x => (!x v) && sub.accepts x
  | _, _, .branchTrue _ _ v _ _ _ _ sub, x => x v && sub.accepts x
  | _, _, .orLeft _ _ _ _ _ _ sub, x => sub.accepts x
  | _, _, .orRight _ _ _ _ _ _ sub, x => sub.accepts x

/-- Agreement outside `qs` never changes `tr.accepts`. -/
theorem OneNBPTrace.accepts_of_agree_on {n : Nat} {N : OneNBP n} :
    ∀ {u qs} (tr : OneNBPTrace N u qs) {x₁ x₂ : Assignment n},
      (∀ v ∈ qs, x₁ v = x₂ v) → tr.accepts x₁ = tr.accepts x₂
  | _, _, .trueLeaf _ _ _, _, _, _ => rfl
  | _, _, .branchFalse _ _ v _ _ _ _ sub, x₁, x₂, hagree => by
      dsimp only [OneNBPTrace.accepts]
      rw [hagree v List.mem_cons_self,
        OneNBPTrace.accepts_of_agree_on sub (fun w hw => hagree w (List.mem_cons_of_mem _ hw))]
  | _, _, .branchTrue _ _ v _ _ _ _ sub, x₁, x₂, hagree => by
      dsimp only [OneNBPTrace.accepts]
      rw [hagree v List.mem_cons_self,
        OneNBPTrace.accepts_of_agree_on sub (fun w hw => hagree w (List.mem_cons_of_mem _ hw))]
  | _, _, .orLeft _ _ _ _ _ _ sub, x₁, x₂, hagree =>
      OneNBPTrace.accepts_of_agree_on sub hagree
  | _, _, .orRight _ _ _ _ _ _ sub, x₁, x₂, hagree =>
      OneNBPTrace.accepts_of_agree_on sub hagree

/-- Any accepting trace `tr : OneNBPTrace N u qs` with `tr.accepts x = true` guarantees
that node `u` evaluates to `true` on `x`. -/
theorem trace_accepts_imp_evalAt {n : Nat} {N : OneNBP n} (hwf : WellFormedOneNBP N = true) :
    ∀ {u qs} (tr : OneNBPTrace N u qs) {x : Assignment n},
      tr.accepts x = true → (evalOneNBPNodes x N.nodes []).getD u false = true
  | _, _, .trueLeaf u hu htrue, x, _ => by
      rw [evalOneNBPNodes_getD_step x hwf hu, htrue]; rfl
  | _, _, .branchFalse u hu v lo hi hbr _ sub, x, hacc => by
      simp only [OneNBPTrace.accepts, Bool.and_eq_true, Bool.not_eq_true'] at hacc
      rw [evalOneNBPNodes_getD_step x hwf hu, hbr]
      dsimp only [OneNBPNode.evalStep]
      rw [hacc.1]
      exact trace_accepts_imp_evalAt hwf sub hacc.2
  | _, _, .branchTrue u hu v lo hi hbr _ sub, x, hacc => by
      simp only [OneNBPTrace.accepts, Bool.and_eq_true] at hacc
      rw [evalOneNBPNodes_getD_step x hwf hu, hbr]
      dsimp only [OneNBPNode.evalStep]
      rw [hacc.1]
      exact trace_accepts_imp_evalAt hwf sub hacc.2
  | _, _, .orLeft u hu iL iR hor _ sub, x, hacc => by
      rw [evalOneNBPNodes_getD_step x hwf hu, hor]
      dsimp only [OneNBPNode.evalStep]
      rw [trace_accepts_imp_evalAt hwf sub hacc, Bool.true_or]
  | _, _, .orRight u hu iL iR hor _ sub, x, hacc => by
      rw [evalOneNBPNodes_getD_step x hwf hu, hor]
      dsimp only [OneNBPNode.evalStep]
      rw [trace_accepts_imp_evalAt hwf sub hacc, Bool.or_true]

/-- Any accepting trace from `N.root` guarantees `evalOneNBP N x = true`. -/
theorem trace_accepts_imp_eval {n : Nat} {N : OneNBP n} (hwf : WellFormedOneNBP N = true)
    {qs} (tr : OneNBPTrace N N.root qs) {x : Assignment n} (hacc : tr.accepts x = true) :
    evalOneNBP N x = true :=
  trace_accepts_imp_evalAt hwf tr hacc

/-- Every variable branched on in a `OneNBPTrace N u qs` belongs to the queried-variable
table `(oneNBPQueriedRun [] N.nodes).getD u []`, and `qs` is duplicate-free (`qs.Nodup`). -/
theorem trace_vars_subset_and_nodup {n : Nat} {N : OneNBP n}
    (hwf : WellFormedOneNBP N = true) :
    ∀ {u qs}, OneNBPTrace N u qs →
      (∀ v ∈ qs, v ∈ (oneNBPQueriedRun [] N.nodes).getD u []) ∧ qs.Nodup
  | _, _, .trueLeaf u hu htrue => ⟨(fun _ h => by cases h), List.nodup_nil⟩
  | _, _, .branchFalse u hu v lo hi hbr qs sub => by
      obtain ⟨hsub_q, hsub_nd⟩ := trace_vars_subset_and_nodup hwf sub
      obtain ⟨hq_eq, _, hpre_get⟩ := oneNBPQueriedRun_getD_step N.nodes hu
      have hwf_u := (wellFormedOneNBP_iff.mp hwf).2 u hu
      rw [hbr] at hwf_u
      obtain ⟨hlo, _, hvlo, _⟩ := hwf_u
      refine ⟨fun w hw => ?_, List.nodup_cons.mpr ⟨fun hv_in => hvlo (hsub_q v hv_in), hsub_nd⟩⟩
      rw [hq_eq, hbr]
      dsimp only [oneNBPNodeVars]
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl
          (hpre_get lo hlo ▸ hsub_q w hmem)))
  | _, _, .branchTrue u hu v lo hi hbr qs sub => by
      obtain ⟨hsub_q, hsub_nd⟩ := trace_vars_subset_and_nodup hwf sub
      obtain ⟨hq_eq, _, hpre_get⟩ := oneNBPQueriedRun_getD_step N.nodes hu
      have hwf_u := (wellFormedOneNBP_iff.mp hwf).2 u hu
      rw [hbr] at hwf_u
      obtain ⟨_, hhi, _, hvhi⟩ := hwf_u
      refine ⟨fun w hw => ?_, List.nodup_cons.mpr ⟨fun hv_in => hvhi (hsub_q v hv_in), hsub_nd⟩⟩
      rw [hq_eq, hbr]
      dsimp only [oneNBPNodeVars]
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr
          (hpre_get hi hhi ▸ hsub_q w hmem)))
  | _, _, .orLeft u hu iL iR hor qs sub => by
      obtain ⟨hsub_q, hsub_nd⟩ := trace_vars_subset_and_nodup hwf sub
      obtain ⟨hq_eq, _, hpre_get⟩ := oneNBPQueriedRun_getD_step N.nodes hu
      have hwf_u := (wellFormedOneNBP_iff.mp hwf).2 u hu
      rw [hor] at hwf_u
      refine ⟨fun w hw => ?_, hsub_nd⟩
      rw [hq_eq, hor]
      exact List.mem_append.mpr (Or.inl (hpre_get iL hwf_u.1 ▸ hsub_q w hw))
  | _, _, .orRight u hu iL iR hor qs sub => by
      obtain ⟨hsub_q, hsub_nd⟩ := trace_vars_subset_and_nodup hwf sub
      obtain ⟨hq_eq, _, hpre_get⟩ := oneNBPQueriedRun_getD_step N.nodes hu
      have hwf_u := (wellFormedOneNBP_iff.mp hwf).2 u hu
      rw [hor] at hwf_u
      refine ⟨fun w hw => ?_, hsub_nd⟩
      rw [hq_eq, hor]
      exact List.mem_append.mpr (Or.inr (hpre_get iR hwf_u.2 ▸ hsub_q w hw))

/-- Constructively extract an accepting top-down trace `OneNBPTrace N N.root qs`
whenever `evalOneNBP N x = true` and `WellFormedOneNBP N = true`. -/
theorem extractAcceptingTrace {n : Nat} {N : OneNBP n} (hwf : WellFormedOneNBP N = true)
    (x : Assignment n) (hev : evalOneNBP N x = true) :
    ∃ (qs : List (Fin n)) (tr : OneNBPTrace N N.root qs), tr.accepts x = true := by
  have haux : ∀ u : Nat, u < N.nodes.length →
      (evalOneNBPNodes x N.nodes []).getD u false = true →
      ∃ (qs : List (Fin n)) (tr : OneNBPTrace N u qs), tr.accepts x = true := by
    refine nat_strong_ind fun u ih hu hev_u => ?_
    rw [evalOneNBPNodes_getD_step x hwf hu] at hev_u
    have hwf_u := (wellFormedOneNBP_iff.mp hwf).2 u hu
    rcases hnd : N.nodes.getD u .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨iL, iR⟩
    · rw [hnd] at hev_u; cases hev_u
    · exact ⟨[], .trueLeaf u hu hnd, rfl⟩
    · rw [hnd] at hwf_u hev_u
      dsimp only [OneNBPNode.evalStep] at hev_u
      cases hxv : x v with
      | false =>
          rw [hxv] at hev_u; simp only [Bool.false_eq_true, ↓reduceIte] at hev_u
          obtain ⟨qs, sub, hsub⟩ := ih lo hwf_u.1 (Nat.lt_trans hwf_u.1 hu) hev_u
          exact ⟨v :: qs, .branchFalse u hu v lo hi_c hnd qs sub,
            by simp [OneNBPTrace.accepts, hxv, hsub]⟩
      | true =>
          rw [hxv] at hev_u; simp only [↓reduceIte] at hev_u
          obtain ⟨qs, sub, hsub⟩ := ih hi_c hwf_u.2.1 (Nat.lt_trans hwf_u.2.1 hu) hev_u
          exact ⟨v :: qs, .branchTrue u hu v lo hi_c hnd qs sub,
            by simp [OneNBPTrace.accepts, hxv, hsub]⟩
    · rw [hnd] at hwf_u hev_u
      dsimp only [OneNBPNode.evalStep] at hev_u
      cases hL : (evalOneNBPNodes x N.nodes []).getD iL false with
      | true =>
          obtain ⟨qs, sub, hsub⟩ := ih iL hwf_u.1 (Nat.lt_trans hwf_u.1 hu) hL
          exact ⟨qs, .orLeft u hu iL iR hnd qs sub, hsub⟩
      | false =>
          rw [hL, Bool.false_or] at hev_u
          obtain ⟨qs, sub, hsub⟩ := ih iR hwf_u.2 (Nat.lt_trans hwf_u.2 hu) hev_u
          exact ⟨qs, .orRight u hu iL iR hnd qs sub, hsub⟩
  exact haux N.root (wellFormedOneNBP_iff.mp hwf).1 hev

/-- Top-down trace prefix inside `N : OneNBP n` from node `u` down to intermediate node `mid`,
recording the sequence `qs` of branched variables along the prefix. -/
inductive OneNBPPrefix {n : Nat} (N : OneNBP n) : Nat → Nat → List (Fin n) → Type where
  | here (u : Nat) : OneNBPPrefix N u u []
  | branchFalse (u mid : Nat) (hu : u < N.nodes.length) (v : Fin n) (lo hi : Nat)
      (hbr : N.nodes.getD u .falseSink = .branch v lo hi)
      (qs : List (Fin n)) (sub : OneNBPPrefix N lo mid qs) :
      OneNBPPrefix N u mid (v :: qs)
  | branchTrue (u mid : Nat) (hu : u < N.nodes.length) (v : Fin n) (lo hi : Nat)
      (hbr : N.nodes.getD u .falseSink = .branch v lo hi)
      (qs : List (Fin n)) (sub : OneNBPPrefix N hi mid qs) :
      OneNBPPrefix N u mid (v :: qs)
  | orLeft (u mid : Nat) (hu : u < N.nodes.length) (iL iR : Nat)
      (hor : N.nodes.getD u .falseSink = .orNode iL iR)
      (qs : List (Fin n)) (sub : OneNBPPrefix N iL mid qs) :
      OneNBPPrefix N u mid qs
  | orRight (u mid : Nat) (hu : u < N.nodes.length) (iL iR : Nat)
      (hor : N.nodes.getD u .falseSink = .orNode iL iR)
      (qs : List (Fin n)) (sub : OneNBPPrefix N iR mid qs) :
      OneNBPPrefix N u mid qs

/-- Boolean check that assignment `x` follows every branch decision along a `OneNBPPrefix`. -/
def OneNBPPrefix.accepts {n : Nat} {N : OneNBP n} :
    ∀ {u mid qs}, OneNBPPrefix N u mid qs → Assignment n → Bool
  | _, _, _, .here _, _ => true
  | _, _, _, .branchFalse _ _ _ v _ _ _ _ sub, x => (!x v) && sub.accepts x
  | _, _, _, .branchTrue _ _ _ v _ _ _ _ sub, x => x v && sub.accepts x
  | _, _, _, .orLeft _ _ _ _ _ _ _ sub, x => sub.accepts x
  | _, _, _, .orRight _ _ _ _ _ _ _ sub, x => sub.accepts x

/-- Agreement on `qs` preserves `OneNBPPrefix.accepts`. -/
theorem OneNBPPrefix.accepts_of_agree_on {n : Nat} {N : OneNBP n} :
    ∀ {u mid qs} (pre : OneNBPPrefix N u mid qs) {x₁ x₂ : Assignment n},
      (∀ v ∈ qs, x₁ v = x₂ v) → pre.accepts x₁ = pre.accepts x₂
  | _, _, _, .here _, _, _, _ => rfl
  | _, _, _, .branchFalse _ _ _ v _ _ _ _ sub, x₁, x₂, hagree => by
      dsimp only [OneNBPPrefix.accepts]
      rw [hagree v List.mem_cons_self,
        OneNBPPrefix.accepts_of_agree_on sub (fun w hw => hagree w (List.mem_cons_of_mem _ hw))]
  | _, _, _, .branchTrue _ _ _ v _ _ _ _ sub, x₁, x₂, hagree => by
      dsimp only [OneNBPPrefix.accepts]
      rw [hagree v List.mem_cons_self,
        OneNBPPrefix.accepts_of_agree_on sub (fun w hw => hagree w (List.mem_cons_of_mem _ hw))]
  | _, _, _, .orLeft _ _ _ _ _ _ _ sub, x₁, x₂, hagree =>
      OneNBPPrefix.accepts_of_agree_on sub hagree
  | _, _, _, .orRight _ _ _ _ _ _ _ sub, x₁, x₂, hagree =>
      OneNBPPrefix.accepts_of_agree_on sub hagree

/-- Splice any `OneNBPPrefix N u mid qs₁` with any `OneNBPTrace N mid qs₂` (even originating
from different assignments) into a valid `OneNBPTrace N u (qs₁ ++ qs₂)`. -/
def OneNBPPrefix.concatTrace {n : Nat} {N : OneNBP n} :
    ∀ {u mid qs₁ qs₂}, OneNBPPrefix N u mid qs₁ → OneNBPTrace N mid qs₂ →
      OneNBPTrace N u (qs₁ ++ qs₂)
  | _, _, _, _, .here _, suf => suf
  | _, _, _, _, .branchFalse u _ hu v lo hi hbr _ sub, suf =>
      .branchFalse u hu v lo hi hbr _ (sub.concatTrace suf)
  | _, _, _, _, .branchTrue u _ hu v lo hi hbr _ sub, suf =>
      .branchTrue u hu v lo hi hbr _ (sub.concatTrace suf)
  | _, _, _, _, .orLeft u _ hu iL iR hor _ sub, suf =>
      .orLeft u hu iL iR hor _ (sub.concatTrace suf)
  | _, _, _, _, .orRight u _ hu iL iR hor _ sub, suf =>
      .orRight u hu iL iR hor _ (sub.concatTrace suf)

/-- Evaluating the spliced trace `pre.concatTrace suf` equals `pre.accepts x && suf.accepts x`. -/
theorem OneNBPPrefix.concatTrace_accepts {n : Nat} {N : OneNBP n} :
    ∀ {u mid qs₁ qs₂} (pre : OneNBPPrefix N u mid qs₁) (suf : OneNBPTrace N mid qs₂)
      (x : Assignment n),
      (pre.concatTrace suf).accepts x = (pre.accepts x && suf.accepts x)
  | _, _, _, _, .here _, suf, x => by simp [concatTrace, accepts]
  | _, _, _, _, .branchFalse _ _ _ _ _ _ _ _ sub, suf, x => by
      simp only [concatTrace, OneNBPTrace.accepts, accepts, sub.concatTrace_accepts suf x,
        Bool.and_assoc]
  | _, _, _, _, .branchTrue _ _ _ _ _ _ _ _ sub, suf, x => by
      simp only [concatTrace, OneNBPTrace.accepts, accepts, sub.concatTrace_accepts suf x,
        Bool.and_assoc]
  | _, _, _, _, .orLeft _ _ _ _ _ _ _ sub, suf, x => by
      simp [concatTrace, OneNBPTrace.accepts, accepts, sub.concatTrace_accepts suf x]
  | _, _, _, _, .orRight _ _ _ _ _ _ _ sub, suf, x => by
      simp [concatTrace, OneNBPTrace.accepts, accepts, sub.concatTrace_accepts suf x]

/-- Root index of a `OneNBPTrace`. -/
def OneNBPTrace.startNode {n : Nat} {N : OneNBP n} {u qs} (_ : OneNBPTrace N u qs) : Nat := u

/-- Root index `u < N.nodes.length` of any `OneNBPTrace N u qs`. -/
theorem OneNBPTrace.start_lt {n : Nat} {N : OneNBP n} :
    ∀ {u qs}, OneNBPTrace N u qs → u < N.nodes.length
  | _, _, .trueLeaf u hu _ => hu
  | _, _, .branchFalse u hu _ _ _ _ _ _ => hu
  | _, _, .branchTrue u hu _ _ _ _ _ _ => hu
  | _, _, .orLeft u hu _ _ _ _ _ => hu
  | _, _, .orRight u hu _ _ _ _ _ => hu

/-- Split an accepting trace `tr : OneNBPTrace N u qs` at the exact prefix reaching
`(qs₁.filter inSet).length = k` whenever `k ≤ (qs.filter inSet).length`, preserving acceptance on
both prefix and suffix. -/
def splitTraceAtCount {n : Nat} {N : OneNBP n} (inSet : Fin n → Bool) :
    ∀ {u qs} (tr : OneNBPTrace N u qs) (k : Nat), k ≤ (qs.filter inSet).length →
      Σ (mid : Nat) (qs₁ qs₂ : List (Fin n))
        (pre : OneNBPPrefix N u mid qs₁) (suf : OneNBPTrace N mid qs₂),
        PLift (qs = qs₁ ++ qs₂ ∧ (qs₁.filter inSet).length = k ∧ mid < N.nodes.length ∧
          ∀ x : Assignment n, tr.accepts x = true →
            pre.accepts x = true ∧ suf.accepts x = true)
  | u, qs, tr, 0, _ =>
      ⟨u, [], qs, .here u, tr, ⟨rfl, rfl, tr.start_lt, fun _ h => ⟨rfl, h⟩⟩⟩
  | _, [], .trueLeaf _ _ _, _ + 1, hk =>
      False.elim (by simp at hk)
  | u, v :: qs, .branchFalse _ hu _ lo hi hbr _ sub, k + 1, hk =>
      if hv : inSet v = true then
        have hk' : k ≤ (qs.filter inSet).length := by
          simp only [List.filter_cons, hv, ↓reduceIte, List.length_cons] at hk; omega
        let ⟨mid, qs₁, qs₂, pre, suf, ⟨hsplit, hcnt, hmid, hacc⟩⟩ :=
          splitTraceAtCount inSet sub k hk'
        ⟨mid, v :: qs₁, qs₂, .branchFalse u mid hu v lo hi hbr qs₁ pre, suf,
          ⟨by rw [hsplit]; rfl,
           by simp only [List.filter_cons, hv, ↓reduceIte, List.length_cons, hcnt],
           hmid,
           fun x hx => by
             simp only [OneNBPTrace.accepts, Bool.and_eq_true] at hx
             simpa only [OneNBPPrefix.accepts, Bool.and_eq_true, hx.1, true_and] using hacc x hx.2⟩⟩
      else
        have hvf : inSet v = false := Bool.eq_false_iff.mpr hv
        have hk' : k + 1 ≤ (qs.filter inSet).length := by
          simpa [List.filter_cons, hvf] using hk
        let ⟨mid, qs₁, qs₂, pre, suf, ⟨hsplit, hcnt, hmid, hacc⟩⟩ :=
          splitTraceAtCount inSet sub (k + 1) hk'
        ⟨mid, v :: qs₁, qs₂, .branchFalse u mid hu v lo hi hbr qs₁ pre, suf,
          ⟨by rw [hsplit]; rfl,
           by simpa [List.filter_cons, hvf] using hcnt,
           hmid,
           fun x hx => by
             simp only [OneNBPTrace.accepts, Bool.and_eq_true] at hx
             simpa only [OneNBPPrefix.accepts, Bool.and_eq_true, hx.1, true_and] using hacc x hx.2⟩⟩
  | u, v :: qs, .branchTrue _ hu _ lo hi hbr _ sub, k + 1, hk =>
      if hv : inSet v = true then
        have hk' : k ≤ (qs.filter inSet).length := by
          simp only [List.filter_cons, hv, ↓reduceIte, List.length_cons] at hk; omega
        let ⟨mid, qs₁, qs₂, pre, suf, ⟨hsplit, hcnt, hmid, hacc⟩⟩ :=
          splitTraceAtCount inSet sub k hk'
        ⟨mid, v :: qs₁, qs₂, .branchTrue u mid hu v lo hi hbr qs₁ pre, suf,
          ⟨by rw [hsplit]; rfl,
           by simp only [List.filter_cons, hv, ↓reduceIte, List.length_cons, hcnt],
           hmid,
           fun x hx => by
             simp only [OneNBPTrace.accepts, Bool.and_eq_true] at hx
             simpa only [OneNBPPrefix.accepts, Bool.and_eq_true, hx.1, true_and] using hacc x hx.2⟩⟩
      else
        have hvf : inSet v = false := Bool.eq_false_iff.mpr hv
        have hk' : k + 1 ≤ (qs.filter inSet).length := by
          simpa [List.filter_cons, hvf] using hk
        let ⟨mid, qs₁, qs₂, pre, suf, ⟨hsplit, hcnt, hmid, hacc⟩⟩ :=
          splitTraceAtCount inSet sub (k + 1) hk'
        ⟨mid, v :: qs₁, qs₂, .branchTrue u mid hu v lo hi hbr qs₁ pre, suf,
          ⟨by rw [hsplit]; rfl,
           by simpa [List.filter_cons, hvf] using hcnt,
           hmid,
           fun x hx => by
             simp only [OneNBPTrace.accepts, Bool.and_eq_true] at hx
             simpa only [OneNBPPrefix.accepts, Bool.and_eq_true, hx.1, true_and] using hacc x hx.2⟩⟩
  | u, _, .orLeft _ hu iL iR hor _ sub, k + 1, hk =>
      let ⟨mid, qs₁, qs₂, pre, suf, ⟨hsplit, hcnt, hmid, hacc⟩⟩ :=
        splitTraceAtCount inSet sub (k + 1) hk
      ⟨mid, qs₁, qs₂, .orLeft u mid hu iL iR hor qs₁ pre, suf, ⟨hsplit, hcnt, hmid, hacc⟩⟩
  | u, _, .orRight _ hu iL iR hor _ sub, k + 1, hk =>
      let ⟨mid, qs₁, qs₂, pre, suf, ⟨hsplit, hcnt, hmid, hacc⟩⟩ :=
        splitTraceAtCount inSet sub (k + 1) hk
      ⟨mid, qs₁, qs₂, .orRight u mid hu iL iR hor qs₁ pre, suf, ⟨hsplit, hcnt, hmid, hacc⟩⟩

/-- Splitting an accepting `OneNBPTrace` via `splitTraceAtCount` preserves acceptance on both
the prefix `OneNBPPrefix` and the suffix `OneNBPTrace`. -/
theorem splitTraceAtCount_accepts {n : Nat} {N : OneNBP n} (inSet : Fin n → Bool)
    {u qs} (tr : OneNBPTrace N u qs) (k : Nat) (hk : k ≤ (qs.filter inSet).length)
    {x : Assignment n} (hacc : tr.accepts x = true) :
    (splitTraceAtCount inSet tr k hk).2.2.2.1.accepts x = true ∧
    (splitTraceAtCount inSet tr k hk).2.2.2.2.1.accepts x = true :=
  (splitTraceAtCount inSet tr k hk).2.2.2.2.2.1.2.2.2 x hacc

/-- **Fundamental `1-NBP` Rectangle-Cover Lemma (`oneNBP_rectangle_cover_of_split`):**
Given a `WellFormedOneNBP N`, a set `W` of accepted assignments, and an arbitrary splitting
node `mid(x)` decomposing each `x ∈ W`'s accepting trace into `pre(x) : N.root → mid(x)` and
`suf(x) : mid(x) → trueSink`, for every fixed `mid` the subset `P_mid := { x ∈ W | mid(x) = mid }`
is covered by a single combinatorial rectangle over `(L_mid, E \ L_mid)` inside `N^{-1}(true)`:
every `qs₁(x)` lies inside `L_mid`, every `qs₂(x')` lies outside `L_mid`, and splicing
`fun v => if v ∈ L_mid then x v else x' v` is always accepted by `N`. -/
theorem oneNBP_rectangle_cover_of_split {n : Nat} {N : OneNBP n}
    (hwf : WellFormedOneNBP N = true) {W : Assignment n → Prop}
    (midOf : ∀ x, W x → Nat)
    (qs1Of : ∀ x, W x → List (Fin n)) (qs2Of : ∀ x, W x → List (Fin n))
    (preOf : ∀ x (hx : W x), OneNBPPrefix N N.root (midOf x hx) (qs1Of x hx))
    (sufOf : ∀ x (hx : W x), OneNBPTrace N (midOf x hx) (qs2Of x hx))
    (hpre_acc : ∀ x (hx : W x), (preOf x hx).accepts x = true)
    (hsuf_acc : ∀ x (hx : W x), (sufOf x hx).accepts x = true)
    (mid : Nat) :
    ∃ L : Finset (Fin n),
      (∀ x (hx : W x), midOf x hx = mid → ∀ v ∈ qs1Of x hx, v ∈ L) ∧
      (∀ x' (hx' : W x'), midOf x' hx' = mid → ∀ v ∈ qs2Of x' hx', v ∉ L) ∧
      ∀ x₁ (hx₁ : W x₁) x₂ (hx₂ : W x₂),
        midOf x₁ hx₁ = mid → midOf x₂ hx₂ = mid →
        evalOneNBP N (fun v => if v ∈ L then x₁ v else x₂ v) = true := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter fun v =>
    ∃ x : Assignment n, ∃ hx : W x, midOf x hx = mid ∧ v ∈ qs1Of x hx
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x hx hm v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, x, hx, hm, hv⟩
  · intro x' hx' hm' v hv2 hvL
    obtain ⟨x, hx, hm, hv1⟩ := (Finset.mem_filter.mp hvL).2
    have hpre : OneNBPPrefix N N.root mid (qs1Of x hx) := hm ▸ preOf x hx
    have hsuf : OneNBPTrace N mid (qs2Of x' hx') := hm' ▸ sufOf x' hx'
    have hnd := (trace_vars_subset_and_nodup hwf (hpre.concatTrace hsuf)).2
    have hdisj := List.disjoint_of_nodup_append hnd
    exact hdisj hv1 hv2
  · intro x₁ hx₁ x₂ hx₂ hm₁ hm₂
    let x_mix : Assignment n := fun v => if v ∈ L then x₁ v else x₂ v
    have hpre_ok : (preOf x₁ hx₁).accepts x_mix = true := by
      have heq := OneNBPPrefix.accepts_of_agree_on (preOf x₁ hx₁)
        (x₁ := x_mix) (x₂ := x₁) fun v hv => by
          have hvL : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ v, x₁, hx₁, hm₁, hv⟩
          simp [x_mix, hvL]
      exact heq.trans (hpre_acc x₁ hx₁)
    have hsuf_ok : (sufOf x₂ hx₂).accepts x_mix = true := by
      have heq := OneNBPTrace.accepts_of_agree_on (sufOf x₂ hx₂)
        (x₁ := x_mix) (x₂ := x₂) fun v hv => by
          have hv_notL : v ∉ L := by
            intro hvL
            obtain ⟨x, hx, hm, hv1⟩ := (Finset.mem_filter.mp hvL).2
            have hpre_x : OneNBPPrefix N N.root mid (qs1Of x hx) := hm ▸ preOf x hx
            have hsuf_2 : OneNBPTrace N mid (qs2Of x₂ hx₂) := hm₂ ▸ sufOf x₂ hx₂
            have hnd := (trace_vars_subset_and_nodup hwf (hpre_x.concatTrace hsuf_2)).2
            exact List.disjoint_of_nodup_append hnd hv1 hv
          simp [x_mix, hv_notL]
      exact heq.trans (hsuf_acc x₂ hx₂)
    have hjoin : ∀ (m₁ m₂ : Nat) (p : OneNBPPrefix N N.root m₁ (qs1Of x₁ hx₁))
        (t : OneNBPTrace N m₂ (qs2Of x₂ hx₂)),
        m₁ = mid → m₂ = mid → p.accepts x_mix = true → t.accepts x_mix = true →
        evalOneNBP N x_mix = true := by
      intro m₁ m₂ p t hm1 hm2 hp ht
      subst hm1; subst hm2
      have hacc : (p.concatTrace t).accepts x_mix = true := by
        rw [OneNBPPrefix.concatTrace_accepts, hp, ht]; rfl
      exact trace_accepts_imp_eval hwf (p.concatTrace t) hacc
    exact hjoin _ _ (preOf x₁ hx₁) (sufOf x₂ hx₂) hm₁ hm₂ hpre_ok hsuf_ok

/-- Original variable embedding `v ↦ ⟨v, _⟩` into extended variable space `Fin (n + m)`. -/
def origVar (n m : Nat) (v : Fin n) : Fin (n + m) := ⟨v.val, by omega⟩

/-- Extension variable embedding `w ↦ ⟨n + w, _⟩` into extended variable space `Fin (n + m)`. -/
def extVar (n m : Nat) (w : Fin m) : Fin (n + m) := ⟨n + w.val, by omega⟩

/-- Lift a clause `c : Clause n` into `Clause (n + m)` along `origVar`. -/
def liftClauseF {n : Nat} (m : Nat) (c : Clause n) : Clause (n + m) :=
  c.map fun lt => ⟨origVar n m lt.var, lt.sign⟩

/-- Lift a CNF `F : CNF n` into `CNF (n + m)` along `origVar`. -/
def liftCNFF {n : Nat} (m : Nat) (F : CNF n) : CNF (n + m) :=
  F.map (liftClauseF m)

/-- Combine an original assignment `x : Assignment n` and extension assignment
`y : Assignment m` into `Assignment (n + m)`. -/
def appendAssign {n m : Nat} (x : Assignment n) (y : Assignment m) : Assignment (n + m) :=
  fun v => if h : v.val < n then x ⟨v.val, h⟩ else y ⟨v.val - n, by omega⟩

/-- `appendAssign x y (origVar n m v) = x v`. -/
@[simp] theorem appendAssign_origVar {n m : Nat} (x : Assignment n) (y : Assignment m)
    (v : Fin n) : appendAssign x y (origVar n m v) = x v := by
  dsimp only [appendAssign, origVar]
  simp only [v.isLt, ↓reduceDIte, Fin.eta]

/-- `appendAssign x y (extVar n m w) = y w`. -/
@[simp] theorem appendAssign_extVar {n m : Nat} (x : Assignment n) (y : Assignment m)
    (w : Fin m) : appendAssign x y (extVar n m w) = y w := by
  dsimp only [appendAssign, extVar]
  have hn : ¬(n + w.val < n) := by omega
  simp only [hn, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Evaluating a lifted clause `liftClauseF m c` on `appendAssign x y` equals `c.eval x`. -/
@[simp] theorem liftClauseF_eval {n : Nat} (m : Nat) (c : Clause n)
    (x : Assignment n) (y : Assignment m) :
    (liftClauseF m c).eval (appendAssign x y) = c.eval x := by
  induction c with
  | nil => rfl
  | cons lt ls ih =>
      change Clause.eval (⟨origVar n m lt.var, lt.sign⟩ :: liftClauseF m ls) (appendAssign x y) = _
      rw [Clause.eval_cons, Clause.eval_cons, ih]
      simp [Lit.eval]

/-- Evaluating a lifted CNF `liftCNFF m F` on `appendAssign x y` equals `F.eval x`. -/
@[simp] theorem liftCNFF_eval {n : Nat} (m : Nat) (F : CNF n)
    (x : Assignment n) (y : Assignment m) :
    (liftCNFF m F).eval (appendAssign x y) = F.eval x := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [liftCNFF, List.map_cons, CNF.eval, List.all_cons, liftClauseF_eval] at ih ⊢
      rw [ih]

/-- Predicate asserting that `Ext : CNF (n + m)` forms valid extension axioms over
`Fin n`: every assignment `x : Assignment n` extends to at least one `y : Assignment m`
satisfying `Ext`. -/
def ExtensionSatisfiable (n m : Nat) (Ext : CNF (n + m)) : Prop :=
  ∀ x : Assignment n, ∃ y : Assignment m, Ext.eval (appendAssign x y) = true

private theorem split_cnf_of_mem_append {n m : Nat} {F : CNF n} {Ext : CNF (n + m)}
    {c : Clause (n + m)} (hc : c ∈ liftCNFF m F ++ Ext) :
    (∃ c₀ ∈ F, liftClauseF m c₀ = c) ∨ c ∈ Ext := by
  rcases List.mem_append.mp hc with hF | hExt
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hF
    exact Or.inl ⟨c₀, hc₀, rfl⟩
  · exact Or.inr hExt

/-- **Extension-Axiom Invariance Theorem for `1-NBP(∧)` (`oneNBP_extension_invariance`):**
In ANY valid `P : OneNBPConjProof (liftCNFF m F ++ Ext)` where `Ext` satisfies
`ExtensionSatisfiable n m Ext`, every proof line `N` corresponds to a pair `(S_F, S_Ext)` with
`S_F ⊆ F` and `S_Ext ⊆ Ext` such that:
1. `evalOneNBP N (appendAssign x y) = (S_F.eval x && S_Ext.eval (appendAssign x y))`,
2. `evalOneNBP N (appendAssign x y) = true → S_F.eval x = true` for all `x, y`,
3. `S_F.eval x = true → ∃ y, evalOneNBP N (appendAssign x y) = true`, and
4. the final line has unsatisfiable `S_F`. -/
theorem oneNBP_extension_invariance {n m : Nat} {F : CNF n} {Ext : CNF (n + m)}
    (hext : ExtensionSatisfiable n m Ext) (P : OneNBPConjProof (liftCNFF m F ++ Ext)) :
    ∃ (pairs : List (CNF n × CNF (n + m))),
      pairs.length = P.steps.length ∧
      (∀ k : Nat, (hk : k < P.steps.length) →
        let N := (P.steps[k]).prog
        let S_F := (pairs.getD k ([], [])).1
        let S_Ext := (pairs.getD k ([], [])).2
        (∀ c ∈ S_F, c ∈ F) ∧
        (∀ c ∈ S_Ext, c ∈ Ext) ∧
        WellFormedOneNBP N = true ∧
        (∀ x y, evalOneNBP N (appendAssign x y) =
          (S_F.eval x && S_Ext.eval (appendAssign x y))) ∧
        (∀ x y, evalOneNBP N (appendAssign x y) = true → S_F.eval x = true) ∧
        (∀ x, S_F.eval x = true → ∃ y, evalOneNBP N (appendAssign x y) = true)) ∧
      ((pairs.getD (P.steps.length - 1) ([], [])).1).Unsatisfiable := by
  classical
  have hbuild : ∀ (ss : List (OneNBPConjStep (n + m))) (prevN : List (OneNBP (n + m)))
      (prevP : List (CNF n × CNF (n + m))),
      prevP.length = prevN.length →
      (∀ k : Nat, (hk : k < prevN.length) →
        let N := prevN[k]
        let S_F := (prevP.getD k ([], [])).1
        let S_Ext := (prevP.getD k ([], [])).2
        (∀ c ∈ S_F, c ∈ F) ∧
        (∀ c ∈ S_Ext, c ∈ Ext) ∧
        WellFormedOneNBP N = true ∧
        ∀ x y, evalOneNBP N (appendAssign x y) =
          (S_F.eval x && S_Ext.eval (appendAssign x y))) →
      oneNBPConjStepsValid (liftCNFF m F ++ Ext) prevN ss →
      ∃ fullP : List (CNF n × CNF (n + m)),
        fullP.length = (prevN ++ ss.map OneNBPConjStep.prog).length ∧
        ∀ k : Nat, (hk : k < (prevN ++ ss.map OneNBPConjStep.prog).length) →
          let Ns := prevN ++ ss.map OneNBPConjStep.prog
          let N := Ns[k]
          let S_F := (fullP.getD k ([], [])).1
          let S_Ext := (fullP.getD k ([], [])).2
          (∀ c ∈ S_F, c ∈ F) ∧
          (∀ c ∈ S_Ext, c ∈ Ext) ∧
          WellFormedOneNBP N = true ∧
          ∀ x y, evalOneNBP N (appendAssign x y) =
            (S_F.eval x && S_Ext.eval (appendAssign x y)) := by
    intro ss
    induction ss with
    | nil =>
        intro prevN prevP hlen hinv _
        exact ⟨prevP, by simpa using hlen, by simpa using hinv⟩
    | cons s ss ih =>
        intro prevN prevP hlen hinv hv
        rcases hv with ⟨hs_v, hss_v⟩
        have hstep : ∃ pr : CNF n × CNF (n + m),
            (∀ c ∈ pr.1, c ∈ F) ∧
            (∀ c ∈ pr.2, c ∈ Ext) ∧
            WellFormedOneNBP s.prog = true ∧
            ∀ x y, evalOneNBP s.prog (appendAssign x y) =
              (pr.1.eval x && pr.2.eval (appendAssign x y)) := by
          cases s with
          | axiomClause c N =>
              obtain ⟨hc, hwf, hev⟩ := hs_v
              dsimp only [OneNBPConjStep.prog]
              rcases split_cnf_of_mem_append hc with ⟨c₀, hc₀, rfl⟩ | hcE
              · refine ⟨([c₀], []), ?_, ?_, hwf, ?_⟩
                · intro d hd; obtain rfl := List.mem_singleton.mp hd; exact hc₀
                · intro _ h; cases h
                · intro x y; rw [hev (appendAssign x y), liftClauseF_eval]; simp [CNF.eval]
              · refine ⟨([], [c]), ?_, ?_, hwf, ?_⟩
                · intro _ h; cases h
                · intro d hd; obtain rfl := List.mem_singleton.mp hd; exact hcE
                · intro x y; rw [hev (appendAssign x y)]; simp [CNF.eval]
          | conjEquiv i j N =>
              obtain ⟨N₁, N₂, hi, hj, hwf, hev⟩ := hs_v
              have hi_lt : i < prevN.length := (List.getElem?_eq_some_iff.mp hi).1
              have hj_lt : j < prevN.length := (List.getElem?_eq_some_iff.mp hj).1
              have hN₁ : prevN[i] = N₁ := (List.getElem?_eq_some_iff.mp hi).2
              have hN₂ : prevN[j] = N₂ := (List.getElem?_eq_some_iff.mp hj).2
              obtain ⟨hF₁, hE₁, _, hev₁⟩ := hinv i hi_lt
              obtain ⟨hF₂, hE₂, _, hev₂⟩ := hinv j hj_lt
              rw [hN₁] at hev₁
              rw [hN₂] at hev₂
              let pr₁ := prevP.getD i ([], [])
              let pr₂ := prevP.getD j ([], [])
              dsimp only [OneNBPConjStep.prog]
              refine ⟨(pr₁.1 ++ pr₂.1, pr₁.2 ++ pr₂.2), fun d hd => ?_, fun d hd => ?_,
                hwf, fun x y => ?_⟩
              · rcases List.mem_append.mp hd with h | h
                · exact hF₁ d h
                · exact hF₂ d h
              · rcases List.mem_append.mp hd with h | h
                · exact hE₁ d h
                · exact hE₂ d h
              · rw [hev (appendAssign x y), hev₁ x y, hev₂ x y]
                simp only [pr₁, pr₂, cnf_eval_append]
                cases pr₁.1.eval x <;> cases pr₁.2.eval (appendAssign x y) <;>
                  cases pr₂.1.eval x <;> cases pr₂.2.eval (appendAssign x y) <;> rfl
        obtain ⟨pr, hF_pr, hE_pr, hwf_pr, hev_pr⟩ := hstep
        let Ns' := prevN ++ [s.prog]
        have hlen' : (prevP ++ [pr]).length = Ns'.length := by
          simp [Ns', List.length_append, hlen]
        have hinv' : ∀ k : Nat, (hk : k < Ns'.length) →
            let N := Ns'[k]
            let S_F := ((prevP ++ [pr]).getD k ([], [])).1
            let S_Ext := ((prevP ++ [pr]).getD k ([], [])).2
            (∀ c ∈ S_F, c ∈ F) ∧
            (∀ c ∈ S_Ext, c ∈ Ext) ∧
            WellFormedOneNBP N = true ∧
            ∀ x y, evalOneNBP N (appendAssign x y) =
              (S_F.eval x && S_Ext.eval (appendAssign x y)) := by
          intro k hk
          rw [show Ns'.length = prevN.length + 1 from by simp [Ns', List.length_append]] at hk
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · have hN : Ns'[k] = prevN[k] := List.getElem_append_left hlt
            have hP : (prevP ++ [pr]).getD k ([], []) = prevP.getD k ([], []) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hlt)]
            dsimp only; rw [hN, hP]; exact hinv k hlt
          · have hN : Ns'[prevN.length] = s.prog := by
              dsimp only [Ns']; simp
            have hP : (prevP ++ [pr]).getD prevN.length ([], []) = pr := by
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            dsimp only; rw [hN, hP]; exact ⟨hF_pr, hE_pr, hwf_pr, hev_pr⟩
        obtain ⟨fullP, hflen, hf_inv⟩ :=
          ih (prevN ++ [s.prog]) (prevP ++ [pr]) hlen' hinv' hss_v
        exact ⟨fullP, by simpa [List.append_assoc] using hflen,
          by simpa [List.append_assoc] using hf_inv⟩
  obtain ⟨pairs, hlen, hinv⟩ := hbuild P.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) P.valid
  simp only [List.nil_append, List.length_map, List.getElem_map] at hlen hinv
  refine ⟨pairs, hlen, fun k hk => ?_, ?_⟩
  · obtain ⟨hF, hE, hwf, hev⟩ := hinv k hk
    refine ⟨hF, hE, hwf, hev, fun x y hxy => ?_, fun x hxF => ?_⟩
    · rw [hev x y, Bool.and_eq_true] at hxy; exact hxy.1
    · obtain ⟨y, hyExt⟩ := hext x
      have hySub : (pairs.getD k ([], [])).2.eval (appendAssign x y) = true :=
        (CNF.eval_eq_true_iff _ _).mpr fun c hc =>
          (CNF.eval_eq_true_iff Ext _).mp hyExt c (hE c hc)
      exact ⟨y, by rw [hev x y, hxF, hySub]; rfl⟩
  · intro x
    let lastIdx := P.steps.length - 1
    have hlast_lt : lastIdx < P.steps.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos
    obtain ⟨_, hE, _, hev⟩ := hinv lastIdx hlast_lt
    have hget : P.steps[lastIdx] = P.steps.getLast P.nonempty :=
      (List.getLast_eq_getElem P.nonempty).symm
    obtain ⟨y, hyExt⟩ := hext x
    have hySub : (pairs.getD lastIdx ([], [])).2.eval (appendAssign x y) = true :=
      (CNF.eval_eq_true_iff _ _).mpr fun c hc =>
        (CNF.eval_eq_true_iff Ext _).mp hyExt c (hE c hc)
    have hfalse : evalOneNBP (P.steps[lastIdx]).prog (appendAssign x y) = false := by
      rw [hget, P.last_false, evalOneNBP_falseConst]
    rw [hev x y, hySub, Bool.and_true] at hfalse
    exact hfalse

/-- **Essential-Block Forced Query under Extension Axioms (`oneNBP_extension_must_query_block`):**
If `x` satisfies `S_F`, `y` witnesses `Ext`, and some `x'` agreeing with `x` outside `B ⊆ Fin n`
falsifies `S_F`, then any accepting trace of `N` on `appendAssign x y` MUST query at least
one variable `origVar n m v` with `v ∈ B`. -/
theorem oneNBP_extension_must_query_block {n m : Nat} {N : OneNBP (n + m)} {S_F : CNF n}
    (hwf : WellFormedOneNBP N = true)
    (hsound : ∀ x y, evalOneNBP N (appendAssign x y) = true → S_F.eval x = true)
    {x : Assignment n} {y : Assignment m} {qs : List (Fin (n + m))}
    (tr : OneNBPTrace N N.root qs) (hacc : tr.accepts (appendAssign x y) = true)
    {B : Finset (Fin n)} {x' : Assignment n}
    (hagree : ∀ v : Fin n, v ∉ B → x' v = x v) (hfals : S_F.eval x' = false) :
    ∃ v ∈ B, origVar n m v ∈ qs := by
  classical
  by_contra hno
  have hnot : ∀ v ∈ B, origVar n m v ∉ qs := fun v hv hm => hno ⟨v, hv, hm⟩
  have htr_agree : ∀ w ∈ qs, appendAssign x' y w = appendAssign x y w := by
    intro w hw
    dsimp only [appendAssign]
    dcases hn : w.val < n
    · simp only [hn, ↓reduceDIte]
      by_cases hB : (⟨w.val, hn⟩ : Fin n) ∈ B
      · exfalso
        have hmw : origVar n m ⟨w.val, hn⟩ = w := Fin.ext rfl
        exact hnot ⟨w.val, hn⟩ hB (hmw.symm ▸ hw)
      · exact hagree ⟨w.val, hn⟩ hB
    · simp only [hn, ↓reduceDIte]
  have hacc' : tr.accepts (appendAssign x' y) = true := by
    rw [OneNBPTrace.accepts_of_agree_on tr htr_agree]; exact hacc
  have hev' : evalOneNBP N (appendAssign x' y) = true := trace_accepts_imp_eval hwf tr hacc'
  have hsat' := hsound x' y hev'
  rw [hfals] at hsat'
  cases hsat'

/-- **Extension-Invariant `x`-Rectangle Cover (`oneNBP_extension_rectangle_cover`):**
When accepting traces of `(x, y(x))` for `x ∈ W` are split at `mid(x)` in `N`, for any fixed
`mid` the projection onto `Fin n` yields disjoint variable sets `L_x` (`qs₁|_x ⊆ L_x`) and
`Fin n \ L_x` (`qs₂|_x ⊆ Fin n \ L_x`) forming a combinatorial rectangle inside `Sat(S_F)`. -/
theorem oneNBP_extension_rectangle_cover {n m : Nat} {N : OneNBP (n + m)} {S_F : CNF n}
    (hwf : WellFormedOneNBP N = true)
    (hsound : ∀ x y, evalOneNBP N (appendAssign x y) = true → S_F.eval x = true)
    {W : Assignment n → Prop} (yOf : Assignment n → Assignment m)
    (midOf : ∀ x, W x → Nat)
    (qs1Of : ∀ x, W x → List (Fin (n + m))) (qs2Of : ∀ x, W x → List (Fin (n + m)))
    (preOf : ∀ x (hx : W x), OneNBPPrefix N N.root (midOf x hx) (qs1Of x hx))
    (sufOf : ∀ x (hx : W x), OneNBPTrace N (midOf x hx) (qs2Of x hx))
    (hpre_acc : ∀ x (hx : W x), (preOf x hx).accepts (appendAssign x (yOf x)) = true)
    (hsuf_acc : ∀ x (hx : W x), (sufOf x hx).accepts (appendAssign x (yOf x)) = true)
    (mid : Nat) :
    ∃ Lx : Finset (Fin n),
      (∀ x (hx : W x), midOf x hx = mid →
        ∀ v : Fin n, origVar n m v ∈ qs1Of x hx → v ∈ Lx) ∧
      (∀ x' (hx' : W x'), midOf x' hx' = mid →
        ∀ v : Fin n, origVar n m v ∈ qs2Of x' hx' → v ∉ Lx) ∧
      ∀ x₁ (hx₁ : W x₁) x₂ (hx₂ : W x₂),
        midOf x₁ hx₁ = mid → midOf x₂ hx₂ = mid →
        S_F.eval (fun v => if v ∈ Lx then x₁ v else x₂ v) = true := by
  classical
  let L_full : Finset (Fin (n + m)) := Finset.univ.filter fun w =>
    ∃ x : Assignment n, ∃ hx : W x, midOf x hx = mid ∧ w ∈ qs1Of x hx
  let Lx : Finset (Fin n) := Finset.univ.filter fun v => origVar n m v ∈ L_full
  refine ⟨Lx, ?_, ?_, ?_⟩
  · intro x hx hm v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hm, hv⟩⟩
  · intro x' hx' hm' v hv2 hvLx
    have hvL : origVar n m v ∈ L_full := (Finset.mem_filter.mp hvLx).2
    obtain ⟨x, hx, hm, hv1⟩ := (Finset.mem_filter.mp hvL).2
    have hpre : OneNBPPrefix N N.root mid (qs1Of x hx) := hm ▸ preOf x hx
    have hsuf : OneNBPTrace N mid (qs2Of x' hx') := hm' ▸ sufOf x' hx'
    have hnd := (trace_vars_subset_and_nodup hwf (hpre.concatTrace hsuf)).2
    exact List.disjoint_of_nodup_append hnd hv1 hv2
  · intro x₁ hx₁ x₂ hx₂ hm₁ hm₂
    let x_mix : Assignment n := fun v => if v ∈ Lx then x₁ v else x₂ v
    let y_mix : Assignment m := fun w => if extVar n m w ∈ L_full then yOf x₁ w else yOf x₂ w
    have hpre_ok : (preOf x₁ hx₁).accepts (appendAssign x_mix y_mix) = true := by
      have heq := OneNBPPrefix.accepts_of_agree_on (preOf x₁ hx₁)
        (x₁ := appendAssign x_mix y_mix) (x₂ := appendAssign x₁ (yOf x₁)) fun w hw => by
          have hwL : w ∈ L_full := Finset.mem_filter.mpr ⟨Finset.mem_univ w, x₁, hx₁, hm₁, hw⟩
          dsimp only [appendAssign]
          dcases hn : w.val < n
          · simp only [hn, ↓reduceDIte]
            have hvLx : (⟨w.val, hn⟩ : Fin n) ∈ Lx := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change (⟨w.val, by omega⟩ : Fin (n + m)) ∈ L_full
              simpa using hwL
            simp [x_mix, hvLx]
          · simp only [hn, ↓reduceDIte]
            have hwE : extVar n m ⟨w.val - n, by omega⟩ = w := by
              apply Fin.ext; dsimp only [extVar]; omega
            simp [y_mix, hwE, hwL]
      exact heq.trans (hpre_acc x₁ hx₁)
    have hsuf_ok : (sufOf x₂ hx₂).accepts (appendAssign x_mix y_mix) = true := by
      have heq := OneNBPTrace.accepts_of_agree_on (sufOf x₂ hx₂)
        (x₁ := appendAssign x_mix y_mix) (x₂ := appendAssign x₂ (yOf x₂)) fun w hw => by
          have hw_notL : w ∉ L_full := by
            intro hwL
            obtain ⟨x, hx, hm, hv1⟩ := (Finset.mem_filter.mp hwL).2
            have hpre_x : OneNBPPrefix N N.root mid (qs1Of x hx) := hm ▸ preOf x hx
            have hsuf_2 : OneNBPTrace N mid (qs2Of x₂ hx₂) := hm₂ ▸ sufOf x₂ hx₂
            have hnd := (trace_vars_subset_and_nodup hwf (hpre_x.concatTrace hsuf_2)).2
            exact List.disjoint_of_nodup_append hnd hv1 hw
          dsimp only [appendAssign]
          dcases hn : w.val < n
          · simp only [hn, ↓reduceDIte]
            have hv_notLx : (⟨w.val, hn⟩ : Fin n) ∉ Lx := by
              intro hvLx
              have hvL : origVar n m ⟨w.val, hn⟩ ∈ L_full := (Finset.mem_filter.mp hvLx).2
              have heq' : origVar n m ⟨w.val, hn⟩ = w := Fin.ext rfl
              exact hw_notL (heq' ▸ hvL)
            simp [x_mix, hv_notLx]
          · simp only [hn, ↓reduceDIte]
            have hwE : extVar n m ⟨w.val - n, by omega⟩ = w := by
              apply Fin.ext; dsimp only [extVar]; omega
            simp [y_mix, hwE, hw_notL]
      exact heq.trans (hsuf_acc x₂ hx₂)
    have hjoin : ∀ (m₁ m₂ : Nat) (p : OneNBPPrefix N N.root m₁ (qs1Of x₁ hx₁))
        (t : OneNBPTrace N m₂ (qs2Of x₂ hx₂)),
        m₁ = mid → m₂ = mid →
        p.accepts (appendAssign x_mix y_mix) = true →
        t.accepts (appendAssign x_mix y_mix) = true →
        S_F.eval x_mix = true := by
      intro m₁ m₂ p t hm1 hm2 hp ht
      subst hm1; subst hm2
      have hmix_acc : (p.concatTrace t).accepts (appendAssign x_mix y_mix) = true := by
        rw [OneNBPPrefix.concatTrace_accepts, hp, ht]; rfl
      exact hsound x_mix y_mix (trace_accepts_imp_eval hwf (p.concatTrace t) hmix_acc)
    exact hjoin _ _ (preOf x₁ hx₁) (sufOf x₂ hx₂) hm₁ hm₂ hpre_ok hsuf_ok

/-- **Extension-Axiom Invariance Corollary for `OBDD(∧, reorder)`
(`obddReorderConj_extension_invariance`):**
Any `OBDDReorderConjProof (liftCNFF m F ++ Ext)` embeds into `1-BP(∧)` / `1-NBP(∧)` and
inherits the exact `(S_F, S_Ext)` decomposition and `x`-rectangle invariance. -/
theorem obddReorderConj_extension_invariance {n m : Nat} {F : CNF n} {Ext : CNF (n + m)}
    (hext : ExtensionSatisfiable n m Ext) (P : OBDDReorderConjProof (liftCNFF m F ++ Ext)) :
    ∃ (pairs : List (CNF n × CNF (n + m))),
      pairs.length = P.steps.length ∧
      (∀ k : Nat, (hk : k < P.steps.length) →
        let L := (P.steps[k]).line
        let S_F := (pairs.getD k ([], [])).1
        let S_Ext := (pairs.getD k ([], [])).2
        (∀ c ∈ S_F, c ∈ F) ∧
        (∀ c ∈ S_Ext, c ∈ Ext) ∧
        WellOrderedOBDD L.ord L.obdd = true ∧
        (∀ x y, evalOBDD L.obdd (appendAssign x y) =
          (S_F.eval x && S_Ext.eval (appendAssign x y))) ∧
        (∀ x y, evalOBDD L.obdd (appendAssign x y) = true → S_F.eval x = true) ∧
        (∀ x, S_F.eval x = true → ∃ y, evalOBDD L.obdd (appendAssign x y) = true)) ∧
      ((pairs.getD (P.steps.length - 1) ([], [])).1).Unsatisfiable := by
  let P1 := (obddReorderConj_embeds_in_oneBPConj P).proof
  obtain ⟨pairs, hlen, hinv, huns⟩ := oneNBP_extension_invariance hext P1
  have hlen_p : P1.steps.length = P.steps.length := List.length_map _
  refine ⟨pairs, hlen.trans hlen_p, fun k hk => ?_, hlen_p ▸ huns⟩
  have hk1 : k < P1.steps.length := hlen_p ▸ hk
  obtain ⟨hF, hE, _, hev, hso, hsa⟩ := hinv k hk1
  have hanc := (obddReorderConj_ancClauses_spec P).2 k hk
  have hp_eq : (P1.steps[k]).prog = obddToOneNBP (P.steps[k]).line.obdd := by
    let mapped := P.steps.map OBDDReorderConjStep.toOneNBP
    have hget : P1.steps[k] = mapped[k]'(by dsimp only [mapped]; rw [List.length_map]; exact hk) := rfl
    rw [hget]
    dsimp only [mapped]
    rw [List.getElem_map]
    cases P.steps[k] <;> rfl
  have hsp := obddToOneNBP_spec hanc.2.1
  refine ⟨hF, hE, hanc.2.1, fun x y => ?_, fun x y hxy => ?_, fun x hx => ?_⟩
  · rw [← hsp.2.2.2 (appendAssign x y), ← hp_eq]; exact hev x y
  · rw [← hsp.2.2.2 (appendAssign x y), ← hp_eq] at hxy; exact hso x y hxy
  · obtain ⟨y, hy⟩ := hsa x hx
    exact ⟨y, by rw [← hsp.2.2.2 (appendAssign x y), ← hp_eq]; exact hy⟩

/-- Per-step base-clause projection helper for `oneNBPExtFClauses`. -/
private def oneNBPExtStepF {n m : Nat} (F : CNF n) (prev : List (CNF n)) :
    OneNBPConjStep (n + m) → CNF n
  | .axiomClause c _ => (F.filter fun c₀ => decide (liftClauseF m c₀ = c)).take 1
  | .conjEquiv i j _ => prev.getD i [] ++ prev.getD j []

/-- Extension-clause splitter tracking only clauses originating from base formula `F`. -/
def oneNBPExtFClauses {n m : Nat} (F : CNF n) :
    List (CNF n) → List (OneNBPConjStep (n + m)) → List (CNF n)
  | prev, [] => prev
  | prev, s :: ss =>
      oneNBPExtFClauses F (prev ++ [oneNBPExtStepF F prev s]) ss

private theorem oneNBPExtFClauses_prefix {n m : Nat} (F : CNF n) :
    ∀ (ss : List (OneNBPConjStep (n + m))) (prev : List (CNF n)),
      ∃ tail : List (CNF n), oneNBPExtFClauses F prev ss = prev ++ tail
  | [], prev => ⟨[], by simp [oneNBPExtFClauses]⟩
  | s :: ss, prev => by
      let S_s := oneNBPExtStepF F prev s
      obtain ⟨tail, htail⟩ := oneNBPExtFClauses_prefix F ss (prev ++ [S_s])
      exact ⟨S_s :: tail, by
        dsimp only [oneNBPExtFClauses]; rw [htail]; simp [S_s, List.append_assoc]⟩

/-- Structural recurrence for `oneNBPExtFClauses`: every step `k` is either empty, a single
clause `[c]` of `F`, or the concatenation of two strictly earlier clause lists `S_i ++ S_j`. -/
theorem oneNBPExtFClauses_recur {n m : Nat} {F : CNF n} {Ext : CNF (n + m)}
    (P : OneNBPConjProof (liftCNFF m F ++ Ext)) :
    ∀ k : Nat, k < P.steps.length →
      let Cs := oneNBPExtFClauses F [] P.steps
      (Cs.getD k [] = [] ∨ ∃ c : Clause n, Cs.getD k [] = [c]) ∨
      ∃ i j : Nat, i < k ∧ j < k ∧ Cs.getD k [] = Cs.getD i [] ++ Cs.getD j [] := by
  have hrec : ∀ (ss : List (OneNBPConjStep (n + m))) (prevN : List (OneNBP (n + m)))
      (prevC : List (CNF n)), prevC.length = prevN.length →
      oneNBPConjStepsValid (liftCNFF m F ++ Ext) prevN ss →
      ∀ k : Nat, prevC.length ≤ k → k < prevC.length + ss.length →
      let Cs := oneNBPExtFClauses F prevC ss
      (Cs.getD k [] = [] ∨ ∃ c : Clause n, Cs.getD k [] = [c]) ∨
      ∃ i j : Nat, i < k ∧ j < k ∧ Cs.getD k [] = Cs.getD i [] ++ Cs.getD j [] := by
    intro ss
    induction ss with
    | nil => intro prevN prevC _ _ k h1 h2; simp at h1 h2; omega
    | cons s ss ih =>
        intro prevN prevC hlen hv k hge hlt
        rcases hv with ⟨hs_v, hss_v⟩
        let S_s := oneNBPExtStepF F prevC s
        rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · obtain ⟨tail, htail⟩ := oneNBPExtFClauses_prefix F ss (prevC ++ [S_s])
          have hget_at : (prevC ++ [S_s] ++ tail).getD prevC.length [] = S_s := by
            simp only [List.getD_eq_getElem?_getD, List.append_assoc,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.singleton_append,
              List.getElem?_cons_zero, Option.getD_some]
          have hget_lt : ∀ m', m' < prevC.length →
              (prevC ++ [S_s] ++ tail).getD m' [] = prevC.getD m' [] :=
            fun m' hm' => by simp only [List.getD_eq_getElem?_getD, List.append_assoc,
              List.getElem?_append_left hm']
          dsimp only [oneNBPExtFClauses]
          change ((oneNBPExtFClauses F (prevC ++ [S_s]) ss).getD prevC.length [] = [] ∨
            ∃ c : Clause n, (oneNBPExtFClauses F (prevC ++ [S_s]) ss).getD prevC.length [] = [c]) ∨
            ∃ i j : Nat, i < prevC.length ∧ j < prevC.length ∧
              (oneNBPExtFClauses F (prevC ++ [S_s]) ss).getD prevC.length [] =
              (oneNBPExtFClauses F (prevC ++ [S_s]) ss).getD i [] ++
              (oneNBPExtFClauses F (prevC ++ [S_s]) ss).getD j []
          rw [htail, hget_at]
          cases s with
          | axiomClause c _ =>
              left
              cases hf : F.filter fun c₀ => decide (liftClauseF m c₀ = c) with
              | nil => exact Or.inl (by simp [S_s, oneNBPExtStepF, hf])
              | cons c₀ _ => exact Or.inr ⟨c₀, by simp [S_s, oneNBPExtStepF, hf]⟩
          | conjEquiv i j _ =>
              right
              obtain ⟨_, _, hi, hj, _, _⟩ := hs_v
              have hi_lt : i < prevC.length := hlen ▸ (List.getElem?_eq_some_iff.mp hi).1
              have hj_lt : j < prevC.length := hlen ▸ (List.getElem?_eq_some_iff.mp hj).1
              exact ⟨i, j, hi_lt, hj_lt, by
                dsimp only [S_s, oneNBPExtStepF]
                rw [List.append_assoc]
                simp only [List.getD_eq_getElem?_getD, List.singleton_append,
                  List.getElem?_append_left hi_lt, List.getElem?_append_left hj_lt]⟩
        · exact ih (prevN ++ [s.prog]) (prevC ++ [S_s]) (by simp [hlen]) hss_v k
            (by simp; omega) (by simp at hlt ⊢; omega)
  intro k hk
  exact hrec P.steps [] [] rfl P.valid k (Nat.zero_le _) (by simpa using hk)

/-- Soundness/completeness invariant pairing `oneNBPExtFClauses` with an arbitrary satisfiable
extension `Ext`. -/
theorem oneNBPExtFClauses_spec {n m : Nat} {F : CNF n} {Ext : CNF (n + m)}
    (hext : ExtensionSatisfiable n m Ext) (P : OneNBPConjProof (liftCNFF m F ++ Ext)) :
    (oneNBPExtFClauses F [] P.steps).length = P.steps.length ∧
    (∀ k : Nat, (hk : k < P.steps.length) →
      let N := (P.steps[k]).prog
      let S_F := (oneNBPExtFClauses F [] P.steps).getD k []
      (∀ c ∈ S_F, c ∈ F) ∧
      WellFormedOneNBP N = true ∧
      (∀ x y, evalOneNBP N (appendAssign x y) = true → S_F.eval x = true) ∧
      (∀ x, S_F.eval x = true → ∃ y, evalOneNBP N (appendAssign x y) = true)) ∧
    ((oneNBPExtFClauses F [] P.steps).getD (P.steps.length - 1) []).Unsatisfiable := by
  have hbuild : ∀ (ss : List (OneNBPConjStep (n + m))) (prevN : List (OneNBP (n + m)))
      (prevC : List (CNF n)) (prevE : List (CNF (n + m))),
      prevC.length = prevN.length → prevE.length = prevN.length →
      (∀ k : Nat, (hk : k < prevN.length) →
        let N := prevN[k]
        let S_F := prevC.getD k []
        let S_E := prevE.getD k []
        (∀ c ∈ S_F, c ∈ F) ∧ (∀ c ∈ S_E, c ∈ Ext) ∧ WellFormedOneNBP N = true ∧
        ∀ x y, evalOneNBP N (appendAssign x y) = (S_F.eval x && S_E.eval (appendAssign x y))) →
      oneNBPConjStepsValid (liftCNFF m F ++ Ext) prevN ss →
      (oneNBPExtFClauses F prevC ss).length = prevN.length + ss.length ∧
      ∃ fullE : List (CNF (n + m)), fullE.length = prevN.length + ss.length ∧
        ∀ k : Nat, (hk : k < (prevN ++ ss.map OneNBPConjStep.prog).length) →
          let Ns := prevN ++ ss.map OneNBPConjStep.prog
          let N := Ns[k]
          let S_F := (oneNBPExtFClauses F prevC ss).getD k []
          let S_E := fullE.getD k []
          (∀ c ∈ S_F, c ∈ F) ∧ (∀ c ∈ S_E, c ∈ Ext) ∧ WellFormedOneNBP N = true ∧
          ∀ x y, evalOneNBP N (appendAssign x y) = (S_F.eval x && S_E.eval (appendAssign x y)) := by
    intro ss
    induction ss with
    | nil =>
        intro prevN prevC prevE hlenC hlenE hinv _
        dsimp only [oneNBPExtFClauses]
        refine ⟨by simpa using hlenC, prevE, by simpa using hlenE, fun k hk => ?_⟩
        simpa using hinv k (by simpa using hk)
    | cons s ss ih =>
        intro prevN prevC prevE hlenC hlenE hinv hv
        rcases hv with ⟨hs_v, hss_v⟩
        have hs_spec : ∃ (S_E : CNF (n + m)),
            let S_F : CNF n := oneNBPExtStepF F prevC s
            (∀ c ∈ S_F, c ∈ F) ∧ (∀ c ∈ S_E, c ∈ Ext) ∧ WellFormedOneNBP s.prog = true ∧
            ∀ x y, evalOneNBP s.prog (appendAssign x y) =
              (CNF.eval S_F x && CNF.eval S_E (appendAssign x y)) := by
          cases s with
          | axiomClause c N =>
              obtain ⟨hc_mem, hwf, hev⟩ := hs_v
              dsimp only [OneNBPConjStep.prog, oneNBPExtStepF]
              by_cases hexF : ∃ c₀ ∈ F, liftClauseF m c₀ = c
              · obtain ⟨c₀, hc₀, rfl⟩ := hexF
                have hfilt :
                    (F.filter fun d => decide (liftClauseF m d = liftClauseF m c₀)).take 1 = [c₀] := by
                  have hinj : ∀ d₁ d₂ : Clause n, liftClauseF m d₁ = liftClauseF m d₂ → d₁ = d₂ := by
                    intro d₁ d₂ h; dsimp only [liftClauseF] at h; clear * - h
                    induction d₁ generalizing d₂ with
                    | nil => cases d₂ <;> simp at h ⊢
                    | cons a as iha =>
                        cases d₂ with
                        | nil => simp at h
                        | cons b bs =>
                            simp only [List.map_cons, List.cons.injEq] at h
                            have hva : a.var = b.var :=
                              Fin.ext (congrArg (fun l : Lit (n + m) => l.var.val) h.1)
                            have hsa : a.sign = b.sign := congrArg (fun l : Lit (n + m) => l.sign) h.1
                            have hab : a = b := by cases a; cases b; cases hva; cases hsa; rfl
                            exact congrArg₂ (· :: ·) hab (iha bs h.2)
                  have halleq :
                      ∀ d ∈ F.filter (fun d => decide (liftClauseF m d = liftClauseF m c₀)), d = c₀ :=
                    fun d hd => hinj d c₀ (decide_eq_true_eq.mp (List.mem_filter.mp hd).2)
                  have hc₀_in : c₀ ∈ F.filter (fun d => decide (liftClauseF m d = liftClauseF m c₀)) :=
                    List.mem_filter.mpr ⟨hc₀, decide_eq_true rfl⟩
                  cases hfs : F.filter (fun d => decide (liftClauseF m d = liftClauseF m c₀)) with
                  | nil => rw [hfs] at hc₀_in; cases hc₀_in
                  | cons y ys =>
                      have hy : y = c₀ := halleq y (hfs ▸ List.mem_cons_self)
                      simp [hy]
                refine ⟨[], ?_, (fun _ h => by cases h), hwf, fun x y => ?_⟩
                · rw [hfilt]; intro d hd; exact (List.mem_singleton.mp hd) ▸ hc₀
                · rw [hfilt, hev (appendAssign x y)]; simp [CNF.eval, liftClauseF_eval]
              · have hnil : F.filter (fun d => decide (liftClauseF m d = c)) = [] :=
                  List.filter_eq_nil_iff.mpr fun d hd hc => hexF ⟨d, hd, decide_eq_true_eq.mp hc⟩
                have hcE : c ∈ Ext := by
                  rcases List.mem_append.mp hc_mem with hF | hE
                  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hF; exact absurd ⟨d, hd, rfl⟩ hexF
                  · exact hE
                refine ⟨[c], ?_, (fun d hd => (List.mem_singleton.mp hd) ▸ hcE), hwf, fun x y => ?_⟩
                · rw [hnil, List.take_nil]; intro _ h; cases h
                · rw [hnil, List.take_nil, hev (appendAssign x y)]; simp [CNF.eval]
          | conjEquiv i j N =>
              obtain ⟨N₁, N₂, hi, hj, hwf, hev⟩ := hs_v
              have hi_lt : i < prevN.length := (List.getElem?_eq_some_iff.mp hi).1
              have hj_lt : j < prevN.length := (List.getElem?_eq_some_iff.mp hj).1
              have hN₁ : prevN[i] = N₁ := (List.getElem?_eq_some_iff.mp hi).2
              have hN₂ : prevN[j] = N₂ := (List.getElem?_eq_some_iff.mp hj).2
              obtain ⟨hF₁, hE₁, _, hev₁⟩ := hinv i hi_lt
              obtain ⟨hF₂, hE₂, _, hev₂⟩ := hinv j hj_lt
              rw [hN₁] at hev₁; rw [hN₂] at hev₂
              refine ⟨prevE.getD i [] ++ prevE.getD j [],
                fun d hd => (List.mem_append.mp hd).elim (hF₁ d) (hF₂ d),
                fun d hd => (List.mem_append.mp hd).elim (hE₁ d) (hE₂ d), hwf, fun x y => ?_⟩
              dsimp only [OneNBPConjStep.prog, oneNBPExtStepF]
              rw [hev (appendAssign x y), hev₁ x y, hev₂ x y]
              simp only [CNF.eval, List.all_append]
              cases (prevC.getD i []).all (fun c => c.eval x) <;>
                cases (prevE.getD i []).all (fun c => c.eval (appendAssign x y)) <;>
                cases (prevC.getD j []).all (fun c => c.eval x) <;>
                cases (prevE.getD j []).all (fun c => c.eval (appendAssign x y)) <;> rfl
        obtain ⟨S_E, hF_s, hE_s, hwf_s, hev_s⟩ := hs_spec
        let S_F := oneNBPExtStepF F prevC s
        let Ns' := prevN ++ [s.prog]
        have hlenC' : (prevC ++ [S_F]).length = Ns'.length := by simp [Ns', hlenC]
        have hlenE' : (prevE ++ [S_E]).length = Ns'.length := by simp [Ns', hlenE]
        have hinv' : ∀ k : Nat, (hk : k < Ns'.length) →
            let N := Ns'[k]
            let SF := (prevC ++ [S_F]).getD k []
            let SE := (prevE ++ [S_E]).getD k []
            (∀ c ∈ SF, c ∈ F) ∧ (∀ c ∈ SE, c ∈ Ext) ∧ WellFormedOneNBP N = true ∧
            ∀ x y, evalOneNBP N (appendAssign x y) = (SF.eval x && SE.eval (appendAssign x y)) := by
          intro k hk
          rw [show Ns'.length = prevN.length + 1 from by simp [Ns']] at hk
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · have hN : Ns'[k] = prevN[k] := List.getElem_append_left hlt
            have hC : (prevC ++ [S_F]).getD k [] = prevC.getD k [] := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenC.symm ▸ hlt)]
            have hE : (prevE ++ [S_E]).getD k [] = prevE.getD k [] := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenE.symm ▸ hlt)]
            dsimp only; rw [hN, hC, hE]; exact hinv k hlt
          · have hN : Ns'[prevN.length] = s.prog := by dsimp [Ns']; simp
            have hC : (prevC ++ [S_F]).getD prevN.length [] = S_F := by
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_of_eq hlenC), hlenC, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            have hE : (prevE ++ [S_E]).getD prevN.length [] = S_E := by
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_of_eq hlenE), hlenE, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            dsimp only; rw [hN, hC, hE]; exact ⟨hF_s, hE_s, hwf_s, hev_s⟩
        obtain ⟨hlenF, fullE, hlenFE, hinvF⟩ := ih Ns' (prevC ++ [S_F]) (prevE ++ [S_E]) hlenC' hlenE' hinv' hss_v
        refine ⟨by dsimp [oneNBPExtFClauses]; rw [hlenF]; simp [Ns']; omega, fullE,
          by rw [hlenFE]; simp [Ns']; omega, fun k hk => ?_⟩
        have hk' : k < (Ns' ++ ss.map OneNBPConjStep.prog).length := by
          dsimp only [Ns']; simpa [List.append_assoc] using hk
        simpa only [Ns', List.map_cons, List.append_assoc, List.singleton_append,
          oneNBPExtFClauses] using hinvF k hk'
  obtain ⟨hlenF, fullE, _, hinv⟩ := hbuild P.steps [] [] [] rfl rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) P.valid
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.length_map,
    List.getElem_map] at hlenF hinv
  refine ⟨hlenF, fun k hk => ?_, ?_⟩
  · obtain ⟨hF, hE, hwf, hev⟩ := hinv k hk
    refine ⟨hF, hwf, fun x y hxy => ?_, fun x hxF => ?_⟩
    · rw [hev x y, Bool.and_eq_true] at hxy; exact hxy.1
    · obtain ⟨y, hyExt⟩ := hext x
      have hySub : (fullE.getD k []).eval (appendAssign x y) = true :=
        (CNF.eval_eq_true_iff _ _).mpr fun c hc => (CNF.eval_eq_true_iff Ext _).mp hyExt c (hE c hc)
      exact ⟨y, by rw [hev x y, hxF, hySub]; rfl⟩
  · intro x
    let lastIdx := P.steps.length - 1
    have hlast_lt : lastIdx < P.steps.length := Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos
    obtain ⟨_, hE, _, hev⟩ := hinv lastIdx hlast_lt
    have hget : P.steps[lastIdx] = P.steps.getLast P.nonempty := (List.getLast_eq_getElem P.nonempty).symm
    obtain ⟨y, hyExt⟩ := hext x
    have hySub : (fullE.getD lastIdx []).eval (appendAssign x y) = true :=
      (CNF.eval_eq_true_iff _ _).mpr fun c hc => (CNF.eval_eq_true_iff Ext _).mp hyExt c (hE c hc)
    have hfalse : evalOneNBP (P.steps[lastIdx]).prog (appendAssign x y) = false := by
      rw [hget, P.last_false, evalOneNBP_falseConst]
    rw [hev x y, hySub, Bool.and_true] at hfalse
    exact hfalse

/-! ## Section 4: Reusable List Counting and `xorList` Utilities -/

/-- Length of a `Nodup` list is bounded by the length of any superset list. -/
theorem mix_nodup_len_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
      have hnd_c := List.nodup_cons.mp hnd
      have hx : x ∈ l₂ := hsub x List.mem_cons_self
      let l₂' := l₂.erase x
      have hsub' : ∀ y ∈ xs, y ∈ l₂' := fun y hy =>
        (List.mem_erase_of_ne (fun h => hnd_c.1 (by subst h; exact hy))).mpr
          (hsub y (List.mem_cons_of_mem _ hy))
      have ih := mix_nodup_len_le xs l₂' hnd_c.2 hsub'
      have hlen : l₂'.length + 1 = l₂.length := by
        have h1 := List.length_erase_of_mem hx
        have h2 := List.length_pos_of_mem hx
        dsimp only [l₂']; omega
      rw [List.length_cons, ← hlen]
      exact Nat.succ_le_succ ih

/-- Enumerate all `k`-element sublists of `xs` in order. -/
def mixSubsets {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (mixSubsets k xs).map (x :: ·) ++ mixSubsets (k + 1) xs

/-- Exact length `xs.length.choose k` of `mixSubsets k xs`. -/
theorem mixSubsets_length {α : Type} :
    ∀ (k : Nat) (xs : List α), (mixSubsets k xs).length = xs.length.choose k
  | 0, xs => by simp [mixSubsets]
  | _ + 1, [] => by simp [mixSubsets]
  | k + 1, x :: xs => by
      rw [mixSubsets, List.length_append, List.length_map,
        mixSubsets_length k xs, mixSubsets_length (k + 1) xs,
        List.length_cons, Nat.choose_succ_succ]

/-- Membership characterization of `mixSubsets k xs` as length-`k` sublists. -/
theorem mem_mixSubsets_iff {α : Type} :
    ∀ (k : Nat) (xs l : List α), l ∈ mixSubsets k xs ↔ l.length = k ∧ l.Sublist xs
  | 0, xs, l => by
      simp only [mixSubsets, List.mem_singleton]
      exact ⟨fun h => ⟨h ▸ rfl, h ▸ List.nil_sublist xs⟩,
        fun ⟨hlen, _⟩ => List.eq_nil_of_length_eq_zero hlen⟩
  | k + 1, [], l => by
      simp only [mixSubsets, List.not_mem_nil, false_iff]
      rintro ⟨hlen, hsub⟩
      obtain rfl := List.sublist_nil.mp hsub
      simp at hlen
  | k + 1, x :: xs, l => by
      rw [mixSubsets, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨l', hl', rfl⟩ | hl)
        · obtain ⟨hlen, hsub⟩ := (mem_mixSubsets_iff k xs l').mp hl'
          exact ⟨by simp [hlen], List.Sublist.cons_cons x hsub⟩
        · obtain ⟨hlen, hsub⟩ := (mem_mixSubsets_iff (k + 1) xs l).mp hl
          exact ⟨hlen, List.Sublist.cons x hsub⟩
      · rintro ⟨hlen, hsub⟩
        cases hsub with
        | cons _ hsub' =>
            exact Or.inr ((mem_mixSubsets_iff (k + 1) xs l).mpr ⟨hlen, hsub'⟩)
        | @cons_cons l' _ _ hsub' =>
            exact Or.inl ⟨l', (mem_mixSubsets_iff k xs l').mpr ⟨by simp_all, hsub'⟩, rfl⟩

/-- Enumerate all `k`-tuples of elements from `L`. -/
def mixTuples {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | L, k + 1 => L.flatMap fun x => (mixTuples L k).map (x :: ·)

/-- Exact length `L.length ^ k` of `mixTuples L k`. -/
theorem mixTuples_length {α : Type} (L : List α) :
    ∀ k : Nat, (mixTuples L k).length = L.length ^ k
  | 0 => by simp [mixTuples]
  | k + 1 => by
      rw [mixTuples]
      have hflat : ∀ xs : List α,
          (xs.flatMap fun x => (mixTuples L k).map (x :: ·)).length = xs.length * L.length ^ k := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map,
              mixTuples_length L k, ih, List.length_cons]
            ring
      rw [hflat L, Nat.pow_succ, Nat.mul_comm]

/-- Membership characterization of `mixTuples L k`. -/
theorem mem_mixTuples_iff {α : Type} (L : List α) :
    ∀ (k : Nat) (ps : List α), ps ∈ mixTuples L k ↔ ps.length = k ∧ ∀ x ∈ ps, x ∈ L
  | 0, ps => by
      simp only [mixTuples, List.mem_singleton]
      exact ⟨fun h => ⟨h ▸ rfl, fun _ hm => by subst h; cases hm⟩,
        fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩
  | k + 1, ps => by
      rw [mixTuples, List.mem_flatMap]
      constructor
      · rintro ⟨x, hx, hps⟩
        obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hps
        obtain ⟨hl, hall⟩ := (mem_mixTuples_iff L k xs).mp hxs
        exact ⟨by simp [hl], fun z hz =>
          (List.mem_cons.mp hz).elim (fun h => h ▸ hx) (hall z)⟩
      · rintro ⟨hl, hall⟩
        cases ps with
        | nil => cases hl
        | cons x xs =>
            exact ⟨x, hall x List.mem_cons_self, List.mem_map.mpr ⟨xs,
              (mem_mixTuples_iff L k xs).mpr ⟨by simp_all,
                fun z hz => hall z (List.mem_cons_of_mem x hz)⟩, rfl⟩⟩

/-- Filtered `flatMap` length splits as sum of filtered branch lengths. -/
theorem mix_filter_flatMap_length {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    ((xs.flatMap f).filter p).length = (xs.map fun x => ((f x).filter p).length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons,
        List.sum_cons]

/-- Filtered `k`-tuples where every coordinate satisfies `q`. -/
theorem filter_all_mixTuples_length {α : Type} (L : List α) (q : α → Bool) :
    ∀ k : Nat, ((mixTuples L k).filter (fun ps => ps.all q)).length = (L.filter q).length ^ k
  | 0 => by simp [mixTuples, List.filter_cons]
  | k + 1 => by
      dsimp only [mixTuples]; rw [mix_filter_flatMap_length]
      have hterm : ∀ x : α, (((mixTuples L k).map (x :: ·)).filter (fun ps => ps.all q)).length =
          if q x = true then (L.filter q).length ^ k else 0 := fun x => by
        rw [List.filter_map, List.length_map]
        change ((mixTuples L k).filter (fun ps => (x :: ps).all q)).length = _
        by_cases hqx : q x = true
        · simp only [hqx, ↓reduceIte]
          rw [List.filter_congr (fun ps _ => show (x :: ps).all q = ps.all q by simp [hqx]),
            filter_all_mixTuples_length L q k]
        · have hqf := Bool.eq_false_iff.mpr hqx
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
          rw [List.filter_congr (fun ps _ => show (x :: ps).all q = false by simp [hqf]),
            List.filter_false, List.length_nil]
      rw [show (L.map fun x => (((mixTuples L k).map (x :: ·)).filter (fun ps => ps.all q)).length).sum =
        (L.map fun x => if q x = true then (L.filter q).length ^ k else 0).sum from
        congrArg List.sum (List.map_congr_left fun x _ => hterm x)]
      have hsum : ∀ xs : List α,
          (xs.map fun x => if q x = true then (L.filter q).length ^ k else 0).sum =
            (xs.filter q).length * (L.filter q).length ^ k := fun xs => by
        induction xs with
        | nil => simp
        | cons x xs ih =>
            rw [List.map_cons, List.sum_cons, List.filter_cons]
            cases q x <;> (simp [ih, Nat.add_mul]; try ring)
      rw [hsum L, Nat.pow_succ, Nat.mul_comm]

/-- Length of `xs.erase x` when `x ∈ xs`. -/
theorem mix_length_erase_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → (xs.erase x).length = xs.length - 1
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [List.erase]
      by_cases hxy : y = x
      · simp [hxy]
      · have hx := (List.mem_cons.mp h).resolve_left (Ne.symm hxy)
        have hpos := List.length_pos_of_mem hx
        simp [beq_false_of_ne hxy, mix_length_erase_mem hx]; omega

/-- `List.erase` preserves `List.Nodup`. -/
theorem mix_nodup_erase {α : Type} [DecidableEq α] (x : α) :
    ∀ {xs : List α}, xs.Nodup → (xs.erase x).Nodup
  | [], _ => List.nodup_nil
  | y :: ys, hnd => by
      obtain ⟨hny, hys⟩ := List.nodup_cons.mp hnd; dsimp only [List.erase]
      by_cases hxy : y = x
      · simp [hxy, hys]
      · simp only [beq_false_of_ne hxy]
        exact List.nodup_cons.mpr ⟨fun hmem => hny (List.mem_of_mem_erase hmem), mix_nodup_erase x hys⟩

/-- Membership characterization of `xs.erase x` for `Nodup` lists. -/
theorem mix_mem_erase_iff {α : Type} [DecidableEq α] {x z : α} :
    ∀ {xs : List α}, xs.Nodup → (z ∈ xs.erase x ↔ z ∈ xs ∧ z ≠ x)
  | [], _ => by simp
  | y :: ys, hnd => by
      obtain ⟨hny, hys⟩ := List.nodup_cons.mp hnd; dsimp only [List.erase]
      by_cases hyx : y = x
      · subst hyx; simp only [beq_self_eq_true, List.mem_cons]
        exact ⟨fun h => ⟨Or.inr h, fun he => hny (he ▸ h)⟩, fun ⟨h1, h2⟩ => h1.resolve_left h2⟩
      · rw [beq_false_of_ne hyx]; simp only [List.mem_cons, mix_mem_erase_iff hys]
        exact ⟨by rintro (rfl | ⟨hz, hzx⟩); exact ⟨Or.inl rfl, hyx⟩; exact ⟨Or.inr hz, hzx⟩,
          by rintro ⟨(rfl | hz), hzx⟩; exact Or.inl rfl; exact Or.inr ⟨hz, hzx⟩⟩

/-- Commutativity of two `List.erase` operations. -/
theorem mix_erase_comm {α : Type} [DecidableEq α] (a b : α) :
    ∀ (xs : List α), (xs.erase a).erase b = (xs.erase b).erase a
  | [] => rfl
  | x :: xs => by
      dsimp only [List.erase]
      by_cases hxa : x = a <;> by_cases hxb : x = b
      · subst hxa; subst hxb; rfl
      · subst hxa; simp [beq_false_of_ne hxb]
      · subst hxb; simp [beq_false_of_ne hxa]
      · simp [beq_false_of_ne hxa, beq_false_of_ne hxb, mix_erase_comm a b xs]

/-- `List.flatMap` preserves `Nodup` when branches are `Nodup` and pairwise disjoint. -/
theorem mix_nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup) (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ b ∈ f x, b ∉ f y) : (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd; rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hf x List.mem_cons_self, ih hxs (fun y hy => hf y (List.mem_cons_of_mem x hy))
        (fun a ha b hb hne z hza => hdisj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hne z hza),
        fun a ha b hb heq => by
          obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb
          exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) (fun h => hx (h ▸ hy)) a ha (heq ▸ hby)⟩

/-- `List.map` preserves `Nodup` when `g` is injective on `l`. -/
theorem mix_nodup_map_on {α β : Type} {g : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → (l.map g).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hmem => by
        obtain ⟨y, hy, hgy⟩ := List.mem_map.mp hmem
        exact hx ((hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hgy) ▸ hy),
        mix_nodup_map_on hxs (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩

/-- Decompose a `Nodup` list `dom` containing `U` as a permutation of `U ++ rest`. -/
theorem mix_perm_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (U dom : List α), U.Nodup → dom.Nodup → (∀ u ∈ U, u ∈ dom) →
      ∃ rest : List α, dom.Perm (U ++ rest) ∧ (U ++ rest).Nodup
  | [], dom, _, hdom, _ => ⟨dom, List.Perm.refl dom, hdom⟩
  | u :: us, dom, hU, hdom, hsub => by
      obtain ⟨hu, hus⟩ := List.nodup_cons.mp hU
      have hsub' : ∀ z ∈ us, z ∈ dom.erase u := fun z hz =>
        (mix_mem_erase_iff hdom).mpr ⟨hsub z (List.mem_cons_of_mem u hz), fun h => hu (h ▸ hz)⟩
      obtain ⟨rest, hperm, _⟩ := mix_perm_of_nodup_subset us (dom.erase u) hus
        (mix_nodup_erase u hdom) hsub'
      have hperm' : dom.Perm ((u :: us) ++ rest) :=
        (List.perm_cons_erase (hsub u List.mem_cons_self)).trans (List.Perm.cons u hperm)
      exact ⟨rest, hperm', hperm'.nodup_iff.mp hdom⟩

/-- Pointwise bound on guarded list sum. -/
theorem mix_sum_filter_ite_bound {α : Type} (p : α → Bool) (f : α → Nat) (M : Nat)
    (hf : ∀ x, p x = true → f x ≤ M) :
    ∀ xs : List α, (xs.map (fun x => if p x = true then f x else 0)).sum ≤ (xs.filter p).length * M
  | [] => by simp
  | x :: xs => by
      rw [List.map_cons, List.sum_cons, List.filter_cons]
      have ih := mix_sum_filter_ite_bound p f M hf xs
      cases hpx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
      · simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hx := hf x hpx; omega

/-- Pointwise comparison of `List.map` sums. -/
theorem mix_sum_map_le_map {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (mix_sum_map_le_map f g xs fun z hz => h z (List.mem_cons_of_mem x hz))

/-- Elementary bound `n.choose k ≤ 2 ^ n`. -/
theorem mix_choose_le_two_pow : ∀ n k : Nat, n.choose k ≤ 2 ^ n
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 0 => by simp [Nat.one_le_pow]
  | n + 1, k + 1 => by
      rw [Nat.choose_succ_succ, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (mix_choose_le_two_pow n k) (mix_choose_le_two_pow n (k + 1))

/-- Union bound for `List.filter (fun a => xs.any ...)`. -/
theorem mix_filter_any {α β : Type} (L : List α) (xs : List β) (p : β → α → Bool) :
    (L.filter (fun a => xs.any (fun b => p b a))).length ≤
      (xs.map (fun b => (L.filter (p b)).length)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons]
      have hstep : (L.filter (fun a => (x :: xs).any (fun b => p b a))).length ≤
          (L.filter (p x)).length + (L.filter (fun a => xs.any (fun b => p b a))).length := by
        clear ih; induction L with
        | nil => simp
        | cons a as ihl =>
            have h_any : ((x :: xs).any (fun b => p b a)) = (p x a || xs.any (fun b => p b a)) := rfl
            rw [List.filter_cons, List.filter_cons, List.filter_cons, h_any]
            rcases Bool.dichotomy (p x a) with hpx | hpx <;>
              rcases Bool.dichotomy (xs.any (fun b => p b a)) with hxs | hxs <;>
              (simp [hpx, hxs] at ihl ⊢; try omega)
      exact hstep.trans (Nat.add_le_add_left ih _)

/-- `s ^ 4 ≤ 2 ^ (4 * s)` for every `s ≥ 4`. -/
theorem mix_pow_four_le_pow_two : ∀ s : Nat, 4 ≤ s → s ^ 4 ≤ 2 ^ (4 * s)
  | 4, _ => by decide
  | s + 5, _ => by
      have ih := mix_pow_four_le_pow_two (s + 4) (by omega)
      have h1 : (s + 5) ^ 4 ≤ (2 * (s + 4)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      calc (s + 5) ^ 4 ≤ 2 ^ 4 * (s + 4) ^ 4 := by simpa [Nat.mul_pow] using h1
        _ ≤ 2 ^ 4 * 2 ^ (4 * (s + 4)) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (4 * (s + 5)) := by rw [← Nat.pow_add]; congr 1; omega

/-- Filter partition length identity. -/
theorem mix_length_filter_add_not {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons, List.length_cons]
      cases p x <;> simp at ih ⊢ <;> omega

/-- Elementwise equality from `List.map f l = List.map g l`. -/
theorem mix_list_map_eq_imp_mem_eq {α β : Type} :
    ∀ (l : List α) (f g : α → β), l.map f = l.map g → ∀ x ∈ l, f x = g x
  | [], _, _, _, _, hx => by cases hx
  | _ :: as, f, g, h, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h.1
      · exact mix_list_map_eq_imp_mem_eq as f g h.2 x hmem

/-- Partition a filtered list by secondary predicate `q`. -/
theorem mix_filter_split_count {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter fun x => p x && !q x).length + (l.filter fun x => p x && q x).length =
      (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      cases p x <;> cases q x <;> simp at ih ⊢ <;> omega

/-- Fold `xor` over indicator-selected constant booleans. -/
theorem foldr_ite_const {α : Type} (es : List α) (f : α → Bool) (c : Bool) :
    (es.map fun e => if f e then c else false).foldr xor false = if xorList f es then c else false := by
  induction es with
  | nil => simp [xorList]
  | cons x xs ih =>
      simp only [List.map_cons, List.foldr_cons, xorList, ih]
      by_cases h1 : f x = true <;> by_cases h2 : xorList f xs = true <;> cases c <;> simp [h1, h2]

/-- `xorList` agrees on `(fun e => if e ∈ S then g e else h e)` over `es ⊆ S`. -/
theorem xorList_ite_mem {E : Nat} (g h : Assignment E) (S : List (Fin E)) :
    ∀ es : List (Fin E), (∀ e ∈ es, e ∈ S) →
      xorList (fun e => if e ∈ S then g e else h e) es = xorList g es
  | [], _ => rfl
  | x :: xs, hm => by
      dsimp only [xorList]
      rw [ite_eq_left_iff.mpr (fun hc => absurd (hm x List.mem_cons_self) hc),
        xorList_ite_mem g h S xs fun z hz => hm z (List.mem_cons_of_mem _ hz)]

/-- Splitting `xorList a es` along predicate `p`. -/
theorem xorList_filter_split {E : Nat} (a : Assignment E) (p : Fin E → Bool) :
    ∀ es : List (Fin E),
      xorList a es = xor (xorList a (es.filter p)) (xorList a (es.filter fun e => !p e))
  | [] => rfl
  | e :: es => by
      rw [List.filter_cons, List.filter_cons]
      have ih := xorList_filter_split a p es
      cases hp : p e <;> simp only [↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        xorList] at ih ⊢ <;> rw [ih] <;>
        cases a e <;> cases xorList a (es.filter p) <;> cases xorList a (es.filter fun e => !p e) <;> rfl

/-- Flipping `e0 ∉ es` preserves `xorList`. -/
theorem xorList_flip_not_mem {E : Nat} (a : Assignment E) (e0 : Fin E) :
    ∀ es : List (Fin E), e0 ∉ es →
      xorList (fun e => if e = e0 then !a e else a e) es = xorList a es
  | [], _ => rfl
  | x :: xs, hnin => by
      have hx : x ≠ e0 := fun h => hnin (by subst h; exact List.mem_cons_self)
      dsimp only [xorList]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hx),
        xorList_flip_not_mem a e0 xs fun h => hnin (List.mem_cons_of_mem _ h)]

/-- Flipping `e0 ∈ es` on a `Nodup` list negates `xorList`. -/
theorem xorList_flip_at {E : Nat} (a : Assignment E) (e0 : Fin E) :
    ∀ es : List (Fin E), es.Nodup → e0 ∈ es →
      xorList (fun e => if e = e0 then !a e else a e) es = !xorList a es
  | [], _, h => by cases h
  | x :: xs, hnd, hmem => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [xorList]
      by_cases hx0 : x = e0
      · subst hx0
        simp only [↓reduceIte, xorList_flip_not_mem a x xs hx_nin]
        cases a x <;> cases xorList a xs <;> rfl
      · simp only [hx0, ↓reduceIte,
          xorList_flip_at a e0 xs hxs_nd ((List.mem_cons.mp hmem).resolve_left (Ne.symm hx0))]
        cases a x <;> cases xorList a xs <;> rfl

end PNP.ReadOnceNBPProofCore

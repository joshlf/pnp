/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderPSpaceExpArithCore
import PNP.ParisWilkieAC0FregeCore
import PNP.SelfReduciblePSPACE

/-!
# Converse Definability in Buss Second-Order Bounded Arithmetic: `U¹₂ ↔ PSPACE` and `V¹₂ ↔ EXP`

This module formalizes the converse definability theorems of Buss's (1986, Chapters 9–10)
second-order bounded arithmetic hierarchy over `PNP.SecondOrderPSpaceExpArithCore`:

1. **`TQBF` totality in `U¹₂` (`tqbfProof`, `tqbf_provably_total_in_u12`):** an explicit `U¹₂`
   derivation (one `Σ¹_1`-`PIND` inference followed by one `Σ¹_1` cut) of the existence of the
   unique (`tqbfTable_unique`) heap-ordered binary evaluation table for any quantified Boolean
   formula, with exact agreement `tqbfTable_root_eq_evalQBF` against `PNP.SelfReduciblePSPACE.evalQBF`.
2. **Savitch reachability in `U¹₂` (`savitchProof`, `savitch_reachability_in_u12`,
   `pspace_definable_in_u12`):** an explicit `U¹₂` derivation of the scale-indexed Savitch
   `Σ¹_1`-`PIND` doubling reachability table (`Reach(c₁, c₂, 2^k) ↔ ∃c_mid, Reach(c₁, c_mid, 2^{k-1})
   ∧ Reach(c_mid, c₂, 2^{k-1})`), with exact directed graph-reachability equivalence
   `savitchTable_root_iff_reachable`.
3. **Exponential-time computation traces in `V¹₂` (`expTraceProof`,
   `exp_simulation_provably_total_in_v12`, `expTrace_unique`):** an explicit `V¹₂` derivation
   (one `Σ¹_1`-`IND` inference) of the unique `(T + 1)`-row computation trace of any
   `Σ^B_0`-definable transition operator.
-/

namespace PNP.SecondOrderPSpaceExpArith

open PNP.ParisWilkieAC0FregeIndependence

/-! ## Section 1: `TQBF` Evaluation Is Provably Total in `U¹₂` -/

/-- Gate of the evaluation tree: an existential node (`q = true`) takes the disjunction of its
children, a universal node (`q = false`) their conjunction. -/
def gateB (q a b : Bool) : Bool := (q && (a || b)) || (!q && (a && b))

/-- `gateB` is the quantifier-dependent choice between `∨` and `∧`. -/
theorem gateB_eq (q a b : Bool) : gateB q a b = if q then a || b else a && b := by
  cases q <;> cases a <;> cases b <;> rfl

/-- Local correctness of an evaluation table `X` at node `v` of the heap-ordered binary tree with
leaves `N, …, 2N - 1` (children of `v` are `2v` and `2v + 1`): leaves carry the matrix values `M`,
internal nodes carry the gate value of their children for the quantifier type `Q v`. -/
def TreeLocal (N : Nat) (M Q X : Nat → Bool) (v : Nat) : Prop :=
  (N ≤ v → X v = M v) ∧ (1 ≤ v → v < N → X v = gateB (Q v) (X (v + v)) (X (v + v + 1)))

/-- Boolean form of a two-clause local-correctness condition. -/
theorem localB_iff (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (a b c : Bool) :
    ((!decide A || (a == b)) && (!(decide B && decide C) || (a == c))) = true ↔
      (A → a = b) ∧ (B → C → a = c) := by
  have h1 : (!decide A || (a == b)) = true ↔ (A → a = b) := by
    rcases Decidable.em A with hA | hA
    · rw [decide_eq_true hA]; cases a <;> cases b <;>
        first | exact ⟨fun _ _ => rfl, fun _ => rfl⟩
              | exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (h hA)⟩
    · rw [decide_eq_false hA]; exact ⟨fun _ ha => absurd ha hA, fun _ => rfl⟩
  have h2 : (!(decide B && decide C) || (a == c)) = true ↔ (B → C → a = c) := by
    rcases Decidable.em B with hB | hB
    · rw [decide_eq_true hB]
      rcases Decidable.em C with hC | hC
      · rw [decide_eq_true hC]; cases a <;> cases c <;>
          first | exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
                | exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (h hB hC)⟩
      · rw [decide_eq_false hC]; exact ⟨fun _ _ hc => absurd hc hC, fun _ => rfl⟩
    · rw [decide_eq_false hB]; exact ⟨fun _ hb _ => absurd hb hB, fun _ => rfl⟩
  rw [Bool.and_eq_true, h1, h2]

/-- `Σ^B_0` gate formula at node `v` (number variable `2`): reads the quantifier type from string
`1` and the children's values from the table string `2`. -/
def tqbfGate : SigmaB0Form :=
  .or (.and (.mem (.var 2) 1) (.or (.mem (numDbl 2) 2) (.mem (numDbl1 2) 2)))
    (.and (.neg (.mem (.var 2) 1)) (.and (.mem (numDbl 2) 2) (.mem (numDbl1 2) 2)))

/-- `Σ^B_0` local-correctness formula at node `v` (number variable `2`) for `N` (number variable
`0`) leaves, matrix string `0`, quantifier-type string `1`, and table string `2`. -/
def tqbfLocal : SigmaB0Form :=
  .and (.or (.neg (.le (.var 0) (.var 2))) (SigmaB0Form.iff (.mem (.var 2) 2) (.mem (.var 2) 0)))
    (.or (.neg (.and (.le .one (.var 2)) (.lt (.var 2) (.var 0))))
      (SigmaB0Form.iff (.mem (.var 2) 2) tqbfGate))

/-- Semantics of `tqbfLocal`: local correctness of the table at node `ρ 2`. -/
theorem sat_tqbfLocal (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ tqbfLocal = true ↔
      TreeLocal (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1))
        (OracleCircuit.lookup (σ 2)) (ρ 2) := by
  have h : satSigmaB0 ρ σ tqbfLocal =
      ((!decide (ρ 0 ≤ ρ 2) ||
          (OracleCircuit.lookup (σ 2) (ρ 2) == OracleCircuit.lookup (σ 0) (ρ 2))) &&
        (!(decide (1 ≤ ρ 2) && decide (ρ 2 < ρ 0)) ||
          (OracleCircuit.lookup (σ 2) (ρ 2) ==
            gateB (OracleCircuit.lookup (σ 1) (ρ 2)) (OracleCircuit.lookup (σ 2) (ρ 2 + ρ 2))
              (OracleCircuit.lookup (σ 2) (ρ 2 + ρ 2 + 1))))) := by
    simp only [tqbfLocal, tqbfGate, satSigmaB0, satSigmaB0_iff]
    rfl
  rw [h]
  exact localB_iff _ _ _ _ _ _

/-- Stage formula of the `Σ¹_1`-`PIND` proof with stage `u` (number variable `1`): every node
`v < 2N` with `N ≤ v * (u + 1)` is locally correct. Stage `0` covers the leaves; doubling the
stage adds one more level of the tree. -/
def tqbfStage : SigmaB0Form :=
  .bAll 2 (numDbl 0) (.or (.neg (.le (.var 0) (.mul (.var 2) (.add (.var 1) .one)))) tqbfLocal)

/-- Semantics of the stage formula. -/
theorem sat_tqbfStage (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ tqbfStage = true ↔
      ∀ v, v < ρ 0 + ρ 0 → ρ 0 ≤ v * (ρ 1 + 1) →
        TreeLocal (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1))
          (OracleCircuit.lookup (σ 2)) v := by
  have hTL : ∀ v, satSigmaB0 (updateEnv ρ 2 v) σ tqbfLocal = true ↔
      TreeLocal (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1))
        (OracleCircuit.lookup (σ 2)) v := fun v => sat_tqbfLocal (updateEnv ρ 2 v) σ
  show (List.range (ρ 0 + ρ 0)).all (fun v =>
    !decide (ρ 0 ≤ v * (ρ 1 + 1)) || satSigmaB0 (updateEnv ρ 2 v) σ tqbfLocal) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro h v hv hthr
    have h1 := h v (List.mem_range.mpr hv)
    rw [decide_eq_true hthr] at h1
    exact (hTL v).mp h1
  · intro h v hv
    rcases Decidable.em (ρ 0 ≤ v * (ρ 1 + 1)) with hthr | hthr
    · rw [decide_eq_true hthr]
      exact (hTL v).mpr (h v (List.mem_range.mp hv) hthr)
    · rw [decide_eq_false hthr]; rfl

/-- Table-correctness formula: every node `1 ≤ v < 2N` is locally correct, i.e. the table string
`2` is the evaluation table of the quantified Boolean formula with matrix `M` and quantifier
types `Q`. -/
def tqbfTable : SigmaB0Form :=
  .bAll 2 (numDbl 0) (.or (.neg (.le .one (.var 2))) tqbfLocal)

/-- Semantics of the table-correctness formula. -/
theorem sat_tqbfTable (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ tqbfTable = true ↔
      ∀ v, v < ρ 0 + ρ 0 → 1 ≤ v →
        TreeLocal (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1))
          (OracleCircuit.lookup (σ 2)) v := by
  have hTL : ∀ v, satSigmaB0 (updateEnv ρ 2 v) σ tqbfLocal = true ↔
      TreeLocal (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1))
        (OracleCircuit.lookup (σ 2)) v := fun v => sat_tqbfLocal (updateEnv ρ 2 v) σ
  show (List.range (ρ 0 + ρ 0)).all (fun v =>
    !decide (1 ≤ v) || satSigmaB0 (updateEnv ρ 2 v) σ tqbfLocal) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro h v hv hthr
    have h1 := h v (List.mem_range.mpr hv)
    rw [decide_eq_true hthr] at h1
    exact (hTL v).mp h1
  · intro h v hv
    rcases Decidable.em (1 ≤ v) with hthr | hthr
    · rw [decide_eq_true hthr]
      exact (hTL v).mpr (h v (List.mem_range.mp hv) hthr)
    · rw [decide_eq_false hthr]; rfl

/-- Comprehension term of the base stage: the table of length `2N` copying the matrix values. -/
def tqbfBaseDef : SigmaB0StrDef :=
  { lenTerm := numDbl 0, bitVar := 2, bitForm := .mem (.var 2) 0 }

/-- Comprehension term of a `PIND` step with eigenvariable `y` (number variable `3`): nodes
already covered at stage `y` keep their value, all other nodes receive the gate value of their
children in the previous table. -/
def tqbfStepDef : SigmaB0StrDef :=
  { lenTerm := numDbl 0
    bitVar := 2
    bitForm :=
      .or (.and (.le (.var 0) (.mul (.var 2) (.add (.var 3) .one))) (.mem (.var 2) 2))
        (.and (.neg (.le (.var 0) (.mul (.var 2) (.add (.var 3) .one)))) tqbfGate) }

/-- Evaluation of the base comprehension term. -/
theorem tqbfBaseDef_eval (ρ : Nat → Nat) (σ : Nat → Word) :
    tqbfBaseDef.eval ρ σ = tab (ρ 0 + ρ 0) (OracleCircuit.lookup (σ 0)) := rfl

/-- Evaluation of the step comprehension term. -/
theorem tqbfStepDef_eval (ρ : Nat → Nat) (σ : Nat → Word) :
    tqbfStepDef.eval ρ σ = tab (ρ 0 + ρ 0) (fun v =>
      (decide (ρ 0 ≤ v * (ρ 3 + 1)) && OracleCircuit.lookup (σ 2) v) ||
        (!decide (ρ 0 ≤ v * (ρ 3 + 1)) &&
          gateB (OracleCircuit.lookup (σ 1) v) (OracleCircuit.lookup (σ 2) (v + v))
            (OracleCircuit.lookup (σ 2) (v + v + 1)))) := rfl

/-- **Combinatorial core of the `PIND` step.** If the table `X` is locally correct at all nodes
`v < 2N` with `N ≤ v * (y + 1)`, then the table obtained by recomputing every other node from
its children is locally correct at all nodes with `N ≤ v * (u' + 1)`, for `u' + 1 ≤ 2 * (y + 1)`
(in particular for `u' = 2y` and `u' = 2y + 1`). -/
theorem tree_step (N y u' : Nat) (M Q X : Nat → Bool) (hu : u' + 1 ≤ 2 * (y + 1))
    (hold : ∀ v, v < N + N → N ≤ v * (y + 1) → TreeLocal N M Q X v) :
    ∀ v, v < N + N → N ≤ v * (u' + 1) →
      TreeLocal N M Q (fun v => decide (v < N + N) &&
        ((decide (N ≤ v * (y + 1)) && X v) ||
          (!decide (N ≤ v * (y + 1)) && gateB (Q v) (X (v + v)) (X (v + v + 1))))) v := by
  have hkeep : ∀ c, c < N + N → N ≤ c * (y + 1) →
      (decide (c < N + N) && ((decide (N ≤ c * (y + 1)) && X c) ||
        (!decide (N ≤ c * (y + 1)) && gateB (Q c) (X (c + c)) (X (c + c + 1))))) = X c := by
    intro c hc hold'
    rw [decide_eq_true hc, decide_eq_true hold']
    cases X c <;> rfl
  intro v hv hthr
  constructor
  · intro hNv
    have hold' : N ≤ v * (y + 1) := Nat.le_trans hNv (Nat.le_mul_of_pos_right v (Nat.succ_pos y))
    show (decide (v < N + N) && _) = M v
    rw [hkeep v hv hold']
    exact (hold v hv hold').1 hNv
  · intro h1 hvN
    have hc₀ : v + v < N + N := by omega
    have hc₁ : v + v + 1 < N + N := by omega
    have hchild : N ≤ (v + v) * (y + 1) := by
      have h2 : v * (u' + 1) ≤ v * (2 * (y + 1)) := Nat.mul_le_mul_left v hu
      have h3 : v * (2 * (y + 1)) = (v + v) * (y + 1) := by ring
      omega
    have hchild₁ : N ≤ (v + v + 1) * (y + 1) :=
      Nat.le_trans hchild (Nat.mul_le_mul_right _ (Nat.le_succ _))
    show (decide (v < N + N) && _) = gateB (Q v) (decide (v + v < N + N) && _)
      (decide (v + v + 1 < N + N) && _)
    rw [hkeep (v + v) hc₀ hchild, hkeep (v + v + 1) hc₁ hchild₁, decide_eq_true hv, Bool.true_and]
    rcases Decidable.em (N ≤ v * (y + 1)) with hold' | hold'
    · rw [decide_eq_true hold']
      have h4 := (hold v hv hold').2 h1 hvN
      rw [← h4]
      cases X v <;> rfl
    · rw [decide_eq_false hold']
      rfl

/-- Base case of the `PIND` proof: the copy of the matrix satisfies the stage formula at
stage `0`. -/
theorem tqbf_base_sat (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ 2 (tqbfBaseDef.eval ρ σ)) (tqbfStage.substNum 1 .zero) = true := by
  rw [satSigmaB0_substNum, sat_tqbfStage]
  intro v hv hthr
  have hv' : v < ρ 0 + ρ 0 := hv
  have hNv : ρ 0 ≤ v := by
    have h : ρ 0 ≤ v * (0 + 1) := hthr
    rw [Nat.zero_add, Nat.mul_one] at h
    exact h
  constructor
  · intro _
    show OracleCircuit.lookup (tqbfBaseDef.eval ρ σ) v = OracleCircuit.lookup (σ 0) v
    rw [tqbfBaseDef_eval, lookup_tab, decide_eq_true hv', Bool.true_and]
  · intro _ hlt
    exact absurd hNv (Nat.not_le_of_lt hlt)

/-- Step case of the `PIND` proof: from the stage formula at `y` (number variable `3`), the step
comprehension term satisfies the stage formula at any `u'` with `u' + 1 ≤ 2 * (y + 1)`. -/
theorem tqbf_step_sat (s : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (hs : ∀ σ' : Nat → Word, s.eval ρ σ' + 1 ≤ 2 * (ρ 3 + 1))
    (hstage : satSigmaB0 ρ σ (tqbfStage.substNum 1 (.var 3)) = true) :
    satSigmaB0 ρ (updateEnv σ 2 (tqbfStepDef.eval ρ σ)) (tqbfStage.substNum 1 s) = true := by
  rw [satSigmaB0_substNum, sat_tqbfStage] at hstage
  rw [satSigmaB0_substNum, sat_tqbfStage]
  have hfun : OracleCircuit.lookup (updateEnv σ 2 (tqbfStepDef.eval ρ σ) 2) = fun v =>
      decide (v < ρ 0 + ρ 0) &&
        ((decide (ρ 0 ≤ v * (ρ 3 + 1)) && OracleCircuit.lookup (σ 2) v) ||
          (!decide (ρ 0 ≤ v * (ρ 3 + 1)) &&
            gateB (OracleCircuit.lookup (σ 1) v) (OracleCircuit.lookup (σ 2) (v + v))
              (OracleCircuit.lookup (σ 2) (v + v + 1)))) := by
    funext v
    show OracleCircuit.lookup (tqbfStepDef.eval ρ σ) v = _
    rw [tqbfStepDef_eval, lookup_tab]
  intro v hv hthr
  show TreeLocal (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1))
    (OracleCircuit.lookup (updateEnv σ 2 (tqbfStepDef.eval ρ σ) 2)) v
  rw [hfun]
  exact tree_step (ρ 0) (ρ 3) _ _ _ _ (hs _) (fun v hv hthr => hstage v hv hthr) v hv hthr

/-- Eigenvariable conditions of the `TQBF` `PIND` inference. -/
theorem tqbf_indFresh : IndFresh 3 2 (numDbl 0) (.var 0) tqbfStage [] :=
  IndFresh.of_syntactic (by decide) (by decide) (by decide) (fun _ h => by cases h) rfl rfl
    (fun _ h => by cases h)

/-- The `Σ¹_1`-`PIND` inference of the `TQBF` totality proof: `U¹₂` proves that for every `N`
there is a table satisfying the stage formula at stage `N`. -/
def tqbfPind : U12Proof [] [.ex 2 (numDbl 0) (tqbfStage.substNum 1 (.var 0))] :=
  .pind rfl 1 3 2 (numDbl 0) (.var 0) tqbfStage tqbf_indFresh
    (SOProof.exI 2 tqbfBaseDef _ [] fun ρ σ _ => tqbf_base_sat ρ σ)
    (SOProof.exI 2 tqbfStepDef _ [] fun ρ σ hΓ =>
      tqbf_step_sat (numDbl 3) ρ σ (fun _ => by
        show ρ 3 + ρ 3 + 1 ≤ 2 * (ρ 3 + 1)
        omega)
        (hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (SOProof.exI 2 tqbfStepDef _ [] fun ρ σ hΓ =>
      tqbf_step_sat (numDbl1 3) ρ σ (fun _ => by
        show ρ 3 + ρ 3 + 1 + 1 ≤ 2 * (ρ 3 + 1)
        omega)
        (hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Final step: a table satisfying the stage formula at stage `N` (renamed to the eigen-string
`3`) is a correct evaluation table. -/
theorem tqbf_final_sat (ρ : Nat → Nat) (σ : Nat → Word)
    (hΓ : ∀ γ ∈ [SigmaB0Form.eq (.len 3) (numDbl 0),
      (tqbfStage.substNum 1 (.var 0)).substStr 2 (strVarDef 3)], satSigmaB0 ρ σ γ = true) :
    satSigmaB0 ρ (updateEnv σ 2 ((copyDef 3 (numDbl 0) 2).eval ρ σ)) tqbfTable = true := by
  have hlen : (σ 3).length = (numDbl 0).eval ρ σ := of_decide_eq_true (hΓ _ List.mem_cons_self)
  have hst := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [sat_substStr_var, satSigmaB0_substNum, sat_tqbfStage] at hst
  rw [copyDef_eval 3 2 (numDbl 0) ρ σ hlen, sat_tqbfTable]
  intro v hv h1
  refine hst v hv ?_
  show ρ 0 ≤ v * (ρ 0 + 1)
  exact Nat.le_trans (Nat.le_succ (ρ 0)) (Nat.le_mul_of_pos_left _ h1)

/-- Eigen-string conditions of the final `Σ¹_1` cut of the `TQBF` totality proof. -/
theorem tqbf_cutFresh :
    CutFresh 2 3 (numDbl 0) (tqbfStage.substNum 1 (.var 0)) [] [.ex 2 (numDbl 0) tqbfTable] := by
  refine ⟨StrFreshT.of_hasStrVar rfl,
    Or.inr (StrFresh.substNum (StrFresh.of_hasStrVar rfl) (StrFreshT.of_hasStrVar rfl)),
    (fun _ h => by cases h), ?_⟩
  intro δ h
  rcases List.mem_singleton.mp h with rfl
  exact ⟨by decide, StrFreshT.of_hasStrVar rfl, StrFresh.of_hasStrVar rfl⟩

/-- **The explicit `U¹₂` derivation of `TQBF` totality:** for every number of leaves `N`, matrix
`M` and quantifier types `Q`, there is an evaluation table `X ≤ 2N` (one `Σ¹_1`-`PIND` inference
with `Σ^B_0`-comprehension steps, followed by one `Σ¹_1` cut). -/
def tqbfProof : U12Proof [] [.ex 2 (numDbl 0) tqbfTable] :=
  .cutS1 2 3 (numDbl 0) (tqbfStage.substNum 1 (.var 0)) tqbf_cutFresh
    (SOProof.addR _ tqbfPind)
    (SOProof.exI 2 (copyDef 3 (numDbl 0) 2) tqbfTable [] tqbf_final_sat)

/-- **Theorem 3a (`TQBF` is provably total in `U¹₂`).** `U¹₂` proves `∃X ≤ 2N, Table(N, M, Q, X)`:
the totality of quantified-Boolean-formula evaluation. -/
theorem tqbf_provably_total_in_u12 : Nonempty (U12Proof [] [.ex 2 (numDbl 0) tqbfTable]) :=
  ⟨tqbfProof⟩

/-! ### Uniqueness of the `TQBF` Evaluation Table and Exact Bridge to `evalQBF` -/

/-- Any two locally correct evaluation tables on `N` leaves agree on every node `1 ≤ v < 2N`. -/
theorem tqbfTable_unique (N : Nat) (M Q X Y : Nat → Bool)
    (hX : ∀ v, v < N + N → 1 ≤ v → TreeLocal N M Q X v)
    (hY : ∀ v, v < N + N → 1 ≤ v → TreeLocal N M Q Y v) :
    ∀ v, v < N + N → 1 ≤ v → X v = Y v := by
  suffices h : ∀ d v, v < N + N → 1 ≤ v → N + N - v ≤ d → X v = Y v from
    fun v hv h1 => h (N + N) v hv h1 (Nat.sub_le _ _)
  intro d
  induction d with
  | zero => intro v hv _ hle; omega
  | succ d ih =>
    intro v hv h1 hle
    rcases Decidable.em (N ≤ v) with hNv | hnot
    · rw [(hX v hv h1).1 hNv, (hY v hv h1).1 hNv]
    · have hvN : v < N := Nat.lt_of_not_le hnot
      rw [(hX v hv h1).2 h1 hvN, (hY v hv h1).2 h1 hvN]
      have hL : X (v + v) = Y (v + v) := ih (v + v) (by omega) (by omega) (by omega)
      have hR : X (v + v + 1) = Y (v + v + 1) := ih (v + v + 1) (by omega) (by omega) (by omega)
      rw [hL, hR]

/-- Binary bit-length on the dyadic interval `[2^j, 2^(j+1))` equals `j + 1`. -/
theorem blen_dyadic : ∀ (j w : Nat), 2 ^ j ≤ w → w < 2 ^ (j + 1) → blen w = j + 1
  | 0, w, hlo, hhi => by
      have hw : w = 1 := by omega
      subst hw
      rw [blen_pos 1 (Nat.succ_pos 0), show 1 / 2 = 0 from rfl, blen_zero]
  | j + 1, w, hlo, hhi => by
      have hpos : 0 < w := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hlo
      rw [blen_pos w hpos]
      have hlo' : 2 ^ j ≤ w / 2 := by
        rw [Nat.pow_succ] at hlo
        omega
      have hhi' : w / 2 < 2 ^ (j + 1) := by
        rw [Nat.pow_succ] at hhi
        omega
      rw [blen_dyadic j (w / 2) hlo' hhi']

/-- Bit `j` of a natural number `a` via integer division and parity. -/
def bitOfNat (a j : Nat) : Bool := decide ((a / 2 ^ j) % 2 = 1)

/-- Bit `k` of a number strictly below `2^k` is `false`. -/
theorem bitOfNat_lt (a k : Nat) (h : a < 2 ^ k) : bitOfNat a k = false := by
  dsimp only [bitOfNat]
  rw [Nat.div_eq_of_lt h]
  rfl

/-- Bit `k` of `2^k + a` (for `a < 2^k`) is `true`. -/
theorem bitOfNat_add_pow_self (a k : Nat) (h : a < 2 ^ k) : bitOfNat (2 ^ k + a) k = true := by
  dsimp only [bitOfNat]
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have hdiv : (2 ^ k + a) / 2 ^ k = 1 := by
    rw [Nat.add_div_left a hp, Nat.div_eq_of_lt h]
  rw [hdiv]
  rfl

/-- Lower bits `j < k` are unchanged by adding `2^k`. -/
theorem bitOfNat_add_pow_lt (a j k : Nat) (hjk : j < k) :
    bitOfNat (2 ^ k + a) j = bitOfNat a j := by
  dsimp only [bitOfNat]
  have hp : 0 < 2 ^ j := Nat.pow_pos (by decide : 0 < 2)
  have hsplit : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
    have hk : k = j + (1 + (k - j - 1)) := by omega
    conv_lhs => rw [hk, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hdiv : (2 ^ k + a) / 2 ^ j = 2 * 2 ^ (k - j - 1) + a / 2 ^ j := by
    rw [hsplit, Nat.mul_add_div hp]
  rw [hdiv, Nat.mul_add_mod]

/-- Quantifier-type word of length `2 ^ qs.length` encoding the quantifier prefix `qs` level by
level in the heap-ordered binary tree. -/
def qbfQuantWord (qs : List Bool) : Word :=
  tab (2 ^ qs.length) fun w => qs.getD (blen w - 1) false

/-- Leaf-matrix word of length `2 * 2 ^ qs.length` encoding the truth table of `f` on leaves
`2 ^ qs.length, …, 2 * 2 ^ qs.length - 1`. -/
def qbfMatrixWord (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) : Word :=
  tab (2 ^ qs.length + 2 ^ qs.length) fun v =>
    f.eval fun i => bitOfNat (v - 2 ^ qs.length) (qs.length - 1 - i.val)

/-- Subtree evaluation lemma: if `X` is a locally correct table whose quantifier types and leaves
below `v` match `(qs, f)`, then `X v` equals `evalQBF qs f`. -/
theorem treeLocal_evalQBF :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) (N : Nat)
      (M Q X : Nat → Bool) (v : Nat),
      (∀ w, w < N + N → 1 ≤ w → TreeLocal N M Q X w) →
      1 ≤ v → N ≤ v * 2 ^ qs.length → (v + 1) * 2 ^ qs.length ≤ N + N →
      (∀ j (hj : j < qs.length) w, v * 2 ^ j ≤ w → w < (v + 1) * 2 ^ j → Q w = qs[j]) →
      (∀ a, a < 2 ^ qs.length →
        M (v * 2 ^ qs.length + a) = f.eval fun i => bitOfNat a (qs.length - 1 - i.val)) →
      X v = PNP.SelfReduciblePSPACE.evalQBF qs f
  | [], f, N, M, Q, X, v, hloc, hv, hlo, hhi, _, hM => by
      simp only [List.length_nil, Nat.pow_zero, Nat.mul_one] at hlo hhi hM
      have hlt : v < N + N := by omega
      have hleaf := (hloc v hlt hv).1 hlo
      rw [hleaf]
      have hm0 := hM 0 (by decide)
      rw [Nat.add_zero] at hm0
      rw [hm0]
      show f.eval _ = f.eval Fin.elim0
      congr 1; funext i; exact Fin.elim0 i
  | q :: qs, f, N, M, Q, X, v, hloc, hv, hlo, hhi, hQ, hM => by
      have hpow : 2 ^ (q :: qs).length = 2 * 2 ^ qs.length := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      have hvN : v < N := by
        have h2 : 2 ≤ 2 ^ (q :: qs).length := by
          rw [hpow]
          exact Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide : 0 < 2))
        have hmul : (v + 1) * 2 ≤ N + N :=
          Nat.le_trans (Nat.mul_le_mul_left (v + 1) h2) hhi
        omega
      have hvlt : v < N + N := Nat.lt_of_lt_of_le hvN (Nat.le_add_right N N)
      rw [(hloc v hvlt hv).2 hv hvN]
      have hQv : Q v = q :=
        hQ 0 (Nat.succ_pos qs.length) v (by rw [Nat.pow_zero, Nat.mul_one])
          (by rw [Nat.pow_zero, Nat.mul_one]; exact Nat.lt_succ_self v)
      rw [hQv, gateB_eq]
      have hL : X (v + v) = PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false) := by
        refine treeLocal_evalQBF qs (f.restrict false) N M Q X (v + v) hloc (by omega) ?_ ?_ ?_ ?_
        · have heq : (v + v) * 2 ^ qs.length = v * 2 ^ (q :: qs).length := by rw [hpow]; ring
          rw [heq]; exact hlo
        · have hle : (v + v + 1) * 2 ^ qs.length ≤ (v + 1) * 2 ^ (q :: qs).length := by
            rw [hpow]
            have : (v + 1) * (2 * 2 ^ qs.length) = (v + v + 2) * 2 ^ qs.length := by ring
            rw [this]
            exact Nat.mul_le_mul_right _ (by omega)
          exact Nat.le_trans hle hhi
        · intro j hj w hwl hwh
          have h1 : v * 2 ^ (j + 1) ≤ w := by
            have heq : v * 2 ^ (j + 1) = (v + v) * 2 ^ j := by rw [Nat.pow_succ]; ring
            rw [heq]; exact hwl
          have h2 : w < (v + 1) * 2 ^ (j + 1) := by
            have hle : (v + v + 1) * 2 ^ j ≤ (v + 1) * 2 ^ (j + 1) := by
              rw [Nat.pow_succ]
              have : (v + 1) * (2 ^ j * 2) = (v + v + 2) * 2 ^ j := by ring
              rw [this]
              exact Nat.mul_le_mul_right _ (by omega)
            exact Nat.lt_of_lt_of_le hwh hle
          exact hQ (j + 1) (Nat.succ_lt_succ hj) w h1 h2
        · intro a ha
          have ha' : a < 2 ^ (q :: qs).length := by rw [hpow]; omega
          have heq : (v + v) * 2 ^ qs.length + a = v * 2 ^ (q :: qs).length + a := by rw [hpow]; ring
          rw [heq, hM a ha', PNP.FiniteSearch.Formula.eval_restrict]
          congr 1; funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [PNP.FiniteSearch.extend, Fin.cases_zero, Fin.val_zero, List.length_cons,
              Nat.add_sub_cancel, Nat.sub_zero]
            exact bitOfNat_lt a qs.length ha
          · simp only [PNP.FiniteSearch.extend, Fin.cases_succ, Fin.val_succ, List.length_cons,
              Nat.add_sub_cancel]
            exact congrArg (bitOfNat a) (by omega)
      have hR : X (v + v + 1) = PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict true) := by
        refine treeLocal_evalQBF qs (f.restrict true) N M Q X (v + v + 1) hloc (by omega) ?_ ?_ ?_ ?_
        · have hle : v * 2 ^ (q :: qs).length ≤ (v + v + 1) * 2 ^ qs.length := by
            rw [hpow]
            have : v * (2 * 2 ^ qs.length) = (v + v) * 2 ^ qs.length := by ring
            rw [this]
            exact Nat.mul_le_mul_right _ (Nat.le_succ _)
          exact Nat.le_trans hlo hle
        · have heq : (v + v + 1 + 1) * 2 ^ qs.length = (v + 1) * 2 ^ (q :: qs).length := by
            rw [hpow]; ring
          rw [heq]; exact hhi
        · intro j hj w hwl hwh
          have h1 : v * 2 ^ (j + 1) ≤ w := by
            have hle : v * 2 ^ (j + 1) ≤ (v + v + 1) * 2 ^ j := by
              rw [Nat.pow_succ]
              have : v * (2 ^ j * 2) = (v + v) * 2 ^ j := by ring
              rw [this]
              exact Nat.mul_le_mul_right _ (Nat.le_succ _)
            exact Nat.le_trans hle hwl
          have h2 : w < (v + 1) * 2 ^ (j + 1) := by
            have heq : (v + v + 1 + 1) * 2 ^ j = (v + 1) * 2 ^ (j + 1) := by
              rw [Nat.pow_succ]; ring
            rw [← heq]; exact hwh
          exact hQ (j + 1) (Nat.succ_lt_succ hj) w h1 h2
        · intro a ha
          have ha' : 2 ^ qs.length + a < 2 ^ (q :: qs).length := by rw [hpow]; omega
          have heq : (v + v + 1) * 2 ^ qs.length + a =
              v * 2 ^ (q :: qs).length + (2 ^ qs.length + a) := by rw [hpow]; ring
          rw [heq, hM (2 ^ qs.length + a) ha', PNP.FiniteSearch.Formula.eval_restrict]
          congr 1; funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [PNP.FiniteSearch.extend, Fin.cases_zero, Fin.val_zero, List.length_cons,
              Nat.add_sub_cancel, Nat.sub_zero]
            exact bitOfNat_add_pow_self a qs.length ha
          · simp only [PNP.FiniteSearch.extend, Fin.cases_succ, Fin.val_succ, List.length_cons,
              Nat.add_sub_cancel]
            rw [show qs.length - (j.val + 1) = qs.length - 1 - j.val by omega]
            exact bitOfNat_add_pow_lt a (qs.length - 1 - j.val) qs.length (by omega)
      rw [hL, hR]
      cases q <;> rfl

/-- **Exact `TQBF` correctness of `tqbfTable`:** for every prenex QBF `(qs, f)`, any table `X`
satisfying `tqbfTable` on `(2 ^ qs.length, qbfMatrixWord qs f, qbfQuantWord qs)` has its root
bit `X[1]` equal to `evalQBF qs f`. -/
theorem tqbfTable_root_eq_evalQBF (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hN : ρ 0 = 2 ^ qs.length) (hM : σ 0 = qbfMatrixWord qs f) (hQ : σ 1 = qbfQuantWord qs)
    (htab : satSigmaB0 ρ σ tqbfTable = true) :
    OracleCircuit.lookup (σ 2) 1 = PNP.SelfReduciblePSPACE.evalQBF qs f := by
  have hloc := (sat_tqbfTable ρ σ).mp htab
  rw [hN, hM, hQ] at hloc
  refine treeLocal_evalQBF qs f (2 ^ qs.length) (OracleCircuit.lookup (qbfMatrixWord qs f))
    (OracleCircuit.lookup (qbfQuantWord qs)) (OracleCircuit.lookup (σ 2)) 1 hloc
    (Nat.le_refl 1) (by rw [Nat.one_mul])
    (by have : (1 + 1) * 2 ^ qs.length = 2 ^ qs.length + 2 ^ qs.length := by ring
        rw [this])
    ?_ ?_
  · intro j hj w hwl hwh
    rw [Nat.one_mul] at hwl
    have hwh' : w < 2 ^ (j + 1) := by
      have : (1 + 1) * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ]; ring
      rw [← this]; exact hwh
    have hwlt : w < 2 ^ qs.length :=
      Nat.lt_of_lt_of_le hwh' (two_pow_le (Nat.succ_le_of_lt hj))
    rw [qbfQuantWord, lookup_tab, decide_eq_true hwlt, Bool.true_and, blen_dyadic j w hwl hwh']
    simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some]
  · intro a ha
    rw [Nat.one_mul]
    have hlt : 2 ^ qs.length + a < 2 ^ qs.length + 2 ^ qs.length := Nat.add_lt_add_left ha _
    rw [qbfMatrixWord, lookup_tab, decide_eq_true hlt, Bool.true_and, Nat.add_sub_cancel_left]

/-! ## Section 2: Savitch Reachability Is Provably Total in `U¹₂` (`U¹₂ ↔ PSPACE`) -/

/-- A directed path in the `M`-vertex graph with reflexive-or-edge adjacency `E` from `u` to `v`. -/
def IsDirPath (M : Nat) (E : Nat → Bool) : Nat → Nat → List Nat → Prop
  | u, v, [] => u = v ∧ u < M
  | u, v, w :: ps => u < M ∧ w < M ∧ (u = w ∨ E (u * M + w) = true) ∧ IsDirPath M E w v ps

/-- Directed graph reachability in the `M`-vertex graph `E`. -/
def GraphReachable (M : Nat) (E : Nat → Bool) (u v : Nat) : Prop :=
  ∃ ps : List Nat, IsDirPath M E u v ps

/-- Concatenation of two directed paths. -/
theorem isDirPath_append {M : Nat} {E : Nat → Bool} {u w v : Nat} {p₁ p₂ : List Nat} :
    IsDirPath M E u w p₁ → IsDirPath M E w v p₂ → IsDirPath M E u v (p₁ ++ p₂) := by
  induction p₁ generalizing u with
  | nil =>
    rintro ⟨rfl, _⟩ h₂
    exact h₂
  | cons x xs ih =>
    rintro ⟨hu, hx, he, hxs⟩ h₂
    exact ⟨hu, hx, he, ih hxs h₂⟩

/-- Splitting a directed path at any prefix length. -/
theorem isDirPath_split {M : Nat} {E : Nat → Bool} {u v : Nat} {p₁ p₂ : List Nat} :
    IsDirPath M E u v (p₁ ++ p₂) →
      ∃ w, w < M ∧ IsDirPath M E u w p₁ ∧ IsDirPath M E w v p₂ := by
  induction p₁ generalizing u with
  | nil =>
    intro h
    have hu : u < M := by
      cases p₂ with
      | nil => exact h.2
      | cons _ _ => exact h.1
    exact ⟨u, hu, ⟨rfl, hu⟩, h⟩
  | cons x xs ih =>
    rintro ⟨hu, hx, he, hrest⟩
    obtain ⟨w, hw, h₁, h₂⟩ := ih hrest
    exact ⟨w, hw, ⟨hu, hx, he, h₁⟩, h₂⟩

/-- Every vertex in a directed path is strictly below `M`. -/
theorem isDirPath_mem_lt {M : Nat} {E : Nat → Bool} {u v : Nat} {ps : List Nat} :
    IsDirPath M E u v ps → ∀ z ∈ ps, z < M := by
  induction ps generalizing u with
  | nil => intro _ z hz; cases hz
  | cons x xs ih =>
    rintro ⟨_, hx, _, hrest⟩ z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hx
    · exact ih hrest z hz'

/-- Savitch doubling reachability predicate: `ReachPow M E r u v` holds iff `v` is reachable from
`u` in at most `2 ^ r` steps via `Reach(c₁, c₂, 2^r) ↔ ∃c_mid < M, Reach(c₁, c_mid, 2^(r-1)) ∧
Reach(c_mid, c₂, 2^(r-1))`. -/
def ReachPow (M : Nat) (E : Nat → Bool) : Nat → Nat → Nat → Prop
  | 0, u, v => u < M ∧ v < M ∧ (u = v ∨ E (u * M + v) = true)
  | r + 1, u, v => ∃ w, w < M ∧ ReachPow M E r u w ∧ ReachPow M E r w v

/-- Reflexivity of Savitch doubling reachability. -/
theorem reachPow_refl (M : Nat) (E : Nat → Bool) (r u : Nat) (hu : u < M) :
    ReachPow M E r u u := by
  induction r with
  | zero => exact ⟨hu, hu, Or.inl rfl⟩
  | succ r ih => exact ⟨u, hu, ih, ih⟩

/-- Equivalence between `ReachPow M E r u v` and existence of a directed path of length `≤ 2 ^ r`. -/
theorem reachPow_iff_dirPath (M : Nat) (E : Nat → Bool) :
    ∀ (r u v : Nat),
      ReachPow M E r u v ↔ ∃ ps : List Nat, ps.length ≤ 2 ^ r ∧ IsDirPath M E u v ps
  | 0, u, v => by
      constructor
      · rintro ⟨hu, hv, h⟩
        exact ⟨[v], Nat.le_refl 1, hu, hv, h, rfl, hv⟩
      · rintro ⟨ps, hlen, hp⟩
        cases ps with
        | nil => exact ⟨hp.2, hp.1 ▸ hp.2, Or.inl hp.1⟩
        | cons w rest =>
          cases rest with
          | nil => exact ⟨hp.1, hp.2.2.2.1 ▸ hp.2.1, hp.2.2.2.1 ▸ hp.2.2.1⟩
          | cons _ _ => simp only [List.length_cons, Nat.pow_zero] at hlen; omega
  | r + 1, u, v => by
      constructor
      · rintro ⟨w, _, h₁, h₂⟩
        obtain ⟨p₁, hl₁, hp₁⟩ := (reachPow_iff_dirPath M E r u w).mp h₁
        obtain ⟨p₂, hl₂, hp₂⟩ := (reachPow_iff_dirPath M E r w v).mp h₂
        refine ⟨p₁ ++ p₂, ?_, isDirPath_append hp₁ hp₂⟩
        rw [List.length_append, Nat.pow_succ]
        omega
      · rintro ⟨ps, hlen, hp⟩
        have hlen' : ps.length ≤ 2 ^ r + 2 ^ r := by rw [Nat.pow_succ] at hlen; omega
        have hsp : ps.take (2 ^ r) ++ ps.drop (2 ^ r) = ps := List.take_append_drop _ _
        rw [← hsp] at hp
        obtain ⟨w, hw, hp₁, hp₂⟩ := isDirPath_split hp
        refine ⟨w, hw, (reachPow_iff_dirPath M E r u w).mpr ⟨ps.take (2 ^ r), ?_, hp₁⟩,
          (reachPow_iff_dirPath M E r w v).mpr ⟨ps.drop (2 ^ r), ?_, hp₂⟩⟩
        · rw [List.length_take]; exact Nat.min_le_left _ _
        · rw [List.length_drop]; exact Nat.sub_le_of_le_add hlen'

/-- Split a list at the first occurrence of `x`. -/
theorem list_split_first (x : Nat) : ∀ (l : List Nat), x ∈ l →
    ∃ a r, l = a ++ x :: r ∧ x ∉ a
  | [], h => by cases h
  | h :: t, hm => by
      rcases Decidable.em (h = x) with rfl | hne
      · exact ⟨[], t, rfl, fun h => by cases h⟩
      · have hmt : x ∈ t := by
          rcases List.mem_cons.mp hm with rfl | ht
          · exact absurd rfl hne
          · exact ht
        obtain ⟨a, r, rfl, hna⟩ := list_split_first x t hmt
        refine ⟨h :: a, r, rfl, fun hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | ha
        · exact hne rfl
        · exact hna ha

/-- A list has a repeated element (`a ++ x :: b ++ x :: c`). -/
def HasDup (l : List Nat) : Prop :=
  ∃ (a b c : List Nat) (x : Nat), l = a ++ x :: b ++ x :: c

/-- Inserting an element anywhere in a list preserves `HasDup`. -/
theorem hasDup_insert (m : Nat) : ∀ (a r : List Nat), HasDup (a ++ r) → HasDup (a ++ m :: r)
  | [], r, ⟨p, q, s, x, heq⟩ =>
      ⟨m :: p, q, s, x, by rw [List.nil_append] at heq; rw [List.nil_append, heq]; rfl⟩
  | h :: t, r, ⟨p, q, s, x, heq⟩ => by
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htr⟩
        have hx : h ∈ t ++ r := by rw [htr]; exact List.mem_append_right q List.mem_cons_self
        have hx' : h ∈ t ++ m :: r := by
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        obtain ⟨q', s', heq', _⟩ := list_split_first h (t ++ m :: r) hx'
        exact ⟨[], q', s', h, by simp only [List.nil_append, List.cons_append, heq']⟩
      | cons h' p' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htr⟩
        obtain ⟨p₁, q₁, s₁, y, heq₁⟩ := hasDup_insert m t r ⟨p', q, s, x, htr⟩
        exact ⟨h :: p₁, q₁, s₁, y, by simp only [List.cons_append, heq₁]⟩

/-- Constructive finite pigeonhole on lists of naturals bounded by `M`: any list of length `> M`
whose entries are all `< M` contains a repeated element. -/
theorem list_dup_of_lt : ∀ (M : Nat) (l : List Nat),
    M < l.length → (∀ z ∈ l, z < M) → HasDup l
  | 0, l, hlen, hlt => by
      cases l with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero x)
  | M + 1, l, hlen, hlt => by
      rcases Decidable.em (M ∈ l) with hmem | hnomem
      · obtain ⟨a, r, rfl, hna⟩ := list_split_first M l hmem
        rcases Decidable.em (M ∈ r) with hmem2 | hnomem2
        · obtain ⟨b, c, rfl, _⟩ := list_split_first M r hmem2
          exact ⟨a, b, c, M, by simp only [List.append_assoc, List.cons_append]⟩
        · have hsub : M < (a ++ r).length := by
            simp only [List.length_append, List.length_cons] at hlen ⊢; omega
          have hsublt : ∀ z ∈ a ++ r, z < M := by
            intro z hz
            have hzm : z < M + 1 := hlt z (by
              rcases List.mem_append.mp hz with h | h
              · exact List.mem_append_left _ h
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hzm) with h | rfl
            · exact h
            · rcases List.mem_append.mp hz with h | h
              · exact absurd h hna
              · exact absurd h hnomem2
          exact hasDup_insert M a r (list_dup_of_lt M (a ++ r) hsub hsublt)
      · have hsublt : ∀ z ∈ l, z < M := by
          intro z hz
          have hzm : z < M + 1 := hlt z hz
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hzm) with h | rfl
          · exact h
          · exact absurd hz hnomem
        exact list_dup_of_lt M l (Nat.lt_of_succ_lt hlen) hsublt

/-- Any directed path in an `M`-vertex graph can be shortened to length at most `M`. -/
theorem isDirPath_shorten (M : Nat) (E : Nat → Bool) (u v : Nat) (ps : List Nat)
    (hp : IsDirPath M E u v ps) : ∃ ps' : List Nat, ps'.length ≤ M ∧ IsDirPath M E u v ps' := by
  suffices h : ∀ k (ps : List Nat), ps.length ≤ k → IsDirPath M E u v ps →
      ∃ ps' : List Nat, ps'.length ≤ M ∧ IsDirPath M E u v ps' from
    h ps.length ps (Nat.le_refl _) hp
  intro k
  induction k with
  | zero =>
    intro ps hlen hp
    exact ⟨ps, Nat.le_trans hlen (Nat.zero_le M), hp⟩
  | succ k ih =>
    intro ps hlen hp
    rcases Decidable.em (ps.length ≤ M) with hle | hnot
    · exact ⟨ps, hle, hp⟩
    · have hgt : M < ps.length := Nat.lt_of_not_le hnot
      have hmem : ∀ z ∈ ps, z < M := isDirPath_mem_lt hp
      obtain ⟨a, b, c, x, rfl⟩ := list_dup_of_lt M ps hgt hmem
      have hsp1 : IsDirPath M E u v ((a ++ [x]) ++ (b ++ [x] ++ c)) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp
      obtain ⟨w₁, _, hp₁, hrest⟩ := isDirPath_split hsp1
      have hw₁ : w₁ = x := by
        obtain ⟨_, _, _, hlast⟩ := isDirPath_split hp₁
        exact hlast.2.2.2.1.symm
      rw [hw₁] at hp₁ hrest
      have hsp2 : IsDirPath M E x v ((b ++ [x]) ++ c) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest
      obtain ⟨w₂, _, hp₂, htail⟩ := isDirPath_split hsp2
      have hw₂ : w₂ = x := by
        obtain ⟨_, _, _, hlast⟩ := isDirPath_split hp₂
        exact hlast.2.2.2.1.symm
      rw [hw₂] at htail
      have hshort : IsDirPath M E u v ((a ++ [x]) ++ c) := isDirPath_append hp₁ htail
      have hlen' : ((a ++ [x]) ++ c).length ≤ k := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      exact ih ((a ++ [x]) ++ c) hlen' hshort

/-- Once `M ≤ 2 ^ r`, Savitch's `2^r`-step reachability equals full graph reachability. -/
theorem reachPow_iff_reachable (M : Nat) (E : Nat → Bool) (r u v : Nat) (hMr : M ≤ 2 ^ r) :
    ReachPow M E r u v ↔ GraphReachable M E u v := by
  rw [reachPow_iff_dirPath]
  constructor
  · rintro ⟨ps, _, hp⟩; exact ⟨ps, hp⟩
  · rintro ⟨ps, hp⟩
    obtain ⟨ps', hle, hp'⟩ := isDirPath_shorten M E u v ps hp
    exact ⟨ps', Nat.le_trans hle hMr, hp'⟩

/-- Flattened table index `(v * M + c₁) * M + c₂` for scale `v`, source `c₁`, and target `c₂`. -/
def savitchIdx (v c₁ c₂ : NumTerm) : NumTerm :=
  .add (.mul (.add (.mul v (.var 0)) c₁) (.var 0)) c₂

/-- Total bit length `(2M) * M * M` of the Savitch scale-indexed reachability table. -/
def savitchLen : NumTerm := .mul (.mul (numDbl 0) (.var 0)) (.var 0)

/-- Injectivity of the 3D table index `(v * M + c₁) * M + c₂` on `c₁, c₂ < M`. -/
theorem savitchIdx_inj {M v v' c₁ c₁' c₂ c₂' : Nat}
    (hc₁ : c₁ < M) (hc₁' : c₁' < M) (hc₂ : c₂ < M) (hc₂' : c₂' < M)
    (heq : (v * M + c₁) * M + c₂ = (v' * M + c₁') * M + c₂') :
    v = v' ∧ c₁ = c₁' ∧ c₂ = c₂' := by
  have pair_inj : ∀ a a' b b', b < M → b' < M → a * M + b = a' * M + b' → a = a' ∧ b = b' := by
    intro a a' b b' hb hb' h
    rcases Nat.lt_trichotomy a a' with hlt | rfl | hgt
    · have h1 : (a + 1) * M ≤ a' * M := Nat.mul_le_mul_right M hlt
      have h2 : a * M + b < (a + 1) * M := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hb _
      omega
    · exact ⟨rfl, by omega⟩
    · have h1 : (a' + 1) * M ≤ a * M := Nat.mul_le_mul_right M hgt
      have h2 : a' * M + b' < (a' + 1) * M := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hb' _
      omega
  obtain ⟨hmid, hc₂eq⟩ := pair_inj (v * M + c₁) (v' * M + c₁') c₂ c₂' hc₂ hc₂' heq
  obtain ⟨hveq, hc₁eq⟩ := pair_inj v v' c₁ c₁' hc₁ hc₁' hmid
  exact ⟨hveq, hc₁eq, hc₂eq⟩

/-- Range bound for the 3D Savitch table index. -/
theorem savitchIdx_lt {M v c₁ c₂ : Nat} (hv : v < M + M) (hc₁ : c₁ < M) (hc₂ : c₂ < M) :
    (v * M + c₁) * M + c₂ < (M + M) * M * M := by
  have h1 : v * M + c₁ < (M + M) * M := by
    have hle : (v + 1) * M ≤ (M + M) * M := Nat.mul_le_mul_right M hv
    have hlt : v * M + c₁ < (v + 1) * M := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hc₁ _
    exact Nat.lt_of_lt_of_le hlt hle
  have hle2 : (v * M + c₁ + 1) * M ≤ (M + M) * M * M := Nat.mul_le_mul_right M h1
  have hlt2 : (v * M + c₁) * M + c₂ < (v * M + c₁ + 1) * M := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left hc₂ _
  exact Nat.lt_of_lt_of_le hlt2 hle2

/-- Helper lemma: inverting an existential 3D index search recovers the unique payload `P v c₁ c₂`. -/
theorem savitch_decode_any (M : Nat) (P : Nat → Nat → Nat → Bool)
    {v c₁ c₂ : Nat} (hv : v < M + M) (hc₁ : c₁ < M) (hc₂ : c₂ < M) :
    (List.range (M + M)).any (fun v' =>
      (List.range M).any fun c₁' =>
        (List.range M).any fun c₂' =>
          decide ((v' * M + c₁') * M + c₂' = (v * M + c₁) * M + c₂) && P v' c₁' c₂') =
      P v c₁ c₂ := by
  cases hP : P v c₁ c₂ with
  | true =>
    rw [List.any_eq_true]
    refine ⟨v, List.mem_range.mpr hv, ?_⟩
    rw [List.any_eq_true]
    refine ⟨c₁, List.mem_range.mpr hc₁, ?_⟩
    rw [List.any_eq_true]
    refine ⟨c₂, List.mem_range.mpr hc₂, ?_⟩
    rw [decide_eq_true rfl, hP]; rfl
  | false =>
    cases hres : (List.range (M + M)).any (fun v' =>
        (List.range M).any fun c₁' =>
          (List.range M).any fun c₂' =>
            decide ((v' * M + c₁') * M + c₂' = (v * M + c₁) * M + c₂) && P v' c₁' c₂') with
    | false => rfl
    | true =>
      rw [List.any_eq_true] at hres
      obtain ⟨v', _, h1⟩ := hres
      rw [List.any_eq_true] at h1
      obtain ⟨c₁', hc₁'m, h2⟩ := h1
      rw [List.any_eq_true] at h2
      obtain ⟨c₂', hc₂'m, h3⟩ := h2
      rw [Bool.and_eq_true] at h3
      have heq := of_decide_eq_true h3.1
      obtain ⟨rfl, rfl, rfl⟩ := savitchIdx_inj (List.mem_range.mp hc₁'m) hc₁
        (List.mem_range.mp hc₂'m) hc₂ heq
      rw [hP] at h3
      exact Bool.noConfusion h3.2

/-- Local Savitch doubling condition at scale `v` (`1 ≤ v < 2M`) and pair `(c₁, c₂)` (`< M`):
base scales `v ≥ M` record 1-step transitions `c₁ = c₂ ∨ E[c₁, c₂]`, while smaller scales
`1 ≤ v < M` satisfy `X[v, c₁, c₂] ↔ ∃c_mid < M, X[2v, c₁, c_mid] ∧ X[2v, c_mid, c₂]`. -/
def SavitchLocal (M : Nat) (E X : Nat → Bool) (v c₁ c₂ : Nat) : Prop :=
  (M ≤ v → X ((v * M + c₁) * M + c₂) = (decide (c₁ = c₂) || E (c₁ * M + c₂))) ∧
  (1 ≤ v → v < M →
    X ((v * M + c₁) * M + c₂) =
      (List.range M).any fun c_mid =>
        X (((v + v) * M + c₁) * M + c_mid) && X (((v + v) * M + c_mid) * M + c₂))

/-- `Σ^B_0` formula for 1-step transition `c₁ = c₂ ∨ (c₁ * M + c₂) ∈ E`. -/
def savitchEdgeF : SigmaB0Form :=
  .or (.eq (.var 3) (.var 4)) (.mem (.add (.mul (.var 3) (.var 0)) (.var 4)) 0)

/-- `Σ^B_0` formula for the Savitch midpoint existential
`∃c_mid < M, X[2v, c₁, c_mid] ∧ X[2v, c_mid, c₂]`. -/
def savitchMidF : SigmaB0Form :=
  .bEx 5 (.var 0)
    (.and (.mem (savitchIdx (numDbl 2) (.var 3) (.var 5)) 1)
      (.mem (savitchIdx (numDbl 2) (.var 5) (.var 4)) 1))

/-- `Σ^B_0` local Savitch condition at scale `v` (var `2`) and pair `c₁, c₂` (vars `3, 4`). -/
def savitchLocal : SigmaB0Form :=
  .and
    (.or (.neg (.le (.var 0) (.var 2)))
      (SigmaB0Form.iff (.mem (savitchIdx (.var 2) (.var 3) (.var 4)) 1) savitchEdgeF))
    (.or (.neg (.and (.le .one (.var 2)) (.lt (.var 2) (.var 0))))
      (SigmaB0Form.iff (.mem (savitchIdx (.var 2) (.var 3) (.var 4)) 1) savitchMidF))

/-- Semantics of `savitchLocal`. -/
theorem sat_savitchLocal (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ savitchLocal = true ↔
      SavitchLocal (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1))
        (ρ 2) (ρ 3) (ρ 4) := by
  have hmid : satSigmaB0 ρ σ savitchMidF =
      (List.range (ρ 0)).any fun c_mid =>
        OracleCircuit.lookup (σ 1) (((ρ 2 + ρ 2) * ρ 0 + ρ 3) * ρ 0 + c_mid) &&
          OracleCircuit.lookup (σ 1) (((ρ 2 + ρ 2) * ρ 0 + c_mid) * ρ 0 + ρ 4) := rfl
  have h : satSigmaB0 ρ σ savitchLocal =
      ((!decide (ρ 0 ≤ ρ 2) ||
          (OracleCircuit.lookup (σ 1) ((ρ 2 * ρ 0 + ρ 3) * ρ 0 + ρ 4) ==
            (decide (ρ 3 = ρ 4) || OracleCircuit.lookup (σ 0) (ρ 3 * ρ 0 + ρ 4)))) &&
        (!(decide (1 ≤ ρ 2) && decide (ρ 2 < ρ 0)) ||
          (OracleCircuit.lookup (σ 1) ((ρ 2 * ρ 0 + ρ 3) * ρ 0 + ρ 4) ==
            (List.range (ρ 0)).any fun c_mid =>
              OracleCircuit.lookup (σ 1) (((ρ 2 + ρ 2) * ρ 0 + ρ 3) * ρ 0 + c_mid) &&
                OracleCircuit.lookup (σ 1) (((ρ 2 + ρ 2) * ρ 0 + c_mid) * ρ 0 + ρ 4)))) := by
    simp only [savitchLocal, savitchEdgeF, satSigmaB0, satSigmaB0_iff, hmid]
    rfl
  rw [h]
  exact localB_iff _ _ _ _ _ _

/-- Stage formula for Savitch `Σ¹_1`-`PIND` at stage `u` (var `1`): every scale `v < 2M` with
`M ≤ v * (u + 1)` satisfies the Savitch doubling equation on all pairs `(c₁, c₂) < M × M`. -/
def savitchStage : SigmaB0Form :=
  .bAll 2 (numDbl 0)
    (.or (.neg (.le (.var 0) (.mul (.var 2) (.add (.var 1) .one))))
      (.bAll 3 (.var 0) (.bAll 4 (.var 0) savitchLocal)))

/-- Semantics of `savitchStage`. -/
theorem sat_savitchStage (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ savitchStage = true ↔
      ∀ v, v < ρ 0 + ρ 0 → ρ 0 ≤ v * (ρ 1 + 1) → ∀ c₁, c₁ < ρ 0 → ∀ c₂, c₂ < ρ 0 →
        SavitchLocal (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1)) v c₁ c₂ := by
  show (List.range (ρ 0 + ρ 0)).all (fun v =>
    !decide (ρ 0 ≤ v * (ρ 1 + 1)) ||
      (List.range (ρ 0)).all fun c₁ =>
        (List.range (ρ 0)).all fun c₂ =>
          satSigmaB0 (updateEnv (updateEnv (updateEnv ρ 2 v) 3 c₁) 4 c₂) σ savitchLocal) = true ↔ _
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h v hv hthr c₁ hc₁ c₂ hc₂
    have h1 := h v hv
    rw [decide_eq_true hthr, Bool.not_true, Bool.false_or] at h1
    simp only [List.all_eq_true, List.mem_range] at h1
    exact (sat_savitchLocal _ σ).mp (h1 c₁ hc₁ c₂ hc₂)
  · intro h v hv
    rcases Decidable.em (ρ 0 ≤ v * (ρ 1 + 1)) with hthr | hthr
    · rw [decide_eq_true hthr, Bool.not_true, Bool.false_or]
      show ((List.range (ρ 0)).all fun c₁ => (List.range (ρ 0)).all fun c₂ =>
        satSigmaB0 (updateEnv (updateEnv (updateEnv ρ 2 v) 3 c₁) 4 c₂) σ savitchLocal) = true
      simp only [List.all_eq_true, List.mem_range]
      intro c₁ hc₁ c₂ hc₂
      exact (sat_savitchLocal _ σ).mpr (h v hv hthr c₁ hc₁ c₂ hc₂)
    · rw [decide_eq_false hthr]; rfl

/-- Full Savitch reachability table formula: every scale `1 ≤ v < 2M` satisfies `savitchLocal`
on all pairs `(c₁, c₂) < M × M`. -/
def savitchTable : SigmaB0Form :=
  .bAll 2 (numDbl 0)
    (.or (.neg (.le .one (.var 2)))
      (.bAll 3 (.var 0) (.bAll 4 (.var 0) savitchLocal)))

/-- Semantics of `savitchTable`. -/
theorem sat_savitchTable (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ savitchTable = true ↔
      ∀ v, v < ρ 0 + ρ 0 → 1 ≤ v → ∀ c₁, c₁ < ρ 0 → ∀ c₂, c₂ < ρ 0 →
        SavitchLocal (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1)) v c₁ c₂ := by
  show (List.range (ρ 0 + ρ 0)).all (fun v =>
    !decide (1 ≤ v) ||
      (List.range (ρ 0)).all fun c₁ =>
        (List.range (ρ 0)).all fun c₂ =>
          satSigmaB0 (updateEnv (updateEnv (updateEnv ρ 2 v) 3 c₁) 4 c₂) σ savitchLocal) = true ↔ _
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h v hv h1 c₁ hc₁ c₂ hc₂
    have h0 := h v hv
    rw [decide_eq_true h1, Bool.not_true, Bool.false_or] at h0
    simp only [List.all_eq_true, List.mem_range] at h0
    exact (sat_savitchLocal _ σ).mp (h0 c₁ hc₁ c₂ hc₂)
  · intro h v hv
    rcases Decidable.em (1 ≤ v) with h1 | h1
    · rw [decide_eq_true h1, Bool.not_true, Bool.false_or]
      show ((List.range (ρ 0)).all fun c₁ => (List.range (ρ 0)).all fun c₂ =>
        satSigmaB0 (updateEnv (updateEnv (updateEnv ρ 2 v) 3 c₁) 4 c₂) σ savitchLocal) = true
      simp only [List.all_eq_true, List.mem_range]
      intro c₁ hc₁ c₂ hc₂
      exact (sat_savitchLocal _ σ).mpr (h v hv h1 c₁ hc₁ c₂ hc₂)
    · rw [decide_eq_false h1]; rfl

/-- Base comprehension term of the Savitch `PIND` proof: populates every `(v, c₁, c₂)` with
1-step reachability `c₁ = c₂ ∨ E[c₁, c₂]`. -/
def savitchBaseDef : SigmaB0StrDef :=
  { lenTerm := savitchLen
    bitVar := 7
    bitForm :=
      .bEx 2 (numDbl 0) (.bEx 3 (.var 0) (.bEx 4 (.var 0)
        (.and (.eq (savitchIdx (.var 2) (.var 3) (.var 4)) (.var 7)) savitchEdgeF))) }

/-- Step comprehension term of the Savitch `PIND` proof with eigenvariable `y` (var `6`):
scales already covered at stage `y` retain their table entries; remaining scales receive the
Savitch midpoint composition `∃c_mid < M, X[2v, c₁, c_mid] ∧ X[2v, c_mid, c₂]`. -/
def savitchStepDef : SigmaB0StrDef :=
  { lenTerm := savitchLen
    bitVar := 7
    bitForm :=
      .bEx 2 (numDbl 0) (.bEx 3 (.var 0) (.bEx 4 (.var 0)
        (.and (.eq (savitchIdx (.var 2) (.var 3) (.var 4)) (.var 7))
          (.or (.and (.le (.var 0) (.mul (.var 2) (.add (.var 6) .one)))
                (.mem (savitchIdx (.var 2) (.var 3) (.var 4)) 1))
            (.and (.neg (.le (.var 0) (.mul (.var 2) (.add (.var 6) .one))))
              savitchMidF))))) }

/-- Lookup formula for `savitchBaseDef`. -/
theorem savitchBaseDef_lookup (ρ : Nat → Nat) (σ : Nat → Word) {v c₁ c₂ : Nat}
    (hv : v < ρ 0 + ρ 0) (hc₁ : c₁ < ρ 0) (hc₂ : c₂ < ρ 0) :
    OracleCircuit.lookup (savitchBaseDef.eval ρ σ) ((v * ρ 0 + c₁) * ρ 0 + c₂) =
      (decide (c₁ = c₂) || OracleCircuit.lookup (σ 0) (c₁ * ρ 0 + c₂)) := by
  have hlt := savitchIdx_lt hv hc₁ hc₂
  have hev : savitchBaseDef.eval ρ σ = tab ((ρ 0 + ρ 0) * ρ 0 * ρ 0) (fun idx =>
      (List.range (ρ 0 + ρ 0)).any fun v' =>
        (List.range (ρ 0)).any fun c₁' =>
          (List.range (ρ 0)).any fun c₂' =>
            decide ((v' * ρ 0 + c₁') * ρ 0 + c₂' = idx) &&
              (decide (c₁' = c₂') || OracleCircuit.lookup (σ 0) (c₁' * ρ 0 + c₂'))) := rfl
  rw [hev, lookup_tab, decide_eq_true hlt, Bool.true_and]
  exact savitch_decode_any (ρ 0) (fun _ a b => decide (a = b) || OracleCircuit.lookup (σ 0) (a * ρ 0 + b))
    hv hc₁ hc₂

/-- Lookup formula for `savitchStepDef`. -/
theorem savitchStepDef_lookup (ρ : Nat → Nat) (σ : Nat → Word) {v c₁ c₂ : Nat}
    (hv : v < ρ 0 + ρ 0) (hc₁ : c₁ < ρ 0) (hc₂ : c₂ < ρ 0) :
    OracleCircuit.lookup (savitchStepDef.eval ρ σ) ((v * ρ 0 + c₁) * ρ 0 + c₂) =
      ((decide (ρ 0 ≤ v * (ρ 6 + 1)) &&
          OracleCircuit.lookup (σ 1) ((v * ρ 0 + c₁) * ρ 0 + c₂)) ||
        (!decide (ρ 0 ≤ v * (ρ 6 + 1)) &&
          (List.range (ρ 0)).any fun c_mid =>
            OracleCircuit.lookup (σ 1) (((v + v) * ρ 0 + c₁) * ρ 0 + c_mid) &&
              OracleCircuit.lookup (σ 1) (((v + v) * ρ 0 + c_mid) * ρ 0 + c₂))) := by
  have hlt := savitchIdx_lt hv hc₁ hc₂
  have hev : savitchStepDef.eval ρ σ = tab ((ρ 0 + ρ 0) * ρ 0 * ρ 0) (fun idx =>
      (List.range (ρ 0 + ρ 0)).any fun v' =>
        (List.range (ρ 0)).any fun c₁' =>
          (List.range (ρ 0)).any fun c₂' =>
            decide ((v' * ρ 0 + c₁') * ρ 0 + c₂' = idx) &&
              ((decide (ρ 0 ≤ v' * (ρ 6 + 1)) &&
                  OracleCircuit.lookup (σ 1) ((v' * ρ 0 + c₁') * ρ 0 + c₂')) ||
                (!decide (ρ 0 ≤ v' * (ρ 6 + 1)) &&
                  (List.range (ρ 0)).any fun c_mid =>
                    OracleCircuit.lookup (σ 1) (((v' + v') * ρ 0 + c₁') * ρ 0 + c_mid) &&
                      OracleCircuit.lookup (σ 1) (((v' + v') * ρ 0 + c_mid) * ρ 0 + c₂')))) := rfl
  rw [hev, lookup_tab, decide_eq_true hlt, Bool.true_and]
  exact savitch_decode_any (ρ 0) _ hv hc₁ hc₂

/-- Base case of the Savitch `PIND` proof. -/
theorem savitch_base_sat (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ 1 (savitchBaseDef.eval ρ σ)) (savitchStage.substNum 1 .zero) = true := by
  rw [satSigmaB0_substNum, sat_savitchStage]
  intro v hv hthr c₁ hc₁ c₂ hc₂
  have hMv : ρ 0 ≤ v := by
    have h : ρ 0 ≤ v * (0 + 1) := hthr
    rw [Nat.zero_add, Nat.mul_one] at h
    exact h
  constructor
  · intro _
    show OracleCircuit.lookup (savitchBaseDef.eval ρ σ) ((v * ρ 0 + c₁) * ρ 0 + c₂) = _
    exact savitchBaseDef_lookup ρ σ hv hc₁ hc₂
  · intro _ hlt
    exact absurd hMv (Nat.not_le_of_lt hlt)

/-- Step case of the Savitch `PIND` proof: advances the covered scales from stage `y` (var `6`)
to any stage `u'` with `u' + 1 ≤ 2 * (y + 1)`. -/
theorem savitch_step_sat (s : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (hs : ∀ σ' : Nat → Word, s.eval ρ σ' + 1 ≤ 2 * (ρ 6 + 1))
    (hstage : satSigmaB0 ρ σ (savitchStage.substNum 1 (.var 6)) = true) :
    satSigmaB0 ρ (updateEnv σ 1 (savitchStepDef.eval ρ σ)) (savitchStage.substNum 1 s) = true := by
  rw [satSigmaB0_substNum, sat_savitchStage] at hstage
  have hstage' : ∀ v, v < ρ 0 + ρ 0 → ρ 0 ≤ v * (ρ 6 + 1) → ∀ c₁, c₁ < ρ 0 → ∀ c₂, c₂ < ρ 0 →
      SavitchLocal (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1)) v c₁ c₂ := hstage
  rw [satSigmaB0_substNum, sat_savitchStage]
  intro v hv hthr c₁ hc₁ c₂ hc₂
  show SavitchLocal (ρ 0) (OracleCircuit.lookup (σ 0))
    (OracleCircuit.lookup (updateEnv σ 1 (savitchStepDef.eval ρ σ) 1)) v c₁ c₂
  have hv : v < ρ 0 + ρ 0 := hv
  have hc₁ : c₁ < ρ 0 := hc₁
  have hc₂ : c₂ < ρ 0 := hc₂
  have hkeep : ∀ w a b, w < ρ 0 + ρ 0 → ρ 0 ≤ w * (ρ 6 + 1) → a < ρ 0 → b < ρ 0 →
      OracleCircuit.lookup (updateEnv σ 1 (savitchStepDef.eval ρ σ) 1) ((w * ρ 0 + a) * ρ 0 + b) =
        OracleCircuit.lookup (σ 1) ((w * ρ 0 + a) * ρ 0 + b) := by
    intro w a b hw hold ha hb
    show OracleCircuit.lookup (savitchStepDef.eval ρ σ) ((w * ρ 0 + a) * ρ 0 + b) = _
    rw [savitchStepDef_lookup ρ σ hw ha hb, decide_eq_true hold]
    cases OracleCircuit.lookup (σ 1) ((w * ρ 0 + a) * ρ 0 + b) <;> rfl
  constructor
  · intro hMv
    have hold : ρ 0 ≤ v * (ρ 6 + 1) :=
      Nat.le_trans hMv (Nat.le_mul_of_pos_right v (Nat.succ_pos (ρ 6)))
    rw [hkeep v c₁ c₂ hv hold hc₁ hc₂]
    exact (hstage' v hv hold c₁ hc₁ c₂ hc₂).1 hMv
  · intro h1 hvM
    have h2v : v + v < ρ 0 + ρ 0 := by omega
    have hchild : ρ 0 ≤ (v + v) * (ρ 6 + 1) := by
      have h2 : v * (s.eval ρ (updateEnv σ 1 (savitchStepDef.eval ρ σ)) + 1) ≤
          v * (2 * (ρ 6 + 1)) := Nat.mul_le_mul_left v (hs _)
      have h3 : v * (2 * (ρ 6 + 1)) = (v + v) * (ρ 6 + 1) := by ring
      exact Nat.le_trans hthr (h3 ▸ h2)
    have hrhs :
        ((List.range (ρ 0)).any fun c_mid =>
          OracleCircuit.lookup (updateEnv σ 1 (savitchStepDef.eval ρ σ) 1)
              (((v + v) * ρ 0 + c₁) * ρ 0 + c_mid) &&
            OracleCircuit.lookup (updateEnv σ 1 (savitchStepDef.eval ρ σ) 1)
              (((v + v) * ρ 0 + c_mid) * ρ 0 + c₂)) =
        ((List.range (ρ 0)).any fun c_mid =>
          OracleCircuit.lookup (σ 1) (((v + v) * ρ 0 + c₁) * ρ 0 + c_mid) &&
            OracleCircuit.lookup (σ 1) (((v + v) * ρ 0 + c_mid) * ρ 0 + c₂)) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨c_mid, hcm, hbw⟩
        have hcm' : c_mid < ρ 0 := List.mem_range.mp hcm
        rw [hkeep (v + v) c₁ c_mid h2v hchild hc₁ hcm',
          hkeep (v + v) c_mid c₂ h2v hchild hcm' hc₂] at hbw
        exact ⟨c_mid, hcm, hbw⟩
      · rintro ⟨c_mid, hcm, hbw⟩
        have hcm' : c_mid < ρ 0 := List.mem_range.mp hcm
        refine ⟨c_mid, hcm, ?_⟩
        rw [hkeep (v + v) c₁ c_mid h2v hchild hc₁ hcm',
          hkeep (v + v) c_mid c₂ h2v hchild hcm' hc₂]
        exact hbw
    rw [hrhs]
    show OracleCircuit.lookup (savitchStepDef.eval ρ σ) ((v * ρ 0 + c₁) * ρ 0 + c₂) = _
    rw [savitchStepDef_lookup ρ σ hv hc₁ hc₂]
    rcases Decidable.em (ρ 0 ≤ v * (ρ 6 + 1)) with hold | hold
    · rw [decide_eq_true hold]
      have heq := (hstage' v hv hold c₁ hc₁ c₂ hc₂).2 h1 hvM
      rw [← heq]
      cases OracleCircuit.lookup (σ 1) ((v * ρ 0 + c₁) * ρ 0 + c₂) <;> rfl
    · rw [decide_eq_false hold]
      rfl

/-- Eigenvariable conditions of the Savitch `PIND` inference. -/
theorem savitch_indFresh : IndFresh 6 1 savitchLen (.var 0) savitchStage [] :=
  IndFresh.of_syntactic (by decide) (by decide) (by decide) (fun _ h => by cases h) rfl rfl
    (fun _ h => by cases h)

/-- The `Σ¹_1`-`PIND` inference of the Savitch reachability proof. -/
def savitchPind : U12Proof [] [.ex 1 savitchLen (savitchStage.substNum 1 (.var 0))] :=
  .pind rfl 1 6 1 savitchLen (.var 0) savitchStage savitch_indFresh
    (SOProof.exI 1 savitchBaseDef _ [] fun ρ σ _ => savitch_base_sat ρ σ)
    (SOProof.exI 1 savitchStepDef _ [] fun ρ σ hΓ =>
      savitch_step_sat (numDbl 6) ρ σ (fun _ => by
        show ρ 6 + ρ 6 + 1 ≤ 2 * (ρ 6 + 1); omega)
        (hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (SOProof.exI 1 savitchStepDef _ [] fun ρ σ hΓ =>
      savitch_step_sat (numDbl1 6) ρ σ (fun _ => by
        show ρ 6 + ρ 6 + 1 + 1 ≤ 2 * (ρ 6 + 1); omega)
        (hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Final step of the Savitch proof: stage `M` implies `savitchTable`. -/
theorem savitch_final_sat (ρ : Nat → Nat) (σ : Nat → Word)
    (hΓ : ∀ γ ∈ [SigmaB0Form.eq (.len 2) savitchLen,
      (savitchStage.substNum 1 (.var 0)).substStr 1 (strVarDef 2)], satSigmaB0 ρ σ γ = true) :
    satSigmaB0 ρ (updateEnv σ 1 ((copyDef 2 savitchLen 7).eval ρ σ)) savitchTable = true := by
  have hlen : (σ 2).length = savitchLen.eval ρ σ := of_decide_eq_true (hΓ _ List.mem_cons_self)
  have hst := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [sat_substStr_var, satSigmaB0_substNum, sat_savitchStage] at hst
  rw [copyDef_eval 2 7 savitchLen ρ σ hlen, sat_savitchTable]
  intro v hv h1 c₁ hc₁ c₂ hc₂
  refine hst v hv ?_ c₁ hc₁ c₂ hc₂
  show ρ 0 ≤ v * (ρ 0 + 1)
  exact Nat.le_trans (Nat.le_succ (ρ 0)) (Nat.le_mul_of_pos_left _ h1)

/-- Eigen-string conditions of the final `Σ¹_1` cut of the Savitch proof. -/
theorem savitch_cutFresh :
    CutFresh 1 2 savitchLen (savitchStage.substNum 1 (.var 0)) [] [.ex 1 savitchLen savitchTable] := by
  refine ⟨StrFreshT.of_hasStrVar rfl,
    Or.inr (StrFresh.substNum (StrFresh.of_hasStrVar rfl) (StrFreshT.of_hasStrVar rfl)),
    (fun _ h => by cases h), ?_⟩
  intro δ h
  rcases List.mem_singleton.mp h with rfl
  exact ⟨by decide, StrFreshT.of_hasStrVar rfl, StrFresh.of_hasStrVar rfl⟩

/-- **Explicit `U¹₂` derivation of Savitch reachability:** for every configuration count `M` and
transition relation `E`, `U¹₂` proves the existence of the scale-indexed Savitch doubling table
`X ≤ 2M³`. -/
def savitchProof : U12Proof [] [.ex 1 savitchLen savitchTable] :=
  .cutS1 1 2 savitchLen (savitchStage.substNum 1 (.var 0)) savitch_cutFresh
    (SOProof.addR _ savitchPind)
    (SOProof.exI 1 (copyDef 2 savitchLen 7) savitchTable [] savitch_final_sat)

/-- **Theorem 3b (Savitch reachability is provably total in `U¹₂`).** -/
theorem savitch_reachability_in_u12 : Nonempty (U12Proof [] [.ex 1 savitchLen savitchTable]) :=
  ⟨savitchProof⟩

/-- Scale-to-doubling equivalence: whenever `X` satisfies `savitchTable`, entry `(v, c₁, c₂)` at
exact doubling depth `r` (`M ≤ v * 2 ^ r` and either `r = 0` or `v * 2 ^ (r - 1) < M`) equals
`ReachPow M E r c₁ c₂`. -/
theorem savitchTable_iff_reachPow (M : Nat) (E X : Nat → Bool)
    (hX : ∀ v, v < M + M → 1 ≤ v → ∀ c₁, c₁ < M → ∀ c₂, c₂ < M → SavitchLocal M E X v c₁ c₂) :
    ∀ (r v : Nat), v < M + M → 1 ≤ v → M ≤ v * 2 ^ r →
      (r = 0 ∨ v * 2 ^ (r - 1) < M) →
      ∀ c₁, c₁ < M → ∀ c₂, c₂ < M →
        (X ((v * M + c₁) * M + c₂) = true ↔ ReachPow M E r c₁ c₂)
  | 0, v, hv, h1, hge, _, c₁, hc₁, c₂, hc₂ => by
      rw [Nat.pow_zero, Nat.mul_one] at hge
      rw [(hX v hv h1 c₁ hc₁ c₂ hc₂).1 hge, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨hc₁, hc₂, h⟩, fun h => h.2.2⟩
  | r + 1, v, hv, h1, hge, hmin, c₁, hc₁, c₂, hc₂ => by
      have hlt : v * 2 ^ r < M := by
        rcases hmin with h0 | hlt
        · exact absurd h0 (Nat.succ_ne_zero r)
        · exact hlt
      have hvM : v < M :=
        Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right v (Nat.pow_pos (by decide : 0 < 2))) hlt
      rw [(hX v hv h1 c₁ hc₁ c₂ hc₂).2 h1 hvM, List.any_eq_true]
      have h2v_lt : v + v < M + M := by omega
      have h2v_ge : M ≤ (v + v) * 2 ^ r := by
        have heq : (v + v) * 2 ^ r = v * 2 ^ (r + 1) := by rw [Nat.pow_succ]; ring
        rw [heq]; exact hge
      have h2v_min : r = 0 ∨ (v + v) * 2 ^ (r - 1) < M := by
        cases r with
        | zero => exact Or.inl rfl
        | succ r' =>
          right
          rw [Nat.add_sub_cancel]
          have heq : (v + v) * 2 ^ r' = v * 2 ^ (r' + 1) := by rw [Nat.pow_succ]; ring
          rw [heq]; exact hlt
      constructor
      · rintro ⟨w, hwm, hbw⟩
        have hw : w < M := List.mem_range.mp hwm
        rw [Bool.and_eq_true] at hbw
        refine ⟨w, hw, ?_, ?_⟩
        · exact (savitchTable_iff_reachPow M E X hX r (v + v) h2v_lt (by omega)
            h2v_ge h2v_min c₁ hc₁ w hw).mp hbw.1
        · exact (savitchTable_iff_reachPow M E X hX r (v + v) h2v_lt (by omega)
            h2v_ge h2v_min w hw c₂ hc₂).mp hbw.2
      · rintro ⟨w, hw, h₁, h₂⟩
        refine ⟨w, List.mem_range.mpr hw, ?_⟩
        rw [Bool.and_eq_true]
        exact ⟨(savitchTable_iff_reachPow M E X hX r (v + v) h2v_lt (by omega)
            h2v_ge h2v_min c₁ hc₁ w hw).mpr h₁,
          (savitchTable_iff_reachPow M E X hX r (v + v) h2v_lt (by omega)
            h2v_ge h2v_min w hw c₂ hc₂).mpr h₂⟩

/-- Minimal exponent `r` with `M ≤ 2 ^ r`. -/
theorem exists_min_pow_ge (M : Nat) :
    ∃ r, M ≤ 2 ^ r ∧ (r = 0 ∨ 2 ^ (r - 1) < M) := by
  suffices h : ∀ k, M ≤ 2 ^ k → ∃ r, M ≤ 2 ^ r ∧ (r = 0 ∨ 2 ^ (r - 1) < M) from
    h M (Nat.le_of_lt (lt_two_pow_self' M))
  intro k
  induction k with
  | zero => intro h0; exact ⟨0, h0, Or.inl rfl⟩
  | succ k ih =>
    intro hle
    rcases Decidable.em (M ≤ 2 ^ k) with h1 | hnot
    · exact ih h1
    · exact ⟨k + 1, hle, Or.inr (Nat.lt_of_not_le hnot)⟩

/-- **Exact graph-reachability correctness of `savitchTable`:** whenever `X` satisfies
`savitchTable` for `M ≥ 1`, scale `v = 1` of `X` decides exact directed reachability on
`{0, …, M - 1}`. -/
theorem savitchTable_root_iff_reachable (ρ : Nat → Nat) (σ : Nat → Word)
    (hM : 1 ≤ ρ 0) (htab : satSigmaB0 ρ σ savitchTable = true)
    {c₁ c₂ : Nat} (hc₁ : c₁ < ρ 0) (hc₂ : c₂ < ρ 0) :
    OracleCircuit.lookup (σ 1) ((1 * ρ 0 + c₁) * ρ 0 + c₂) = true ↔
      GraphReachable (ρ 0) (OracleCircuit.lookup (σ 0)) c₁ c₂ := by
  have hX := (sat_savitchTable ρ σ).mp htab
  obtain ⟨r, hge, hmin⟩ := exists_min_pow_ge (ρ 0)
  have h1lt : 1 < ρ 0 + ρ 0 := by omega
  have hge' : ρ 0 ≤ 1 * 2 ^ r := by rw [Nat.one_mul]; exact hge
  have hmin' : r = 0 ∨ 1 * 2 ^ (r - 1) < ρ 0 := by
    rcases hmin with rfl | hlt
    · exact Or.inl rfl
    · rw [Nat.one_mul]; exact Or.inr hlt
  rw [savitchTable_iff_reachPow (ρ 0) (OracleCircuit.lookup (σ 0)) (OracleCircuit.lookup (σ 1))
    hX r 1 h1lt (Nat.le_refl 1) hge' hmin' c₁ hc₁ c₂ hc₂]
  exact reachPow_iff_reachable (ρ 0) (OracleCircuit.lookup (σ 0)) r c₁ c₂ hge

/-- **Theorem 3 (`U¹₂` provably defines `PSPACE` — `TQBF` and Savitch reachability).** Both
`TQBF` evaluation (`evalQBF`) and Savitch configuration-graph reachability have explicit `U¹₂`
totality proofs whose witnesses decide the exact target predicates, and by `U¹₂` witnessing each
admits a `PSpaceWitness`. -/
theorem pspace_definable_in_u12 :
    Nonempty (U12Proof [] [.ex 2 (numDbl 0) tqbfTable]) ∧
    Nonempty (U12Proof [] [.ex 1 savitchLen savitchTable]) ∧
    (∃ W : PSpaceWitness, W.len = numDbl 0 ∧
      ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        let ρ : Nat → Nat := fun i => if i = 0 then 2 ^ qs.length else 0
        let σ : Nat → Word := fun i =>
          if i = 0 then qbfMatrixWord qs f else if i = 1 then qbfQuantWord qs else []
        W.prog.sem ρ σ 1 = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∃ W : PSpaceWitness, W.len = savitchLen ∧
      ∀ (M : Nat) (E : Word) (c₁ c₂ : Nat), 1 ≤ M → c₁ < M → c₂ < M →
        let ρ : Nat → Nat := fun i => if i = 0 then M else 0
        let σ : Nat → Word := fun i => if i = 0 then E else []
        (W.prog.sem ρ σ ((1 * M + c₁) * M + c₂) = true ↔
          GraphReachable M (OracleCircuit.lookup E) c₁ c₂)) := by
  refine ⟨⟨tqbfProof⟩, ⟨savitchProof⟩, ?_, ?_⟩
  · obtain ⟨W, hlen, hspec⟩ := u12_sigma11b_witnessing_pspace tqbfProof
    refine ⟨W, hlen, fun qs f => ?_⟩
    dsimp only
    let ρ : Nat → Nat := fun i => if i = 0 then 2 ^ qs.length else 0
    let σ : Nat → Word := fun i =>
      if i = 0 then qbfMatrixWord qs f else if i = 1 then qbfQuantWord qs else []
    have hsat := hspec ρ σ (fun _ h => by cases h)
    have hroot := tqbfTable_root_eq_evalQBF qs f ρ
      (updateEnv σ 2 (tab ((numDbl 0).eval ρ σ) (W.prog.sem ρ σ)))
      rfl (by simp only [updateEnv, σ]; rfl) (by simp only [updateEnv, σ]; rfl) hsat
    have h1lt : 1 < (numDbl 0).eval ρ σ := by
      show 1 < 2 ^ qs.length + 2 ^ qs.length
      have hp : 1 ≤ 2 ^ qs.length := Nat.pow_pos (by decide : 0 < 2)
      omega
    have hlu : OracleCircuit.lookup (updateEnv σ 2 (tab ((numDbl 0).eval ρ σ) (W.prog.sem ρ σ)) 2) 1 =
        W.prog.sem ρ σ 1 := by
      rw [updateEnv_same, lookup_tab, decide_eq_true h1lt, Bool.true_and]
    rw [← hlu]
    exact hroot
  · obtain ⟨W, hlen, hspec⟩ := u12_sigma11b_witnessing_pspace savitchProof
    refine ⟨W, hlen, fun M E c₁ c₂ hM hc₁ hc₂ => ?_⟩
    dsimp only
    let ρ : Nat → Nat := fun i => if i = 0 then M else 0
    let σ : Nat → Word := fun i => if i = 0 then E else []
    have hsat := hspec ρ σ (fun _ h => by cases h)
    have hroot := savitchTable_root_iff_reachable ρ
      (updateEnv σ 1 (tab (savitchLen.eval ρ σ) (W.prog.sem ρ σ))) hM hsat hc₁ hc₂
    have hlt : (1 * M + c₁) * M + c₂ < savitchLen.eval ρ σ := by
      show (1 * M + c₁) * M + c₂ < (M + M) * M * M
      exact savitchIdx_lt (by omega) hc₁ hc₂
    have hlu : OracleCircuit.lookup (updateEnv σ 1 (tab (savitchLen.eval ρ σ) (W.prog.sem ρ σ)) 1)
        ((1 * M + c₁) * M + c₂) = W.prog.sem ρ σ ((1 * M + c₁) * M + c₂) := by
      rw [updateEnv_same, lookup_tab, decide_eq_true hlt, Bool.true_and]
    have hE : updateEnv σ 1 (tab (savitchLen.eval ρ σ) (W.prog.sem ρ σ)) 0 = E := rfl
    have hρ0 : ρ 0 = M := rfl
    rw [hρ0, hlu, hE] at hroot
    exact hroot


/-! ## Section 3: Exponential-Time Computation Traces Are Provably Total in `V¹₂` (`V¹₂ ↔ EXP`) -/

/-- Freshness hypotheses on a `Σ^B_0` transition formula `ν`: all number variables appearing in `ν`
are at most `4` (reserving `5`, `6`, `7` for the induction and comprehension infrastructure), and
`ν` does not reference the trace-table string variable `1`. -/
structure TransFresh (ν : SigmaB0Form) : Prop where
  maxVar : ν.maxVar ≤ 4
  noTable : ν.hasStrVar 1 = false

/-- Total bit length `(T + 1) * S` of a computation trace table with `T + 1` rows (times
`0, …, T`) of configuration width `S`. -/
def expLen : NumTerm := .mul (.add (.var 1) .one) (.var 0)

/-- One semantic transition step of width `S = ρ 0` at time `e` from configuration `c`: cell `j`
is set iff `ν` holds with time `3 := e`, cell `4 := j`, and current configuration `2 := c`. -/
def stepRow (ν : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) (e : Nat) (c : Word) : Word :=
  tab (ρ 0) fun j => satSigmaB0 (updateEnv (updateEnv ρ 3 e) 4 j) (updateEnv σ 2 c) ν

/-- Semantic computation trace row at time `e`: row `0` is the initial configuration (string `0`
truncated or padded to width `ρ 0`), and row `e + 1` applies `stepRow ν` to row `e`. -/
def traceRow (ν : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) : Nat → Word
  | 0 => tab (ρ 0) (OracleCircuit.lookup (σ 0))
  | e + 1 => stepRow ν ρ σ e (traceRow ν ρ σ e)

/-! ### Trace Formulas and Semantic Characterizations -/

/-- `Σ^B_0` formula asserting that row `0` of table `1` agrees with the initial configuration
(string `0`) on all cells `j < S`. -/
def expTrInit : SigmaB0Form :=
  .bAll 4 (.var 0) (SigmaB0Form.iff (.mem (.var 4) 1) (.mem (.var 4) 0))

/-- `Σ^B_0` formula asserting that row `e + 1` (with `e` in variable `3`) of table `1` is the
`ν`-successor of row `e` of table `1` across all cells `j < S`. -/
def expTrStepAt (ν : SigmaB0Form) : SigmaB0Form :=
  .bAll 4 (.var 0)
    (SigmaB0Form.iff
      (.mem (.add (.mul (.add (.var 3) .one) (.var 0)) (.var 4)) 1)
      (ν.substStr 2 (rowDef 1 3 6 (.var 0))))

/-- `Σ^B_0` matrix of the trace-existence statement: row `0` of string `1` matches the initial
configuration on cells `j < S`, and for every time `e < T` and cell `j < S`, bit `(e + 1) * S + j`
of string `1` holds iff `ν` holds with string `2` bound to row `e` of string `1`. -/
def expTraceForm (ν : SigmaB0Form) : SigmaB0Form :=
  .and expTrInit (.bAll 3 (.var 1) (expTrStepAt ν))

/-- Stage formula for `Σ¹_1`-`IND` on stage variable `7`: row `0` matches the initial
configuration, and the transition step condition holds for all times `e < T` with `e < z`. -/
def expTrStage (ν : SigmaB0Form) : SigmaB0Form :=
  .and expTrInit (.bAll 3 (.var 1) (.imp (.lt (.var 3) (.var 7)) (expTrStepAt ν)))

/-- Evaluation of `expLen` under any two-sorted assignment `(ρ, σ)`. -/
theorem expTr_expLen_eval (ρ : Nat → Nat) (σ : Nat → Word) :
    expLen.eval ρ σ = (ρ 1 + 1) * ρ 0 := rfl

/-- Boolean implication `(!a || b) = true` is equivalent to `a = true → b = true`. -/
theorem expTr_bool_imp_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

/-- Semantics of `expTrInit`: every cell `j < S` of table `1` agrees with string `0`. -/
theorem expTr_sat_init (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ expTrInit = true ↔
      ∀ j, j < ρ 0 → OracleCircuit.lookup (σ 1) j = OracleCircuit.lookup (σ 0) j := by
  show (List.range (ρ 0)).all (fun j =>
    satSigmaB0 (updateEnv ρ 4 j) σ
      (SigmaB0Form.iff (.mem (.var 4) 1) (.mem (.var 4) 0))) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have h1 := h j (List.mem_range.mpr hj)
    simp only [satSigmaB0_iff, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same,
      beq_iff_eq] at h1
    exact h1
  · intro h j hj
    simp only [satSigmaB0_iff, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same,
      beq_iff_eq]
    exact h j (List.mem_range.mp hj)

/-- Semantics of `expTrStepAt ν`: at time `e = ρ 3`, every cell `j < S` of row `e + 1` in table
`1` agrees with `ν` evaluated on row `e` of table `1`. -/
theorem expTr_sat_stepAt (ν : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (expTrStepAt ν) = true ↔
      ∀ j, j < ρ 0 →
        OracleCircuit.lookup (σ 1) ((ρ 3 + 1) * ρ 0 + j) =
          satSigmaB0 (updateEnv ρ 4 j) (updateEnv σ 2 (rowOf (σ 1) (ρ 0) (ρ 3))) ν := by
  have hrow : ∀ j, (rowDef 1 3 6 (.var 0)).eval (updateEnv ρ 4 j) σ =
      rowOf (σ 1) (ρ 0) (ρ 3) := by
    intro j
    rw [rowDef_eval 1 3 6 (.var 0) (updateEnv ρ 4 j) σ
      (NumFreshT.of_maxVar (by decide)) (by decide)]
    rfl
  show (List.range (ρ 0)).all (fun j =>
    satSigmaB0 (updateEnv ρ 4 j) σ
      (SigmaB0Form.iff
        (.mem (.add (.mul (.add (.var 3) .one) (.var 0)) (.var 4)) 1)
        (ν.substStr 2 (rowDef 1 3 6 (.var 0))))) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have h1 := h j (List.mem_range.mpr hj)
    simp only [satSigmaB0_iff, satSigmaB0, satSigmaB0_substStr, hrow, NumTerm.eval,
      NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ (show (0 : Nat) ≠ 4 by decide),
      updateEnv_ne _ _ (show (3 : Nat) ≠ 4 by decide), beq_iff_eq] at h1
    exact h1
  · intro h j hj
    simp only [satSigmaB0_iff, satSigmaB0, satSigmaB0_substStr, hrow, NumTerm.eval,
      NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ (show (0 : Nat) ≠ 4 by decide),
      updateEnv_ne _ _ (show (3 : Nat) ≠ 4 by decide), beq_iff_eq]
    exact h j (List.mem_range.mp hj)

/-- Semantics of `expTraceForm ν`: row `0` matches the initial configuration, and for every time
`e < T` and cell `j < S`, row `e + 1` is given by `ν` applied to row `e`. -/
theorem expTr_sat_trace (ν : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (expTraceForm ν) = true ↔
      (∀ j, j < ρ 0 → OracleCircuit.lookup (σ 1) j = OracleCircuit.lookup (σ 0) j) ∧
      (∀ e, e < ρ 1 → ∀ j, j < ρ 0 →
        OracleCircuit.lookup (σ 1) ((e + 1) * ρ 0 + j) =
          satSigmaB0 (updateEnv (updateEnv ρ 3 e) 4 j) (updateEnv σ 2 (rowOf (σ 1) (ρ 0) e)) ν) := by
  simp only [expTraceForm, satSigmaB0, Bool.and_eq_true, expTr_sat_init, List.all_eq_true,
    List.mem_range]
  apply and_congr Iff.rfl
  constructor
  · intro h e he j hj
    exact (expTr_sat_stepAt ν (updateEnv ρ 3 e) σ).mp (h e he) j hj
  · intro h e he
    exact (expTr_sat_stepAt ν (updateEnv ρ 3 e) σ).mpr fun j hj => h e he j hj

/-- Semantics of the stage formula `expTrStage ν`: row `0` matches the initial configuration, and
the transition condition holds for all `e < T` with `e < ρ 7`. -/
theorem expTr_sat_stage (ν : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (expTrStage ν) = true ↔
      (∀ j, j < ρ 0 → OracleCircuit.lookup (σ 1) j = OracleCircuit.lookup (σ 0) j) ∧
      (∀ e, e < ρ 1 → e < ρ 7 → ∀ j, j < ρ 0 →
        OracleCircuit.lookup (σ 1) ((e + 1) * ρ 0 + j) =
          satSigmaB0 (updateEnv (updateEnv ρ 3 e) 4 j) (updateEnv σ 2 (rowOf (σ 1) (ρ 0) e)) ν) := by
  simp only [expTrStage, satSigmaB0, satSigmaB0_imp, Bool.and_eq_true, expTr_sat_init,
    List.all_eq_true, List.mem_range]
  apply and_congr Iff.rfl
  constructor
  · intro h e he hez j hj
    have h1 := (expTr_bool_imp_iff _ _).mp (h e he) (decide_eq_true hez)
    exact (expTr_sat_stepAt ν (updateEnv ρ 3 e) σ).mp h1 j hj
  · intro h e he
    refine (expTr_bool_imp_iff _ _).mpr fun hez => ?_
    exact (expTr_sat_stepAt ν (updateEnv ρ 3 e) σ).mpr fun j hj =>
      h e he (of_decide_eq_true hez) j hj

/-! ### Freshness Infrastructure for `V¹₂` Trace Induction -/

/-- Maximum string-variable index occurring in a `NumTerm` (`0` if none occur). -/
def expTrMaxStrVarT : NumTerm → Nat
  | .len X => X
  | .add t₁ t₂ | .mul t₁ t₂ => max (expTrMaxStrVarT t₁) (expTrMaxStrVarT t₂)
  | .var _ | .zero | .one => 0

/-- Maximum string-variable index occurring in a `SigmaB0Form` (`0` if none occur). -/
def expTrMaxStrVar : SigmaB0Form → Nat
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => max (expTrMaxStrVarT t₁) (expTrMaxStrVarT t₂)
  | .mem t X => max (expTrMaxStrVarT t) X
  | .const _ => 0
  | .neg φ => expTrMaxStrVar φ
  | .and φ ψ | .or φ ψ => max (expTrMaxStrVar φ) (expTrMaxStrVar ψ)
  | .bAll _ b φ | .bEx _ b φ => max (expTrMaxStrVarT b) (expTrMaxStrVar φ)

/-- A string variable strictly above `expTrMaxStrVarT t` does not occur in `t`. -/
theorem expTr_hasStrVarT_false_of_gt : ∀ (t : NumTerm) (Z : Nat),
    expTrMaxStrVarT t < Z → t.hasStrVar Z = false
  | .var _, _, _ | .zero, _, _ | .one, _, _ => rfl
  | .len X, Z, h => decide_eq_false (Nat.ne_of_lt h)
  | .add t₁ t₂, Z, h | .mul t₁ t₂, Z, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨expTr_hasStrVarT_false_of_gt t₁ Z (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        expTr_hasStrVarT_false_of_gt t₂ Z (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)⟩

/-- A string variable strictly above `expTrMaxStrVar φ` does not occur in `φ`. -/
theorem expTr_hasStrVar_false_of_gt : ∀ (φ : SigmaB0Form) (Z : Nat),
    expTrMaxStrVar φ < Z → φ.hasStrVar Z = false
  | .eq t₁ t₂, Z, h | .le t₁ t₂, Z, h | .lt t₁ t₂, Z, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨expTr_hasStrVarT_false_of_gt t₁ Z (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        expTr_hasStrVarT_false_of_gt t₂ Z (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)⟩
  | .mem t X, Z, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨expTr_hasStrVarT_false_of_gt t Z (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        decide_eq_false (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h))⟩
  | .const _, _, _ => rfl
  | .neg φ, Z, h => expTr_hasStrVar_false_of_gt φ Z h
  | .and φ ψ, Z, h | .or φ ψ, Z, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨expTr_hasStrVar_false_of_gt φ Z (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        expTr_hasStrVar_false_of_gt ψ Z (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)⟩
  | .bAll _ b φ, Z, h | .bEx _ b φ, Z, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨expTr_hasStrVarT_false_of_gt b Z (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        expTr_hasStrVar_false_of_gt φ Z (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)⟩

/-- A fresh string variable distinct from `0`, `1`, `2` and unused in `ν`. -/
def expTrFreshStr (ν : SigmaB0Form) : Nat := max 3 (expTrMaxStrVar ν + 1)

/-- `ν` is semantically independent of any number variable above `4`. -/
theorem expTr_nu_update_fresh (ν : SigmaB0Form) (h : TransFresh ν) (y v : Nat) (hy : 4 < y)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 (updateEnv ρ y v) σ ν = satSigmaB0 ρ σ ν :=
  sat_update_fresh y v ρ σ ν (Nat.lt_of_le_of_lt h.maxVar hy)

/-- Two Booleans with equivalent `= true` predicates are equal. -/
theorem expTr_bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The induction eigenvariable `5` is semantically fresh for `expTrStage ν`. -/
theorem expTr_numFresh_stage (ν : SigmaB0Form) (h : TransFresh ν) :
    NumFresh 5 (expTrStage ν) := by
  intro ρ σ v
  apply expTr_bool_eq_of_iff
  rw [expTr_sat_stage, expTr_sat_stage]
  have hnu : ∀ e j,
      satSigmaB0 (updateEnv (updateEnv (updateEnv ρ 5 v) 3 e) 4 j)
        (updateEnv σ 2 (rowOf (σ 1) (ρ 0) e)) ν =
      satSigmaB0 (updateEnv (updateEnv ρ 3 e) 4 j)
        (updateEnv σ 2 (rowOf (σ 1) (ρ 0) e)) ν := by
    intro e j
    rw [updateEnv_comm ρ v e (show (5 : Nat) ≠ 3 by decide),
      updateEnv_comm (updateEnv ρ 3 e) v j (show (5 : Nat) ≠ 4 by decide)]
    exact expTr_nu_update_fresh ν h 5 v (by decide) _ _
  simp only [updateEnv_ne _ _ (show (0 : Nat) ≠ 5 by decide),
    updateEnv_ne _ _ (show (1 : Nat) ≠ 5 by decide),
    updateEnv_ne _ _ (show (7 : Nat) ≠ 5 by decide), hnu]

/-- Eigenvariable conditions for the `Σ¹_1`-`IND` inference on stage variable `7` with
eigenvariable `5`, eigen-string `1`, length `expLen`, and bound `.var 1`. -/
theorem expTr_indFresh (ν : SigmaB0Form) (h : TransFresh ν) :
    IndFresh 5 1 expLen (.var 1) (expTrStage ν) [] :=
  ⟨expTr_numFresh_stage ν h,
    NumFreshT.of_maxVar (by decide),
    NumFreshT.of_maxVar (by decide),
    (fun _ hmem => by cases hmem),
    StrFreshT.of_hasStrVar rfl,
    StrFreshT.of_hasStrVar rfl,
    (fun _ hmem => by cases hmem)⟩

/-- A string variable `Z` distinct from `0`, `1`, `2` and unused in `ν` is semantically fresh for
`expTrStage ν`. -/
theorem expTr_strFresh_stage (ν : SigmaB0Form) (Z : Nat) (h0 : Z ≠ 0) (h1 : Z ≠ 1) (h2 : Z ≠ 2)
    (hZ : ν.hasStrVar Z = false) : StrFresh Z (expTrStage ν) := by
  intro ρ σ w
  apply expTr_bool_eq_of_iff
  rw [expTr_sat_stage, expTr_sat_stage]
  have hnu : ∀ e j,
      satSigmaB0 (updateEnv (updateEnv ρ 3 e) 4 j)
        (updateEnv (updateEnv σ Z w) 2 (rowOf (σ 1) (ρ 0) e)) ν =
      satSigmaB0 (updateEnv (updateEnv ρ 3 e) 4 j)
        (updateEnv σ 2 (rowOf (σ 1) (ρ 0) e)) ν := by
    intro e j
    rw [updateEnv_comm σ w _ h2]
    exact satSigmaB0_updateStr_unused Z w _ ν _ hZ
  simp only [updateEnv_ne _ _ (Ne.symm h0), updateEnv_ne _ _ (Ne.symm h1), hnu]

/-- A string variable `Z` distinct from `0`, `1`, `2` and unused in `ν` is semantically fresh for
`expTraceForm ν`. -/
theorem expTr_strFresh_trace (ν : SigmaB0Form) (Z : Nat) (h0 : Z ≠ 0) (h1 : Z ≠ 1) (h2 : Z ≠ 2)
    (hZ : ν.hasStrVar Z = false) : StrFresh Z (expTraceForm ν) := by
  intro ρ σ w
  apply expTr_bool_eq_of_iff
  rw [expTr_sat_trace, expTr_sat_trace]
  have hnu : ∀ e j,
      satSigmaB0 (updateEnv (updateEnv ρ 3 e) 4 j)
        (updateEnv (updateEnv σ Z w) 2 (rowOf (σ 1) (ρ 0) e)) ν =
      satSigmaB0 (updateEnv (updateEnv ρ 3 e) 4 j)
        (updateEnv σ 2 (rowOf (σ 1) (ρ 0) e)) ν := by
    intro e j
    rw [updateEnv_comm σ w _ h2]
    exact satSigmaB0_updateStr_unused Z w _ ν _ hZ
  simp only [updateEnv_ne _ _ (Ne.symm h0), updateEnv_ne _ _ (Ne.symm h1), hnu]

/-- Eigen-string conditions for the final `Σ¹_1` cut converting `(expTrStage ν)[T/z]` to
`expTraceForm ν`. -/
theorem expTr_cutFresh (ν : SigmaB0Form) :
    CutFresh 1 (expTrFreshStr ν) expLen ((expTrStage ν).substNum 7 (.var 1)) []
      [.ex 1 expLen (expTraceForm ν)] := by
  have hge : 3 ≤ expTrFreshStr ν := Nat.le_max_left _ _
  have hgt : expTrMaxStrVar ν < expTrFreshStr ν :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  have h0 : expTrFreshStr ν ≠ 0 := by omega
  have h1 : expTrFreshStr ν ≠ 1 := by omega
  have h2 : expTrFreshStr ν ≠ 2 := by omega
  have hZ : ν.hasStrVar (expTrFreshStr ν) = false :=
    expTr_hasStrVar_false_of_gt ν (expTrFreshStr ν) hgt
  refine ⟨fun _ _ _ => rfl,
    Or.inr (StrFresh.substNum (expTr_strFresh_stage ν _ h0 h1 h2 hZ) fun _ _ _ => rfl),
    (fun _ hmem => by cases hmem), ?_⟩
  intro δ hmem
  rcases List.mem_singleton.mp hmem with rfl
  exact ⟨Ne.symm h1, fun _ _ _ => rfl, expTr_strFresh_trace ν _ h0 h1 h2 hZ⟩

/-! ### Base and Step Comprehensions for `V¹₂` Trace Induction -/

/-- Base-stage comprehension: the table of length `expLen` copying the initial configuration
(string `0`) into its prefix. -/
def expTrBaseDef : SigmaB0StrDef := copyDef 0 expLen 4

/-- Starting bit offset `(y + 1) * S` of row `y + 1` (with `y` in variable `5`). -/
def expTrNextStart : NumTerm := .mul (.add (.var 5) .one) (.var 0)

/-- Exclusive ending bit offset `(y + 2) * S` of row `y + 1` (with `y` in variable `5`). -/
def expTrNextEnd : NumTerm := .mul (.add (.add (.var 5) .one) .one) (.var 0)

/-- Step-stage comprehension with induction eigenvariable `5` (`y`) and eigen-string `1` (`W`):
recomputes row `y + 1` from row `y` via `ν` when `y < T`, leaving every other bit of `W`
unchanged. -/
def expTrStepDef (ν : SigmaB0Form) : SigmaB0StrDef :=
  { lenTerm := expLen
    bitVar := 6
    bitForm :=
      .or
        (.bEx 4 (.var 0)
          (.and (.eq (.var 6) (.add expTrNextStart (.var 4)))
            (.and (.lt (.var 5) (.var 1))
              ((ν.substStr 2 (rowDef 1 5 6 (.var 0))).substNum 3 (.var 5)))))
        (.and
          (.neg (.and (.lt (.var 5) (.var 1))
            (.and (.le expTrNextStart (.var 6)) (.lt (.var 6) expTrNextEnd))))
          (.mem (.var 6) 1)) }

/-- Helper evaluating the substituted transition formula inside `expTrStepDef ν` at bit index `i`
and cell `j`. -/
theorem expTr_stepBit_nu (ν : SigmaB0Form) (h : TransFresh ν) (ρ : Nat → Nat) (σ : Nat → Word)
    (i j : Nat) :
    satSigmaB0 (updateEnv (updateEnv ρ 6 i) 4 j) σ
      ((ν.substStr 2 (rowDef 1 5 6 (.var 0))).substNum 3 (.var 5)) =
    satSigmaB0 (updateEnv (updateEnv ρ 3 (ρ 5)) 4 j)
      (updateEnv σ 2 (rowOf (σ 1) (ρ 0) (ρ 5))) ν := by
  rw [satSigmaB0_substNum, satSigmaB0_substStr]
  have h5 : (.var 5 : NumTerm).eval (updateEnv (updateEnv ρ 6 i) 4 j) σ = ρ 5 := rfl
  rw [h5]
  have hrow : (rowDef 1 5 6 (.var 0)).eval (updateEnv (updateEnv (updateEnv ρ 6 i) 4 j) 3 (ρ 5)) σ =
      rowOf (σ 1) (ρ 0) (ρ 5) := by
    rw [rowDef_eval 1 5 6 (.var 0) _ σ (NumFreshT.of_maxVar (by decide)) (by decide)]
    rfl
  rw [hrow]
  refine satSigmaB0_congr_env _ ν _ _ fun x hx => ?_
  have hx6 : x ≠ 6 := by have := h.maxVar; omega
  by_cases hx3 : x = 3
  · subst hx3; rfl
  · by_cases hx4 : x = 4
    · subst hx4; rfl
    · simp only [updateEnv_ne _ _ hx3, updateEnv_ne _ _ hx4, updateEnv_ne _ _ hx6]

/-- Bit lookup in `(expTrStepDef ν).eval ρ σ` at any index `i < (ρ 1 + 1) * ρ 0` that lies
strictly before row `ρ 5 + 1` leaves the bit of `σ 1` unchanged. -/
theorem expTr_stepDef_lookup_before (ν : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word)
    {i : Nat} (hi : i < (ρ 1 + 1) * ρ 0) (hlt : i < (ρ 5 + 1) * ρ 0) :
    OracleCircuit.lookup ((expTrStepDef ν).eval ρ σ) i = OracleCircuit.lookup (σ 1) i := by
  have hdec : decide (i < (expTrStepDef ν).lenTerm.eval ρ σ) = true := decide_eq_true hi
  rw [SigmaB0StrDef.eval_lookup, hdec, Bool.true_and]
  have hdisj1 :
      satSigmaB0 (updateEnv ρ 6 i) σ
        (.bEx 4 (.var 0)
          (.and (.eq (.var 6) (.add expTrNextStart (.var 4)))
            (.and (.lt (.var 5) (.var 1))
              ((ν.substStr 2 (rowDef 1 5 6 (.var 0))).substNum 3 (.var 5))))) = false := by
    show (List.range (ρ 0)).any _ = false
    rw [List.any_eq_false]
    intro j _
    have hne : i ≠ (ρ 5 + 1) * ρ 0 + j := by omega
    show ¬((decide (i = (ρ 5 + 1) * ρ 0 + j) && _) = true)
    rw [decide_eq_false hne, Bool.false_and]
    decide
  have hnotle : ¬((ρ 5 + 1) * ρ 0 ≤ i) := Nat.not_le_of_lt hlt
  show (satSigmaB0 (updateEnv ρ 6 i) σ _ ||
    (!(decide (ρ 5 < ρ 1) && (decide ((ρ 5 + 1) * ρ 0 ≤ i) &&
      decide (i < (ρ 5 + 1 + 1) * ρ 0))) && OracleCircuit.lookup (σ 1) i)) = _
  rw [hdisj1, decide_eq_false hnotle, Bool.false_and, Bool.and_false, Bool.not_false,
    Bool.true_and, Bool.false_or]

/-- Bit lookup in `(expTrStepDef ν).eval ρ σ` at cell `j < ρ 0` of row `ρ 5 + 1` (when
`ρ 5 < ρ 1`) computes `ν` on row `ρ 5` of `σ 1`. -/
theorem expTr_stepDef_lookup_new (ν : SigmaB0Form) (h : TransFresh ν) (ρ : Nat → Nat)
    (σ : Nat → Word) {j : Nat} (hyT : ρ 5 < ρ 1) (hj : j < ρ 0) :
    OracleCircuit.lookup ((expTrStepDef ν).eval ρ σ) ((ρ 5 + 1) * ρ 0 + j) =
      satSigmaB0 (updateEnv (updateEnv ρ 3 (ρ 5)) 4 j)
        (updateEnv σ 2 (rowOf (σ 1) (ρ 0) (ρ 5))) ν := by
  have hi_lt : (ρ 5 + 1) * ρ 0 + j < (ρ 1 + 1) * ρ 0 := by
    have h1 : (ρ 5 + 1) * ρ 0 + j < (ρ 5 + 1) * ρ 0 + ρ 0 := Nat.add_lt_add_left hj _
    have h2 : (ρ 5 + 1) * ρ 0 + ρ 0 = (ρ 5 + 1 + 1) * ρ 0 := by ring
    have h3 : (ρ 5 + 1 + 1) * ρ 0 ≤ (ρ 1 + 1) * ρ 0 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hi_ge : (ρ 5 + 1) * ρ 0 ≤ (ρ 5 + 1) * ρ 0 + j := Nat.le_add_right _ _
  have hi_end : (ρ 5 + 1) * ρ 0 + j < (ρ 5 + 1 + 1) * ρ 0 := by
    have h1 : (ρ 5 + 1) * ρ 0 + j < (ρ 5 + 1) * ρ 0 + ρ 0 := Nat.add_lt_add_left hj _
    have h2 : (ρ 5 + 1) * ρ 0 + ρ 0 = (ρ 5 + 1 + 1) * ρ 0 := by ring
    omega
  have hdec : decide ((ρ 5 + 1) * ρ 0 + j < (expTrStepDef ν).lenTerm.eval ρ σ) = true :=
    decide_eq_true hi_lt
  rw [SigmaB0StrDef.eval_lookup, hdec, Bool.true_and]
  have hdisj2 :
      (!(decide (ρ 5 < ρ 1) && (decide ((ρ 5 + 1) * ρ 0 ≤ (ρ 5 + 1) * ρ 0 + j) &&
        decide ((ρ 5 + 1) * ρ 0 + j < (ρ 5 + 1 + 1) * ρ 0))) &&
        OracleCircuit.lookup (σ 1) ((ρ 5 + 1) * ρ 0 + j)) = false := by
    rw [decide_eq_true hyT, decide_eq_true hi_ge, decide_eq_true hi_end]
    rfl
  show (satSigmaB0 (updateEnv ρ 6 ((ρ 5 + 1) * ρ 0 + j)) σ _ ||
    (!(decide (ρ 5 < ρ 1) && (decide ((ρ 5 + 1) * ρ 0 ≤ (ρ 5 + 1) * ρ 0 + j) &&
      decide ((ρ 5 + 1) * ρ 0 + j < (ρ 5 + 1 + 1) * ρ 0))) &&
      OracleCircuit.lookup (σ 1) ((ρ 5 + 1) * ρ 0 + j))) = _
  rw [hdisj2, Bool.or_false]
  apply expTr_bool_eq_of_iff
  show (List.range (ρ 0)).any _ = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j', hj', hbody⟩
    simp only [satSigmaB0, Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, expTrNextStart,
      updateEnv_same, updateEnv_ne _ _ (show (0 : Nat) ≠ 4 by decide),
      updateEnv_ne _ _ (show (0 : Nat) ≠ 6 by decide),
      updateEnv_ne _ _ (show (1 : Nat) ≠ 4 by decide),
      updateEnv_ne _ _ (show (1 : Nat) ≠ 6 by decide),
      updateEnv_ne _ _ (show (5 : Nat) ≠ 4 by decide),
      updateEnv_ne _ _ (show (5 : Nat) ≠ 6 by decide),
      updateEnv_ne _ _ (show (6 : Nat) ≠ 4 by decide),
      decide_eq_true_eq] at hbody
    have hjeq : j' = j := by omega
    subst hjeq
    rw [← expTr_stepBit_nu ν h ρ σ ((ρ 5 + 1) * ρ 0 + j') j']
    exact hbody.2.2
  · intro hsat
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    simp only [satSigmaB0, Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, expTrNextStart,
      updateEnv_same, updateEnv_ne _ _ (show (0 : Nat) ≠ 4 by decide),
      updateEnv_ne _ _ (show (0 : Nat) ≠ 6 by decide),
      updateEnv_ne _ _ (show (1 : Nat) ≠ 4 by decide),
      updateEnv_ne _ _ (show (1 : Nat) ≠ 6 by decide),
      updateEnv_ne _ _ (show (5 : Nat) ≠ 4 by decide),
      updateEnv_ne _ _ (show (5 : Nat) ≠ 6 by decide),
      updateEnv_ne _ _ (show (6 : Nat) ≠ 4 by decide),
      decide_eq_true_eq]
    refine ⟨trivial, hyT, ?_⟩
    rw [expTr_stepBit_nu ν h ρ σ ((ρ 5 + 1) * ρ 0 + j) j]
    exact hsat

/-- Every row `r ≤ ρ 5` with `r ≤ ρ 1` is preserved verbatim by `expTrStepDef ν`. -/
theorem expTr_stepDef_row_preserved (ν : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word)
    {r : Nat} (hrT : r ≤ ρ 1) (hry : r ≤ ρ 5) :
    rowOf ((expTrStepDef ν).eval ρ σ) (ρ 0) r = rowOf (σ 1) (ρ 0) r := by
  apply tab_congr
  intro k hk
  have hiT : r * ρ 0 + k < (ρ 1 + 1) * ρ 0 := by
    have h1 : r * ρ 0 + k < r * ρ 0 + ρ 0 := Nat.add_lt_add_left hk _
    have h2 : r * ρ 0 + ρ 0 = (r + 1) * ρ 0 := by ring
    have h3 : (r + 1) * ρ 0 ≤ (ρ 1 + 1) * ρ 0 := Nat.mul_le_mul_right _ (Nat.succ_le_succ hrT)
    omega
  have hiy : r * ρ 0 + k < (ρ 5 + 1) * ρ 0 := by
    have h1 : r * ρ 0 + k < r * ρ 0 + ρ 0 := Nat.add_lt_add_left hk _
    have h2 : r * ρ 0 + ρ 0 = (r + 1) * ρ 0 := by ring
    have h3 : (r + 1) * ρ 0 ≤ (ρ 5 + 1) * ρ 0 := Nat.mul_le_mul_right _ (Nat.succ_le_succ hry)
    omega
  exact expTr_stepDef_lookup_before ν ρ σ hiT hiy

/-- Semantic obligation for the base case of `Σ¹_1`-`IND`: `expTrBaseDef` satisfies
`(expTrStage ν)[0/z]`. -/
theorem expTr_base_sat (ν : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ 1 (expTrBaseDef.eval ρ σ)) ((expTrStage ν).substNum 7 .zero) =
      true := by
  rw [satSigmaB0_substNum, expTr_sat_stage]
  constructor
  · intro j hj
    have hj' : j < ρ 0 := hj
    have hj_len : j < (ρ 1 + 1) * ρ 0 := by
      have h1 : ρ 0 ≤ (ρ 1 + 1) * ρ 0 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    have hdec : decide (j < expTrBaseDef.lenTerm.eval ρ σ) = true := decide_eq_true hj_len
    show OracleCircuit.lookup (expTrBaseDef.eval ρ σ) j = OracleCircuit.lookup (σ 0) j
    rw [SigmaB0StrDef.eval_lookup, hdec, Bool.true_and]
    rfl
  · intro e _ he0
    exact absurd he0 (Nat.not_lt_zero e)

/-- Semantic obligation for the step case of `Σ¹_1`-`IND`: from `(expTrStage ν)[y/z]`,
`expTrStepDef ν` satisfies `(expTrStage ν)[y+1/z]`. -/
theorem expTr_step_sat (ν : SigmaB0Form) (h : TransFresh ν) (ρ : Nat → Nat) (σ : Nat → Word)
    (hstage : satSigmaB0 ρ σ ((expTrStage ν).substNum 7 (.var 5)) = true) :
    satSigmaB0 ρ (updateEnv σ 1 ((expTrStepDef ν).eval ρ σ))
      ((expTrStage ν).substNum 7 (numSucc 5)) = true := by
  rw [satSigmaB0_substNum, expTr_sat_stage] at hstage
  rw [satSigmaB0_substNum, expTr_sat_stage]
  have hnu_tbl : ∀ e j c,
      satSigmaB0 (updateEnv (updateEnv (updateEnv ρ 7 (ρ 5 + 1)) 3 e) 4 j)
        (updateEnv (updateEnv σ 1 ((expTrStepDef ν).eval ρ σ)) 2 c) ν =
      satSigmaB0 (updateEnv (updateEnv ρ 3 e) 4 j) (updateEnv σ 2 c) ν := by
    intro e j c
    rw [updateEnv_comm ρ (ρ 5 + 1) e (show (7 : Nat) ≠ 3 by decide),
      updateEnv_comm (updateEnv ρ 3 e) (ρ 5 + 1) j (show (7 : Nat) ≠ 4 by decide),
      expTr_nu_update_fresh ν h 7 (ρ 5 + 1) (by decide),
      updateEnv_comm σ _ c (show (1 : Nat) ≠ 2 by decide),
      satSigmaB0_updateStr_unused 1 _ _ ν _ h.noTable]
  have hnu_old : ∀ e j c,
      satSigmaB0 (updateEnv (updateEnv (updateEnv ρ 7 (ρ 5)) 3 e) 4 j) (updateEnv σ 2 c) ν =
      satSigmaB0 (updateEnv (updateEnv ρ 3 e) 4 j) (updateEnv σ 2 c) ν := by
    intro e j c
    rw [updateEnv_comm ρ (ρ 5) e (show (7 : Nat) ≠ 3 by decide),
      updateEnv_comm (updateEnv ρ 3 e) (ρ 5) j (show (7 : Nat) ≠ 4 by decide),
      expTr_nu_update_fresh ν h 7 (ρ 5) (by decide)]
  constructor
  · intro j hj
    have hj' : j < ρ 0 := hj
    have hjT : j < (ρ 1 + 1) * ρ 0 := by
      have h1 : ρ 0 ≤ (ρ 1 + 1) * ρ 0 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    have hjy : j < (ρ 5 + 1) * ρ 0 := by
      have h1 : ρ 0 ≤ (ρ 5 + 1) * ρ 0 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    show OracleCircuit.lookup ((expTrStepDef ν).eval ρ σ) j = OracleCircuit.lookup (σ 0) j
    rw [expTr_stepDef_lookup_before ν ρ σ hjT hjy]
    exact hstage.1 j hj'
  · intro e heT he_lt j hj
    have heT' : e < ρ 1 := heT
    have he_le : e ≤ ρ 5 := Nat.lt_succ_iff.mp he_lt
    have hj' : j < ρ 0 := hj
    show OracleCircuit.lookup ((expTrStepDef ν).eval ρ σ) ((e + 1) * ρ 0 + j) =
      satSigmaB0 (updateEnv (updateEnv (updateEnv ρ 7 (ρ 5 + 1)) 3 e) 4 j)
        (updateEnv (updateEnv σ 1 ((expTrStepDef ν).eval ρ σ)) 2
          (rowOf ((expTrStepDef ν).eval ρ σ) (ρ 0) e)) ν
    rw [hnu_tbl, expTr_stepDef_row_preserved ν ρ σ (Nat.le_of_lt heT') he_le]
    by_cases hey : e = ρ 5
    · subst hey
      exact expTr_stepDef_lookup_new ν h ρ σ heT' hj'
    · have helt : e < ρ 5 := Nat.lt_of_le_of_ne he_le hey
      have hiT : (e + 1) * ρ 0 + j < (ρ 1 + 1) * ρ 0 := by
        have h1 : (e + 1) * ρ 0 + j < (e + 1) * ρ 0 + ρ 0 := Nat.add_lt_add_left hj' _
        have h2 : (e + 1) * ρ 0 + ρ 0 = (e + 2) * ρ 0 := by ring
        have h3 : (e + 2) * ρ 0 ≤ (ρ 1 + 1) * ρ 0 := Nat.mul_le_mul_right _ (by omega)
        omega
      have hiy : (e + 1) * ρ 0 + j < (ρ 5 + 1) * ρ 0 := by
        have h1 : (e + 1) * ρ 0 + j < (e + 1) * ρ 0 + ρ 0 := Nat.add_lt_add_left hj' _
        have h2 : (e + 1) * ρ 0 + ρ 0 = (e + 2) * ρ 0 := by ring
        have h3 : (e + 2) * ρ 0 ≤ (ρ 5 + 1) * ρ 0 := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [expTr_stepDef_lookup_before ν ρ σ hiT hiy]
      have hprev : OracleCircuit.lookup (σ 1) ((e + 1) * ρ 0 + j) =
          satSigmaB0 (updateEnv (updateEnv (updateEnv ρ 7 (ρ 5)) 3 e) 4 j)
            (updateEnv σ 2 (rowOf (σ 1) (ρ 0) e)) ν := hstage.2 e heT' helt j hj'
      rw [hnu_old] at hprev
      exact hprev

/-! ### Explicit `V¹₂` Derivation and Trace Uniqueness -/

/-- The `Σ¹_1`-`IND` inference proving the existence of a table satisfying `(expTrStage ν)[T/z]`. -/
def expTrInd (ν : SigmaB0Form) (h : TransFresh ν) :
    V12Proof [] [.ex 1 expLen ((expTrStage ν).substNum 7 (.var 1))] :=
  .ind rfl 7 5 1 expLen (.var 1) (expTrStage ν) (expTr_indFresh ν h)
    (SOProof.exI 1 expTrBaseDef _ [] fun ρ σ _ => expTr_base_sat ν ρ σ)
    (SOProof.exI 1 (expTrStepDef ν) _ [] fun ρ σ hΓ =>
      expTr_step_sat ν h ρ σ (hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Semantic obligation for the final `Σ¹_1` cut: a table satisfying `(expTrStage ν)[T/z]`
(carried in eigen-string `Z = expTrFreshStr ν`) satisfies `expTraceForm ν`. -/
theorem expTr_final_sat (ν : SigmaB0Form) (h : TransFresh ν) (ρ : Nat → Nat) (σ : Nat → Word)
    (hΓ : ∀ γ ∈ [SigmaB0Form.eq (.len (expTrFreshStr ν)) expLen,
      ((expTrStage ν).substNum 7 (.var 1)).substStr 1 (strVarDef (expTrFreshStr ν))],
      satSigmaB0 ρ σ γ = true) :
    satSigmaB0 ρ (updateEnv σ 1 ((copyDef (expTrFreshStr ν) expLen 4).eval ρ σ))
      (expTraceForm ν) = true := by
  have hlen : (σ (expTrFreshStr ν)).length = expLen.eval ρ σ :=
    of_decide_eq_true (hΓ _ List.mem_cons_self)
  have hst := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [sat_substStr_var, satSigmaB0_substNum, expTr_sat_stage] at hst
  rw [copyDef_eval (expTrFreshStr ν) 4 expLen ρ σ hlen, expTr_sat_trace]
  refine ⟨hst.1, fun e heT j hj => ?_⟩
  have hprev : OracleCircuit.lookup (updateEnv σ 1 (σ (expTrFreshStr ν)) 1) ((e + 1) * ρ 0 + j) =
      satSigmaB0 (updateEnv (updateEnv (updateEnv ρ 7 (ρ 1)) 3 e) 4 j)
        (updateEnv (updateEnv σ 1 (σ (expTrFreshStr ν))) 2
          (rowOf (updateEnv σ 1 (σ (expTrFreshStr ν)) 1) (ρ 0) e)) ν := hst.2 e heT heT j hj
  rw [updateEnv_comm ρ (ρ 1) e (show (7 : Nat) ≠ 3 by decide),
    updateEnv_comm (updateEnv ρ 3 e) (ρ 1) j (show (7 : Nat) ≠ 4 by decide),
    expTr_nu_update_fresh ν h 7 (ρ 1) (by decide)] at hprev
  exact hprev

/-- **Explicit `V¹₂` derivation of exponential-time trace existence.** For any `Σ^B_0` transition
formula `ν` satisfying `TransFresh ν`, `V¹₂` derives `∃W ≤ (T + 1) * S, expTraceForm ν` via one
`Σ¹_1`-`IND` inference followed by one `Σ¹_1` cut. -/
def expTraceProof (ν : SigmaB0Form) (h : TransFresh ν) :
    V12Proof [] [.ex 1 expLen (expTraceForm ν)] :=
  .cutS1 1 (expTrFreshStr ν) expLen ((expTrStage ν).substNum 7 (.var 1)) (expTr_cutFresh ν)
    (SOProof.addR _ (expTrInd ν h))
    (SOProof.exI 1 (copyDef (expTrFreshStr ν) expLen 4) (expTraceForm ν) []
      (expTr_final_sat ν h))

/-- **Buss's converse (`EXP`-simulation totality in `V¹₂`).** Every `Σ^B_0`-definable transition
operator satisfying `TransFresh ν` has a provably total computation trace in `V¹₂`. -/
theorem exp_simulation_provably_total_in_v12 (ν : SigmaB0Form) (h : TransFresh ν) :
    Nonempty (V12Proof [] [.ex 1 expLen (expTraceForm ν)]) :=
  ⟨expTraceProof ν h⟩

/-- **Uniqueness of the computation trace.** Any word `w` of length `expLen` satisfying
`expTraceForm ν` agrees row by row with `traceRow ν ρ σ e` for every time `e ≤ ρ 1`. -/
theorem expTrace_unique (ν : SigmaB0Form) (h : TransFresh ν) (ρ : Nat → Nat) (σ : Nat → Word)
    (w : Word) (hw : w.length = expLen.eval ρ σ)
    (hsat : satSigmaB0 ρ (updateEnv σ 1 w) (expTraceForm ν) = true) :
    ∀ e, e ≤ ρ 1 → rowOf w (ρ 0) e = traceRow ν ρ σ e := by
  have _ := hw
  rw [expTr_sat_trace] at hsat
  intro e
  induction e with
  | zero =>
    intro _
    apply tab_congr
    intro k hk
    simpa [Nat.zero_mul, Nat.zero_add] using hsat.1 k hk
  | succ e ih =>
    intro he
    have heT : e < ρ 1 := Nat.lt_of_succ_le he
    have hrow : rowOf w (ρ 0) e = traceRow ν ρ σ e := ih (Nat.le_of_lt heT)
    apply tab_congr
    intro j hj
    have hstep := hsat.2 e heT j hj
    simp only [updateEnv_same] at hstep
    rw [updateEnv_comm σ w _ (show (1 : Nat) ≠ 2 by decide),
      satSigmaB0_updateStr_unused 1 w _ ν _ h.noTable, hrow] at hstep
    exact hstep

end PNP.SecondOrderPSpaceExpArith

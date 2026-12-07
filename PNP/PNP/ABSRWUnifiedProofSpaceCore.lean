/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ResolutionBlackboardSpaceCore
import PNP.BlackboardFregeSpaceCore
import PNP.EstebanToranStrahlerTreeSpace
import PNP.ConstantFormulaSpaceFregeAndAC0
import PNP.AlgebraicProofCore

/-!
# Unified Propositional Proof-Space Models Across Resolution, `PC`/`PCR`, and Frege

This module formalizes the unified blackboard proof-space framework of Alekhnovich, Ben-Sasson,
Razborov, and Wigderson (*SIAM J. Comput.* **31**(4):1184–1211, 2002,
`doi:10.1137/S0097539700366735`), connecting simultaneous-erasure blackboard Resolution,
standard Polynomial Calculus (`PC` without twin variables), Polynomial Calculus with Resolution
(`PCR`), and Hilbert Frege formula/line space cleanly to the existing blackboard infrastructure
in `PNP`:

1. **Simultaneous-Erasure Blackboard Resolution (`ABSRWResStep`, `ABSRWResProof`, `Section 1`):**
   - Models the exact replacing/simultaneous-erasure blackboard transitions (`download`, `resolve`,
     `weaken`, `erase`), with deduplicated `clauseSpace`, `varSpace`, and `totalSpace`.
   - Proves choice-free soundness (`absrwRes_sound`), structural space inequalities
     (`1 ≤ clauseSpace`, `varSpace ≤ totalSpace`, `varSpace ≤ n`, `clauseSpace ≤ totalSpace + 1`,
     `totalSpace ≤ 2 * n * clauseSpace`), CNF monotonicity (`absrwRes_mono_cnf`), and exact
     partial-assignment restriction closure (`absrwRes_restrict`) preserving `clauseSpace`,
     `varSpace`, and `totalSpace`.
   - Proves bidirectional space equivalence with `ResSpaceProof` and `ResConfigProof` within the
     exact `+ 1` add-before-erase offset (`resSpace_to_absrwRes`, `resConfig_to_absrwRes`,
     `absrwRes_to_resSpace`, `absrwRes_to_resConfig`).
2. **Exact Universal `n + 1` Clause-Space Upper Bound & Tree-Resolution Depth Bounds (`Section 2`):**
   - `absrwRes_universal_clauseSpace_ub`: every unsatisfiable `cnf : CNF n` admits a choice-free,
     weakening-free `ABSRWResProof cnf` with **`clauseSpace ≤ n + 1`** (exact match to the
     tight `n + 1` lower bounds on `CT_n` and `PHP_n`).
   - `treeRes_absrwSpace_le_strahler`, `treeRes_absrwSpace_le_depth_add_one`, and
     `treeRes_resSpace_le_depth_add_two`: exact Strahler-rank and depth bounds for tree-like
     Resolution refutations (`TreeResProof`).
3. **Standard Blackboard Polynomial Calculus `PC` Without Twin Variables (`PCSpaceProof`, `Section 3`):**
   - Models blackboard `PC_F` over `n` variables `Fin n` (without twin variables `x̄_v`), where
     each clause `c` downloads as `pcClausePoly F c = ∏_{l ∈ c} (if l.sign then 1 - X v else X v)`.
   - Defines `pcMonomialSpace`, `pcTermSpace`, and `pcLineSpace`, proves soundness (`pcSpace_sound`),
     exact monomial-count characterization for clean clauses (`card_support_pcClausePoly_eq`),
     and proves space-preserving compilation `pcSpace_to_pcrSpace_of_clean` and
     `pcSpace_to_pcrSpace_of_width` into `PCRSpaceProof F cnf`.
4. **Unified Cross-System Proof-Space Interface (`Section 4`):**
   - Exports clean comparison wrappers linking Resolution (`ClauseSpace`, `VarSpace`, `TotalSpace`),
     `PC_F` (`PCMonomialSpace`), `PCR_F` (`PCRMonomialSpace`), and Hilbert Frege (`FregeLineSpace`,
     `FregeSymbolSpace`).

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2002),
  *Space complexity in propositional calculus*, SIAM J. Comput. 31(4), 1184–1211.
- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*,
  Inform. and Comput. 171(1), 84–97.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABSRWUnifiedProofSpaceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardSpaceSimulations
open PNP.ResolutionBlackboardSpaceCore
open PNP.BlackboardFregeSpaceCore
open PNP.EstebanToranStrahlerTreeSpace
open PNP.ConstantFormulaSpaceFregeAndAC0
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth (clauseToBalBForm)

/-! ## Section 1: Simultaneous-Erasure Blackboard Resolution (`ABSRWResProof`) -/

/-- A single simultaneous-erasure blackboard Resolution transition over `n` variables, following
Alekhnovich–Ben-Sasson–Razborov–Wigderson (2002) and Esteban–Torán (2001): each inference or
download may simultaneously discard any subset of existing clauses via `keep`. -/
inductive ABSRWResStep (n : Nat) where
  | download (c : Clause n) (keep : List Nat)
  | resolve (v : Fin n) (iL iR : Nat) (keep : List Nat)
  | weaken (i : Nat) (c : Clause n) (keep : List Nat)
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Next blackboard configuration after applying an `ABSRWResStep`. -/
def ABSRWResStep.next {n : Nat} (cfg : List (Clause n)) : ABSRWResStep n → List (Clause n)
  | .download c keep => keep.map (fun k => cfg.getD k []) ++ [c]
  | .resolve v iL iR keep =>
      keep.map (fun k => cfg.getD k []) ++ [exactResolvent (cfg.getD iL []) (cfg.getD iR []) v]
  | .weaken _ c keep => keep.map (fun k => cfg.getD k []) ++ [c]
  | .erase keep => keep.map (fun k => cfg.getD k [])

/-- Validity predicate for a single `ABSRWResStep` relative to `cnf` and `cfg`. -/
def ABSRWResStep.isValid {n : Nat} (cnf : CNF n) (cfg : List (Clause n)) :
    ABSRWResStep n → Prop
  | .download c keep =>
      c ∈ cnf ∧ keep.Nodup ∧ ∀ k ∈ keep, k < cfg.length
  | .resolve v iL iR keep =>
      ∃ (hL : iL < cfg.length) (hR : iR < cfg.length),
        ⟨v, true⟩ ∈ cfg[iL]'hL ∧ ⟨v, false⟩ ∈ cfg[iR]'hR ∧
        keep.Nodup ∧ ∀ k ∈ keep, k < cfg.length
  | .weaken i c keep =>
      ∃ hi : i < cfg.length,
        (∀ l ∈ cfg[i]'hi, l ∈ c) ∧ keep.Nodup ∧ ∀ k ∈ keep, k < cfg.length
  | .erase keep =>
      keep.Nodup ∧ ∀ k ∈ keep, k < cfg.length

/-- Final configuration reached by executing `steps` from `cfg`. -/
def absrwResRun {n : Nat} (cfg : List (Clause n)) : List (ABSRWResStep n) → List (Clause n)
  | [] => cfg
  | s :: ss => absrwResRun (s.next cfg) ss

/-- Trace `[𝕄₀, 𝕄₁, ..., 𝕄_T]` of configurations visited along `steps`. -/
def absrwResTrace {n : Nat} (cfg : List (Clause n)) :
    List (ABSRWResStep n) → List (List (Clause n))
  | [] => [cfg]
  | s :: ss => cfg :: absrwResTrace (s.next cfg) ss

/-- Sequential validity of a list of `ABSRWResStep` transitions starting from `cfg`. -/
def absrwResValid {n : Nat} (cnf : CNF n) (cfg : List (Clause n)) :
    List (ABSRWResStep n) → Prop
  | [] => True
  | s :: ss => s.isValid cnf cfg ∧ absrwResValid cnf (s.next cfg) ss

/-- `absrwResRun` distributes over step-list concatenation. -/
theorem absrwResRun_append {n : Nat} (cfg : List (Clause n))
    (s₁ s₂ : List (ABSRWResStep n)) :
    absrwResRun cfg (s₁ ++ s₂) = absrwResRun (absrwResRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, absrwResRun, ih]

/-- `absrwResValid` splits cleanly across step-list concatenation. -/
theorem absrwResValid_append {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
    (s₁ s₂ : List (ABSRWResStep n)) :
    absrwResValid cnf cfg (s₁ ++ s₂) ↔
      absrwResValid cnf cfg s₁ ∧ absrwResValid cnf (absrwResRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => simp [absrwResValid, absrwResRun]
  | cons s ss ih => simp only [List.cons_append, absrwResValid, absrwResRun, ih, and_assoc]

/-- Trace membership splits across step-list concatenation. -/
theorem mem_absrwResTrace_append {n : Nat} (cfg : List (Clause n))
    (s₁ s₂ : List (ABSRWResStep n)) {m : List (Clause n)}
    (hm : m ∈ absrwResTrace cfg (s₁ ++ s₂)) :
    m ∈ absrwResTrace cfg s₁ ∨ m ∈ absrwResTrace (absrwResRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, absrwResTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- The final configuration `absrwResRun cfg ss` always belongs to `absrwResTrace cfg ss`. -/
theorem absrwResRun_mem_trace {n : Nat} (cfg : List (Clause n)) (ss : List (ABSRWResStep n)) :
    absrwResRun cfg ss ∈ absrwResTrace cfg ss := by
  induction ss generalizing cfg with
  | nil => exact List.mem_cons_self
  | cons s ss ih => exact List.mem_cons_of_mem _ (ih (s.next cfg))

/-- Peak deduplicated clause space along a trace. -/
def absrwTraceClauseSpace {n : Nat} (cfg : List (Clause n))
    (ss : List (ABSRWResStep n)) : Nat :=
  (absrwResTrace cfg ss).foldl (fun acc m => max acc (cfgResClauseSpace m)) 0

/-- Peak variable space along a trace. -/
def absrwTraceVarSpace {n : Nat} (cfg : List (Clause n))
    (ss : List (ABSRWResStep n)) : Nat :=
  (absrwResTrace cfg ss).foldl (fun acc m => max acc (cfgResVarSpace m)) 0

/-- Peak total literal space along a trace. -/
def absrwTraceTotalSpace {n : Nat} (cfg : List (Clause n))
    (ss : List (ABSRWResStep n)) : Nat :=
  (absrwResTrace cfg ss).foldl (fun acc m => max acc (cfgResTotalSpace m)) 0

private theorem foldl_max_le_all {α : Type*} (f : α → Nat) (xs : List α) (init B : Nat)
    (hinit : init ≤ B) (hall : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      exact ih (max init (f x)) (Nat.max_le.mpr ⟨hinit, hall x List.mem_cons_self⟩)
        (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem mem_le_foldl_max_aux {α : Type*} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  have hmono : ∀ (ys : List α) (a : Nat), a ≤ ys.foldl (fun acc y => max acc (f y)) a := by
    intro ys
    induction ys with
    | nil => intro a; exact le_refl a
    | cons y ys ih => intro a; exact le_trans (le_max_left a (f y)) (ih (max a (f y)))
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact le_trans (le_max_right init (f x)) (hmono ys (max init (f x)))
      · exact ih hrest (max init (f y))

/-- Uniform upper bound criterion for `absrwTraceClauseSpace`. -/
theorem absrwTraceClauseSpace_le {n : Nat} (cfg : List (Clause n))
    (ss : List (ABSRWResStep n)) {B : Nat}
    (h : ∀ m ∈ absrwResTrace cfg ss, cfgResClauseSpace m ≤ B) :
    absrwTraceClauseSpace cfg ss ≤ B :=
  foldl_max_le_all cfgResClauseSpace (absrwResTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Uniform upper bound criterion for `absrwTraceVarSpace`. -/
theorem absrwTraceVarSpace_le {n : Nat} (cfg : List (Clause n))
    (ss : List (ABSRWResStep n)) {B : Nat}
    (h : ∀ m ∈ absrwResTrace cfg ss, cfgResVarSpace m ≤ B) :
    absrwTraceVarSpace cfg ss ≤ B :=
  foldl_max_le_all cfgResVarSpace (absrwResTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Uniform upper bound criterion for `absrwTraceTotalSpace`. -/
theorem absrwTraceTotalSpace_le {n : Nat} (cfg : List (Clause n))
    (ss : List (ABSRWResStep n)) {B : Nat}
    (h : ∀ m ∈ absrwResTrace cfg ss, cfgResTotalSpace m ≤ B) :
    absrwTraceTotalSpace cfg ss ≤ B :=
  foldl_max_le_all cfgResTotalSpace (absrwResTrace cfg ss) 0 B (Nat.zero_le B) h

/-- A simultaneous-erasure ABSRW blackboard Resolution refutation of `cnf : CNF n`. -/
structure ABSRWResProof {n : Nat} (cnf : CNF n) where
  steps : List (ABSRWResStep n)
  valid : absrwResValid cnf [] steps
  derives_nil : [] ∈ absrwResRun [] steps

/-- Clause space `max_t |𝕄_t|` of an `ABSRWResProof`. -/
def ABSRWResProof.clauseSpace {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) : Nat :=
  absrwTraceClauseSpace [] π.steps

/-- Variable space `max_t |vars(𝕄_t)|` of an `ABSRWResProof`. -/
def ABSRWResProof.varSpace {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) : Nat :=
  absrwTraceVarSpace [] π.steps

/-- Total literal space `max_t ∑_{C ∈ 𝕄_t} |C|` of an `ABSRWResProof`. -/
def ABSRWResProof.totalSpace {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) : Nat :=
  absrwTraceTotalSpace [] π.steps

/-- Every configuration in the trace has clause space at most `π.clauseSpace`. -/
theorem cfgResClauseSpace_le_absrw_clauseSpace {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf)
    {m : List (Clause n)} (hm : m ∈ absrwResTrace [] π.steps) :
    cfgResClauseSpace m ≤ π.clauseSpace :=
  mem_le_foldl_max_aux cfgResClauseSpace hm 0

/-- Every configuration in the trace has variable space at most `π.varSpace`. -/
theorem cfgResVarSpace_le_absrw_varSpace {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf)
    {m : List (Clause n)} (hm : m ∈ absrwResTrace [] π.steps) :
    cfgResVarSpace m ≤ π.varSpace :=
  mem_le_foldl_max_aux cfgResVarSpace hm 0

/-- Every configuration in the trace has total space at most `π.totalSpace`. -/
theorem cfgResTotalSpace_le_absrw_totalSpace {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf)
    {m : List (Clause n)} (hm : m ∈ absrwResTrace [] π.steps) :
    cfgResTotalSpace m ≤ π.totalSpace :=
  mem_le_foldl_max_aux cfgResTotalSpace hm 0

/-- Every `ABSRWResProof` has clause space at least `1` (the final configuration holds `[]`). -/
theorem one_le_absrw_clauseSpace {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) :
    1 ≤ π.clauseSpace := by
  have hmem : absrwResRun [] π.steps ∈ absrwResTrace [] π.steps :=
    absrwResRun_mem_trace [] π.steps
  have hle := cfgResClauseSpace_le_absrw_clauseSpace π hmem
  have hpos : 1 ≤ cfgResClauseSpace (absrwResRun [] π.steps) := by
    dsimp only [cfgResClauseSpace]
    exact Finset.one_le_card.mpr
      ⟨clauseSet [], List.mem_toFinset.mpr (List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩)⟩
  exact le_trans hpos hle

/-- Variable space never exceeds total literal space. -/
theorem absrw_varSpace_le_totalSpace {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) :
    π.varSpace ≤ π.totalSpace := by
  apply absrwTraceVarSpace_le
  intro m hm
  exact le_trans (cfgResVarSpace_le_total m) (cfgResTotalSpace_le_absrw_totalSpace π hm)

/-- Variable space never exceeds the number of variables `n`. -/
theorem absrw_varSpace_le_n {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) :
    π.varSpace ≤ n := by
  apply absrwTraceVarSpace_le
  intro m _
  exact cfgResVarSpace_le_vars m

/-- Clause space is bounded by `totalSpace + 1`. -/
theorem absrw_clauseSpace_le_totalSpace_add_one {n : Nat} {cnf : CNF n}
    (π : ABSRWResProof cnf) :
    π.clauseSpace ≤ π.totalSpace + 1 := by
  apply absrwTraceClauseSpace_le
  intro m hm
  have h1 : cfgResClauseSpace m ≤ cfgResTotalSpace m + 1 := by
    classical
    dsimp only [cfgResClauseSpace, cfgResTotalSpace]
    let S := (m.map clauseSet).toFinset
    have hsplit : S.card ≤ (S.erase ∅).card + 1 := by
      by_cases h0 : (∅ : Finset (Lit n)) ∈ S
      · rw [Finset.card_erase_of_mem h0]
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨∅, h0⟩
        omega
      · rw [Finset.erase_eq_of_notMem h0]; omega
    have hsum : (S.erase ∅).card ≤ ∑ s ∈ S, s.card := by
      calc (S.erase ∅).card
          = ∑ _s ∈ S.erase ∅, (1 : Nat) := by simp
        _ ≤ ∑ s ∈ S.erase ∅, s.card := by
            apply Finset.sum_le_sum
            intro s hs
            exact Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs))
        _ ≤ ∑ s ∈ S, s.card := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    exact le_trans hsplit (Nat.add_le_add_right hsum 1)
  have h2 := cfgResTotalSpace_le_absrw_totalSpace π hm
  omega

/-- Total literal space is bounded by `(2 * n) * clauseSpace`. -/
theorem absrw_totalSpace_le_mul_clauseSpace {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) :
    π.totalSpace ≤ (2 * n) * π.clauseSpace := by
  apply absrwTraceTotalSpace_le
  intro m hm
  exact le_trans (cfgResTotalSpace_le_mul_clauseSpace m)
    (Nat.mul_le_mul_left _ (cfgResClauseSpace_le_absrw_clauseSpace π hm))

/-- Single-step semantic soundness of `ABSRWResStep` (choice-free). -/
theorem absrwResStep_sound {n : Nat} {cnf : CNF n} {cfg : List (Clause n)}
    {s : ABSRWResStep n} (hv : s.isValid cnf cfg) {a : Assignment n}
    (hcnf : cnf.eval a = true) (hcfg : ∀ c ∈ cfg, c.eval a = true) :
    ∀ c ∈ s.next cfg, c.eval a = true := by
  have hkeep : ∀ (keep : List Nat), (∀ k ∈ keep, k < cfg.length) →
      ∀ c ∈ keep.map (fun k => cfg.getD k []), c.eval a = true := by
    intro keep hk c hc
    obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hc
    rw [bbGetD_eq_getElem cfg (hk k hkm) []]
    exact hcfg _ (List.getElem_mem _)
  cases s with
  | download c0 keep =>
      rcases hv with ⟨hc0, _, hk⟩
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hkeep keep hk c h1
      · obtain rfl := List.mem_singleton.mp h2
        exact (CNF.eval_eq_true_iff cnf a).mp hcnf c hc0
  | resolve v iL iR keep =>
      rcases hv with ⟨hL, hR, _, _, _, hk⟩
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hkeep keep hk c h1
      · obtain rfl := List.mem_singleton.mp h2
        rw [bbGetD_eq_getElem cfg hL [], bbGetD_eq_getElem cfg hR []]
        exact exactResolvent_eval_true (hcfg _ (List.getElem_mem hL))
          (hcfg _ (List.getElem_mem hR))
  | weaken i c0 keep =>
      rcases hv with ⟨hi, hsub, _, hk⟩
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hkeep keep hk c h1
      · obtain rfl := List.mem_singleton.mp h2
        obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ a).mp (hcfg _ (List.getElem_mem hi))
        exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hsub l hl, hev⟩
  | erase keep =>
      exact hkeep keep hv.2

/-- Soundness of `ABSRWResProof`: every refutable CNF is unsatisfiable (`[propext, Quot.sound]`). -/
theorem absrwRes_sound {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hrun : ∀ (cfg : List (Clause n)) (ss : List (ABSRWResStep n)),
          absrwResValid cnf cfg ss → (∀ c ∈ cfg, c.eval a = true) →
          ∀ c ∈ absrwResRun cfg ss, c.eval a = true := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ hc; exact hc
        | cons s ss ih =>
            intro ⟨hs, hss⟩ hc
            exact ih (s.next cfg) hss (absrwResStep_sound hs ha hc)
      have hnil := hrun [] π.steps π.valid (fun _ h => absurd h (List.not_mem_nil)) [] π.derives_nil
      simp [Clause.eval] at hnil

/-- Monotonicity of `ABSRWResProof` under CNF inclusion: adding axioms never increases space. -/
def absrwRes_mono_cnf {n : Nat} {cnf₁ cnf₂ : CNF n} (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂)
    (π : ABSRWResProof cnf₁) : ABSRWResProof cnf₂ where
  steps := π.steps
  valid := by
    have aux : ∀ (cfg : List (Clause n)) (ss : List (ABSRWResStep n)),
        absrwResValid cnf₁ cfg ss → absrwResValid cnf₂ cfg ss := by
      intro cfg ss
      induction ss generalizing cfg with
      | nil => intro _; trivial
      | cons s ss ih =>
          intro ⟨hs, hss⟩
          refine ⟨?_, ih (s.next cfg) hss⟩
          cases s with
          | download c keep => exact ⟨hsub c hs.1, hs.2⟩
          | resolve v iL iR keep => exact hs
          | weaken i c keep => exact hs
          | erase keep => exact hs
    exact aux [] π.steps π.valid
  derives_nil := π.derives_nil

/-- `absrwRes_mono_cnf` preserves `clauseSpace`, `varSpace`, and `totalSpace` identically. -/
theorem absrwRes_mono_cnf_preserves {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (π : ABSRWResProof cnf₁) :
    (absrwRes_mono_cnf hsub π).clauseSpace = π.clauseSpace ∧
    (absrwRes_mono_cnf hsub π).varSpace = π.varSpace ∧
    (absrwRes_mono_cnf hsub π).totalSpace = π.totalSpace :=
  ⟨rfl, rfl, rfl⟩

/-! ### Restriction Closure of `ABSRWResProof` -/

/-- Whether a clause `c` is satisfied by partial assignment `ρ : Fin n → Option Bool`. -/
def clauseSatByPA {n : Nat} (ρ : Fin n → Option Bool) (c : Clause n) : Bool :=
  c.any (fun l => match ρ l.var with | some b => b == l.sign | none => false)

/-- Restrict a clause `c` under partial assignment `ρ`: delete all literals falsified by `ρ`. -/
def restrictClause {n : Nat} (ρ : Fin n → Option Bool) (c : Clause n) : Clause n :=
  c.filter (fun l => match ρ l.var with | some b => decide (b = l.sign) | none => true)

/-- Restrict a CNF under partial assignment `ρ`: drop clauses satisfied by `ρ` and delete
falsified literals from the remaining clauses. -/
def restrictCNF {n : Nat} (ρ : Fin n → Option Bool) (cnf : CNF n) : CNF n :=
  (cnf.filter (fun c => !clauseSatByPA ρ c)).map (restrictClause ρ)

/-- Membership characterization for `restrictClause`. -/
theorem mem_restrictClause_iff {n : Nat} (ρ : Fin n → Option Bool) (c : Clause n) (l : Lit n) :
    l ∈ restrictClause ρ c ↔ l ∈ c ∧ ρ l.var ≠ some (!l.sign) := by
  dsimp only [restrictClause]
  rw [List.mem_filter]
  cases h : ρ l.var with
  | none => simp
  | some b =>
      cases b <;> cases l.sign <;> simp

/-- `clauseSatByPA ρ c = true` iff some literal in `c` is forced true by `ρ`. -/
theorem clauseSatByPA_eq_true_iff {n : Nat} (ρ : Fin n → Option Bool) (c : Clause n) :
    clauseSatByPA ρ c = true ↔ ∃ l ∈ c, ρ l.var = some l.sign := by
  dsimp only [clauseSatByPA]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩
    cases hv : ρ l.var with
    | none => rw [hv] at h; cases h
    | some b =>
        rw [hv] at h
        have hbeq : b = l.sign := beq_iff_eq.mp h
        exact ⟨l, hl, by rw [hv, hbeq]⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨l, hl, by rw [hv]; simp⟩

/-- If `c` is not satisfied by `ρ` and `ρ` assigns `v`, restricting `c` removes any literal on `v`. -/
private theorem not_mem_restrictClause_of_not_sat {n : Nat} (ρ : Fin n → Option Bool)
    {c : Clause n} (hns : clauseSatByPA ρ c = false) {l : Lit n} (hl : l ∈ restrictClause ρ c) :
    ρ l.var = none := by
  obtain ⟨hlc, hne⟩ := (mem_restrictClause_iff ρ c l).mp hl
  cases hv : ρ l.var with
  | none => rfl
  | some b =>
      by_cases hbeq : b = l.sign
      · subst hbeq
        have hsat : clauseSatByPA ρ c = true :=
          (clauseSatByPA_eq_true_iff ρ c).mpr ⟨l, hlc, hv⟩
        rw [hsat] at hns; cases hns
      · exfalso
        apply hne
        rw [hv]
        cases b <;> cases l.sign <;> simp_all

/-- Keep only the unsatisfied clauses of `cfg`, restricted under `ρ`, tracking surviving indices. -/
private def restrictCfgIndices {n : Nat} (ρ : Fin n → Option Bool) (cfg : List (Clause n)) :
    List Nat :=
  (List.range cfg.length).filter (fun i => !clauseSatByPA ρ (cfg.getD i []))

/-- Restricted blackboard configuration: restricted versions of all clauses in `cfg` not satisfied
by `ρ`. -/
def restrictCfg {n : Nat} (ρ : Fin n → Option Bool) (cfg : List (Clause n)) :
    List (Clause n) :=
  (restrictCfgIndices ρ cfg).map (fun i => restrictClause ρ (cfg.getD i []))

private theorem mem_restrictCfgIndices_iff {n : Nat} (ρ : Fin n → Option Bool)
    (cfg : List (Clause n)) (i : Nat) :
    i ∈ restrictCfgIndices ρ cfg ↔ i < cfg.length ∧ clauseSatByPA ρ (cfg.getD i []) = false := by
  dsimp only [restrictCfgIndices]
  rw [List.mem_filter, List.mem_range]
  simp only [Bool.not_eq_true']

private theorem restrictCfgIndices_nodup {n : Nat} (ρ : Fin n → Option Bool)
    (cfg : List (Clause n)) : (restrictCfgIndices ρ cfg).Nodup :=
  List.nodup_range.filter _

private theorem mem_restrictCfg_iff {n : Nat} (ρ : Fin n → Option Bool)
    (cfg : List (Clause n)) (c : Clause n) :
    c ∈ restrictCfg ρ cfg ↔
      ∃ (i : Nat) (hi : i < cfg.length),
        clauseSatByPA ρ (cfg[i]'hi) = false ∧ c = restrictClause ρ (cfg[i]'hi) := by
  dsimp only [restrictCfg]
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hlt, hns⟩ := (mem_restrictCfgIndices_iff ρ cfg i).mp hi
    rw [bbGetD_eq_getElem cfg hlt []] at hns ⊢
    exact ⟨i, hlt, hns, rfl⟩
  · rintro ⟨i, hi, hns, rfl⟩
    refine ⟨i, (mem_restrictCfgIndices_iff ρ cfg i).mpr ⟨hi, ?_⟩, ?_⟩
    · rw [bbGetD_eq_getElem cfg hi []]; exact hns
    · rw [bbGetD_eq_getElem cfg hi []]

private theorem restrictCfg_clauseSpace_le {n : Nat} (ρ : Fin n → Option Bool)
    (cfg : List (Clause n)) :
    cfgResClauseSpace (restrictCfg ρ cfg) ≤ cfgResClauseSpace cfg := by
  classical
  dsimp only [cfgResClauseSpace]
  let f : Finset (Lit n) → Finset (Lit n) :=
    fun s => s.filter (fun l => match ρ l.var with | some b => b = l.sign | none => true)
  have hsub : ((restrictCfg ρ cfg).map clauseSet).toFinset ⊆
      ((cfg.map clauseSet).toFinset).image f := by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨i, hi, _, rfl⟩ := (mem_restrictCfg_iff ρ cfg c).mp hc
    refine Finset.mem_image.mpr ⟨clauseSet (cfg[i]'hi),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨cfg[i]'hi, List.getElem_mem hi, rfl⟩), ?_⟩
    ext l
    simp only [f, clauseSet, Finset.mem_filter, List.mem_toFinset, mem_restrictClause_iff]
    cases hv : ρ l.var with
    | none => simp
    | some b =>
        cases b <;> cases l.sign <;> simp
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private theorem restrictCfg_varSpace_le {n : Nat} (ρ : Fin n → Option Bool)
    (cfg : List (Clause n)) :
    cfgResVarSpace (restrictCfg ρ cfg) ≤ cfgResVarSpace cfg := by
  dsimp only [cfgResVarSpace]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨c, hc, l, hl, rfl⟩ := mem_cfgVarSet_iff.mp hv
  obtain ⟨i, hi, _, rfl⟩ := (mem_restrictCfg_iff ρ cfg c).mp hc
  exact mem_cfgVarSet_iff.mpr
    ⟨cfg[i]'hi, List.getElem_mem hi, l, ((mem_restrictClause_iff ρ _ l).mp hl).1, rfl⟩

private theorem restrictCfg_totalSpace_le {n : Nat} (ρ : Fin n → Option Bool)
    (cfg : List (Clause n)) :
    cfgResTotalSpace (restrictCfg ρ cfg) ≤ cfgResTotalSpace cfg := by
  classical
  dsimp only [cfgResTotalSpace]
  let f : Finset (Lit n) → Finset (Lit n) :=
    fun s => s.filter (fun l => match ρ l.var with | some b => b = l.sign | none => true)
  have hsub : ((restrictCfg ρ cfg).map clauseSet).toFinset ⊆
      ((cfg.map clauseSet).toFinset).image f := by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨i, hi, _, rfl⟩ := (mem_restrictCfg_iff ρ cfg c).mp hc
    refine Finset.mem_image.mpr ⟨clauseSet (cfg[i]'hi),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨cfg[i]'hi, List.getElem_mem hi, rfl⟩), ?_⟩
    ext l
    simp only [f, clauseSet, Finset.mem_filter, List.mem_toFinset, mem_restrictClause_iff]
    cases hv : ρ l.var with
    | none => simp
    | some b =>
        cases b <;> cases l.sign <;> simp
  calc ∑ s ∈ ((restrictCfg ρ cfg).map clauseSet).toFinset, s.card
      ≤ ∑ s ∈ ((cfg.map clauseSet).toFinset).image f, s.card :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ s ∈ (cfg.map clauseSet).toFinset, (f s).card := Finset.sum_image_le_of_nonneg
        (fun _ _ => Nat.zero_le _)
    _ ≤ ∑ s ∈ (cfg.map clauseSet).toFinset, s.card := by
        apply Finset.sum_le_sum
        intro s _
        exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Find the index of `x` in `xs` (returning `0` if absent). -/
private def findIdxIn {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if y = x then 0 else findIdxIn x ys + 1

private theorem findIdxIn_spec {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ xs →
      ∃ h : findIdxIn x xs < xs.length, xs[findIdxIn x xs]'h = x
  | [], h => absurd h (List.not_mem_nil)
  | y :: ys, h => by
      dsimp only [findIdxIn]
      by_cases hy : y = x
      · subst hy; simp only [↓reduceIte]; exact ⟨Nat.zero_lt_succ _, rfl⟩
      · simp only [hy, ↓reduceIte]
        have hx : x ∈ ys := (List.mem_cons.mp h).resolve_left (Ne.symm hy)
        obtain ⟨h1, h2⟩ := findIdxIn_spec hx
        exact ⟨Nat.succ_lt_succ h1, h2⟩

private theorem findIdxIn_inj_of_nodup {α : Type} [DecidableEq α] {xs : List α}
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (heq : findIdxIn x xs = findIdxIn y xs) : x = y := by
  obtain ⟨h1, e1⟩ := findIdxIn_spec hx
  obtain ⟨h2, e2⟩ := findIdxIn_spec hy
  rw [← e1, ← e2]
  congr 1

private def mapKeep {n : Nat} (ρ : Fin n → Option Bool) (cfg : List (Clause n))
    (keep : List Nat) : List Nat :=
  (keep.filter (fun k => !clauseSatByPA ρ (cfg.getD k []))).map
    (fun k => findIdxIn k (restrictCfgIndices ρ cfg))

private theorem mapKeep_spec {n : Nat} (ρ : Fin n → Option Bool) (cfg : List (Clause n))
    (keep : List Nat) (hnd : keep.Nodup) (hk : ∀ k ∈ keep, k < cfg.length) :
    (mapKeep ρ cfg keep).Nodup ∧
    (∀ j ∈ mapKeep ρ cfg keep, j < (restrictCfg ρ cfg).length) ∧
    (mapKeep ρ cfg keep).map (fun j => (restrictCfg ρ cfg).getD j []) =
      restrictCfg ρ (keep.map (fun k => cfg.getD k [])) := by
  have hfilt_mem : ∀ k ∈ keep.filter (fun k => !clauseSatByPA ρ (cfg.getD k [])),
      k ∈ restrictCfgIndices ρ cfg := by
    intro k hm
    rcases List.mem_filter.mp hm with ⟨hk1, hk2⟩
    refine (mem_restrictCfgIndices_iff ρ cfg k).mpr ⟨hk k hk1, ?_⟩
    cases hs : clauseSatByPA ρ (cfg.getD k []) with
    | false => rfl
    | true => rw [hs] at hk2; cases hk2
  have hnd' : (mapKeep ρ cfg keep).Nodup := by
    dsimp only [mapKeep]
    apply List.Nodup.map_on _ (hnd.filter _)
    intro x hx y hy heq
    exact findIdxIn_inj_of_nodup (hfilt_mem x hx) (hfilt_mem y hy) heq
  have hlt' : ∀ j ∈ mapKeep ρ cfg keep, j < (restrictCfg ρ cfg).length := by
    intro j hj
    obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hj
    obtain ⟨h1, _⟩ := findIdxIn_spec (hfilt_mem k hkm)
    simp only [restrictCfg, List.length_map]
    exact h1
  have heq_lhs : (mapKeep ρ cfg keep).map (fun j => (restrictCfg ρ cfg).getD j []) =
      (keep.filter (fun k => !clauseSatByPA ρ (cfg.getD k []))).map
        (fun k => restrictClause ρ (cfg.getD k [])) := by
    dsimp only [mapKeep]
    rw [List.map_map]
    apply List.map_congr_left
    intro k hkm
    obtain ⟨h1, h2⟩ := findIdxIn_spec (hfilt_mem k hkm)
    have h1' : findIdxIn k (restrictCfgIndices ρ cfg) < (restrictCfg ρ cfg).length := by
      simp only [restrictCfg, List.length_map]; exact h1
    dsimp only [Function.comp_apply]
    rw [bbGetD_eq_getElem (restrictCfg ρ cfg) h1' []]
    simp only [restrictCfg, List.getElem_map, h2]
  have heq_rhs : restrictCfg ρ (keep.map (fun k => cfg.getD k [])) =
      (keep.filter (fun k => !clauseSatByPA ρ (cfg.getD k []))).map
        (fun k => restrictClause ρ (cfg.getD k [])) := by
    dsimp only [restrictCfg, restrictCfgIndices]
    have hlen : (keep.map (fun k => cfg.getD k [])).length = keep.length := List.length_map ..
    rw [hlen]
    have hget : ∀ (l : List Nat),
        ((List.range l.length).filter (fun i => !clauseSatByPA ρ ((l.map (fun k => cfg.getD k [])).getD i []))).map
          (fun i => restrictClause ρ ((l.map (fun k => cfg.getD k [])).getD i [])) =
        (l.filter (fun k => !clauseSatByPA ρ (cfg.getD k []))).map
          (fun k => restrictClause ρ (cfg.getD k [])) := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
          simp only [List.map_cons, List.getD_cons_zero]
          have hcomp :
              ((List.range as.length).filter
                ((fun i => !clauseSatByPA ρ
                  ((cfg.getD a [] :: as.map (fun k => cfg.getD k [])).getD i [])) ∘ Nat.succ)).map
                (fun i => restrictClause ρ ((cfg.getD a [] :: as.map (fun k => cfg.getD k [])).getD (i + 1) [])) =
              ((List.range as.length).filter
                (fun i => !clauseSatByPA ρ ((as.map (fun k => cfg.getD k [])).getD i []))).map
                (fun i => restrictClause ρ ((as.map (fun k => cfg.getD k [])).getD i [])) := rfl
          cases hsat : !clauseSatByPA ρ (cfg.getD a []) with
          | false =>
              simp only [List.filter_cons, hsat, Bool.false_eq_true, ↓reduceIte, List.map_map]
              exact hcomp.trans ih
          | true =>
              simp only [List.filter_cons, hsat, ↓reduceIte, List.map_cons, List.map_map]
              exact congrArg (restrictClause ρ (cfg.getD a []) :: ·) (hcomp.trans ih)
    exact hget keep
  exact ⟨hnd', hlt', heq_lhs.trans heq_rhs.symm⟩

private theorem restrictCfg_append_singleton {n : Nat} (ρ : Fin n → Option Bool)
    (xs : List (Clause n)) (c : Clause n) :
    restrictCfg ρ (xs ++ [c]) =
      if clauseSatByPA ρ c = true then restrictCfg ρ xs
      else restrictCfg ρ xs ++ [restrictClause ρ c] := by
  dsimp only [restrictCfg, restrictCfgIndices]
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  have hpref : (List.range xs.length).filter (fun i => !clauseSatByPA ρ ((xs ++ [c]).getD i [])) =
      (List.range xs.length).filter (fun i => !clauseSatByPA ρ (xs.getD i [])) := by
    apply List.filter_congr
    intro i hi
    rw [bbGetD_append_left xs [c] (List.mem_range.mp hi) []]
  have hmap_pref :
      ((List.range xs.length).filter (fun i => !clauseSatByPA ρ (xs.getD i []))).map
        (fun i => restrictClause ρ ((xs ++ [c]).getD i [])) =
      ((List.range xs.length).filter (fun i => !clauseSatByPA ρ (xs.getD i []))).map
        (fun i => restrictClause ρ (xs.getD i [])) := by
    apply List.map_congr_left
    intro i hi
    rw [bbGetD_append_left xs [c] (List.mem_range.mp (List.mem_filter.mp hi).1) []]
  rw [hpref, List.map_append, hmap_pref]
  have hlast : (xs ++ [c]).getD xs.length [] = c := bbGetD_append_self xs c [] []
  rw [List.filter_cons, List.filter_nil, hlast]
  cases hc : clauseSatByPA ρ c <;> simp

/-- Compile a single `ABSRWResStep` under partial assignment `ρ` into `0` or `1` valid steps
preserving `restrictCfg ρ` exactly. -/
private def restrictStep {n : Nat} (ρ : Fin n → Option Bool) (cfg : List (Clause n))
    (s : ABSRWResStep n) : List (ABSRWResStep n) :=
  match s with
  | .download c keep =>
      if clauseSatByPA ρ c = true then [.erase (mapKeep ρ cfg keep)]
      else [.download (restrictClause ρ c) (mapKeep ρ cfg keep)]
  | .erase keep => [.erase (mapKeep ρ cfg keep)]
  | .weaken i c keep =>
      if clauseSatByPA ρ c = true then [.erase (mapKeep ρ cfg keep)]
      else [.weaken (findIdxIn i (restrictCfgIndices ρ cfg)) (restrictClause ρ c)
        (mapKeep ρ cfg keep)]
  | .resolve v iL iR keep =>
      let res := exactResolvent (cfg.getD iL []) (cfg.getD iR []) v
      if clauseSatByPA ρ res = true then [.erase (mapKeep ρ cfg keep)]
      else
        match ρ v with
        | none =>
            [.resolve v (findIdxIn iL (restrictCfgIndices ρ cfg))
              (findIdxIn iR (restrictCfgIndices ρ cfg)) (mapKeep ρ cfg keep),
             .weaken (mapKeep ρ cfg keep).length (restrictClause ρ res)
              (List.range (mapKeep ρ cfg keep).length)]
        | some false =>
            [.weaken (findIdxIn iL (restrictCfgIndices ρ cfg)) (restrictClause ρ res)
              (mapKeep ρ cfg keep)]
        | some true =>
            [.weaken (findIdxIn iR (restrictCfgIndices ρ cfg)) (restrictClause ρ res)
              (mapKeep ρ cfg keep)]

private theorem clauseSatByPA_of_subset {n : Nat} (ρ : Fin n → Option Bool)
    {c₁ c₂ : Clause n} (hsub : ∀ l ∈ c₁, l ∈ c₂) (h1 : clauseSatByPA ρ c₁ = true) :
    clauseSatByPA ρ c₂ = true := by
  obtain ⟨l, hl, hv⟩ := (clauseSatByPA_eq_true_iff ρ c₁).mp h1
  exact (clauseSatByPA_eq_true_iff ρ c₂).mpr ⟨l, hsub l hl, hv⟩

private theorem restrictStep_spec {n : Nat} (ρ : Fin n → Option Bool) {cnf : CNF n}
    {cfg : List (Clause n)} {s : ABSRWResStep n} (hv : s.isValid cnf cfg) :
    absrwResValid (restrictCNF ρ cnf) (restrictCfg ρ cfg) (restrictStep ρ cfg s) ∧
    absrwResRun (restrictCfg ρ cfg) (restrictStep ρ cfg s) = restrictCfg ρ (s.next cfg) ∧
    (∀ m ∈ absrwResTrace (restrictCfg ρ cfg) (restrictStep ρ cfg s),
      cfgResClauseSpace m ≤ max (cfgResClauseSpace (restrictCfg ρ cfg))
        (cfgResClauseSpace (restrictCfg ρ (s.next cfg))) ∧
      cfgResVarSpace m ≤ max (cfgResVarSpace (restrictCfg ρ cfg))
        (cfgResVarSpace (restrictCfg ρ (s.next cfg))) ∧
      cfgResTotalSpace m ≤ max (cfgResTotalSpace (restrictCfg ρ cfg))
        (cfgResTotalSpace (restrictCfg ρ (s.next cfg)))) := by
  cases s with
  | download c keep =>
      rcases hv with ⟨hc, hnd, hk⟩
      obtain ⟨hmnd, hmlt, hmeq⟩ := mapKeep_spec ρ cfg keep hnd hk
      dsimp only [restrictStep, ABSRWResStep.next]
      rw [restrictCfg_append_singleton]
      cases hsat : clauseSatByPA ρ c with
      | true =>
          simp only [↓reduceIte, absrwResValid, ABSRWResStep.isValid, absrwResRun,
            ABSRWResStep.next, absrwResTrace, true_and, and_true]
          refine ⟨⟨hmnd, hmlt⟩, hmeq, ?_⟩
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm2
          · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
          · obtain rfl := List.mem_singleton.mp hm2
            rw [hmeq]
            exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
      | false =>
          have hmem : restrictClause ρ c ∈ restrictCNF ρ cnf :=
            List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hsat]⟩, rfl⟩
          simp only [Bool.false_eq_true, ↓reduceIte, absrwResValid, ABSRWResStep.isValid,
            absrwResRun, ABSRWResStep.next, absrwResTrace, true_and, and_true]
          refine ⟨⟨hmem, hmnd, hmlt⟩, by rw [hmeq], ?_⟩
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm2
          · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
          · obtain rfl := List.mem_singleton.mp hm2
            rw [hmeq]
            exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
  | erase keep =>
      rcases hv with ⟨hnd, hk⟩
      obtain ⟨hmnd, hmlt, hmeq⟩ := mapKeep_spec ρ cfg keep hnd hk
      dsimp only [restrictStep, ABSRWResStep.next, absrwResValid, ABSRWResStep.isValid,
        absrwResRun, absrwResTrace]
      refine ⟨⟨⟨hmnd, hmlt⟩, trivial⟩, hmeq, ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm2
      · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
      · obtain rfl := List.mem_singleton.mp hm2
        rw [hmeq]
        exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
  | weaken i c keep =>
      rcases hv with ⟨hi, hsub, hnd, hk⟩
      obtain ⟨hmnd, hmlt, hmeq⟩ := mapKeep_spec ρ cfg keep hnd hk
      dsimp only [restrictStep, ABSRWResStep.next]
      rw [restrictCfg_append_singleton]
      cases hsat : clauseSatByPA ρ c with
      | true =>
          simp only [↓reduceIte, absrwResValid, ABSRWResStep.isValid, absrwResRun,
            ABSRWResStep.next, absrwResTrace, true_and, and_true]
          refine ⟨⟨hmnd, hmlt⟩, hmeq, ?_⟩
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm2
          · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
          · obtain rfl := List.mem_singleton.mp hm2
            rw [hmeq]
            exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
      | false =>
          have hns_i : clauseSatByPA ρ (cfg.getD i []) = false := by
            rw [bbGetD_eq_getElem cfg hi []]
            cases hsi : clauseSatByPA ρ (cfg[i]'hi) with
            | false => rfl
            | true =>
                have := clauseSatByPA_of_subset ρ hsub hsi
                rw [this] at hsat; cases hsat
          have himem : i ∈ restrictCfgIndices ρ cfg :=
            (mem_restrictCfgIndices_iff ρ cfg i).mpr ⟨hi, hns_i⟩
          obtain ⟨hf_lt, hf_eq⟩ := findIdxIn_spec himem
          have hf_lt' : findIdxIn i (restrictCfgIndices ρ cfg) < (restrictCfg ρ cfg).length := by
            simp only [restrictCfg, List.length_map]; exact hf_lt
          let rcfg := restrictCfg ρ cfg
          have hf_lt_r : findIdxIn i (restrictCfgIndices ρ cfg) < rcfg.length := hf_lt'
          have hget_i : rcfg[findIdxIn i (restrictCfgIndices ρ cfg)]'hf_lt_r =
              restrictClause ρ (cfg[i]'hi) := by
            simp only [rcfg, restrictCfg, List.getElem_map, hf_eq, bbGetD_eq_getElem cfg hi []]
          have hsub' : ∀ l ∈ rcfg[findIdxIn i (restrictCfgIndices ρ cfg)]'hf_lt_r,
              l ∈ restrictClause ρ c := by
            rw [hget_i]
            intro l hl
            obtain ⟨hl1, hl2⟩ := (mem_restrictClause_iff ρ _ l).mp hl
            exact (mem_restrictClause_iff ρ c l).mpr ⟨hsub l hl1, hl2⟩
          simp only [Bool.false_eq_true, ↓reduceIte, absrwResValid, ABSRWResStep.isValid,
            absrwResRun, ABSRWResStep.next, absrwResTrace, true_and, and_true]
          refine ⟨⟨hf_lt_r, hsub', hmnd, hmlt⟩, by rw [hmeq], ?_⟩
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm2
          · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
          · obtain rfl := List.mem_singleton.mp hm2
            rw [hmeq]
            exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
  | resolve v iL iR keep =>
      rcases hv with ⟨hL, hR, hLpiv, hRpiv, hnd, hk⟩
      obtain ⟨hmnd, hmlt, hmeq⟩ := mapKeep_spec ρ cfg keep hnd hk
      let cL := cfg.getD iL []
      let cR := cfg.getD iR []
      let res := exactResolvent cL cR v
      have hcL : cL = cfg[iL]'hL := bbGetD_eq_getElem cfg hL []
      have hcR : cR = cfg[iR]'hR := bbGetD_eq_getElem cfg hR []
      dsimp only [restrictStep, ABSRWResStep.next]
      change absrwResValid (restrictCNF ρ cnf) (restrictCfg ρ cfg)
        (if clauseSatByPA ρ res = true then [.erase (mapKeep ρ cfg keep)]
         else match ρ v with
          | none =>
              [.resolve v (findIdxIn iL (restrictCfgIndices ρ cfg))
                (findIdxIn iR (restrictCfgIndices ρ cfg)) (mapKeep ρ cfg keep),
               .weaken (mapKeep ρ cfg keep).length (restrictClause ρ res)
                (List.range (mapKeep ρ cfg keep).length)]
          | some false =>
              [.weaken (findIdxIn iL (restrictCfgIndices ρ cfg)) (restrictClause ρ res)
                (mapKeep ρ cfg keep)]
          | some true =>
              [.weaken (findIdxIn iR (restrictCfgIndices ρ cfg)) (restrictClause ρ res)
                (mapKeep ρ cfg keep)]) ∧ _
      rw [restrictCfg_append_singleton]
      cases hsat : clauseSatByPA ρ res with
      | true =>
          simp only [↓reduceIte, absrwResValid, ABSRWResStep.isValid, absrwResRun,
            ABSRWResStep.next, absrwResTrace, true_and, and_true]
          refine ⟨⟨hmnd, hmlt⟩, hmeq, ?_⟩
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm2
          · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
          · obtain rfl := List.mem_singleton.mp hm2
            rw [hmeq]
            exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hrv : ρ v with
          | none =>
              have hnsL : clauseSatByPA ρ cL = false := by
                cases h : clauseSatByPA ρ cL with
                | false => rfl
                | true =>
                    obtain ⟨l, hl, hlv⟩ := (clauseSatByPA_eq_true_iff ρ cL).mp h
                    have hne : l ≠ ⟨v, true⟩ := fun heq => by
                      subst heq; rw [hrv] at hlv; cases hlv
                    have hsatr : clauseSatByPA ρ res = true :=
                      (clauseSatByPA_eq_true_iff ρ res).mpr
                        ⟨l, (mem_exactResolvent cL cR v l).mpr (Or.inl ⟨hl, hne⟩), hlv⟩
                    rw [hsatr] at hsat; cases hsat
              have hnsR : clauseSatByPA ρ cR = false := by
                cases h : clauseSatByPA ρ cR with
                | false => rfl
                | true =>
                    obtain ⟨l, hl, hlv⟩ := (clauseSatByPA_eq_true_iff ρ cR).mp h
                    have hne : l ≠ ⟨v, false⟩ := fun heq => by
                      subst heq; rw [hrv] at hlv; cases hlv
                    have hsatr : clauseSatByPA ρ res = true :=
                      (clauseSatByPA_eq_true_iff ρ res).mpr
                        ⟨l, (mem_exactResolvent cL cR v l).mpr (Or.inr ⟨hl, hne⟩), hlv⟩
                    rw [hsatr] at hsat; cases hsat
              have hiLm : iL ∈ restrictCfgIndices ρ cfg :=
                (mem_restrictCfgIndices_iff ρ cfg iL).mpr ⟨hL, hnsL⟩
              have hiRm : iR ∈ restrictCfgIndices ρ cfg :=
                (mem_restrictCfgIndices_iff ρ cfg iR).mpr ⟨hR, hnsR⟩
              obtain ⟨fL_lt, fL_eq⟩ := findIdxIn_spec hiLm
              obtain ⟨fR_lt, fR_eq⟩ := findIdxIn_spec hiRm
              have fL_lt' : findIdxIn iL (restrictCfgIndices ρ cfg) < (restrictCfg ρ cfg).length := by
                simp only [restrictCfg, List.length_map]; exact fL_lt
              have fR_lt' : findIdxIn iR (restrictCfgIndices ρ cfg) < (restrictCfg ρ cfg).length := by
                simp only [restrictCfg, List.length_map]; exact fR_lt
              let rcfg := restrictCfg ρ cfg
              have fL_r : findIdxIn iL (restrictCfgIndices ρ cfg) < rcfg.length := fL_lt'
              have fR_r : findIdxIn iR (restrictCfgIndices ρ cfg) < rcfg.length := fR_lt'
              have hgetL : rcfg[findIdxIn iL (restrictCfgIndices ρ cfg)]'fL_r =
                  restrictClause ρ cL := by
                simp only [rcfg, restrictCfg, List.getElem_map, fL_eq, cL]
              have hgetR : rcfg[findIdxIn iR (restrictCfgIndices ρ cfg)]'fR_r =
                  restrictClause ρ cR := by
                simp only [rcfg, restrictCfg, List.getElem_map, fR_eq, cR]
              have hLpiv' : ⟨v, true⟩ ∈ restrictClause ρ cL :=
                (mem_restrictClause_iff ρ cL ⟨v, true⟩).mpr ⟨hcL ▸ hLpiv, by simp [hrv]⟩
              have hRpiv' : ⟨v, false⟩ ∈ restrictClause ρ cR :=
                (mem_restrictClause_iff ρ cR ⟨v, false⟩).mpr ⟨hcR ▸ hRpiv, by simp [hrv]⟩
              let rMid := exactResolvent (restrictClause ρ cL) (restrictClause ρ cR) v
              have hrMid_iff : ∀ l, l ∈ rMid ↔ l ∈ restrictClause ρ res := by
                intro l
                rw [mem_exactResolvent, mem_restrictClause_iff, mem_restrictClause_iff,
                  mem_restrictClause_iff, mem_exactResolvent]
                tauto
              have hrMid_set : clauseSet rMid = clauseSet (restrictClause ρ res) := by
                ext l; simp only [clauseSet, List.mem_toFinset, hrMid_iff]
              have hmid_eq : (ABSRWResStep.resolve v (findIdxIn iL (restrictCfgIndices ρ cfg))
                  (findIdxIn iR (restrictCfgIndices ρ cfg)) (mapKeep ρ cfg keep)).next
                  (restrictCfg ρ cfg) =
                  restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [rMid] := by
                dsimp only [ABSRWResStep.next]
                rw [hmeq, bbGetD_eq_getElem rcfg fL_r [],
                  bbGetD_eq_getElem rcfg fR_r [], hgetL, hgetR]
              have hlen_mk : (mapKeep ρ cfg keep).length =
                  (restrictCfg ρ (keep.map (fun k => cfg.getD k []))).length := by
                rw [← hmeq, List.length_map]
              have hrange_map :
                  (List.range (mapKeep ρ cfg keep).length).map
                    (fun k => (restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [rMid]).getD k []) =
                  restrictCfg ρ (keep.map (fun k => cfg.getD k [])) := by
                rw [hlen_mk]
                apply List.ext_getElem
                · simp
                · intro k hk1 hk2
                  simp only [List.length_map, List.length_range] at hk1
                  simp only [List.getElem_map, List.getElem_range]
                  rw [bbGetD_append_left _ [rMid] hk1 [], bbGetD_eq_getElem _ hk1 []]
              have hmid_cset : ((restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [rMid]).map
                  clauseSet).toFinset =
                  ((restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [restrictClause ρ res]).map
                    clauseSet).toFinset := by
                simp only [List.map_append, List.map_singleton, List.toFinset_append,
                  List.toFinset_cons, List.toFinset_nil, hrMid_set]
              have hmid_cs : cfgResClauseSpace
                  (restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [rMid]) =
                  cfgResClauseSpace
                    (restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [restrictClause ρ res]) := by
                dsimp only [cfgResClauseSpace]; rw [hmid_cset]
              have hmid_ts : cfgResTotalSpace
                  (restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [rMid]) =
                  cfgResTotalSpace
                    (restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [restrictClause ρ res]) := by
                dsimp only [cfgResTotalSpace]; rw [hmid_cset]
              have hmid_vs : cfgResVarSpace
                  (restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [rMid]) =
                  cfgResVarSpace
                    (restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [restrictClause ρ res]) := by
                dsimp only [cfgResVarSpace]
                rw [cfgVarSet_eq_biUnion, cfgVarSet_eq_biUnion, hmid_cset]
              dsimp only [absrwResValid, absrwResRun, absrwResTrace]
              rw [hmid_eq]
              refine ⟨⟨⟨fL_r, fR_r, hgetL ▸ hLpiv', hgetR ▸ hRpiv', hmnd, hmlt⟩,
                ⟨?_, trivial⟩⟩, ?_, ?_⟩
              · dsimp only [ABSRWResStep.isValid]
                let midCfg := restrictCfg ρ (keep.map (fun k => cfg.getD k [])) ++ [rMid]
                have hidx : (mapKeep ρ cfg keep).length < midCfg.length := by
                  simp only [midCfg, List.length_append, List.length_singleton, hlen_mk]; omega
                refine ⟨hidx, ?_, List.nodup_range, fun k hk => ?_⟩
                · intro l hl
                  have hget_last : midCfg[(mapKeep ρ cfg keep).length]'hidx = rMid := by
                    rw [← bbGetD_eq_getElem midCfg hidx [], hlen_mk, bbGetD_append_self]
                  rw [hget_last] at hl
                  exact (hrMid_iff l).mp hl
                · rw [List.mem_range] at hk
                  simp only [midCfg, List.length_append, List.length_singleton, hlen_mk]; omega
              · dsimp only [ABSRWResStep.next]
                rw [hrange_map]
              · intro m hm
                rcases List.mem_cons.mp hm with rfl | hm2
                · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
                · rcases List.mem_cons.mp hm2 with rfl | hm3
                  · rw [hmid_cs, hmid_vs, hmid_ts]
                    exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
                  · obtain rfl := List.mem_singleton.mp hm3
                    dsimp only [ABSRWResStep.next]
                    rw [hrange_map]
                    exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
          | some b =>
              cases b with
              | false =>
                  have hnsL : clauseSatByPA ρ cL = false := by
                    cases h : clauseSatByPA ρ cL with
                    | false => rfl
                    | true =>
                        obtain ⟨l, hl, hlv⟩ := (clauseSatByPA_eq_true_iff ρ cL).mp h
                        have hne : l ≠ ⟨v, true⟩ := fun heq => by
                          subst heq; rw [hrv] at hlv; cases hlv
                        have hsatr : clauseSatByPA ρ res = true :=
                          (clauseSatByPA_eq_true_iff ρ res).mpr
                            ⟨l, (mem_exactResolvent cL cR v l).mpr (Or.inl ⟨hl, hne⟩), hlv⟩
                        rw [hsatr] at hsat; cases hsat
                  have hiLm : iL ∈ restrictCfgIndices ρ cfg :=
                    (mem_restrictCfgIndices_iff ρ cfg iL).mpr ⟨hL, hnsL⟩
                  obtain ⟨fL_lt, fL_eq⟩ := findIdxIn_spec hiLm
                  have fL_lt' : findIdxIn iL (restrictCfgIndices ρ cfg) < (restrictCfg ρ cfg).length := by
                    simp only [restrictCfg, List.length_map]; exact fL_lt
                  let rcfg := restrictCfg ρ cfg
                  have fL_r : findIdxIn iL (restrictCfgIndices ρ cfg) < rcfg.length := fL_lt'
                  have hgetL : rcfg[findIdxIn iL (restrictCfgIndices ρ cfg)]'fL_r =
                      restrictClause ρ cL := by
                    simp only [rcfg, restrictCfg, List.getElem_map, fL_eq, cL]
                  have hsubL : ∀ l ∈ restrictClause ρ cL, l ∈ restrictClause ρ res := by
                    intro l hl
                    obtain ⟨hlc, hne⟩ := (mem_restrictClause_iff ρ cL l).mp hl
                    have hnpiv : l ≠ ⟨v, true⟩ := fun heq => by
                      subst heq; exact hne (by simp [hrv])
                    exact (mem_restrictClause_iff ρ res l).mpr
                      ⟨(mem_exactResolvent cL cR v l).mpr (Or.inl ⟨hlc, hnpiv⟩), hne⟩
                  dsimp only [absrwResValid, ABSRWResStep.isValid, absrwResRun, ABSRWResStep.next,
                    absrwResTrace]
                  refine ⟨⟨⟨fL_r, hgetL ▸ hsubL, hmnd, hmlt⟩, trivial⟩, by rw [hmeq], ?_⟩
                  intro m hm
                  rcases List.mem_cons.mp hm with rfl | hm2
                  · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
                  · obtain rfl := List.mem_singleton.mp hm2
                    rw [hmeq]
                    exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
              | true =>
                  have hnsR : clauseSatByPA ρ cR = false := by
                    cases h : clauseSatByPA ρ cR with
                    | false => rfl
                    | true =>
                        obtain ⟨l, hl, hlv⟩ := (clauseSatByPA_eq_true_iff ρ cR).mp h
                        have hne : l ≠ ⟨v, false⟩ := fun heq => by
                          subst heq; rw [hrv] at hlv; cases hlv
                        have hsatr : clauseSatByPA ρ res = true :=
                          (clauseSatByPA_eq_true_iff ρ res).mpr
                            ⟨l, (mem_exactResolvent cL cR v l).mpr (Or.inr ⟨hl, hne⟩), hlv⟩
                        rw [hsatr] at hsat; cases hsat
                  have hiRm : iR ∈ restrictCfgIndices ρ cfg :=
                    (mem_restrictCfgIndices_iff ρ cfg iR).mpr ⟨hR, hnsR⟩
                  obtain ⟨fR_lt, fR_eq⟩ := findIdxIn_spec hiRm
                  have fR_lt' : findIdxIn iR (restrictCfgIndices ρ cfg) < (restrictCfg ρ cfg).length := by
                    simp only [restrictCfg, List.length_map]; exact fR_lt
                  let rcfg := restrictCfg ρ cfg
                  have fR_r : findIdxIn iR (restrictCfgIndices ρ cfg) < rcfg.length := fR_lt'
                  have hgetR : rcfg[findIdxIn iR (restrictCfgIndices ρ cfg)]'fR_r =
                      restrictClause ρ cR := by
                    simp only [rcfg, restrictCfg, List.getElem_map, fR_eq, cR]
                  have hsubR : ∀ l ∈ restrictClause ρ cR, l ∈ restrictClause ρ res := by
                    intro l hl
                    obtain ⟨hlc, hne⟩ := (mem_restrictClause_iff ρ cR l).mp hl
                    have hnpiv : l ≠ ⟨v, false⟩ := fun heq => by
                      subst heq; exact hne (by simp [hrv])
                    exact (mem_restrictClause_iff ρ res l).mpr
                      ⟨(mem_exactResolvent cL cR v l).mpr (Or.inr ⟨hlc, hnpiv⟩), hne⟩
                  dsimp only [absrwResValid, ABSRWResStep.isValid, absrwResRun, ABSRWResStep.next,
                    absrwResTrace]
                  refine ⟨⟨⟨fR_r, hgetR ▸ hsubR, hmnd, hmlt⟩, trivial⟩, by rw [hmeq], ?_⟩
                  intro m hm
                  rcases List.mem_cons.mp hm with rfl | hm2
                  · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
                  · obtain rfl := List.mem_singleton.mp hm2
                    rw [hmeq]
                    exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩

private def restrictSteps {n : Nat} (ρ : Fin n → Option Bool) (cfg : List (Clause n)) :
    List (ABSRWResStep n) → List (ABSRWResStep n)
  | [] => []
  | s :: ss => restrictStep ρ cfg s ++ restrictSteps ρ (s.next cfg) ss

private theorem restrictSteps_spec {n : Nat} (ρ : Fin n → Option Bool) {cnf : CNF n}
    (cfg : List (Clause n)) (ss : List (ABSRWResStep n)) (hv : absrwResValid cnf cfg ss) :
    absrwResValid (restrictCNF ρ cnf) (restrictCfg ρ cfg) (restrictSteps ρ cfg ss) ∧
    absrwResRun (restrictCfg ρ cfg) (restrictSteps ρ cfg ss) =
      restrictCfg ρ (absrwResRun cfg ss) ∧
    (∀ m ∈ absrwResTrace (restrictCfg ρ cfg) (restrictSteps ρ cfg ss),
      cfgResClauseSpace m ≤ absrwTraceClauseSpace cfg ss ∧
      cfgResVarSpace m ≤ absrwTraceVarSpace cfg ss ∧
      cfgResTotalSpace m ≤ absrwTraceTotalSpace cfg ss) := by
  induction ss generalizing cfg with
  | nil =>
      refine ⟨trivial, rfl, fun m hm => ?_⟩
      obtain rfl := List.mem_singleton.mp hm
      exact ⟨le_trans (restrictCfg_clauseSpace_le ρ cfg)
          (mem_le_foldl_max_aux cfgResClauseSpace List.mem_cons_self 0),
        le_trans (restrictCfg_varSpace_le ρ cfg)
          (mem_le_foldl_max_aux cfgResVarSpace List.mem_cons_self 0),
        le_trans (restrictCfg_totalSpace_le ρ cfg)
          (mem_le_foldl_max_aux cfgResTotalSpace List.mem_cons_self 0)⟩
  | cons s ss ih =>
      rcases hv with ⟨hs, hss⟩
      obtain ⟨h1v, h1r, h1t⟩ := restrictStep_spec ρ hs
      obtain ⟨h2v, h2r, h2t⟩ := ih (s.next cfg) hss
      dsimp only [restrictSteps]
      refine ⟨(absrwResValid_append _ _ _ _).mpr ⟨h1v, h1r ▸ h2v⟩, ?_, ?_⟩
      · rw [absrwResRun_append, h1r, h2r]; rfl
      · intro m hm
        have htrace_sub : ∀ x ∈ absrwResTrace (s.next cfg) ss,
            x ∈ absrwResTrace cfg (s :: ss) := fun _ hx => List.mem_cons_of_mem _ hx
        have hcs_next : absrwTraceClauseSpace (s.next cfg) ss ≤
            absrwTraceClauseSpace cfg (s :: ss) := by
          apply absrwTraceClauseSpace_le
          intro x hx
          exact mem_le_foldl_max_aux cfgResClauseSpace (htrace_sub x hx) 0
        have hvs_next : absrwTraceVarSpace (s.next cfg) ss ≤
            absrwTraceVarSpace cfg (s :: ss) := by
          apply absrwTraceVarSpace_le
          intro x hx
          exact mem_le_foldl_max_aux cfgResVarSpace (htrace_sub x hx) 0
        have hts_next : absrwTraceTotalSpace (s.next cfg) ss ≤
            absrwTraceTotalSpace cfg (s :: ss) := by
          apply absrwTraceTotalSpace_le
          intro x hx
          exact mem_le_foldl_max_aux cfgResTotalSpace (htrace_sub x hx) 0
        rcases mem_absrwResTrace_append _ _ _ hm with hL | hR
        · obtain ⟨hc, hv', ht⟩ := h1t m hL
          have hc0 : cfgResClauseSpace cfg ≤ absrwTraceClauseSpace cfg (s :: ss) :=
            mem_le_foldl_max_aux cfgResClauseSpace List.mem_cons_self 0
          have hc1 : cfgResClauseSpace (s.next cfg) ≤ absrwTraceClauseSpace cfg (s :: ss) :=
            mem_le_foldl_max_aux cfgResClauseSpace (List.mem_cons_of_mem _ (by
              cases ss <;> exact List.mem_cons_self)) 0
          have hv0 : cfgResVarSpace cfg ≤ absrwTraceVarSpace cfg (s :: ss) :=
            mem_le_foldl_max_aux cfgResVarSpace List.mem_cons_self 0
          have hv1 : cfgResVarSpace (s.next cfg) ≤ absrwTraceVarSpace cfg (s :: ss) :=
            mem_le_foldl_max_aux cfgResVarSpace (List.mem_cons_of_mem _ (by
              cases ss <;> exact List.mem_cons_self)) 0
          have ht0 : cfgResTotalSpace cfg ≤ absrwTraceTotalSpace cfg (s :: ss) :=
            mem_le_foldl_max_aux cfgResTotalSpace List.mem_cons_self 0
          have ht1 : cfgResTotalSpace (s.next cfg) ≤ absrwTraceTotalSpace cfg (s :: ss) :=
            mem_le_foldl_max_aux cfgResTotalSpace (List.mem_cons_of_mem _ (by
              cases ss <;> exact List.mem_cons_self)) 0
          exact ⟨le_trans hc (Nat.max_le.mpr
              ⟨le_trans (restrictCfg_clauseSpace_le ρ cfg) hc0,
               le_trans (restrictCfg_clauseSpace_le ρ (s.next cfg)) hc1⟩),
            le_trans hv' (Nat.max_le.mpr
              ⟨le_trans (restrictCfg_varSpace_le ρ cfg) hv0,
               le_trans (restrictCfg_varSpace_le ρ (s.next cfg)) hv1⟩),
            le_trans ht (Nat.max_le.mpr
              ⟨le_trans (restrictCfg_totalSpace_le ρ cfg) ht0,
               le_trans (restrictCfg_totalSpace_le ρ (s.next cfg)) ht1⟩)⟩
        · rw [h1r] at hR
          obtain ⟨hc, hv', ht⟩ := h2t m hR
          exact ⟨le_trans hc hcs_next, le_trans hv' hvs_next, le_trans ht hts_next⟩

/-- **Restriction Closure of Blackboard Resolution (`absrwRes_restrict`, choice-free):**
Under any partial assignment `ρ : Fin n → Option Bool`, every `ABSRWResProof cnf` restricts
to an `ABSRWResProof (restrictCNF ρ cnf)` without increasing `clauseSpace`, `varSpace`, or
`totalSpace`. -/
def absrwRes_restrict {n : Nat} {cnf : CNF n} (ρ : Fin n → Option Bool)
    (π : ABSRWResProof cnf) :
    { π' : ABSRWResProof (restrictCNF ρ cnf) //
      π'.clauseSpace ≤ π.clauseSpace ∧
      π'.varSpace ≤ π.varSpace ∧
      π'.totalSpace ≤ π.totalSpace } := by
  have hsp := restrictSteps_spec ρ [] π.steps π.valid
  have hnil : [] ∈ restrictCfg ρ (absrwResRun [] π.steps) := by
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp π.derives_nil
    exact (mem_restrictCfg_iff ρ (absrwResRun [] π.steps) []).mpr
      ⟨i, hi, by rw [hget]; rfl, by rw [hget]; rfl⟩
  let π' : ABSRWResProof (restrictCNF ρ cnf) :=
    { steps := restrictSteps ρ [] π.steps
      valid := hsp.1
      derives_nil := hsp.2.1.symm ▸ hnil }
  refine ⟨π', absrwTraceClauseSpace_le _ _ (fun m hm => (hsp.2.2 m hm).1),
    absrwTraceVarSpace_le _ _ (fun m hm => (hsp.2.2 m hm).2.1),
    absrwTraceTotalSpace_le _ _ (fun m hm => (hsp.2.2 m hm).2.2)⟩

/-! ### Bidirectional Space Equivalence with `ResSpaceProof` and `ResConfigProof` -/

private theorem map_range_getD_self {n : Nat} (cfg : List (Clause n)) :
    (List.range cfg.length).map (fun k => cfg.getD k []) = cfg := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.length_map, List.length_range] at hk1
    simp only [List.getElem_map, List.getElem_range]
    exact bbGetD_eq_getElem cfg hk1 []

/-- Direct zero-overhead embedding of weakening-free `ResConfigProof cnf` into `ABSRWResProof cnf`. -/
def resConfigStepToABSRW {n : Nat} (cfg : List (Clause n)) :
    ResConfigStep n → ABSRWResStep n
  | .download c => .download c (List.range cfg.length)
  | .resolve v iL iR => .resolve v iL iR (List.range cfg.length)
  | .erase keep => .erase keep

private def resConfigStepsToABSRW {n : Nat} (cfg : List (Clause n)) :
    List (ResConfigStep n) → List (ABSRWResStep n)
  | [] => []
  | s :: ss => resConfigStepToABSRW cfg s :: resConfigStepsToABSRW (s.next cfg) ss

private theorem resConfigStepsToABSRW_spec {n : Nat} {cnf : CNF n} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (hv : resConfigValid cnf cfg ss = true) :
    absrwResValid cnf cfg (resConfigStepsToABSRW cfg ss) ∧
    absrwResRun cfg (resConfigStepsToABSRW cfg ss) = resConfigRun cfg ss ∧
    absrwResTrace cfg (resConfigStepsToABSRW cfg ss) = resConfigTrace cfg ss := by
  induction ss generalizing cfg with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons s ss ih =>
      simp only [resConfigValid, Bool.and_eq_true] at hv
      obtain ⟨hs, hss⟩ := hv
      have hnext : (resConfigStepToABSRW cfg s).next cfg = s.next cfg := by
        cases s with
        | download c => dsimp only [resConfigStepToABSRW, ABSRWResStep.next, ResConfigStep.next]
                        rw [map_range_getD_self]
        | resolve v iL iR =>
            dsimp only [resConfigStepToABSRW, ABSRWResStep.next, ResConfigStep.next]
            rw [map_range_getD_self]
        | erase keep => rfl
      have hval : (resConfigStepToABSRW cfg s).isValid cnf cfg := by
        cases s with
        | download c =>
            simp only [ResConfigStep.isValid, decide_eq_true_eq] at hs
            exact ⟨hs, List.nodup_range, fun _ h => List.mem_range.mp h⟩
        | resolve v iL iR =>
            dsimp only [ResConfigStep.isValid] at hs
            cases hL : cfg[iL]? with
            | none => rw [hL] at hs; cases hs
            | some cL =>
                cases hR : cfg[iR]? with
                | none => rw [hL, hR] at hs; cases hs
                | some cR =>
                    rw [hL, hR] at hs
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
                    have hLt : iL < cfg.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                    have hRt : iR < cfg.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                    rw [List.getElem?_eq_getElem hLt] at hL
                    rw [List.getElem?_eq_getElem hRt] at hR
                    obtain rfl := Option.some.inj hL
                    obtain rfl := Option.some.inj hR
                    exact ⟨hLt, hRt, hs.1, hs.2, List.nodup_range, fun _ h => List.mem_range.mp h⟩
        | erase keep =>
            simp only [ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true] at hs
            exact hs
      obtain ⟨h1, h2, h3⟩ := ih (s.next cfg) hss
      refine ⟨⟨hval, hnext ▸ h1⟩, ?_, ?_⟩
      · dsimp only [resConfigStepsToABSRW, absrwResRun, resConfigRun]
        rw [hnext, h2]
      · dsimp only [resConfigStepsToABSRW, absrwResTrace, resConfigTrace]
        rw [hnext, h3]

/-- Embed any `ResConfigProof cnf` into `ABSRWResProof cnf` with identical trace and space. -/
def resConfig_to_absrwRes {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    ABSRWResProof cnf where
  steps := resConfigStepsToABSRW [] π.steps
  valid := (resConfigStepsToABSRW_spec [] π.steps π.valid).1
  derives_nil := (resConfigStepsToABSRW_spec [] π.steps π.valid).2.1 ▸ π.derives_nil

/-- `resConfig_to_absrwRes` preserves `clauseSpace`, `varSpace`, and `totalSpace` identically. -/
theorem resConfig_to_absrwRes_preserves {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    (resConfig_to_absrwRes π).clauseSpace = π.clauseSpace ∧
    (resConfig_to_absrwRes π).varSpace = π.varSpace ∧
    (resConfig_to_absrwRes π).totalSpace = π.totalSpace := by
  have htr := (resConfigStepsToABSRW_spec [] π.steps π.valid).2.2
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [ABSRWResProof.clauseSpace, ABSRWResProof.varSpace, ABSRWResProof.totalSpace,
      absrwTraceClauseSpace, absrwTraceVarSpace, absrwTraceTotalSpace,
      ResConfigProof.clauseSpace, ResConfigProof.varSpace, ResConfigProof.totalSpace,
      resConfigTraceClauseSpace, resConfigTraceVarSpace, resConfigTraceTotalSpace,
      resConfig_to_absrwRes, htr]

/-- Embed any `ResSpaceProof cnf` into `ABSRWResProof cnf` via weakening elimination without
increasing `clauseSpace` or `totalSpace`. -/
def resSpace_to_absrwRes {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    { π' : ABSRWResProof cnf //
      π'.clauseSpace ≤ resClauseSpace π ∧ π'.totalSpace ≤ resTotalSpace π } := by
  let rc := resSpace_to_resConfig π
  have hrc := resSpace_to_resConfig_preserves π
  let a := resConfig_to_absrwRes rc
  have ha := resConfig_to_absrwRes_preserves rc
  exact ⟨a, ha.1.symm ▸ hrc.2.1, ha.2.2.symm ▸ hrc.2.2⟩

private def absrwStepToResSpace {n : Nat} (cfg : List (Clause n)) :
    ABSRWResStep n → List (ResSpaceStep n)
  | .download c keep => [.axiomClause c, .erase (keep ++ [cfg.length])]
  | .resolve v iL iR keep =>
      [.resolve v iL iR (exactResolvent (cfg.getD iL []) (cfg.getD iR []) v),
       .erase (keep ++ [cfg.length])]
  | .weaken i c keep => [.weaken i c, .erase (keep ++ [cfg.length])]
  | .erase keep => [.erase keep]

private theorem absrwStepToResSpace_spec {n : Nat} {cnf : CNF n} {cfg : List (Clause n)}
    {s : ABSRWResStep n} (hv : s.isValid cnf cfg) :
    resSpaceValid cnf cfg (absrwStepToResSpace cfg s) = true ∧
    resSpaceRun cfg (absrwStepToResSpace cfg s) = s.next cfg ∧
    (∀ m ∈ resSpaceTrace cfg (absrwStepToResSpace cfg s),
      cfgResClauseSpace m ≤ max (cfgResClauseSpace cfg + 1) (cfgResClauseSpace (s.next cfg))) := by
  have hadd : ∀ (c : Clause n) (keep : List Nat), keep.Nodup → (∀ k ∈ keep, k < cfg.length) →
      (ResSpaceStep.erase (keep ++ [cfg.length])).isValid cnf (cfg ++ [c]) = true ∧
      (keep ++ [cfg.length]).map (fun k => (cfg ++ [c]).getD k []) =
        keep.map (fun k => cfg.getD k []) ++ [c] ∧
      cfgResClauseSpace (cfg ++ [c]) ≤ cfgResClauseSpace cfg + 1 := by
    intro c keep hnd hk
    refine ⟨?_, ?_, ?_⟩
    · simp only [ResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
        subst heq
        obtain rfl := List.mem_singleton.mp hy
        exact Nat.lt_irrefl _ (hk _ hx)
      · intro k hkm
        rw [List.length_append, List.length_singleton]
        rcases List.mem_append.mp hkm with h1 | h2
        · exact Nat.lt_succ_of_lt (hk k h1)
        · obtain rfl := List.mem_singleton.mp h2; exact Nat.lt_succ_self _
    · rw [List.map_append, List.map_singleton, bbGetD_append_self]
      congr 1
      apply List.map_congr_left
      intro k hkm
      exact bbGetD_append_left cfg [c] (hk k hkm) []
    · classical
      dsimp only [cfgResClauseSpace]
      simp only [List.map_append, List.map_singleton, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil]
      exact le_trans (Finset.card_union_le _ _) (by simp)
  cases s with
  | download c keep =>
      rcases hv with ⟨hc, hnd, hk⟩
      obtain ⟨her, hmap, hcs⟩ := hadd c keep hnd hk
      dsimp only [absrwStepToResSpace, ABSRWResStep.next, resSpaceValid, resSpaceRun,
        ResSpaceStep.next, resSpaceTrace]
      refine ⟨?_, hmap, ?_⟩
      · simp only [ResSpaceStep.isValid, decide_eq_true_eq, Bool.and_eq_true, and_true]
        exact ⟨hc, by simpa only [ResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] using her⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm2
        · exact le_trans (Nat.le_succ _) (le_max_left _ _)
        · rcases List.mem_cons.mp hm2 with rfl | hm3
          · exact le_trans hcs (le_max_left _ _)
          · obtain rfl := List.mem_singleton.mp hm3
            rw [hmap]; exact le_max_right _ _
  | resolve v iL iR keep =>
      rcases hv with ⟨hL, hR, hLp, hRp, hnd, hk⟩
      let r0 := exactResolvent (cfg.getD iL []) (cfg.getD iR []) v
      obtain ⟨her, hmap, hcs⟩ := hadd r0 keep hnd hk
      have hres_valid : (ResSpaceStep.resolve v iL iR r0).isValid cnf cfg = true := by
        dsimp only [ResSpaceStep.isValid]
        rw [List.getElem?_eq_getElem hL, List.getElem?_eq_getElem hR]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨hLp, hRp⟩, ?_⟩, ?_⟩
        · intro l hl
          by_cases heq : l = ⟨v, true⟩
          · exact Or.inl heq
          · exact Or.inr ((mem_exactResolvent _ _ v l).mpr
              (Or.inl ⟨(bbGetD_eq_getElem cfg hL []).symm ▸ hl, heq⟩))
        · intro l hl
          by_cases heq : l = ⟨v, false⟩
          · exact Or.inl heq
          · exact Or.inr ((mem_exactResolvent _ _ v l).mpr
              (Or.inr ⟨(bbGetD_eq_getElem cfg hR []).symm ▸ hl, heq⟩))
      dsimp only [absrwStepToResSpace, ABSRWResStep.next, resSpaceValid, resSpaceRun,
        ResSpaceStep.next, resSpaceTrace]
      refine ⟨?_, hmap, ?_⟩
      · simp only [Bool.and_eq_true, and_true]
        exact ⟨hres_valid, her⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm2
        · exact le_trans (Nat.le_succ _) (le_max_left _ _)
        · rcases List.mem_cons.mp hm2 with rfl | hm3
          · exact le_trans hcs (le_max_left _ _)
          · obtain rfl := List.mem_singleton.mp hm3
            rw [hmap]; exact le_max_right _ _
  | weaken i c keep =>
      rcases hv with ⟨hi, hsub, hnd, hk⟩
      obtain ⟨her, hmap, hcs⟩ := hadd c keep hnd hk
      have hw_valid : (ResSpaceStep.weaken i c).isValid cnf cfg = true := by
        dsimp only [ResSpaceStep.isValid]
        rw [List.getElem?_eq_getElem hi]
        simp only [List.all_eq_true, decide_eq_true_eq]
        exact hsub
      dsimp only [absrwStepToResSpace, ABSRWResStep.next, resSpaceValid, resSpaceRun,
        ResSpaceStep.next, resSpaceTrace]
      refine ⟨?_, hmap, ?_⟩
      · simp only [Bool.and_eq_true, and_true]
        exact ⟨hw_valid, her⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm2
        · exact le_trans (Nat.le_succ _) (le_max_left _ _)
        · rcases List.mem_cons.mp hm2 with rfl | hm3
          · exact le_trans hcs (le_max_left _ _)
          · obtain rfl := List.mem_singleton.mp hm3
            rw [hmap]; exact le_max_right _ _
  | erase keep =>
      rcases hv with ⟨hnd, hk⟩
      dsimp only [absrwStepToResSpace, ABSRWResStep.next, resSpaceValid, resSpaceRun,
        ResSpaceStep.next, resSpaceTrace]
      refine ⟨?_, rfl, ?_⟩
      · simp only [ResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          and_true]
        exact ⟨hnd, hk⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm2
        · exact le_trans (Nat.le_succ _) (le_max_left _ _)
        · obtain rfl := List.mem_singleton.mp hm2
          exact le_max_right _ _

private def absrwStepsToResSpace {n : Nat} (cfg : List (Clause n)) :
    List (ABSRWResStep n) → List (ResSpaceStep n)
  | [] => []
  | s :: ss => absrwStepToResSpace cfg s ++ absrwStepsToResSpace (s.next cfg) ss

private theorem absrwStepsToResSpace_spec {n : Nat} {cnf : CNF n} (cfg : List (Clause n))
    (ss : List (ABSRWResStep n)) (hv : absrwResValid cnf cfg ss) :
    resSpaceValid cnf cfg (absrwStepsToResSpace cfg ss) = true ∧
    resSpaceRun cfg (absrwStepsToResSpace cfg ss) = absrwResRun cfg ss ∧
    (∀ m ∈ resSpaceTrace cfg (absrwStepsToResSpace cfg ss),
      cfgResClauseSpace m ≤ absrwTraceClauseSpace cfg ss + 1) := by
  induction ss generalizing cfg with
  | nil =>
      refine ⟨rfl, rfl, fun m hm => ?_⟩
      obtain rfl := List.mem_singleton.mp hm
      exact le_trans (mem_le_foldl_max_aux cfgResClauseSpace List.mem_cons_self 0) (Nat.le_succ _)
  | cons s ss ih =>
      rcases hv with ⟨hs, hss⟩
      obtain ⟨h1v, h1r, h1t⟩ := absrwStepToResSpace_spec hs
      obtain ⟨h2v, h2r, h2t⟩ := ih (s.next cfg) hss
      dsimp only [absrwStepsToResSpace]
      refine ⟨?_, ?_, ?_⟩
      · rw [resSpaceValid_append, h1v, h1r, h2v]; rfl
      · rw [resSpaceRun_append, h1r, h2r]; rfl
      · intro m hm
        have hcs_next : absrwTraceClauseSpace (s.next cfg) ss ≤
            absrwTraceClauseSpace cfg (s :: ss) := by
          apply absrwTraceClauseSpace_le
          intro x hx
          exact mem_le_foldl_max_aux cfgResClauseSpace (List.mem_cons_of_mem _ hx) 0
        rcases mem_resSpaceTrace_append _ _ _ hm with hL | hR
        · have h0 : cfgResClauseSpace cfg ≤ absrwTraceClauseSpace cfg (s :: ss) :=
            mem_le_foldl_max_aux cfgResClauseSpace List.mem_cons_self 0
          have h1 : cfgResClauseSpace (s.next cfg) ≤ absrwTraceClauseSpace cfg (s :: ss) :=
            mem_le_foldl_max_aux cfgResClauseSpace (List.mem_cons_of_mem _ (by
              cases ss <;> exact List.mem_cons_self)) 0
          exact le_trans (h1t m hL) (Nat.max_le.mpr ⟨Nat.add_le_add_right h0 1,
            le_trans h1 (Nat.le_succ _)⟩)
        · rw [h1r] at hR
          exact le_trans (h2t m hR) (Nat.add_le_add_right hcs_next 1)

/-- Compile any `ABSRWResProof cnf` into `ResSpaceProof cnf` at exact additive `+ 1` space
overhead (the add-before-erase gap). -/
def absrwRes_to_resSpace {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) :
    { π' : ResSpaceProof cnf // resClauseSpace π' ≤ π.clauseSpace + 1 } := by
  have hsp := absrwStepsToResSpace_spec [] π.steps π.valid
  let π' : ResSpaceProof cnf :=
    { steps := absrwStepsToResSpace [] π.steps
      valid := hsp.1
      derives_nil := hsp.2.1.symm ▸ π.derives_nil }
  exact ⟨π', resTraceClauseSpace_le [] π'.steps (π.clauseSpace + 1) hsp.2.2⟩

/-- Compile any `ABSRWResProof cnf` into weakening-free `ResConfigProof cnf` with
`clauseSpace ≤ π.clauseSpace + 1`. -/
def absrwRes_to_resConfig {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) :
    { π' : ResConfigProof cnf // π'.clauseSpace ≤ π.clauseSpace + 1 } := by
  let rs := absrwRes_to_resSpace π
  let rc := resSpace_to_resConfig rs.1
  have hrc := resSpace_to_resConfig_preserves rs.1
  exact ⟨rc, le_trans hrc.2.1 rs.2⟩

/-! ## Section 2: Exact Universal `n + 1` Clause-Space Upper Bound & Tree-Resolution Bounds -/

/-- Find a clause in `cnf` falsified by total assignment `a`, given `cnf.Unsatisfiable`
(computable and choice-free). -/
private def findFalsifiedClause {n : Nat} : (cnf : CNF n) → (a : Assignment n) →
    CNF.eval cnf a = false → { c : Clause n // c ∈ cnf ∧ Clause.eval c a = false }
  | [], _, h => by simp [CNF.eval] at h
  | c :: cs, a, h =>
      match hc : Clause.eval c a with
      | false => ⟨c, List.mem_cons_self, hc⟩
      | true =>
          have hcs : CNF.eval cs a = false := by
            simp only [CNF.eval, List.all_cons, hc, Bool.true_and] at h; exact h
          let r := findFalsifiedClause cs a hcs
          ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩

/-- Pure computable step generator for the exact `n + 1` universal clause-space refutation. -/
private def universalTreeSearchData {n : Nat} (cnf : CNF n) (huns : cnf.Unsatisfiable) :
    (rem : Nat) → (k : Nat) → (k + rem = n) →
    (ctxLen : Nat) → (pref : Assignment n) → List (ABSRWResStep n) × Clause n
  | 0, _, _, ctxLen, pref =>
      let fc := (findFalsifiedClause cnf pref (huns pref)).1
      ([.download fc (List.range ctxLen)], fc)
  | rem + 1, k, hsum, ctxLen, pref =>
      let kv : Fin n := ⟨k, by omega⟩
      let prefT : Assignment n := fun v => if v = kv then true else pref v
      let prefF : Assignment n := fun v => if v = kv then false else pref v
      let left := universalTreeSearchData cnf huns rem (k + 1) (by omega) ctxLen prefT
      if ⟨kv, false⟩ ∈ left.2 then
        let right := universalTreeSearchData cnf huns rem (k + 1) (by omega) (ctxLen + 1) prefF
        if ⟨kv, true⟩ ∈ right.2 then
          (left.1 ++ right.1 ++ [.resolve kv (ctxLen + 1) ctxLen (List.range ctxLen)],
           exactResolvent right.2 left.2 kv)
        else
          (left.1 ++ right.1 ++ [.erase (List.range ctxLen ++ [ctxLen + 1])], right.2)
      else
        left

private theorem universalTreeSearch_spec {n : Nat} (cnf : CNF n) (huns : cnf.Unsatisfiable) :
    ∀ (rem k : Nat) (hsum : k + rem = n) (ctx : List (Clause n)) (pref : Assignment n),
      let p := universalTreeSearchData cnf huns rem k hsum ctx.length pref
      absrwResValid cnf ctx p.1 ∧
      absrwResRun ctx p.1 = ctx ++ [p.2] ∧
      (∀ l ∈ p.2, l.var.val < k ∧ l.sign = !(pref l.var)) ∧
      (∀ m ∈ absrwResTrace ctx p.1, m.length ≤ ctx.length + rem + 1) := by
  intro rem
  induction rem with
  | zero =>
      intro k hsum ctx pref
      have hk : k = n := by omega
      let fc := findFalsifiedClause cnf pref (huns pref)
      dsimp only [universalTreeSearchData]
      refine ⟨⟨⟨fc.2.1, List.nodup_range, fun _ h => List.mem_range.mp h⟩, trivial⟩, ?_, ?_, ?_⟩
      · dsimp only [absrwResRun, ABSRWResStep.next]; rw [map_range_getD_self]
      · intro l hl
        refine ⟨hk ▸ l.var.isLt, ?_⟩
        have hlf : l.eval pref = false := by
          cases he : l.eval pref with
          | false => rfl
          | true =>
              have hct : Clause.eval fc.1 pref = true :=
                (Clause.eval_eq_true_iff fc.1 pref).mpr ⟨l, hl, he⟩
              have hcf : Clause.eval fc.1 pref = false := fc.2.2
              rw [hct] at hcf; cases hcf
        dsimp only [Lit.eval] at hlf
        cases hls : l.sign <;> cases hp : pref l.var <;> simp_all
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm2
        · omega
        · obtain rfl := List.mem_singleton.mp hm2
          dsimp only [ABSRWResStep.next]
          rw [map_range_getD_self, List.length_append, List.length_singleton]
  | succ rem ih =>
      intro k hsum ctx pref
      have hk_lt : k < n := by omega
      let kv : Fin n := ⟨k, hk_lt⟩
      let prefT : Assignment n := fun v => if v = kv then true else pref v
      let prefF : Assignment n := fun v => if v = kv then false else pref v
      let left := universalTreeSearchData cnf huns rem (k + 1) (by omega) ctx.length prefT
      have hLspec := ih (k + 1) (by omega) ctx prefT
      dsimp only [universalTreeSearchData]
      split_ifs with hmemL hmemR
      · have hcl : (ctx ++ [left.2]).length = ctx.length + 1 := by simp
        let right := universalTreeSearchData cnf huns rem (k + 1) (by omega) (ctx.length + 1) prefF
        have hRspec := ih (k + 1) (by omega) (ctx ++ [left.2]) prefF
        simp only [hcl] at hRspec
        let res := exactResolvent right.2 left.2 kv
        let stepRes : ABSRWResStep n :=
          .resolve kv (ctx.length + 1) ctx.length (List.range ctx.length)
        let cfg2 := ctx ++ [left.2] ++ [right.2]
        have hpref : (List.range ctx.length).map (fun j => cfg2.getD j []) = ctx := by
          dsimp only [cfg2]
          rw [List.append_assoc]
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.length_map, List.length_range] at hj1
            simp only [List.getElem_map, List.getElem_range]
            rw [bbGetD_append_left ctx _ hj1 [], bbGetD_eq_getElem ctx hj1 []]
        have hlen2 : cfg2.length = ctx.length + 2 := by simp [cfg2]
        have hiR : ctx.length + 1 < cfg2.length := by omega
        have hiL : ctx.length < cfg2.length := by omega
        have hgR_d : cfg2.getD (ctx.length + 1) [] = right.2 := by
          simpa only [cfg2, ← hcl] using bbGetD_append_self (ctx ++ [left.2]) right.2 [] []
        have hgL_d : cfg2.getD ctx.length [] = left.2 := by
          dsimp only [cfg2]
          rw [bbGetD_append_left (ctx ++ [left.2]) [right.2] (by simp) [], bbGetD_append_self]
        have hgR : cfg2[ctx.length + 1]'hiR = right.2 :=
          (bbGetD_eq_getElem cfg2 hiR []).symm.trans hgR_d
        have hgL : cfg2[ctx.length]'hiL = left.2 :=
          (bbGetD_eq_getElem cfg2 hiL []).symm.trans hgL_d
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [absrwResValid_append, absrwResValid_append, absrwResRun_append,
            hLspec.2.1, hRspec.2.1]
          refine ⟨⟨hLspec.1, hRspec.1⟩, ?_, trivial⟩
          dsimp only [stepRes, ABSRWResStep.isValid]
          refine ⟨hiR, hiL, by rw [hgR]; exact hmemR, by rw [hgL]; exact hmemL,
            List.nodup_range, fun j hj => by rw [List.mem_range] at hj; simp; omega⟩
        · rw [absrwResRun_append, absrwResRun_append, hLspec.2.1, hRspec.2.1]
          dsimp only [absrwResRun, stepRes, ABSRWResStep.next]
          change (List.range ctx.length).map (fun j => cfg2.getD j []) ++
            [exactResolvent (cfg2.getD (ctx.length + 1) []) (cfg2.getD ctx.length []) kv] = _
          rw [hpref, hgR_d, hgL_d]
        · intro l hl
          rcases (mem_exactResolvent right.2 left.2 kv l).mp hl with ⟨hlR, hneR⟩ | ⟨hlL, hneL⟩
          · obtain ⟨hlt, hsgn⟩ := hRspec.2.2.1 l hlR
            have hnev : l.var ≠ kv := by
              intro heq
              apply hneR
              cases l with
              | mk v s =>
                  dsimp only at heq hsgn; subst heq
                  simp only [prefF, ↓reduceIte, Bool.not_false] at hsgn; subst hsgn; rfl
            have hne_val : l.var.val ≠ k := fun hv => hnev (Fin.ext hv)
            exact ⟨by omega, by simpa only [prefF, hnev, ↓reduceIte] using hsgn⟩
          · obtain ⟨hlt, hsgn⟩ := hLspec.2.2.1 l hlL
            have hnev : l.var ≠ kv := by
              intro heq
              apply hneL
              cases l with
              | mk v s =>
                  dsimp only at heq hsgn; subst heq
                  simp only [prefT, ↓reduceIte, Bool.not_true] at hsgn; subst hsgn; rfl
            have hne_val : l.var.val ≠ k := fun hv => hnev (Fin.ext hv)
            exact ⟨by omega, by simpa only [prefT, hnev, ↓reduceIte] using hsgn⟩
        · intro m hm
          rcases mem_absrwResTrace_append _ _ _ hm with hLR | hLast
          · rcases mem_absrwResTrace_append _ _ _ hLR with hL | hR
            · have := hLspec.2.2.2 m hL; omega
            · rw [hLspec.2.1] at hR
              have := hRspec.2.2.2 m hR; omega
          · rw [absrwResRun_append, hLspec.2.1, hRspec.2.1] at hLast
            rcases List.mem_cons.mp hLast with rfl | hEnd
            · simp only [List.length_append, List.length_singleton]; omega
            · obtain rfl := List.mem_singleton.mp hEnd
              dsimp only [stepRes, ABSRWResStep.next]
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_singleton]
              omega
      · have hcl : (ctx ++ [left.2]).length = ctx.length + 1 := by simp
        let right := universalTreeSearchData cnf huns rem (k + 1) (by omega) (ctx.length + 1) prefF
        have hRspec := ih (k + 1) (by omega) (ctx ++ [left.2]) prefF
        simp only [hcl] at hRspec
        let stepEr : ABSRWResStep n :=
          .erase (List.range ctx.length ++ [ctx.length + 1])
        let cfg2 := ctx ++ [left.2] ++ [right.2]
        have hpref : (List.range ctx.length).map (fun j => cfg2.getD j []) = ctx := by
          dsimp only [cfg2]
          rw [List.append_assoc]
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.length_map, List.length_range] at hj1
            simp only [List.getElem_map, List.getElem_range]
            rw [bbGetD_append_left ctx _ hj1 [], bbGetD_eq_getElem ctx hj1 []]
        have hgR_d : cfg2.getD (ctx.length + 1) [] = right.2 := by
          simpa only [cfg2, ← hcl] using bbGetD_append_self (ctx ++ [left.2]) right.2 [] []
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [absrwResValid_append, absrwResValid_append, absrwResRun_append,
            hLspec.2.1, hRspec.2.1]
          refine ⟨⟨hLspec.1, hRspec.1⟩, ?_, trivial⟩
          dsimp only [stepEr, ABSRWResStep.isValid]
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨List.nodup_range, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
            subst heq; obtain rfl := List.mem_singleton.mp hy
            rw [List.mem_range] at hx; omega
          · intro j hj
            simp only [List.length_append, List.length_singleton]
            rcases List.mem_append.mp hj with h1 | h2
            · rw [List.mem_range] at h1; omega
            · obtain rfl := List.mem_singleton.mp h2; omega
        · rw [absrwResRun_append, absrwResRun_append, hLspec.2.1, hRspec.2.1]
          dsimp only [absrwResRun, stepEr, ABSRWResStep.next]
          rw [List.map_append, List.map_singleton]
          change (List.range ctx.length).map (fun j => cfg2.getD j []) ++
            [cfg2.getD (ctx.length + 1) []] = _
          rw [hpref, hgR_d]
        · intro l hl
          obtain ⟨hlt, hsgn⟩ := hRspec.2.2.1 l hl
          have hnev : l.var ≠ kv := by
            intro heq
            apply hmemR
            have hleq : l = ⟨kv, true⟩ := by
              cases l with
              | mk v s =>
                  dsimp only at heq hsgn; subst heq
                  simp only [prefF, ↓reduceIte, Bool.not_false] at hsgn; subst hsgn; rfl
            exact hleq ▸ hl
          have hne_val : l.var.val ≠ k := fun hv => hnev (Fin.ext hv)
          exact ⟨by omega, by simpa only [prefF, hnev, ↓reduceIte] using hsgn⟩
        · intro m hm
          rcases mem_absrwResTrace_append _ _ _ hm with hLR | hLast
          · rcases mem_absrwResTrace_append _ _ _ hLR with hL | hR
            · have := hLspec.2.2.2 m hL; omega
            · rw [hLspec.2.1] at hR
              have := hRspec.2.2.2 m hR; omega
          · rw [absrwResRun_append, hLspec.2.1, hRspec.2.1] at hLast
            rcases List.mem_cons.mp hLast with rfl | hEnd
            · simp only [List.length_append, List.length_singleton]; omega
            · obtain rfl := List.mem_singleton.mp hEnd
              dsimp only [stepEr, ABSRWResStep.next]
              simp only [List.length_map, List.length_append, List.length_range,
                List.length_singleton]
              omega
      · refine ⟨hLspec.1, hLspec.2.1, ?_, fun m hm => ?_⟩
        · intro l hl
          obtain ⟨hlt, hsgn⟩ := hLspec.2.2.1 l hl
          have hnev : l.var ≠ kv := by
            intro heq
            apply hmemL
            have hleq : l = ⟨kv, false⟩ := by
              cases l with
              | mk v s =>
                  dsimp only at heq hsgn; subst heq
                  simp only [prefT, ↓reduceIte, Bool.not_true] at hsgn; subst hsgn; rfl
            exact hleq ▸ hl
          have hne_val : l.var.val ≠ k := fun hv => hnev (Fin.ext hv)
          exact ⟨by omega, by simpa only [prefT, hnev, ↓reduceIte] using hsgn⟩
        · have := hLspec.2.2.2 m hm; omega

/-- **Exact Universal `n + 1` Resolution Clause-Space Upper Bound (ABSRW 2002 / ET 2001,
choice-free `[propext, Quot.sound]`):** every unsatisfiable `n`-variable CNF admits a
weakening-free simultaneous-erasure `ABSRWResProof cnf` with **`clauseSpace ≤ n + 1`**. -/
def absrwRes_universal_clauseSpace_ub {n : Nat} {cnf : CNF n} (huns : cnf.Unsatisfiable) :
    { π : ABSRWResProof cnf // π.clauseSpace ≤ n + 1 } := by
  let p := universalTreeSearchData cnf huns n 0 (Nat.zero_add n) 0 (fun _ => false)
  have hsp := universalTreeSearch_spec cnf huns n 0 (Nat.zero_add n) [] (fun _ => false)
  change absrwResValid cnf [] p.1 ∧ absrwResRun [] p.1 = [] ++ [p.2] ∧
      (∀ l ∈ p.2, l.var.val < 0 ∧ l.sign = !false) ∧
      (∀ m ∈ absrwResTrace [] p.1, m.length ≤ [].length + n + 1) at hsp
  have hnil : p.2 = [] := by
    cases h : p.2 with
    | nil => rfl
    | cons l ls =>
        have hlt := (hsp.2.2.1 l (h ▸ List.mem_cons_self)).1
        exact absurd hlt (Nat.not_lt_zero _)
  let π : ABSRWResProof cnf :=
    { steps := p.1
      valid := hsp.1
      derives_nil := by rw [hsp.2.1, hnil]; exact List.mem_singleton.mpr rfl }
  refine ⟨π, absrwTraceClauseSpace_le [] π.steps (fun m hm => ?_)⟩
  have hlen := hsp.2.2.2 m hm
  simp only [List.length_nil, Nat.zero_add] at hlen
  exact le_trans (cfgResClauseSpace_le_length m) hlen

/-- Exact depth of a `TreeResTree`: leaves have depth `0`, resolution nodes `1 + max`. -/
def treeResDepth {n : Nat} : TreeResTree n → Nat
  | .leaf _ => 0
  | .resolve _ _ l r => 1 + max (treeResDepth l) (treeResDepth r)

/-- Strahler rank of a `TreeResTree` never exceeds `treeResDepth t + 1`. -/
theorem strahlerRank_treeResToBinTree_le_depth_add_one {n : Nat} :
    ∀ t : TreeResTree n, strahlerRank (treeResToBinTree t) ≤ treeResDepth t + 1
  | .leaf _ => le_refl 1
  | .resolve _ _ l r => by
      have h1 := strahlerRank_treeResToBinTree_le_depth_add_one l
      have h2 := strahlerRank_treeResToBinTree_le_depth_add_one r
      dsimp only [treeResToBinTree, strahlerRank, treeResDepth]
      split_ifs <;> omega

/-- Tree-Resolution clause space in `ResSpaceProof` is bounded by `treeResDepth + 2` (and by
`Nat.log2 leaves + 2`). -/
def treeRes_resSpace_le_depth_add_two {n : Nat} {cnf : CNF n} (π : TreeResProof cnf) :
    { b : ResSpaceProof cnf //
      resClauseSpace b ≤ treeResDepth π.tree + 2 ∧
      resClauseSpace b ≤ Nat.log2 π.tree.leaves + 2 } := by
  let s := treeRes_space_le_log_size π
  exact ⟨s.1,
    le_trans s.2.1 (Nat.add_le_add_right (strahlerRank_treeResToBinTree_le_depth_add_one π.tree) 1),
    s.2.2.1⟩

/-- Direct Strahler scheduling of any `TreeResTree` into simultaneous-erasure `ABSRWResProof`
using **exact** `strahlerRank` clauses (matching `depth + 1` with zero `+1` slack!). -/
private def scheduleTreeResABSRW {n : Nat} (cnf : CNF n) :
    (t : TreeResTree n) → t.isValid cnf = true → (ctx : List (Clause n)) →
    { ss : List (ABSRWResStep n) //
      absrwResValid cnf ctx ss ∧
      absrwResRun ctx ss = ctx ++ [t.rootClause] ∧
      (∀ m ∈ absrwResTrace ctx ss,
        m.length ≤ ctx.length + strahlerRank (treeResToBinTree t)) }
  | .leaf c, hv, ctx => by
      have hc : c ∈ cnf := of_decide_eq_true hv
      refine ⟨[.download c (List.range ctx.length)],
        ⟨⟨hc, List.nodup_range, fun _ h => List.mem_range.mp h⟩, trivial⟩, ?_, ?_⟩
      · dsimp only [absrwResRun, ABSRWResStep.next]; rw [map_range_getD_self]; rfl
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm2
        · dsimp only [treeResToBinTree, strahlerRank]; omega
        · obtain rfl := List.mem_singleton.mp hm2
          dsimp only [ABSRWResStep.next, treeResToBinTree, strahlerRank]
          rw [map_range_getD_self, List.length_append, List.length_singleton]
  | .resolve v c l r, hv, ctx => by
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, hLpiv⟩, hRpiv⟩, hLsub⟩, hRsub⟩ := hv
      let rl := strahlerRank (treeResToBinTree l)
      let rr := strahlerRank (treeResToBinTree r)
      have hposL : 1 ≤ rl := strahlerRank_pos _
      have hposR : 1 ≤ rr := strahlerRank_pos _
      have hrk : strahlerRank (treeResToBinTree (.resolve v c l r)) =
          if rl = rr then rl + 1 else max rl rr := rfl
      -- Build a helper that schedules child `a` first then `b`, then resolves and weakens to `c`.
      have hcomb : ∀ (swap : Bool),
          (if swap then rr + 1 else rl + 1) ≤ (if rl = rr then rl + 1 else max rl rr) ∨
          (if swap then rl else rr) < (if rl = rr then rl + 1 else max rl rr) := by
        intro swap; cases swap <;> split_ifs <;> omega
      if hge : rr ≤ rl then
        -- Schedule `l` first (higher or equal rank), then `r` with `l.rootClause` held.
        let sl := scheduleTreeResABSRW cnf l hlv ctx
        let sr := scheduleTreeResABSRW cnf r hrv (ctx ++ [l.rootClause])
        let res0 := exactResolvent l.rootClause r.rootClause v
        let step1 : ABSRWResStep n :=
          .resolve v ctx.length (ctx.length + 1) (List.range ctx.length)
        let step2 : ABSRWResStep n :=
          .weaken ctx.length c (List.range ctx.length)
        refine ⟨sl.1 ++ sr.1 ++ [step1, step2], ?_, ?_, ?_⟩
        · rw [absrwResValid_append, absrwResValid_append, absrwResRun_append,
            sl.2.2.1, sr.2.2.1]
          let cfg2 := ctx ++ [l.rootClause] ++ [r.rootClause]
          have hcl : (ctx ++ [l.rootClause]).length = ctx.length + 1 := by simp
          have hiL : ctx.length < cfg2.length := by simp [cfg2]
          have hiR : ctx.length + 1 < cfg2.length := by simp [cfg2]
          have hgL : cfg2[ctx.length]'hiL = l.rootClause := by
            rw [← bbGetD_eq_getElem cfg2 hiL []]
            dsimp only [cfg2]
            rw [bbGetD_append_left (ctx ++ [l.rootClause]) [r.rootClause] (by simp) [],
              bbGetD_append_self]
          have hgR : cfg2[ctx.length + 1]'hiR = r.rootClause := by
            rw [← bbGetD_eq_getElem cfg2 hiR []]
            simpa only [cfg2, ← hcl] using
              bbGetD_append_self (ctx ++ [l.rootClause]) r.rootClause [] []
          have hpref : (List.range ctx.length).map (fun j => cfg2.getD j []) = ctx := by
            dsimp only [cfg2]
            rw [List.append_assoc]
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              simp only [List.length_map, List.length_range] at hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [bbGetD_append_left ctx _ hj1 [], bbGetD_eq_getElem ctx hj1 []]
          have hnext1 : step1.next cfg2 = ctx ++ [res0] := by
            dsimp only [step1, ABSRWResStep.next, res0]
            rw [hpref, bbGetD_eq_getElem cfg2 hiL [], bbGetD_eq_getElem cfg2 hiR [], hgL, hgR]
          refine ⟨⟨sl.2.1, sr.2.1⟩, ?_, ?_, trivial⟩
          · dsimp only [step1, ABSRWResStep.isValid]
            exact ⟨hiL, hiR, by rw [hgL]; exact hLpiv, by rw [hgR]; exact hRpiv, List.nodup_range,
              fun j hj => by rw [List.mem_range] at hj; simp [cfg2]; omega⟩
          · rw [hnext1]
            dsimp only [step2, ABSRWResStep.isValid]
            let cfg3 := ctx ++ [res0]
            have hidx : ctx.length < cfg3.length := by simp [cfg3]
            have hget0 : cfg3[ctx.length]'hidx = res0 := by
              rw [← bbGetD_eq_getElem cfg3 hidx []]
              exact bbGetD_append_self ctx res0 [] []
            refine ⟨hidx, ?_, List.nodup_range,
              fun j hj => by rw [List.mem_range] at hj; simp [cfg3]; omega⟩
            rw [hget0]
            intro lt hlt
            rcases (mem_exactResolvent l.rootClause r.rootClause v lt).mp hlt with ⟨h1, hne⟩ | ⟨h2, hne⟩
            · exact (hLsub lt h1).resolve_left hne
            · exact (hRsub lt h2).resolve_left hne
        · rw [absrwResRun_append, absrwResRun_append, sl.2.2.1, sr.2.2.1]
          have hpref : (List.range ctx.length).map
              (fun j => (ctx ++ [l.rootClause] ++ [r.rootClause]).getD j []) = ctx := by
            rw [List.append_assoc]
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              simp only [List.length_map, List.length_range] at hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [bbGetD_append_left ctx _ hj1 [], bbGetD_eq_getElem ctx hj1 []]
          have hpref2 : ∀ x : Clause n, (List.range ctx.length).map
              (fun j => (ctx ++ [x]).getD j []) = ctx := by
            intro x
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              simp only [List.length_map, List.length_range] at hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [bbGetD_append_left ctx [x] hj1 [], bbGetD_eq_getElem ctx hj1 []]
          dsimp only [absrwResRun, step1, step2, ABSRWResStep.next]
          rw [hpref, hpref2]; rfl
        · intro m hm
          rw [hrk]
          rcases mem_absrwResTrace_append _ _ _ hm with hLR | hTail
          · rcases mem_absrwResTrace_append _ _ _ hLR with hL | hR
            · have := sl.2.2.2 m hL; split_ifs <;> omega
            · rw [sl.2.2.1] at hR
              have := sr.2.2.2 m hR
              simp only [List.length_append, List.length_singleton] at this
              split_ifs <;> omega
          · rw [absrwResRun_append, sl.2.2.1, sr.2.2.1] at hTail
            rcases List.mem_cons.mp hTail with rfl | hT2
            · simp only [List.length_append, List.length_singleton]
              split_ifs <;> omega
            · rcases List.mem_cons.mp hT2 with rfl | hT3
              · dsimp only [step1, ABSRWResStep.next]
                simp only [List.length_append, List.length_map, List.length_range,
                  List.length_singleton]
                split_ifs <;> omega
              · obtain rfl := List.mem_singleton.mp hT3
                dsimp only [step2, ABSRWResStep.next]
                simp only [List.length_append, List.length_map, List.length_range,
                  List.length_singleton]
                split_ifs <;> omega
      else
        -- Schedule `r` first (strictly higher rank), then `l` with `r.rootClause` held.
        let sr := scheduleTreeResABSRW cnf r hrv ctx
        let sl := scheduleTreeResABSRW cnf l hlv (ctx ++ [r.rootClause])
        let res0 := exactResolvent l.rootClause r.rootClause v
        let step1 : ABSRWResStep n :=
          .resolve v (ctx.length + 1) ctx.length (List.range ctx.length)
        let step2 : ABSRWResStep n :=
          .weaken ctx.length c (List.range ctx.length)
        refine ⟨sr.1 ++ sl.1 ++ [step1, step2], ?_, ?_, ?_⟩
        · rw [absrwResValid_append, absrwResValid_append, absrwResRun_append,
            sr.2.2.1, sl.2.2.1]
          let cfg2 := ctx ++ [r.rootClause] ++ [l.rootClause]
          have hcl : (ctx ++ [r.rootClause]).length = ctx.length + 1 := by simp
          have hiR : ctx.length < cfg2.length := by simp [cfg2]
          have hiL : ctx.length + 1 < cfg2.length := by simp [cfg2]
          have hgR : cfg2[ctx.length]'hiR = r.rootClause := by
            rw [← bbGetD_eq_getElem cfg2 hiR []]
            dsimp only [cfg2]
            rw [bbGetD_append_left (ctx ++ [r.rootClause]) [l.rootClause] (by simp) [],
              bbGetD_append_self]
          have hgL : cfg2[ctx.length + 1]'hiL = l.rootClause := by
            rw [← bbGetD_eq_getElem cfg2 hiL []]
            simpa only [cfg2, ← hcl] using
              bbGetD_append_self (ctx ++ [r.rootClause]) l.rootClause [] []
          have hpref : (List.range ctx.length).map (fun j => cfg2.getD j []) = ctx := by
            dsimp only [cfg2]
            rw [List.append_assoc]
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              simp only [List.length_map, List.length_range] at hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [bbGetD_append_left ctx _ hj1 [], bbGetD_eq_getElem ctx hj1 []]
          have hnext1 : step1.next cfg2 = ctx ++ [res0] := by
            dsimp only [step1, ABSRWResStep.next, res0]
            rw [hpref, bbGetD_eq_getElem cfg2 hiL [], bbGetD_eq_getElem cfg2 hiR [], hgL, hgR]
          refine ⟨⟨sr.2.1, sl.2.1⟩, ?_, ?_, trivial⟩
          · dsimp only [step1, ABSRWResStep.isValid]
            exact ⟨hiL, hiR, by rw [hgL]; exact hLpiv, by rw [hgR]; exact hRpiv, List.nodup_range,
              fun j hj => by rw [List.mem_range] at hj; simp [cfg2]; omega⟩
          · rw [hnext1]
            dsimp only [step2, ABSRWResStep.isValid]
            let cfg3 := ctx ++ [res0]
            have hidx : ctx.length < cfg3.length := by simp [cfg3]
            have hget0 : cfg3[ctx.length]'hidx = res0 := by
              rw [← bbGetD_eq_getElem cfg3 hidx []]
              exact bbGetD_append_self ctx res0 [] []
            refine ⟨hidx, ?_, List.nodup_range,
              fun j hj => by rw [List.mem_range] at hj; simp [cfg3]; omega⟩
            rw [hget0]
            intro lt hlt
            rcases (mem_exactResolvent l.rootClause r.rootClause v lt).mp hlt with ⟨h1, hne⟩ | ⟨h2, hne⟩
            · exact (hLsub lt h1).resolve_left hne
            · exact (hRsub lt h2).resolve_left hne
        · rw [absrwResRun_append, absrwResRun_append, sr.2.2.1, sl.2.2.1]
          have hpref : (List.range ctx.length).map
              (fun j => (ctx ++ [r.rootClause] ++ [l.rootClause]).getD j []) = ctx := by
            rw [List.append_assoc]
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              simp only [List.length_map, List.length_range] at hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [bbGetD_append_left ctx _ hj1 [], bbGetD_eq_getElem ctx hj1 []]
          have hpref2 : ∀ x : Clause n, (List.range ctx.length).map
              (fun j => (ctx ++ [x]).getD j []) = ctx := by
            intro x
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              simp only [List.length_map, List.length_range] at hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [bbGetD_append_left ctx [x] hj1 [], bbGetD_eq_getElem ctx hj1 []]
          dsimp only [absrwResRun, step1, step2, ABSRWResStep.next]
          rw [hpref, hpref2]; rfl
        · intro m hm
          rw [hrk]
          rcases mem_absrwResTrace_append _ _ _ hm with hRL | hTail
          · rcases mem_absrwResTrace_append _ _ _ hRL with hR | hL
            · have := sr.2.2.2 m hR; split_ifs <;> omega
            · rw [sr.2.2.1] at hL
              have := sl.2.2.2 m hL
              simp only [List.length_append, List.length_singleton] at this
              split_ifs <;> omega
          · rw [absrwResRun_append, sr.2.2.1, sl.2.2.1] at hTail
            rcases List.mem_cons.mp hTail with rfl | hT2
            · simp only [List.length_append, List.length_singleton]
              split_ifs <;> omega
            · rcases List.mem_cons.mp hT2 with rfl | hT3
              · dsimp only [step1, ABSRWResStep.next]
                simp only [List.length_append, List.length_map, List.length_range,
                  List.length_singleton]
                split_ifs <;> omega
              · obtain rfl := List.mem_singleton.mp hT3
                dsimp only [step2, ABSRWResStep.next]
                simp only [List.length_append, List.length_map, List.length_range,
                  List.length_singleton]
                split_ifs <;> omega

/-- **Exact Strahler & Depth Tree-Resolution Space Upper Bound (`treeRes_absrwSpace_le_strahler`,
choice-free):** every `TreeResProof cnf` schedules into an `ABSRWResProof cnf` with
`clauseSpace ≤ strahlerRank (treeResToBinTree π.tree) ≤ treeResDepth π.tree + 1` and
`clauseSpace ≤ Nat.log2 π.tree.leaves + 1`. -/
def treeRes_absrwSpace_le_strahler {n : Nat} {cnf : CNF n} (π : TreeResProof cnf) :
    { b : ABSRWResProof cnf //
      b.clauseSpace ≤ strahlerRank (treeResToBinTree π.tree) ∧
      b.clauseSpace ≤ treeResDepth π.tree + 1 ∧
      b.clauseSpace ≤ Nat.log2 π.tree.leaves + 1 } := by
  let s := scheduleTreeResABSRW cnf π.tree π.valid []
  let b : ABSRWResProof cnf :=
    { steps := s.1
      valid := s.2.1
      derives_nil := by rw [s.2.2.1, π.root_nil]; exact List.mem_singleton.mpr rfl }
  have hstr : b.clauseSpace ≤ strahlerRank (treeResToBinTree π.tree) := by
    apply absrwTraceClauseSpace_le
    intro m hm
    have hlen := s.2.2.2 m hm
    simp only [List.length_nil, Nat.zero_add] at hlen
    exact le_trans (cfgResClauseSpace_le_length m) hlen
  have hlog : strahlerRank (treeResToBinTree π.tree) ≤ Nat.log2 π.tree.leaves + 1 := by
    have hcnt := (treeResToBinTree_counts π.tree).1
    rw [← hcnt]
    exact strahlerRank_le_log2_leaves (treeResToBinTree π.tree)
  exact ⟨b, hstr, le_trans hstr (strahlerRank_treeResToBinTree_le_depth_add_one π.tree),
    le_trans hstr hlog⟩

/-! ## Section 3: Standard Blackboard Polynomial Calculus (`PC` Without Twin Variables) -/

/-- Standard Polynomial Calculus (`PC`) falsity encoding of a literal over `Fin n` (without twin
variables): `x_v` encodes as `1 - X v` and `¬x_v` encodes as `X v`. -/
noncomputable def pcLitPoly (F : Type) [CommRing F] {n : Nat} (l : Lit n) :
    MvPolynomial (Fin n) F :=
  if l.sign then 1 - MvPolynomial.X l.var else MvPolynomial.X l.var

/-- Standard Polynomial Calculus (`PC`) falsity encoding of a CNF clause `c` over `Fin n`:
`∏_{l ∈ c} (if l.sign then 1 - X l.var else X l.var)`. -/
noncomputable def pcClausePoly (F : Type) [CommRing F] {n : Nat} (c : Clause n) :
    MvPolynomial (Fin n) F :=
  (c.map (pcLitPoly F)).prod

/-- Boolean evaluation map `a : Assignment n` into a commutative ring `F`. -/
def pcBoolAssign (F : Type) [CommRing F] {n : Nat} (a : Assignment n) : Fin n → F :=
  fun v => if a v then 1 else 0

/-- Evaluating `pcLitPoly F l` on `pcBoolAssign F a` yields `0` if `l.eval a` else `1`. -/
theorem eval_pcLitPoly {F : Type} [CommRing F] {n : Nat} (l : Lit n) (a : Assignment n) :
    MvPolynomial.eval (pcBoolAssign F a) (pcLitPoly F l) = if l.eval a then 0 else 1 := by
  cases l with
  | mk v s =>
      dsimp only [pcLitPoly, pcBoolAssign, Lit.eval]
      cases s <;> by_cases h : a v = true <;> simp [pcBoolAssign, h]

/-- Evaluating `pcClausePoly F c` on `pcBoolAssign F a` yields `0` if `c.eval a` else `1`. -/
theorem eval_pcClausePoly {F : Type} [CommRing F] {n : Nat} (c : Clause n) (a : Assignment n) :
    MvPolynomial.eval (pcBoolAssign F a) (pcClausePoly F c) = if Clause.eval c a then 0 else 1 := by
  dsimp only [pcClausePoly]
  induction c with
  | nil => simp [Clause.eval]
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, eval_pcLitPoly, ih, Clause.eval_cons]
      by_cases h1 : l.eval a = true <;> by_cases h2 : Clause.eval ls a = true <;> simp [h1, h2]

/-- A clause `c` is *clean* if no propositional variable appears twice in `c`. -/
def clauseIsClean {n : Nat} (c : Clause n) : Prop :=
  (c.map Lit.var).Nodup

/-- Number of positive literals in a clause `c`. -/
def clausePosCount {n : Nat} (c : Clause n) : Nat :=
  (c.filter (fun l => l.sign)).length

private theorem support_X_mul_eq {F : Type} [Field F] {m : Nat} (v : Fin m)
    (p : MvPolynomial (Fin m) F) :
    (MvPolynomial.X v * p).support =
      p.support.image (fun e => e + Finsupp.single v 1) := by
  classical
  ext e
  simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
  have hX : (MvPolynomial.X v : MvPolynomial (Fin m) F) =
      MvPolynomial.monomial (Finsupp.single v 1) 1 := rfl
  rw [hX, MvPolynomial.coeff_monomial_mul']
  constructor
  · intro hne
    split_ifs at hne with hle
    · refine ⟨e - Finsupp.single v 1, ?_, ?_⟩
      · intro h0; rw [h0, mul_zero] at hne; exact hne rfl
      · exact tsub_add_cancel_of_le hle
    · exact absurd rfl hne
  · rintro ⟨e', he', rfl⟩
    have hle : Finsupp.single v 1 ≤ e' + Finsupp.single v 1 := le_add_self
    have hsub : e' + Finsupp.single v 1 - Finsupp.single v 1 = e' := add_tsub_cancel_right e' _
    simp [hle, hsub, he']

private theorem coeff_sub_eq {F : Type} [CommRing F] {m : Nat}
    (e : Fin m →₀ Nat) (p q : MvPolynomial (Fin m) F) :
    (p - q).coeff e = p.coeff e - q.coeff e := by
  have h := congrArg (fun r : MvPolynomial (Fin m) F => r.coeff e) (sub_add_cancel p q)
  rw [AddMonoidAlgebra.coeff_add] at h
  exact eq_sub_of_add_eq h

private theorem support_sub_subset {F : Type} [CommRing F] {m : Nat}
    (p q : MvPolynomial (Fin m) F) :
    (p - q).support ⊆ p.support ∪ q.support := by
  classical
  intro e he
  rw [MvPolynomial.mem_support_iff, coeff_sub_eq] at he
  rw [Finset.mem_union, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
  by_contra hboth
  simp only [not_or, Classical.not_not] at hboth
  rw [hboth.1, hboth.2, sub_self] at he
  exact he rfl

private theorem support_C_mul_subset {F : Type} [CommRing F] {m : Nat}
    (a : F) (p : MvPolynomial (Fin m) F) :
    (MvPolynomial.C a * p).support ⊆ p.support := by
  intro e he
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at he
  rw [MvPolynomial.mem_support_iff]
  intro h0; rw [h0, mul_zero] at he; exact he rfl

/-- Support cardinality of `pcClausePoly F c` for any clean clause `c` over any nontrivial field
`[Field F]` is **exact** `2 ^ clausePosCount c`. -/
theorem card_support_pcClausePoly_of_clean {F : Type} [Field F] {n : Nat}
    {c : Clause n} (hclean : clauseIsClean c) :
    (pcClausePoly F c).support.card = 2 ^ clausePosCount c := by
  classical
  have haux : ∀ (ls : List (Lit n)), (ls.map Lit.var).Nodup →
      (pcClausePoly F ls).support.card = 2 ^ clausePosCount ls ∧
      ∀ m ∈ (pcClausePoly F ls).support, ∀ v ∈ m.support, v ∈ ls.map Lit.var := by
    intro ls
    induction ls with
    | nil =>
        intro _
        refine ⟨by simp [pcClausePoly, clausePosCount], fun m hm v hv => ?_⟩
        rw [pcClausePoly, List.map_nil, List.prod_nil, MvPolynomial.support_one,
          Finset.mem_singleton] at hm
        subst hm
        simp at hv
    | cons l rest ih =>
        intro hnd
        simp only [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨hnot, hnd'⟩ := hnd
        obtain ⟨hcard, hvars⟩ := ih hnd'
        have hfresh : ∀ m ∈ (pcClausePoly F rest).support, m l.var = 0 := by
          intro m hm
          by_contra hne
          exact hnot (hvars m hm l.var (Finsupp.mem_support_iff.mpr hne))
        have hpc_cons : pcClausePoly F (l :: rest) = pcLitPoly F l * pcClausePoly F rest := by
          simp [pcClausePoly]
        rw [hpc_cons]
        cases hsgn : l.sign with
        | false =>
            have hlit : pcLitPoly F l = MvPolynomial.X l.var := by simp [pcLitPoly, hsgn]
            rw [hlit, support_X_mul_eq]
            have hinj : Function.Injective (fun m : Fin n →₀ Nat => m + Finsupp.single l.var 1) :=
              fun a b h => add_right_cancel h
            refine ⟨?_, ?_⟩
            · rw [Finset.card_image_of_injective _ hinj, hcard]
              simp [clausePosCount, hsgn]
            · intro m hm v hv
              obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
              rw [List.map_cons, List.mem_cons]
              by_cases hv' : v = l.var
              · exact Or.inl hv'
              · refine Or.inr (hvars m' hm' v ?_)
                have hne : (m' + Finsupp.single l.var 1 : Fin n →₀ Nat) v ≠ 0 :=
                  Finsupp.mem_support_iff.mp hv
                rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hv', add_zero] at hne
                exact Finsupp.mem_support_iff.mpr hne
        | true =>
            have hlit : pcLitPoly F l = 1 - MvPolynomial.X l.var := by simp [pcLitPoly, hsgn]
            rw [hlit, sub_mul, one_mul]
            have hdisj : Disjoint (pcClausePoly F rest).support
                (MvPolynomial.X l.var * pcClausePoly F rest).support := by
              rw [support_X_mul_eq, Finset.disjoint_left]
              intro m hm1 hm2
              obtain ⟨m', _, rfl⟩ := Finset.mem_image.mp hm2
              have h0 := hfresh _ hm1
              simp at h0
            have hsupp : (pcClausePoly F rest - MvPolynomial.X l.var * pcClausePoly F rest).support =
                (pcClausePoly F rest).support ∪
                  (MvPolynomial.X l.var * pcClausePoly F rest).support := by
              ext m
              simp only [MvPolynomial.mem_support_iff, Finset.mem_union, coeff_sub_eq]
              constructor
              · intro hne
                by_contra hboth
                simp only [not_or, Classical.not_not] at hboth
                rw [hboth.1, hboth.2, sub_self] at hne
                exact hne rfl
              · rintro (h1 | h2)
                · have h20 : (MvPolynomial.X l.var * pcClausePoly F rest).coeff m = 0 := by
                    by_contra hc
                    exact Finset.disjoint_left.mp hdisj (MvPolynomial.mem_support_iff.mpr h1)
                      (MvPolynomial.mem_support_iff.mpr hc)
                  rw [h20, sub_zero]; exact h1
                · have h10 : (pcClausePoly F rest).coeff m = 0 := by
                    by_contra hc
                    exact Finset.disjoint_left.mp hdisj (MvPolynomial.mem_support_iff.mpr hc)
                      (MvPolynomial.mem_support_iff.mpr h2)
                  rw [h10, zero_sub]; exact neg_ne_zero.mpr h2
            rw [hsupp, Finset.card_union_of_disjoint hdisj, support_X_mul_eq]
            have hinj : Function.Injective (fun m : Fin n →₀ Nat => m + Finsupp.single l.var 1) :=
              fun a b h => add_right_cancel h
            rw [Finset.card_image_of_injective _ hinj, hcard]
            refine ⟨?_, ?_⟩
            · have hpc : clausePosCount (l :: rest) = clausePosCount rest + 1 := by
                simp [clausePosCount, hsgn]
              rw [hpc, Nat.pow_succ]; omega
            · intro m hm v hv
              rw [List.map_cons, List.mem_cons]
              rcases Finset.mem_union.mp hm with h1 | h2
              · exact Or.inr (hvars m h1 v hv)
              · obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp h2
                by_cases hv' : v = l.var
                · exact Or.inl hv'
                · refine Or.inr (hvars m' hm' v ?_)
                  have hne : (m' + Finsupp.single l.var 1 : Fin n →₀ Nat) v ≠ 0 :=
                    Finsupp.mem_support_iff.mp hv
                  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hv', add_zero] at hne
                  exact Finsupp.mem_support_iff.mpr hne
  exact (haux c hclean).1

/-- A single blackboard step in standard Polynomial Calculus (`PC`, without twin variables)
over field `F` and `n` variables `Fin n`. -/
inductive PCSpaceStep (F : Type) [CommRing F] (n : Nat) where
  | axiomClause (c : Clause n)
  | boolAxiom (v : Fin n)
  | linComb (a b : F) (i j : Nat)
  | mulVar (v : Fin n) (i : Nat)
  | erase (keep : List Nat)

/-- Next blackboard configuration for `PCSpaceStep`. -/
noncomputable def PCSpaceStep.next {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) :
    PCSpaceStep F n → List (MvPolynomial (Fin n) F)
  | .axiomClause c => cfg ++ [pcClausePoly F c]
  | .boolAxiom v => cfg ++ [MvPolynomial.X v ^ 2 - MvPolynomial.X v]
  | .linComb a b i j =>
      cfg ++ [MvPolynomial.C a * cfg.getD i 0 + MvPolynomial.C b * cfg.getD j 0]
  | .mulVar v i => cfg ++ [MvPolynomial.X v * cfg.getD i 0]
  | .erase keep => keep.map (fun k => cfg.getD k 0)

/-- Validity predicate for `PCSpaceStep` relative to `cnf` and `cfg`. -/
def PCSpaceStep.Valid {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (cfg : List (MvPolynomial (Fin n) F)) : PCSpaceStep F n → Prop
  | .axiomClause c => c ∈ cnf
  | .boolAxiom _ => True
  | .linComb _ _ i j => i < cfg.length ∧ j < cfg.length
  | .mulVar _ i => i < cfg.length
  | .erase keep => keep.Nodup ∧ ∀ k ∈ keep, k < cfg.length

/-- Execute a list of `PCSpaceStep` transitions from `cfg`. -/
noncomputable def pcSpaceRun {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) :
    List (PCSpaceStep F n) → List (MvPolynomial (Fin n) F)
  | [] => cfg
  | s :: ss => pcSpaceRun (s.next cfg) ss

/-- Configuration trace of a `PCSpaceStep` sequence. -/
noncomputable def pcSpaceTrace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) :
    List (PCSpaceStep F n) → List (List (MvPolynomial (Fin n) F))
  | [] => [cfg]
  | s :: ss => cfg :: pcSpaceTrace (s.next cfg) ss

/-- Sequential validity of a `PCSpaceStep` sequence. -/
def pcSpaceValid {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (cfg : List (MvPolynomial (Fin n) F)) : List (PCSpaceStep F n) → Prop
  | [] => True
  | s :: ss => s.Valid cnf cfg ∧ pcSpaceValid cnf (s.next cfg) ss

/-- Monomial space of a `PC` configuration: `∑_{p ∈ cfg} |supp(p)|`. -/
noncomputable def cfgPCMonomialSpace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) : Nat :=
  (cfg.map (fun p => p.support.card)).sum

/-- Term space of a `PC` configuration: `|⋃_{p ∈ cfg} supp(p)|`. -/
noncomputable def cfgPCTermSpace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) : Nat := by
  classical
  exact (cfg.foldl (fun (acc : Finset (Fin n →₀ Nat)) (p : MvPolynomial (Fin n) F) =>
    acc ∪ p.support) ∅).card

/-- Line space of a `PC` configuration: number of polynomials on the blackboard. -/
def cfgPCLineSpace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) : Nat :=
  cfg.length

/-- Term space never exceeds monomial space for any `PC` configuration. -/
theorem cfgPCTermSpace_le_cfgPCMonomialSpace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) :
    cfgPCTermSpace cfg ≤ cfgPCMonomialSpace cfg := by
  classical
  have haux : ∀ (ps : List (MvPolynomial (Fin n) F)) (acc : Finset (Fin n →₀ Nat)),
      (ps.foldl (fun s p => s ∪ p.support) acc).card ≤
        acc.card + (ps.map (fun p => p.support.card)).sum := by
    intro ps
    induction ps with
    | nil => intro acc; simp
    | cons p ps ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have h1 := ih (acc ∪ p.support)
        have h2 : (acc ∪ p.support).card ≤ acc.card + p.support.card := Finset.card_union_le _ _
        omega
  simpa only [cfgPCTermSpace, cfgPCMonomialSpace, Finset.card_empty, Nat.zero_add] using
    haux cfg ∅

/-- A blackboard `PC_F` refutation of `cnf` (without twin variables). -/
structure PCSpaceProof (F : Type) [Field F] {n : Nat} (cnf : CNF n) where
  steps : List (PCSpaceStep F n)
  valid : pcSpaceValid cnf [] steps
  derives_one : (1 : MvPolynomial (Fin n) F) ∈ pcSpaceRun [] steps

/-- Peak monomial space of a `PCSpaceProof`. -/
noncomputable def pcMonomialSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCSpaceProof F cnf) : Nat :=
  (pcSpaceTrace [] π.steps).foldl (fun acc m => max acc (cfgPCMonomialSpace m)) 0

/-- Peak term space of a `PCSpaceProof`. -/
noncomputable def pcTermSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCSpaceProof F cnf) : Nat :=
  (pcSpaceTrace [] π.steps).foldl (fun acc m => max acc (cfgPCTermSpace m)) 0

/-- Peak line space of a `PCSpaceProof`. -/
noncomputable def pcLineSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCSpaceProof F cnf) : Nat :=
  (pcSpaceTrace [] π.steps).foldl (fun acc m => max acc (cfgPCLineSpace m)) 0

/-- Every configuration in the trace of `π` has monomial space `≤ pcMonomialSpace π`. -/
theorem cfgPCMonomialSpace_le_pcMonomialSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCSpaceProof F cnf) {m : List (MvPolynomial (Fin n) F)}
    (hm : m ∈ pcSpaceTrace [] π.steps) :
    cfgPCMonomialSpace m ≤ pcMonomialSpace π :=
  mem_le_foldl_max_aux cfgPCMonomialSpace hm 0

/-- Term space is always bounded above by monomial space in `PC_F`. -/
theorem pcTermSpace_le_pcMonomialSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCSpaceProof F cnf) :
    pcTermSpace π ≤ pcMonomialSpace π := by
  apply foldl_max_le_all
  · exact Nat.zero_le _
  · intro m hm
    exact le_trans (cfgPCTermSpace_le_cfgPCMonomialSpace m)
      (cfgPCMonomialSpace_le_pcMonomialSpace π hm)

/-- Soundness of `PCSpaceProof`: every `PC_F`-refutable CNF is unsatisfiable over every `[Field F]`. -/
theorem pcSpace_sound {F : Type} [Field F] {n : Nat} {cnf : CNF n} (π : PCSpaceProof F cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hstep : ∀ {cfg : List (MvPolynomial (Fin n) F)} {s : PCSpaceStep F n},
          s.Valid cnf cfg →
          (∀ p ∈ cfg, MvPolynomial.eval (pcBoolAssign F a) p = 0) →
          ∀ p ∈ s.next cfg, MvPolynomial.eval (pcBoolAssign F a) p = 0 := by
        intro cfg s hv hcfg p hp
        cases s with
        | axiomClause c =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact hcfg p h1
            · obtain rfl := List.mem_singleton.mp h2
              rw [eval_pcClausePoly, (CNF.eval_eq_true_iff cnf a).mp ha c hv]; simp
        | boolAxiom v =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact hcfg p h1
            · obtain rfl := List.mem_singleton.mp h2
              simp only [map_sub, map_pow, MvPolynomial.eval_X, pcBoolAssign]
              cases a v <;> simp
        | linComb α β i j =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact hcfg p h1
            · obtain rfl := List.mem_singleton.mp h2
              rw [bbGetD_eq_getElem cfg hv.1 0, bbGetD_eq_getElem cfg hv.2 0]
              simp [hcfg _ (List.getElem_mem hv.1), hcfg _ (List.getElem_mem hv.2)]
        | mulVar v i =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact hcfg p h1
            · obtain rfl := List.mem_singleton.mp h2
              rw [bbGetD_eq_getElem cfg hv 0]
              simp [hcfg _ (List.getElem_mem hv)]
        | erase keep =>
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
            rw [bbGetD_eq_getElem cfg (hv.2 k hk) 0]
            exact hcfg _ (List.getElem_mem (hv.2 k hk))
      have hrun : ∀ (cfg : List (MvPolynomial (Fin n) F)) (ss : List (PCSpaceStep F n)),
          pcSpaceValid cnf cfg ss →
          (∀ p ∈ cfg, MvPolynomial.eval (pcBoolAssign F a) p = 0) →
          ∀ p ∈ pcSpaceRun cfg ss, MvPolynomial.eval (pcBoolAssign F a) p = 0 := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ hc; exact hc
        | cons s ss ih =>
            intro ⟨hs, hss⟩ hc
            exact ih (s.next cfg) hss (hstep hs hc)
      have h1 := hrun [] π.steps π.valid (fun _ h => absurd h (List.not_mem_nil)) 1 π.derives_one
      simp at h1

/-! ### Space-Preserving Compilation `PCSpaceProof F cnf → PCRSpaceProof F cnf` -/

/-- Lift a variable index `v : Fin n` to the positive-variable half of `Fin (2 * n)`. -/
def pcToPCRVar {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨v.val, by have := v.isLt; omega⟩

/-- Lift an `MvPolynomial (Fin n) F` into `MvPolynomial (Fin (2 * n)) F` on the first `n` variables. -/
noncomputable def liftPCToPCRMv {F : Type} [CommRing F] {n : Nat} :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin (2 * n)) F :=
  MvPolynomial.rename pcToPCRVar

/-- `pcToPCRVar` is injective. -/
theorem pcToPCRVar_injective {n : Nat} : Function.Injective (@pcToPCRVar n) := by
  intro u v h
  exact Fin.ext (congrArg (fun x : Fin (2 * n) => x.val) h)

/-- Monomial support cardinality is preserved identically by `liftPCToPCRMv`. -/
theorem card_support_liftPCToPCRMv {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin n) F) :
    (liftPCToPCRMv p).support.card = p.support.card := by
  classical
  have hsupp : (liftPCToPCRMv p).support =
      p.support.image (Finsupp.mapDomain pcToPCRVar) :=
    MvPolynomial.support_rename_of_injective pcToPCRVar_injective
  rw [hsupp, Finset.card_image_of_injective _ (Finsupp.mapDomain_injective pcToPCRVar_injective)]

/-- Convert any `MvPolynomial (Fin m) F` into a `SparsePoly F m` with exact same polynomial
semantics and exact monomial count. -/
noncomputable def mvPolyToSparse {F : Type} [CommRing F] {m : Nat}
    (p : MvPolynomial (Fin m) F) : SparsePoly F m :=
  p.support.toList.map fun e =>
    (p.coeff e,
      (e.support.toList.flatMap fun v => List.replicate (e v) v))

/-- `sparsePolyToMvPoly (mvPolyToSparse p) = p`. -/
theorem sparsePolyToMvPoly_mvPolyToSparse {F : Type} [CommRing F] {m : Nat}
    (p : MvPolynomial (Fin m) F) :
    sparsePolyToMvPoly (mvPolyToSparse p) = p := by
  classical
  have hmon : ∀ e : Fin m →₀ Nat,
      ((e.support.toList.flatMap fun v => List.replicate (e v) v).map
        (MvPolynomial.X (R := F))).prod = MvPolynomial.monomial e (1 : F) := by
    intro e
    have hprod : ∀ (vs : List (Fin m)), vs.Nodup →
        ((vs.flatMap fun v => List.replicate (e v) v).map (MvPolynomial.X (R := F))).prod =
        ∏ v ∈ vs.toFinset, (MvPolynomial.X v : MvPolynomial (Fin m) F) ^ (e v) := by
      intro vs
      induction vs with
      | nil => simp
      | cons v vs ih =>
          intro hnd
          obtain ⟨hv, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
            List.prod_replicate, List.toFinset_cons]
          rw [Finset.prod_insert (by rwa [List.mem_toFinset]), ih hnd']
    rw [hprod _ (Finset.nodup_toList _)]
    have hto : e.support.toList.toFinset = e.support := by ext v; simp
    rw [hto, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  dsimp only [sparsePolyToMvPoly, SparsePoly.evalHom, mvPolyToSparse]
  rw [List.map_map]
  have hterm : ∀ e : Fin m →₀ Nat,
      ((fun t : F × List (Fin m) =>
        MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod) ∘
        fun e => (p.coeff e, e.support.toList.flatMap fun v => List.replicate (e v) v)) e =
      MvPolynomial.monomial e (p.coeff e) := by
    intro e
    simp only [Function.comp_apply, hmon e, MvPolynomial.C_mul_monomial, mul_one]
  rw [List.map_congr_left (fun e _ => hterm e)]
  have hsum : (p.support.toList.map fun e => MvPolynomial.monomial e (p.coeff e)).sum =
      ∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hsum, ← MvPolynomial.as_sum p]

/-- Exact `PCR` monomial-set cardinality of `mvPolyToSparse (liftPCToPCRMv p)`. -/
theorem card_pcrPolyMonomials_lift {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin n) F) :
    (pcrPolyMonomials (mvPolyToSparse (liftPCToPCRMv p))).card = p.support.card := by
  dsimp only [pcrPolyMonomials]
  rw [sparsePolyToMvPoly_mvPolyToSparse, card_support_liftPCToPCRMv]

private theorem card_pcrPolyMonomials_eq_support {F : Type} [CommRing F] {m : Nat}
    (p : SparsePoly F m) :
    (pcrPolyMonomials p).card = (sparsePolyToMvPoly p).support.card := rfl

private theorem mul_monomial_in_pcr_steps {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (q : MvPolynomial (Fin (2 * n)) F)
    (vs : List (Fin (2 * n))) :
    ∃ ss : List (PCRSpaceStep F n),
      pcrSpaceValid cnf (base ++ [mvPolyToSparse q]) ss ∧
      pcrSpaceRun (base ++ [mvPolyToSparse q]) ss =
        base ++ [mvPolyToSparse ((vs.map MvPolynomial.X).prod * q)] ∧
      ∀ m ∈ pcrSpaceTrace (base ++ [mvPolyToSparse q]) ss,
        cfgPCRMonomialSpace m ≤ cfgPCRMonomialSpace base + 2 * q.support.card := by
  classical
  induction vs generalizing q with
  | nil =>
      refine ⟨[], trivial, by simp [pcrSpaceRun], fun m hm => ?_⟩
      obtain rfl := List.mem_singleton.mp hm
      simp only [cfgPCRMonomialSpace, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, card_pcrPolyMonomials_eq_support, sparsePolyToMvPoly_mvPolyToSparse]
      omega
  | cons v vs ih =>
      let q' : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X v * q
      have hcard_q' : q'.support.card ≤ q.support.card := by
        dsimp only [q']
        rw [support_X_mul_eq]
        exact Finset.card_image_le
      let step1 : PCRSpaceStep F n := .mulVarStep v base.length (mvPolyToSparse q')
      let step2 : PCRSpaceStep F n := .erase (List.range base.length ++ [base.length + 1])
      obtain ⟨ss2, h2v, h2r, h2t⟩ := ih q'
      have hrun1 : pcrSpaceRun (base ++ [mvPolyToSparse q]) [step1, step2] =
          base ++ [mvPolyToSparse q'] := by
        dsimp only [pcrSpaceRun, step1, step2, PCRSpaceStep.next]
        rw [List.map_append, List.map_singleton]
        have hpref : (List.range base.length).map
            (fun i => (base ++ [mvPolyToSparse q] ++ [mvPolyToSparse q']).getD i []) = base := by
          rw [List.append_assoc]
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.length_map, List.length_range] at hj1
            simp only [List.getElem_map, List.getElem_range]
            rw [bbGetD_append_left base _ hj1 [], bbGetD_eq_getElem base hj1 []]
        have hcl : (base ++ [mvPolyToSparse q]).length = base.length + 1 := by simp
        have hlast : (base ++ [mvPolyToSparse q] ++ [mvPolyToSparse q']).getD (base.length + 1) [] =
            mvPolyToSparse q' := by
          rw [← hcl, bbGetD_append_self]
        rw [hpref, hlast]
      have hval1 : pcrSpaceValid cnf (base ++ [mvPolyToSparse q]) [step1, step2] := by
        refine ⟨?_, ?_, trivial⟩
        · dsimp only [step1, PCRSpaceStep.Valid]
          let cfg0 := base ++ [mvPolyToSparse q]
          have hi : base.length < cfg0.length := by simp [cfg0]
          refine ⟨hi, ?_⟩
          have hget : cfg0[base.length]'hi = mvPolyToSparse q := by
            rw [← bbGetD_eq_getElem cfg0 hi []]
            exact bbGetD_append_self base (mvPolyToSparse q) [] []
          rw [hget, sparsePolyToMvPoly_mvPolyToSparse, sparsePolyToMvPoly_mvPolyToSparse]
        · dsimp only [step1, step2, PCRSpaceStep.next, PCRSpaceStep.Valid]
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨List.nodup_range, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
            subst heq
            obtain rfl := List.mem_singleton.mp hy
            rw [List.mem_range] at hx; omega
          · intro j hj
            simp only [List.length_append, List.length_singleton]
            rcases List.mem_append.mp hj with h1 | h2
            · rw [List.mem_range] at h1; omega
            · obtain rfl := List.mem_singleton.mp h2; omega
      refine ⟨[step1, step2] ++ ss2, (pcrSpaceValid_append _ _ _ _).mpr ⟨hval1, hrun1 ▸ h2v⟩, ?_, ?_⟩
      · rw [pcrSpaceRun_append, hrun1, h2r]
        simp only [List.map_cons, List.prod_cons, q', mul_assoc, mul_left_comm]
      · intro m hm
        rcases mem_pcrSpaceTrace_append _ _ _ hm with hL | hR
        · rcases List.mem_cons.mp hL with rfl | hL2
          · simp only [cfgPCRMonomialSpace, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, card_pcrPolyMonomials_eq_support, sparsePolyToMvPoly_mvPolyToSparse]
            omega
          · rcases List.mem_cons.mp hL2 with rfl | hL3
            · dsimp only [step1, PCRSpaceStep.next]
              simp only [cfgPCRMonomialSpace, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, card_pcrPolyMonomials_eq_support,
                sparsePolyToMvPoly_mvPolyToSparse]
              omega
            · obtain rfl := List.mem_singleton.mp hL3
              have hcfg2 : step2.next (step1.next (base ++ [mvPolyToSparse q])) =
                  base ++ [mvPolyToSparse q'] := hrun1
              rw [hcfg2]
              simp only [cfgPCRMonomialSpace, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, card_pcrPolyMonomials_eq_support,
                sparsePolyToMvPoly_mvPolyToSparse]
              omega
        · rw [hrun1] at hR
          exact le_trans (h2t m hR) (by omega)

/-- Derive `base ++ [mvPolyToSparse (A - Q * (X v + X (n+v) - 1))]` from
`base ++ [mvPolyToSparse A]` in `PCR` one monomial of `Q` at a time, using at most
`cfgPCRMonomialSpace base + 2 * A.support.card + 6 * terms.length + 12` monomial space. -/
private theorem sub_mul_twin_in_pcr_steps {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (v : Fin n)
    (A : MvPolynomial (Fin (2 * n)) F)
    (terms : List (F × (Fin (2 * n) →₀ Nat))) :
    let twin : MvPolynomial (Fin (2 * n)) F :=
      MvPolynomial.X ⟨v.val, by have := v.isLt; omega⟩ +
      MvPolynomial.X ⟨n + v.val, by have := v.isLt; omega⟩ - 1
    let Q : MvPolynomial (Fin (2 * n)) F :=
      (terms.map fun t => MvPolynomial.monomial t.2 t.1).sum
    ∃ ss : List (PCRSpaceStep F n),
      pcrSpaceValid cnf (base ++ [mvPolyToSparse A]) ss ∧
      pcrSpaceRun (base ++ [mvPolyToSparse A]) ss =
        base ++ [mvPolyToSparse (A - Q * twin)] ∧
      ∀ m ∈ pcrSpaceTrace (base ++ [mvPolyToSparse A]) ss,
        cfgPCRMonomialSpace m ≤
          cfgPCRMonomialSpace base + 2 * A.support.card + 6 * terms.length + 12 := by
  classical
  let twin : MvPolynomial (Fin (2 * n)) F :=
    MvPolynomial.X ⟨v.val, by have := v.isLt; omega⟩ +
    MvPolynomial.X ⟨n + v.val, by have := v.isLt; omega⟩ - 1
  have htwin_card : twin.support.card ≤ 3 := by
    have h1 : (MvPolynomial.X (⟨v.val, by have := v.isLt; omega⟩ : Fin (2 * n)) +
        MvPolynomial.X (⟨n + v.val, by have := v.isLt; omega⟩ : Fin (2 * n)) -
        (1 : MvPolynomial (Fin (2 * n)) F)).support ⊆
        (MvPolynomial.X (⟨v.val, by have := v.isLt; omega⟩ : Fin (2 * n)) :
          MvPolynomial (Fin (2 * n)) F).support ∪
        ((MvPolynomial.X (⟨n + v.val, by have := v.isLt; omega⟩ : Fin (2 * n)) :
          MvPolynomial (Fin (2 * n)) F).support ∪ (1 : MvPolynomial (Fin (2 * n)) F).support) := by
      intro e he
      have hsub1 := support_sub_subset _ _ he
      rcases Finset.mem_union.mp hsub1 with hL | hR
      · have hsub2 := MvPolynomial.support_add hL
        rcases Finset.mem_union.mp hsub2 with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hR)
    have hX1 : (MvPolynomial.X (⟨v.val, by have := v.isLt; omega⟩ : Fin (2 * n)) :
        MvPolynomial (Fin (2 * n)) F).support.card ≤ 1 := by
      rw [MvPolynomial.support_X]; simp
    have hX2 : (MvPolynomial.X (⟨n + v.val, by have := v.isLt; omega⟩ : Fin (2 * n)) :
        MvPolynomial (Fin (2 * n)) F).support.card ≤ 1 := by
      rw [MvPolynomial.support_X]; simp
    have h1c : (1 : MvPolynomial (Fin (2 * n)) F).support.card ≤ 1 := by
      rw [MvPolynomial.support_one]; simp
    exact le_trans (Finset.card_le_card h1)
      (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add hX1 (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hX2 h1c))))
  induction terms generalizing A with
  | nil =>
      refine ⟨[], trivial, by simp [pcrSpaceRun], fun m hm => ?_⟩
      obtain rfl := List.mem_singleton.mp hm
      simp only [cfgPCRMonomialSpace, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, card_pcrPolyMonomials_eq_support, sparsePolyToMvPoly_mvPolyToSparse]
      omega
  | cons t ts ih =>
      let vs : List (Fin (2 * n)) :=
        t.2.support.toList.flatMap fun u => List.replicate (t.2 u) u
      have hvs_prod : (vs.map (MvPolynomial.X (R := F))).prod = MvPolynomial.monomial t.2 1 := by
        have hprod : ∀ (us : List (Fin (2 * n))), us.Nodup →
            ((us.flatMap fun u => List.replicate (t.2 u) u).map (MvPolynomial.X (R := F))).prod =
            ∏ u ∈ us.toFinset, (MvPolynomial.X u : MvPolynomial (Fin (2 * n)) F) ^ (t.2 u) := by
          intro us
          induction us with
          | nil => simp
          | cons u us ihu =>
              intro hnd
              obtain ⟨hu, hnd'⟩ := List.nodup_cons.mp hnd
              simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
                List.prod_replicate, List.toFinset_cons]
              rw [Finset.prod_insert (by rwa [List.mem_toFinset]), ihu hnd']
        rw [hprod _ (Finset.nodup_toList _)]
        have hto : t.2.support.toList.toFinset = t.2.support := by ext u; simp
        rw [hto, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      let base1 := base ++ [mvPolyToSparse A]
      let stepTwin : PCRSpaceStep F n := .twinStep v (mvPolyToSparse twin)
      obtain ⟨ssMul, hmv, hmr, hmt⟩ := mul_monomial_in_pcr_steps cnf base1 twin vs
      let termPoly : MvPolynomial (Fin (2 * n)) F := MvPolynomial.monomial t.2 1 * twin
      let A' : MvPolynomial (Fin (2 * n)) F := A - MvPolynomial.monomial t.2 t.1 * twin
      have hA'_eq : A' = MvPolynomial.C (1 : F) * A + MvPolynomial.C (-t.1) * termPoly := by
        dsimp only [A', termPoly]
        rw [map_one, one_mul, map_neg, neg_mul, ← sub_eq_add_neg, ← mul_assoc,
          MvPolynomial.C_mul_monomial, mul_one]
      have hterm_card : termPoly.support.card ≤ 3 := by
        dsimp only [termPoly]
        have hsub : (MvPolynomial.monomial t.2 (1 : F) * twin).support ⊆
            twin.support.image (fun e => t.2 + e) := by
          intro e he
          have hne := MvPolynomial.mem_support_iff.mp he
          rw [MvPolynomial.coeff_monomial_mul'] at hne
          split_ifs at hne with hle
          · refine Finset.mem_image.mpr ⟨e - t.2, MvPolynomial.mem_support_iff.mpr ?_, ?_⟩
            · intro h0; rw [h0, mul_zero] at hne; exact hne rfl
            · exact add_tsub_cancel_of_le hle
          · exact absurd rfl hne
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le htwin_card)
      have hA'_card : A'.support.card ≤ A.support.card + 3 := by
        have hsub : A'.support ⊆ A.support ∪ (MvPolynomial.monomial t.2 t.1 * twin).support :=
          support_sub_subset _ _
        have hmcard : (MvPolynomial.monomial t.2 t.1 * twin).support.card ≤ 3 := by
          have hmul : MvPolynomial.monomial t.2 t.1 * twin = MvPolynomial.C t.1 * termPoly := by
            dsimp only [termPoly]; rw [← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
          rw [hmul]
          exact le_trans (Finset.card_le_card (support_C_mul_subset _ _)) hterm_card
        exact le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hmcard _))
      let stepSub : PCRSpaceStep F n :=
        .linCombStep 1 (-t.1) base.length (base.length + 1) (mvPolyToSparse A')
      let stepEr : PCRSpaceStep F n :=
        .erase (List.range base.length ++ [base.length + 2])
      obtain ⟨ssRest, hrv, hrr, hrt⟩ := ih A'
      have hrun_mid : pcrSpaceRun base1 ([stepTwin] ++ ssMul) =
          base1 ++ [mvPolyToSparse termPoly] := by
        rw [pcrSpaceRun_append]
        change pcrSpaceRun (base1 ++ [mvPolyToSparse twin]) ssMul = _
        rw [hmr, hvs_prod]
      have hrun_one : pcrSpaceRun base1 (([stepTwin] ++ ssMul) ++ [stepSub, stepEr]) =
          base ++ [mvPolyToSparse A'] := by
        rw [pcrSpaceRun_append, hrun_mid]
        dsimp only [pcrSpaceRun, stepSub, stepEr, PCRSpaceStep.next, base1]
        rw [List.map_append, List.map_singleton]
        have hpref : (List.range base.length).map
            (fun i => (base ++ [mvPolyToSparse A] ++ [mvPolyToSparse termPoly] ++
              [mvPolyToSparse A']).getD i []) = base := by
          rw [List.append_assoc, List.append_assoc]
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.length_map, List.length_range] at hj1
            simp only [List.getElem_map, List.getElem_range]
            rw [bbGetD_append_left base _ hj1 [], bbGetD_eq_getElem base hj1 []]
        have hcl : (base ++ [mvPolyToSparse A] ++ [mvPolyToSparse termPoly]).length =
            base.length + 2 := by simp
        have hlast : (base ++ [mvPolyToSparse A] ++ [mvPolyToSparse termPoly] ++
            [mvPolyToSparse A']).getD (base.length + 2) [] = mvPolyToSparse A' := by
          rw [← hcl, bbGetD_append_self]
        rw [hpref, hlast]
      have hval_one : pcrSpaceValid cnf base1 (([stepTwin] ++ ssMul) ++ [stepSub, stepEr]) := by
        rw [pcrSpaceValid_append, pcrSpaceValid_append, hrun_mid]
        refine ⟨⟨⟨?_, trivial⟩, hmv⟩, ?_, ?_, trivial⟩
        · dsimp only [stepTwin, PCRSpaceStep.Valid]
          rw [sparsePolyToMvPoly_mvPolyToSparse]
        · dsimp only [stepSub, PCRSpaceStep.Valid, base1]
          let cfg2 := base ++ [mvPolyToSparse A] ++ [mvPolyToSparse termPoly]
          have hi1 : base.length < cfg2.length := by simp [cfg2]
          have hi2 : base.length + 1 < cfg2.length := by simp [cfg2]
          refine ⟨hi1, hi2, ?_⟩
          have hg1 : cfg2[base.length]'hi1 = mvPolyToSparse A := by
            rw [← bbGetD_eq_getElem cfg2 hi1 []]
            dsimp only [cfg2]
            rw [bbGetD_append_left (base ++ [mvPolyToSparse A]) [mvPolyToSparse termPoly]
              (by simp) [], bbGetD_append_self]
          have hg2 : cfg2[base.length + 1]'hi2 = mvPolyToSparse termPoly := by
            have hcl : (base ++ [mvPolyToSparse A]).length = base.length + 1 := by simp
            rw [← bbGetD_eq_getElem cfg2 hi2 []]
            simpa only [cfg2, ← hcl] using
              bbGetD_append_self (base ++ [mvPolyToSparse A]) (mvPolyToSparse termPoly) [] []
          rw [hg1, hg2, sparsePolyToMvPoly_mvPolyToSparse, sparsePolyToMvPoly_mvPolyToSparse,
            sparsePolyToMvPoly_mvPolyToSparse, hA'_eq]
        · dsimp only [stepSub, stepEr, PCRSpaceStep.next, PCRSpaceStep.Valid, base1]
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨List.nodup_range, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
            subst heq; obtain rfl := List.mem_singleton.mp hy
            rw [List.mem_range] at hx; omega
          · intro j hj
            simp only [List.length_append, List.length_singleton]
            rcases List.mem_append.mp hj with h1 | h2
            · rw [List.mem_range] at h1; omega
            · obtain rfl := List.mem_singleton.mp h2; omega
      refine ⟨(([stepTwin] ++ ssMul) ++ [stepSub, stepEr]) ++ ssRest,
        (pcrSpaceValid_append _ _ _ _).mpr ⟨hval_one, hrun_one ▸ hrv⟩, ?_, ?_⟩
      · rw [pcrSpaceRun_append, hrun_one, hrr]
        have hpoly : A' - ((ts.map fun t => MvPolynomial.monomial t.2 t.1).sum) * twin =
            A - (((t :: ts).map fun t => MvPolynomial.monomial t.2 t.1).sum) * twin := by
          dsimp only [A']
          simp only [List.map_cons, List.sum_cons, add_mul, sub_sub]
        rw [hpoly]
      · intro m hm
        rcases mem_pcrSpaceTrace_append _ _ _ hm with hL | hR
        · rcases mem_pcrSpaceTrace_append _ _ _ hL with hL1 | hL2
          · rcases mem_pcrSpaceTrace_append _ _ _ hL1 with hTw | hMu
            · rcases List.mem_cons.mp hTw with rfl | hTw2
              · simp only [base1, cfgPCRMonomialSpace, List.map_append, List.sum_append,
                  List.map_singleton, List.sum_singleton, card_pcrPolyMonomials_eq_support,
                  sparsePolyToMvPoly_mvPolyToSparse, List.length_cons]
                omega
              · obtain rfl := List.mem_singleton.mp hTw2
                dsimp only [stepTwin, PCRSpaceStep.next, base1]
                simp only [cfgPCRMonomialSpace, List.map_append, List.sum_append,
                  List.map_singleton, List.sum_singleton, card_pcrPolyMonomials_eq_support,
                  sparsePolyToMvPoly_mvPolyToSparse, List.length_cons]
                omega
            · change m ∈ pcrSpaceTrace (base1 ++ [mvPolyToSparse twin]) ssMul at hMu
              have h1 := hmt m hMu
              simp only [base1, cfgPCRMonomialSpace, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton, card_pcrPolyMonomials_eq_support,
                sparsePolyToMvPoly_mvPolyToSparse, List.length_cons] at h1 ⊢
              omega
          · rw [hrun_mid] at hL2
            rcases List.mem_cons.mp hL2 with rfl | hL3
            · simp only [base1, cfgPCRMonomialSpace, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton, card_pcrPolyMonomials_eq_support,
                sparsePolyToMvPoly_mvPolyToSparse, List.length_cons]
              omega
            · rcases List.mem_cons.mp hL3 with rfl | hL4
              · dsimp only [stepSub, PCRSpaceStep.next, base1]
                simp only [cfgPCRMonomialSpace, List.map_append, List.sum_append,
                  List.map_singleton, List.sum_singleton, card_pcrPolyMonomials_eq_support,
                  sparsePolyToMvPoly_mvPolyToSparse, List.length_cons]
                omega
              · obtain rfl := List.mem_singleton.mp hL4
                have hcfg2 : stepEr.next (stepSub.next (base1 ++ [mvPolyToSparse termPoly])) =
                    base ++ [mvPolyToSparse A'] := by
                  have h1 := hrun_one
                  rw [pcrSpaceRun_append, hrun_mid] at h1
                  exact h1
                rw [hcfg2]
                simp only [cfgPCRMonomialSpace, List.map_append, List.sum_append,
                  List.map_singleton, List.sum_singleton, card_pcrPolyMonomials_eq_support,
                  sparsePolyToMvPoly_mvPolyToSparse, List.length_cons]
                omega
        · rw [hrun_one] at hR
          have h1 := hrt m hR
          simp only [List.length_cons]
          omega

/-- Derive `base ++ [mvPolyToSparse (liftPCToPCRMv (pcClausePoly F c))]` inside `PCR` from
`c ∈ cnf`, with peak monomial space bounded by
`cfgPCRMonomialSpace base + 8 * 2 ^ clausePosCount c + 12`. -/
private theorem derive_pcClausePoly_in_pcr {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (base : List (SparsePoly F (2 * n))) {c : Clause n} (hc : c ∈ cnf) :
    ∃ ss : List (PCRSpaceStep F n),
      pcrSpaceValid cnf base ss ∧
      pcrSpaceRun base ss = base ++ [mvPolyToSparse (liftPCToPCRMv (pcClausePoly F c))] ∧
      ∀ m ∈ pcrSpaceTrace base ss,
        cfgPCRMonomialSpace m ≤ cfgPCRMonomialSpace base + 8 * 2 ^ clausePosCount c + 12 := by
  classical
  have hloop : ∀ (done todo : List (Lit n)),
      ((done.map (fun l => liftPCToPCRMv (pcLitPoly F l))).prod *
        (todo.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod).support.card ≤
          2 ^ clausePosCount done →
      ∃ ss : List (PCRSpaceStep F n),
        pcrSpaceValid cnf
          (base ++ [mvPolyToSparse
            ((done.map (fun l => liftPCToPCRMv (pcLitPoly F l))).prod *
              (todo.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod)]) ss ∧
        pcrSpaceRun
          (base ++ [mvPolyToSparse
            ((done.map (fun l => liftPCToPCRMv (pcLitPoly F l))).prod *
              (todo.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod)]) ss =
          base ++ [mvPolyToSparse
            (((done ++ todo).map (fun l => liftPCToPCRMv (pcLitPoly F l))).prod)] ∧
        ∀ m ∈ pcrSpaceTrace
          (base ++ [mvPolyToSparse
            ((done.map (fun l => liftPCToPCRMv (pcLitPoly F l))).prod *
              (todo.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod)]) ss,
          cfgPCRMonomialSpace m ≤
            cfgPCRMonomialSpace base + 8 * 2 ^ clausePosCount (done ++ todo) + 12 := by
    intro done todo
    induction todo generalizing done with
    | nil =>
        intro hcard
        refine ⟨[], trivial, ?_, fun m hm => ?_⟩
        · simp [pcrSpaceRun]
        · obtain rfl := List.mem_singleton.mp hm
          simp only [cfgPCRMonomialSpace, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, card_pcrPolyMonomials_eq_support, sparsePolyToMvPoly_mvPolyToSparse,
            List.append_nil]
          have hpow : 1 ≤ 2 ^ clausePosCount done := Nat.one_le_pow _ _ (by omega)
          omega
    | cons l rest ih =>
        intro hcard
        let A_cur : MvPolynomial (Fin (2 * n)) F :=
          (done.map (fun lt => liftPCToPCRMv (pcLitPoly F lt))).prod *
          ((l :: rest).map (fun lt => MvPolynomial.X (pcrTwinLitVar lt))).prod
        let A_next : MvPolynomial (Fin (2 * n)) F :=
          ((done ++ [l]).map (fun lt => liftPCToPCRMv (pcLitPoly F lt))).prod *
          (rest.map (fun lt => MvPolynomial.X (pcrTwinLitVar lt))).prod
        have hpos_app : clausePosCount (done ++ l :: rest) =
            clausePosCount ((done ++ [l]) ++ rest) := by
          simp [clausePosCount]
        cases hsgn : l.sign with
        | false =>
            have hlit_eq : liftPCToPCRMv (pcLitPoly F l) = MvPolynomial.X (pcrTwinLitVar l) := by
              simp [pcLitPoly, hsgn, liftPCToPCRMv, pcToPCRVar, pcrTwinLitVar]
            have hAeq : A_next = A_cur := by
              dsimp only [A_next, A_cur]
              simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
                List.map_nil, List.prod_nil, mul_one, hlit_eq, mul_assoc]
            have hcard_next : A_next.support.card ≤ 2 ^ clausePosCount (done ++ [l]) := by
              rw [hAeq]
              have hp : clausePosCount (done ++ [l]) = clausePosCount done := by
                simp [clausePosCount, hsgn]
              rw [hp]; exact hcard
            obtain ⟨ss, hv, hr, ht⟩ := ih (done ++ [l]) hcard_next
            refine ⟨ss, ?_, ?_, ?_⟩
            · change pcrSpaceValid cnf (base ++ [mvPolyToSparse A_cur]) ss
              rw [← hAeq]; exact hv
            · change pcrSpaceRun (base ++ [mvPolyToSparse A_cur]) ss = _
              rw [← hAeq, hr]; simp [List.append_assoc]
            · intro m hm
              change m ∈ pcrSpaceTrace (base ++ [mvPolyToSparse A_cur]) ss at hm
              rw [← hAeq] at hm
              rw [hpos_app]
              exact ht m hm
        | true =>
            let Q : MvPolynomial (Fin (2 * n)) F :=
              (done.map (fun lt => liftPCToPCRMv (pcLitPoly F lt))).prod *
              (rest.map (fun lt => MvPolynomial.X (pcrTwinLitVar lt))).prod
            have hQcard : Q.support.card ≤ 2 ^ clausePosCount done := by
              have hA_eq : A_cur = MvPolynomial.X (pcrTwinLitVar l) * Q := by
                dsimp only [A_cur, Q]
                simp only [List.map_cons, List.prod_cons]
                ring
              have hle : Q.support.card ≤ A_cur.support.card := by
                rw [hA_eq, support_X_mul_eq,
                  Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)]
              exact le_trans hle hcard
            let terms : List (F × (Fin (2 * n) →₀ Nat)) :=
              Q.support.toList.map fun e => (Q.coeff e, e)
            have hterms_len : terms.length = Q.support.card := by
              simp [terms]
            have hterms_sum : (terms.map fun t => MvPolynomial.monomial t.2 t.1).sum = Q := by
              dsimp only [terms]
              rw [List.map_map]
              have hsum : (Q.support.toList.map
                  fun e => MvPolynomial.monomial e (Q.coeff e)).sum =
                  ∑ e ∈ Q.support, MvPolynomial.monomial e (Q.coeff e) := by
                rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
              exact hsum.trans (MvPolynomial.as_sum Q).symm
            let twin : MvPolynomial (Fin (2 * n)) F :=
              MvPolynomial.X ⟨l.var.val, by have := l.var.isLt; omega⟩ +
              MvPolynomial.X ⟨n + l.var.val, by have := l.var.isLt; omega⟩ - 1
            have hA_step : A_cur - Q * twin = A_next := by
              dsimp only [A_cur, A_next, Q, twin]
              simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
                List.map_nil, List.prod_nil, mul_one, pcLitPoly, pcrTwinLitVar, hsgn, ↓reduceIte,
                map_sub, map_one, liftPCToPCRMv, MvPolynomial.rename_X, pcToPCRVar]
              ring
            obtain ⟨ss1, h1v, h1r, h1t⟩ := sub_mul_twin_in_pcr_steps cnf base l.var A_cur terms
            rw [hterms_sum, hA_step] at h1r
            have hcard_next : A_next.support.card ≤ 2 ^ clausePosCount (done ++ [l]) := by
              have hA_next_eq : A_next = Q - MvPolynomial.X (pcToPCRVar l.var) * Q := by
                dsimp only [A_next, Q]
                simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
                  List.map_nil, List.prod_nil, mul_one, pcLitPoly, hsgn, ↓reduceIte, map_sub,
                  map_one, liftPCToPCRMv, MvPolynomial.rename_X]
                ring
              rw [hA_next_eq]
              have hsub : (Q - MvPolynomial.X (pcToPCRVar l.var) * Q).support ⊆
                  Q.support ∪ (MvPolynomial.X (pcToPCRVar l.var) * Q).support :=
                support_sub_subset _ _
              have hmul_le : (MvPolynomial.X (pcToPCRVar l.var) * Q).support.card ≤ Q.support.card := by
                rw [support_X_mul_eq]
                exact Finset.card_image_le
              have hp : clausePosCount (done ++ [l]) = clausePosCount done + 1 := by
                simp [clausePosCount, hsgn]
              rw [hp, Nat.pow_succ]
              have htot := le_trans (Finset.card_le_card hsub)
                (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hmul_le _))
              omega
            obtain ⟨ss2, h2v, h2r, h2t⟩ := ih (done ++ [l]) hcard_next
            refine ⟨ss1 ++ ss2, (pcrSpaceValid_append _ _ _ _).mpr ⟨h1v, h1r ▸ h2v⟩, ?_, ?_⟩
            · rw [pcrSpaceRun_append, h1r, h2r]; simp [List.append_assoc]
            · intro m hm
              have hAcur_le : A_cur.support.card ≤ 2 ^ clausePosCount done := hcard
              have hpow_le : 2 ^ clausePosCount done ≤ 2 ^ clausePosCount (done ++ l :: rest) := by
                apply Nat.pow_le_pow_right (by omega)
                simp only [clausePosCount, List.filter_append, List.length_append]
                omega
              rcases mem_pcrSpaceTrace_append _ _ _ hm with hL | hR
              · have h1 := h1t m hL
                rw [hterms_len] at h1
                omega
              · rw [h1r] at hR
                rw [hpos_app]
                exact h2t m hR
  let A0 : MvPolynomial (Fin (2 * n)) F := (c.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod
  have hA0_card : A0.support.card ≤ 1 := by
    have h1 := card_pcrPolyMonomials_le_length (pcrClausePoly F c)
    rw [card_pcrPolyMonomials_eq_support, sparsePolyToMvPoly_pcrClausePoly] at h1
    simpa [pcrClausePoly] using h1
  let step0 : PCRSpaceStep F n := .axiomClause c (mvPolyToSparse A0)
  obtain ⟨ss, hsv, hsr, hst⟩ := hloop [] c (by simpa [A0, clausePosCount] using hA0_card)
  have hA0_eq : (([] : List (Lit n)).map (fun l => liftPCToPCRMv (pcLitPoly F l))).prod *
      (c.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod = A0 := by
    simp [A0]
  have hfin_eq : (([] ++ c).map (fun l => liftPCToPCRMv (pcLitPoly F l))).prod =
      liftPCToPCRMv (pcClausePoly F c) := by
    simp [pcClausePoly, map_list_prod, List.map_map, Function.comp_def]
  refine ⟨step0 :: ss, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [step0, PCRSpaceStep.Valid]
    refine ⟨hc, ?_⟩
    rw [sparsePolyToMvPoly_mvPolyToSparse, sparsePolyToMvPoly_pcrClausePoly]
  · dsimp only [step0, PCRSpaceStep.next]
    exact hA0_eq ▸ hsv
  · dsimp only [pcrSpaceRun, step0, PCRSpaceStep.next]
    simpa only [hA0_eq, hfin_eq] using hsr
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · omega
    · dsimp only [step0, PCRSpaceStep.next] at hrest
      have h1 := hst m (hA0_eq ▸ hrest)
      simpa only [List.nil_append] using h1

private theorem pcStep_to_pcrSteps {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (cfg : List (MvPolynomial (Fin n) F)) (s : PCSpaceStep F n) (hv : s.Valid cnf cfg)
    (B_clause : Nat)
    (hB : ∀ c, s = .axiomClause c → 2 ^ clausePosCount c ≤ B_clause) :
    let cfg' := cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))
    ∃ ss : List (PCRSpaceStep F n),
      pcrSpaceValid cnf cfg' ss ∧
      pcrSpaceRun cfg' ss = (s.next cfg).map (fun p => mvPolyToSparse (liftPCToPCRMv p)) ∧
      ∀ m ∈ pcrSpaceTrace cfg' ss,
        cfgPCRMonomialSpace m ≤
          max (cfgPCMonomialSpace cfg + 8 * B_clause + 12)
              (cfgPCMonomialSpace (s.next cfg)) := by
  classical
  have hcfg_ms : ∀ ps : List (MvPolynomial (Fin n) F),
      cfgPCRMonomialSpace (ps.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) =
        cfgPCMonomialSpace ps := by
    intro ps
    dsimp only [cfgPCRMonomialSpace, cfgPCMonomialSpace]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact card_pcrPolyMonomials_lift p
  cases s with
  | axiomClause c =>
      obtain ⟨ss, hsv, hsr, hst⟩ := derive_pcClausePoly_in_pcr
        (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) hv
      have hbc := hB c rfl
      refine ⟨ss, hsv, ?_, fun m hm => ?_⟩
      · simpa only [PCSpaceStep.next, List.map_append, List.map_singleton] using hsr
      · have h1 := hst m hm
        rw [hcfg_ms cfg] at h1
        exact le_trans (by omega : cfgPCRMonomialSpace m ≤ cfgPCMonomialSpace cfg + 8 * B_clause + 12)
          (le_max_left _ _)
  | boolAxiom v =>
      let q : MvPolynomial (Fin n) F := MvPolynomial.X v ^ 2 - MvPolynomial.X v
      let st : PCRSpaceStep F n := .boolStep (pcToPCRVar v) (mvPolyToSparse (liftPCToPCRMv q))
      refine ⟨[st], ⟨?_, trivial⟩, ?_, fun m hm => ?_⟩
      · dsimp only [st, PCRSpaceStep.Valid, q]
        rw [sparsePolyToMvPoly_mvPolyToSparse, map_sub, map_pow, liftPCToPCRMv,
          MvPolynomial.rename_X]
      · simp [pcrSpaceRun, st, PCRSpaceStep.next, PCSpaceStep.next, q]
      · rcases List.mem_cons.mp hm with rfl | h2
        · rw [hcfg_ms cfg]; exact le_trans (by omega) (le_max_left _ _)
        · obtain rfl := List.mem_singleton.mp h2
          dsimp only [st, PCRSpaceStep.next]
          have heq : cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p)) ++
              [mvPolyToSparse (liftPCToPCRMv q)] =
              (cfg ++ [q]).map (fun p => mvPolyToSparse (liftPCToPCRMv p)) := by simp
          rw [heq, hcfg_ms]
          exact le_max_right _ _
  | linComb a b i j =>
      let q : MvPolynomial (Fin n) F :=
        MvPolynomial.C a * cfg.getD i 0 + MvPolynomial.C b * cfg.getD j 0
      let st : PCRSpaceStep F n := .linCombStep a b i j (mvPolyToSparse (liftPCToPCRMv q))
      refine ⟨[st], ⟨?_, trivial⟩, ?_, fun m hm => ?_⟩
      · dsimp only [st, PCRSpaceStep.Valid]
        have hi : i < (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))).length := by
          simp [hv.1]
        have hj : j < (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))).length := by
          simp [hv.2]
        refine ⟨hi, hj, ?_⟩
        simp only [List.getElem_map, sparsePolyToMvPoly_mvPolyToSparse, q, map_add, map_mul,
          liftPCToPCRMv, MvPolynomial.rename_C, bbGetD_eq_getElem cfg hv.1 0,
          bbGetD_eq_getElem cfg hv.2 0]
      · simp [pcrSpaceRun, st, PCRSpaceStep.next, PCSpaceStep.next, q]
      · rcases List.mem_cons.mp hm with rfl | h2
        · rw [hcfg_ms cfg]; exact le_trans (by omega) (le_max_left _ _)
        · obtain rfl := List.mem_singleton.mp h2
          dsimp only [st, PCRSpaceStep.next]
          have heq : cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p)) ++
              [mvPolyToSparse (liftPCToPCRMv q)] =
              (cfg ++ [q]).map (fun p => mvPolyToSparse (liftPCToPCRMv p)) := by simp
          rw [heq, hcfg_ms]
          exact le_max_right _ _
  | mulVar v i =>
      dsimp only [PCSpaceStep.Valid] at hv
      let q : MvPolynomial (Fin n) F := MvPolynomial.X v * cfg.getD i 0
      let st : PCRSpaceStep F n := .mulVarStep (pcToPCRVar v) i (mvPolyToSparse (liftPCToPCRMv q))
      refine ⟨[st], ⟨?_, trivial⟩, ?_, fun m hm => ?_⟩
      · dsimp only [st, PCRSpaceStep.Valid]
        have hi : i < (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))).length := by
          simp [hv]
        refine ⟨hi, ?_⟩
        simp only [List.getElem_map, sparsePolyToMvPoly_mvPolyToSparse, q, map_mul,
          liftPCToPCRMv, MvPolynomial.rename_X, bbGetD_eq_getElem cfg hv 0]
      · simp [pcrSpaceRun, st, PCRSpaceStep.next, PCSpaceStep.next, q]
      · rcases List.mem_cons.mp hm with rfl | h2
        · rw [hcfg_ms cfg]; exact le_trans (by omega) (le_max_left _ _)
        · obtain rfl := List.mem_singleton.mp h2
          dsimp only [st, PCRSpaceStep.next]
          have heq : cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p)) ++
              [mvPolyToSparse (liftPCToPCRMv q)] =
              (cfg ++ [q]).map (fun p => mvPolyToSparse (liftPCToPCRMv p)) := by simp
          rw [heq, hcfg_ms]
          exact le_max_right _ _
  | erase keep =>
      let st : PCRSpaceStep F n := .erase keep
      have hnext_eq : st.next (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) =
          (keep.map (fun k => cfg.getD k 0)).map (fun p => mvPolyToSparse (liftPCToPCRMv p)) := by
        dsimp only [st, PCRSpaceStep.next]
        rw [List.map_map]
        apply List.map_congr_left
        intro k hk
        have hlt := hv.2 k hk
        have hlt' : k < (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))).length := by
          simp [hlt]
        dsimp only [Function.comp_apply]
        rw [bbGetD_eq_getElem _ hlt' [], bbGetD_eq_getElem cfg hlt 0, List.getElem_map]
      refine ⟨[st], ⟨⟨hv.1, fun k hk => by simp [hv.2 k hk]⟩, trivial⟩, ?_, fun m hm => ?_⟩
      · exact hnext_eq
      · rcases List.mem_cons.mp hm with rfl | h2
        · rw [hcfg_ms cfg]; exact le_trans (by omega) (le_max_left _ _)
        · obtain rfl := List.mem_singleton.mp h2
          rw [hnext_eq, hcfg_ms]
          exact le_max_right _ _

/-- **Space-Preserving Compilation `PC_F → PCR_F` for Bounded-Width `k`-CNFs
(`pcSpace_to_pcrSpace_of_width`):** for any `cnf` whose clauses each have at most `k` positive
literals (in particular any `k`-CNF), every `PCSpaceProof F cnf` compiles over every `[Field F]`
into a `PCRSpaceProof F cnf` with `pcrMonomialSpace π' ≤ pcMonomialSpace π + 8 * 2 ^ k + 12`. -/
theorem pcSpace_to_pcrSpace_of_width {F : Type} [Field F] {n k : Nat} {cnf : CNF n}
    (hw : ∀ c ∈ cnf, clausePosCount c ≤ k) (π : PCSpaceProof F cnf) :
    ∃ π' : PCRSpaceProof F cnf,
      pcrMonomialSpace π' ≤ pcMonomialSpace π + 8 * 2 ^ k + 12 := by
  classical
  have haux : ∀ (cfg : List (MvPolynomial (Fin n) F)) (ss : List (PCSpaceStep F n)),
      pcSpaceValid cnf cfg ss →
      ∃ ss' : List (PCRSpaceStep F n),
        pcrSpaceValid cnf (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) ss' ∧
        pcrSpaceRun (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) ss' =
          (pcSpaceRun cfg ss).map (fun p => mvPolyToSparse (liftPCToPCRMv p)) ∧
        ∀ m ∈ pcrSpaceTrace (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) ss',
          cfgPCRMonomialSpace m ≤
            (pcSpaceTrace cfg ss).foldl (fun acc c => max acc (cfgPCMonomialSpace c)) 0 +
              8 * 2 ^ k + 12 := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil =>
        intro _
        refine ⟨[], trivial, rfl, fun m hm => ?_⟩
        obtain rfl := List.mem_singleton.mp hm
        have hcfg : cfgPCRMonomialSpace (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) =
            cfgPCMonomialSpace cfg := by
          dsimp only [cfgPCRMonomialSpace, cfgPCMonomialSpace]
          rw [List.map_map]; congr 1
          exact List.map_congr_left (fun p _ => card_pcrPolyMonomials_lift p)
        rw [hcfg]
        have h0 : cfgPCMonomialSpace cfg ≤
            (pcSpaceTrace cfg []).foldl (fun acc c => max acc (cfgPCMonomialSpace c)) 0 :=
          mem_le_foldl_max_aux cfgPCMonomialSpace
            (List.mem_cons_self : cfg ∈ pcSpaceTrace cfg []) 0
        omega
    | cons s ss ih =>
        intro ⟨hs, hss⟩
        obtain ⟨ss1, h1v, h1r, h1t⟩ := pcStep_to_pcrSteps cfg s hs (2 ^ k)
          (fun c heq => by
            subst heq
            exact Nat.pow_le_pow_right (by omega) (hw c hs))
        obtain ⟨ss2, h2v, h2r, h2t⟩ := ih (s.next cfg) hss
        refine ⟨ss1 ++ ss2, (pcrSpaceValid_append _ _ _ _).mpr ⟨h1v, h1r ▸ h2v⟩,
          by rw [pcrSpaceRun_append, h1r, h2r]; rfl, fun m hm => ?_⟩
        have htr_next : (pcSpaceTrace (s.next cfg) ss).foldl
            (fun acc c => max acc (cfgPCMonomialSpace c)) 0 ≤
            (pcSpaceTrace cfg (s :: ss)).foldl (fun acc c => max acc (cfgPCMonomialSpace c)) 0 := by
          apply foldl_max_le_all
          · exact Nat.zero_le _
          · intro x hx
            exact mem_le_foldl_max_aux cfgPCMonomialSpace (List.mem_cons_of_mem _ hx) 0
        rcases mem_pcrSpaceTrace_append _ _ _ hm with hL | hR
        · have h0 : cfgPCMonomialSpace cfg ≤
              (pcSpaceTrace cfg (s :: ss)).foldl (fun acc c => max acc (cfgPCMonomialSpace c)) 0 :=
            mem_le_foldl_max_aux cfgPCMonomialSpace
              (List.mem_cons_self : cfg ∈ pcSpaceTrace cfg (s :: ss)) 0
          have h1 : cfgPCMonomialSpace (s.next cfg) ≤
              (pcSpaceTrace cfg (s :: ss)).foldl (fun acc c => max acc (cfgPCMonomialSpace c)) 0 :=
            mem_le_foldl_max_aux cfgPCMonomialSpace
              (List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self) :
                s.next cfg ∈ pcSpaceTrace cfg (s :: ss)) 0
          have hbm := h1t m hL
          omega
        · rw [h1r] at hR
          have h2 := h2t m hR
          omega
  obtain ⟨ss', hv, hr, ht⟩ := haux [] π.steps π.valid
  simp only [List.map_nil] at hv hr ht
  refine ⟨{
    steps := ss'
    valid := hv
    derives_one := by
      rw [hr]
      refine ⟨mvPolyToSparse (liftPCToPCRMv (1 : MvPolynomial (Fin n) F)),
        List.mem_map.mpr ⟨1, π.derives_one, rfl⟩, ?_⟩
      rw [sparsePolyToMvPoly_mvPolyToSparse, map_one]
  }, pcrTraceMonomialSpace_le [] ss' _ ht⟩

/-- **Space-Preserving Compilation `PC_F → PCR_F` for Clean CNFs (`pcSpace_to_pcrSpace_of_clean`):**
When every clause of `cnf` has distinct variables (`clauseIsClean`), downloading `c` in `PC_F`
already puts `2 ^ clausePosCount c` monomials on the blackboard, so every `PCSpaceProof F cnf`
compiles to a `PCRSpaceProof F cnf` with **`pcrMonomialSpace π' ≤ 9 * pcMonomialSpace π + 12`**. -/
theorem pcSpace_to_pcrSpace_of_clean {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (hclean : ∀ c ∈ cnf, clauseIsClean c) (π : PCSpaceProof F cnf) :
    ∃ π' : PCRSpaceProof F cnf,
      pcrMonomialSpace π' ≤ 9 * pcMonomialSpace π + 12 := by
  classical
  have haux : ∀ (cfg : List (MvPolynomial (Fin n) F)) (ss : List (PCSpaceStep F n)),
      pcSpaceValid cnf cfg ss →
      (∀ m ∈ pcSpaceTrace cfg ss, cfgPCMonomialSpace m ≤ pcMonomialSpace π) →
      ∃ ss' : List (PCRSpaceStep F n),
        pcrSpaceValid cnf (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) ss' ∧
        pcrSpaceRun (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) ss' =
          (pcSpaceRun cfg ss).map (fun p => mvPolyToSparse (liftPCToPCRMv p)) ∧
        ∀ m ∈ pcrSpaceTrace (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) ss',
          cfgPCRMonomialSpace m ≤ 9 * pcMonomialSpace π + 12 := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil =>
        intro _ htr
        refine ⟨[], trivial, rfl, fun m hm => ?_⟩
        obtain rfl := List.mem_singleton.mp hm
        have hcfg : cfgPCRMonomialSpace (cfg.map (fun p => mvPolyToSparse (liftPCToPCRMv p))) =
            cfgPCMonomialSpace cfg := by
          dsimp only [cfgPCRMonomialSpace, cfgPCMonomialSpace]
          rw [List.map_map]; congr 1
          exact List.map_congr_left (fun p _ => card_pcrPolyMonomials_lift p)
        rw [hcfg]
        have h0 := htr cfg List.mem_cons_self
        omega
    | cons s ss ih =>
        intro ⟨hs, hss⟩ htr
        have hcfg_le : cfgPCMonomialSpace cfg ≤ pcMonomialSpace π :=
          htr cfg List.mem_cons_self
        have hnext_le : cfgPCMonomialSpace (s.next cfg) ≤ pcMonomialSpace π :=
          htr (s.next cfg) (List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self))
        obtain ⟨ss1, h1v, h1r, h1t⟩ := pcStep_to_pcrSteps cfg s hs (pcMonomialSpace π)
          (fun c heq => by
            subst heq
            have hc_card := card_support_pcClausePoly_of_clean (F := F) (hclean c hs)
            have hle : (pcClausePoly F c).support.card ≤
                cfgPCMonomialSpace ((PCSpaceStep.axiomClause c).next cfg) := by
              simp [PCSpaceStep.next, cfgPCMonomialSpace]
            omega)
        obtain ⟨ss2, h2v, h2r, h2t⟩ := ih (s.next cfg) hss
          (fun m hm => htr m (List.mem_cons_of_mem _ hm))
        refine ⟨ss1 ++ ss2, (pcrSpaceValid_append _ _ _ _).mpr ⟨h1v, h1r ▸ h2v⟩,
          by rw [pcrSpaceRun_append, h1r, h2r]; rfl, fun m hm => ?_⟩
        rcases mem_pcrSpaceTrace_append _ _ _ hm with hL | hR
        · have hbm := h1t m hL; omega
        · rw [h1r] at hR; exact h2t m hR
  obtain ⟨ss', hv, hr, ht⟩ := haux [] π.steps π.valid
    (fun m hm => cfgPCMonomialSpace_le_pcMonomialSpace π hm)
  simp only [List.map_nil] at hv hr ht
  refine ⟨{
    steps := ss'
    valid := hv
    derives_one := by
      rw [hr]
      refine ⟨mvPolyToSparse (liftPCToPCRMv (1 : MvPolynomial (Fin n) F)),
        List.mem_map.mpr ⟨1, π.derives_one, rfl⟩, ?_⟩
      rw [sparsePolyToMvPoly_mvPolyToSparse, map_one]
  }, pcrTraceMonomialSpace_le [] ss' _ ht⟩

/-! ## Section 4: Unified Cross-System Proof-Space Wrappers -/

/-- Unified Frege blackboard line/formula space for CNF refutations (reusing
`PNP.BlackboardFregeSpaceCore.FregeBlackboardDeriv`). -/
abbrev FregeCNFRefutation {n : Nat} (cnf : CNF n) :=
  FregeBlackboardDeriv (cnf.map clauseToBalBForm) .bot

/-- Frege formula/line space (`max_t |M_t|`) of a `FregeCNFRefutation`. -/
def fregeLineSpace {n : Nat} {cnf : CNF n} (π : FregeCNFRefutation cnf) : Nat :=
  π.formulaSpace

/-- Frege total symbol space (`max_t ∑_{φ ∈ M_t} bSize φ`) of a `FregeCNFRefutation`. -/
def fregeSymbolSpace {n : Nat} {cnf : CNF n} (π : FregeCNFRefutation cnf) : Nat :=
  π.totalSymbolSpace

/-- Summary theorem collecting the core unified space bounds and simulations of Module 1. -/
theorem absrw_unified_space_core_summary :
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π : ABSRWResProof cnf, π.clauseSpace ≤ n + 1) ∧
    (∀ {n : Nat} {cnf : CNF n} (ρ : Fin n → Option Bool) (π : ABSRWResProof cnf),
      ∃ π' : ABSRWResProof (restrictCNF ρ cnf),
        π'.clauseSpace ≤ π.clauseSpace ∧ π'.varSpace ≤ π.varSpace ∧
        π'.totalSpace ≤ π.totalSpace) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : TreeResProof cnf),
      ∃ b : ABSRWResProof cnf,
        b.clauseSpace ≤ strahlerRank (treeResToBinTree π.tree) ∧
        b.clauseSpace ≤ treeResDepth π.tree + 1) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : TreeResProof cnf),
      ∃ b : ResSpaceProof cnf, resClauseSpace b ≤ treeResDepth π.tree + 2) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n},
      (∀ c ∈ cnf, clauseIsClean c) → ∀ π : PCSpaceProof F cnf,
        ∃ π' : PCRSpaceProof F cnf, pcrMonomialSpace π' ≤ 9 * pcMonomialSpace π + 12) := by
  refine ⟨fun huns => ?_, fun ρ π => ?_, fun π => ?_, fun π => ?_, fun F _ n cnf hcl π => ?_⟩
  · let r := absrwRes_universal_clauseSpace_ub huns; exact ⟨r.1, r.2⟩
  · let r := absrwRes_restrict ρ π; exact ⟨r.1, r.2⟩
  · let r := treeRes_absrwSpace_le_strahler π; exact ⟨r.1, r.2.1, r.2.2.1⟩
  · let r := treeRes_resSpace_le_depth_add_two π; exact ⟨r.1, r.2.1⟩
  · exact pcSpace_to_pcrSpace_of_clean hcl π

end PNP.ABSRWUnifiedProofSpaceCore

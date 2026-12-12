/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CDCLAssertingLearningCore
import PNP.SubResolutionHierarchyCore

/-!
# Ordered-Decision Positional CDCL, Amendments, & Two-Typed `π-P₀` (`MPR '19/'22` §2)
Formalizes the positional CDCL framework, cumulative solver amendments, and two-typed
clause/trail calculus `π-P₀` of Mull, Pang, and Razborov (*On CDCL-Based Proof Systems with the
Ordered Decision Strategy*, `arXiv:1909.04135`, `doi:10.48550/arXiv.1909.04135`; *SAT 2020*,
`doi:10.1007/978-3-030-51825-7_12`; *SIAM J. Comput.* 2022, `doi:10.1137/20m1362528`),
anchored directly to `CDCLAssertingLearningCore` (`TrailEntry`, `trailAssign`, `isUnitReason`,
`trailWF`) and `SubResolutionHierarchyCore` (`VarOrder`, `VarOrder.reverse`, `OrderedResProof`):
1. **Clause Restrictions, Non-Tautological Normalization, & Exact Resolution (`Section 1`):**
   - `isTautology`, `clauseSatisfiedBy`, `clauseRestrLits`, `mprResolve`, and `ResProof`:
     non-tautological, weakening-free exact resolution DAGs, together with sound contraction of
     arbitrary `DAGResProof`s into `ResProof`s of at most the same size.
2. **Positional `(C, t)` Transition Graph & `C_k(S)` Backtracking (`Section 2`):**
   - `MPRState`, `MPRLearnWitness`, `InSuffixCk` / `InCkSet` (formalizing the inductive backtrack
     sets `C_k(S)`), `Claim 2.9` (`D|_t = 0` and non-tautological resolvability for every
     `D ∈ C_k(S)`), and `MPRAction` (`D(S) ∪ U(S) ∪ L(S)` with Eq. (5) empty-clause priority).
3. **Solver Amendments & `CDCL(A_1, ..., A_r)` (`Section 3`):**
   - Cumulative `Amendment` predicates: `π-D` (`amendPiD`), `DECISION-L`, `FIRST-L`,
     `ASSERTING-L`, `WIDTH-w`, `ALWAYS-C`, `ALWAYS-U`, `ALWAYS-R`, `NEVER-R`, packaged into
     `MPRCDCLRefutation` and `mprCDCLSystem`, with constructive soundness (`mprCDCL_sound`,
     `mprCDCL_sound_unSatWord`).
4. **Symmetric Two-Typed Proof System `π-P₀` (`Section 4`, Def 2.16):**
   - Clause and trail derivations (`PiP0Step`, `PiP0Deriv`, `PiP0Proof`, `piP0System`) with
     polarity-symmetric `Learning`, `Decision`, and `UnitProp` rules and soundness.
-/
namespace PNP.OrderedDecisionCDCLCore
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le cnfSize_append)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.OptimalProofSystems (unSatWord)
open PNP.CDCLAssertingLearningCore
open PNP.RegularResAndROBP (dagStepResolvedVars dagResolvedVarsRun)
open PNP.SubResolutionHierarchyCore

/-! ## Section 1: Clauses, Restrictions, Non-Tautological `ResProof`, & `DAGRes` Contraction -/
/-- Decidable check whether a clause contains a complementary literal pair `l` and `litNeg l`. -/
def isTautology {n : Nat} (c : Clause n) : Bool := c.any (fun l => memBool (litNeg l) c)
/-- Decidable membership predicate matching `x ∈ xs`. -/
theorem memBool_iff_mpr {α : Type} [DecidableEq α] {x : α} {xs : List α} : memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons y ys ih =>
    simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    exact ⟨(fun h => h.elim Or.inl (fun h2 => Or.inr (ih.mp h2))),
      (fun h => h.elim Or.inl (fun h2 => Or.inr (ih.mpr h2)))⟩
/-- Decidable non-membership predicate matching `x ∉ xs`. -/
theorem memBool_false_iff_mpr {α : Type} [DecidableEq α] {x : α} {xs : List α} : memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs
  · exact ⟨(fun _ h => by have := memBool_iff_mpr.mpr h; rw [hm] at this; cases this), (fun _ => rfl)⟩
  · exact ⟨(fun h => by cases h), (fun h => absurd (memBool_iff_mpr.mp hm) h)⟩
/-- Characterization of `isTautology c = false`: no literal and its negation coexist in `c`. -/
theorem isTautology_false_iff {n : Nat} {c : Clause n} : isTautology c = false ↔ ∀ l ∈ c, litNeg l ∉ c := by
  simp only [isTautology, List.any_eq_false, Bool.not_eq_true, memBool_false_iff_mpr]
/-- Every tautological clause evaluates to `true` under every total assignment. -/
theorem clause_eval_of_isTautology {n : Nat} {c : Clause n} (ht : isTautology c = true)
    (a : Assignment n) : Clause.eval c a = true := by
  simp only [isTautology, List.any_eq_true, memBool_iff_mpr] at ht; obtain ⟨l, hl, hneg⟩ := ht; rcases l with ⟨v, s⟩
  cases hav : a v <;> cases s
  · exact (Clause.eval_eq_true_iff c a).mpr ⟨⟨v, false⟩, hl, by simp [Lit.eval, hav]⟩
  · exact (Clause.eval_eq_true_iff c a).mpr ⟨⟨v, false⟩, hneg, by simp [Lit.eval, hav]⟩
  · exact (Clause.eval_eq_true_iff c a).mpr ⟨⟨v, true⟩, hneg, by simp [Lit.eval, hav]⟩
  · exact (Clause.eval_eq_true_iff c a).mpr ⟨⟨v, true⟩, hl, by simp [Lit.eval, hav]⟩
/-- A clause falsified by a consistent partial assignment `ρ` cannot be a tautology. -/
theorem not_isTautology_of_falsifiedBy {n : Nat} {c : Clause n} {ρ : PartialAssign n}
    (hf : c.falsifiedBy ρ = true) : isTautology c = false := by
  refine isTautology_false_iff.mpr fun l hl hneg => ?_; have h1 := (Clause.falsifiedBy_iff ρ c).mp hf l hl
  have h2 := (Clause.falsifiedBy_iff ρ c).mp hf (litNeg l) hneg; simp only [litNeg] at h2; rw [h1] at h2
  cases hs : l.sign <;> simp [hs] at h2
/-- Test whether partial assignment `ρ` satisfies clause `c` (`∃ l ∈ c, ρ l.var = some l.sign`). -/
def clauseSatisfiedBy {n : Nat} (c : Clause n) (ρ : PartialAssign n) : Bool := c.any (fun l => ρ l.var == some l.sign)
/-- Remaining unassigned literals of `c` under partial assignment `ρ`. -/
def clauseRestrLits {n : Nat} (c : Clause n) (ρ : PartialAssign n) : Clause n :=
  dedupLits (c.filter (fun l => (ρ l.var).isNone))
/-- Membership characterization for `clauseRestrLits`. -/
theorem mem_clauseRestrLits {n : Nat} {c : Clause n} {ρ : PartialAssign n} {l : Lit n} :
    l ∈ clauseRestrLits c ρ ↔ l ∈ c ∧ ρ l.var = none := by
  dsimp only [clauseRestrLits]; rw [mem_dedupLits, List.mem_filter, Option.isNone_iff_eq_none]
/-- Characterization of `clauseSatisfiedBy c ρ = true`. -/
theorem clauseSatisfiedBy_eq_true_iff {n : Nat} {c : Clause n} {ρ : PartialAssign n} :
    clauseSatisfiedBy c ρ = true ↔ ∃ l ∈ c, ρ l.var = some l.sign := by
  simp only [clauseSatisfiedBy, List.any_eq_true, beq_iff_eq]
/-- Characterization of `clauseSatisfiedBy c ρ = false`. -/
theorem clauseSatisfiedBy_eq_false_iff {n : Nat} {c : Clause n} {ρ : PartialAssign n} :
    clauseSatisfiedBy c ρ = false ↔ ∀ l ∈ c, ρ l.var ≠ some l.sign := by
  simp only [clauseSatisfiedBy, List.any_eq_false, beq_iff_eq]
/-- `C|_ρ = 0` holds iff `C` is falsified by `ρ`, equivalently unsatisfied with empty restriction. -/
theorem falsifiedBy_iff_not_sat_and_nil {n : Nat} {c : Clause n} {ρ : PartialAssign n} : c.falsifiedBy ρ = true ↔
      clauseSatisfiedBy c ρ = false ∧ clauseRestrLits c ρ = [] := by
  constructor
  · intro hf; refine ⟨clauseSatisfiedBy_eq_false_iff.mpr fun l hl heq => ?_, ?_⟩
    · have hfn := (Clause.falsifiedBy_iff ρ c).mp hf l hl; rw [hfn] at heq; cases l.sign <;> simp at heq
    · cases hcr : clauseRestrLits c ρ with
      | nil => rfl
      | cons l ls =>
        have hmem := mem_clauseRestrLits.mp (hcr ▸ List.mem_cons_self)
        have hfn := (Clause.falsifiedBy_iff ρ c).mp hf l hmem.1; rw [hmem.2] at hfn; cases hfn
  · rintro ⟨hns, hnil⟩; refine (Clause.falsifiedBy_iff ρ c).mpr fun l hl => ?_
    cases hrv : ρ l.var with
    | none => have hm : l ∈ clauseRestrLits c ρ := mem_clauseRestrLits.mpr ⟨hl, hrv⟩; rw [hnil] at hm; cases hm
    | some b =>
      have hne : b ≠ l.sign := fun heq => (by subst heq; exact clauseSatisfiedBy_eq_false_iff.mp hns l hl hrv)
      rcases l with ⟨lv, ls⟩
      dsimp only at hrv hne ⊢; rw [Option.some.injEq]; cases b <;> cases ls <;> first | exact absurd rfl hne | rfl
/-- Unit-clause restriction check `C|_ρ = l` (`C` unsatisfied by `ρ` and restricts to unit `l`). -/
def clauseIsUnitUnder {n : Nat} (c : Clause n) (ρ : PartialAssign n) (l : Lit n) : Bool :=
  !clauseSatisfiedBy c ρ && isUnitClause (clauseRestrLits c ρ) l
/-- Specification of `clauseIsUnitUnder c ρ l = true`: `l ∈ c`, `ρ l.var = none`, and every
other literal in `c` is falsified by `ρ`. -/
theorem clauseIsUnitUnder_iff {n : Nat} {c : Clause n} {ρ : PartialAssign n} {l : Lit n} :
    clauseIsUnitUnder c ρ l = true ↔ l ∈ c ∧ ρ l.var = none ∧
      ∀ lt ∈ c, lt = l ∨ lt.falsifiedBy ρ = true := by
  constructor
  · intro h; simp only [clauseIsUnitUnder, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hmem, hall⟩ := isUnitClause_mem h.2; obtain ⟨hlc, hln⟩ := mem_clauseRestrLits.mp hmem
    refine ⟨hlc, hln, fun lt hlt => ?_⟩; cases hrv : ρ lt.var with
    | none => have hmt : lt ∈ clauseRestrLits c ρ := mem_clauseRestrLits.mpr ⟨hlt, hrv⟩; exact Or.inl (hall lt hmt)
    | some b =>
      have hne : b ≠ lt.sign := fun heq => (by subst heq; exact clauseSatisfiedBy_eq_false_iff.mp h.1 lt hlt hrv); right
      rcases lt with ⟨lv, lts⟩
      dsimp only [Lit.falsifiedBy] at hrv hne ⊢; rw [hrv]; cases b <;> cases lts <;> first | exact absurd rfl hne | rfl
  · rintro ⟨hlc, hln, hall⟩; simp only [clauseIsUnitUnder, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨clauseSatisfiedBy_eq_false_iff.mpr fun lt hlt heq => ?_, ?_⟩
    · rcases hall lt hlt with rfl | hf
      · rw [hln] at heq; cases heq
      · have hfn := beq_iff_eq.mp hf; rw [hfn] at heq; cases lt.sign <;> simp at heq
    · rw [isUnitClause_iff]; refine ⟨fun hnil => ?_, fun lt hlt => ?_⟩
      · have hm : l ∈ clauseRestrLits c ρ := mem_clauseRestrLits.mpr ⟨hlc, hln⟩; rw [hnil] at hm; cases hm
      · obtain ⟨hltc, hltn⟩ := mem_clauseRestrLits.mp hlt
        rcases hall lt hltc with rfl | hf
        · rfl
        · have hfn := beq_iff_eq.mp hf; rw [hltn] at hfn; cases hfn
/-- Membership equality predicate between two clauses as sets of literals. -/
def clauseSetEq {n : Nat} (c₁ c₂ : Clause n) : Bool := c₁.all (fun l => memBool l c₂) && c₂.all (fun l => memBool l c₁)
/-- Specification of `clauseSetEq c₁ c₂ = true`. -/
theorem clauseSetEq_iff {n : Nat} {c₁ c₂ : Clause n} : clauseSetEq c₁ c₂ = true ↔ ∀ l, l ∈ c₁ ↔ l ∈ c₂ := by
  simp only [clauseSetEq, Bool.and_eq_true, List.all_eq_true, memBool_iff_mpr]
  exact ⟨fun ⟨h1, h2⟩ l => ⟨h1 l, h2 l⟩, fun h => ⟨fun l hl => (h l).mp hl, fun l hl => (h l).mpr hl⟩⟩
/-- Symmetric `clauseSetEq` implies identical evaluation on every assignment. -/
theorem clauseSetEq_eval {n : Nat} {c₁ c₂ : Clause n} (h : clauseSetEq c₁ c₂ = true)
    (a : Assignment n) : Clause.eval c₁ a = Clause.eval c₂ a := by
  have heq := clauseSetEq_iff.mp h; cases h1 : Clause.eval c₁ a <;> cases h2 : Clause.eval c₂ a
  · rfl
  · obtain ⟨l, hl, hv⟩ := (Clause.eval_eq_true_iff c₂ a).mp h2
    have := (Clause.eval_eq_true_iff c₁ a).mpr ⟨l, (heq l).mpr hl, hv⟩; rw [h1] at this; cases this
  · obtain ⟨l, hl, hv⟩ := (Clause.eval_eq_true_iff c₁ a).mp h1
    have := (Clause.eval_eq_true_iff c₂ a).mpr ⟨l, (heq l).mp hl, hv⟩; rw [h2] at this; cases this
  · rfl
/-- Distinct variables appearing in clause `c`, deduplicated. -/
def clauseVars {n : Nat} (c : Clause n) : List (Fin n) := dedupLits (c.map Lit.var)
/-- Membership in `clauseVars c`. -/
theorem mem_clauseVars {n : Nat} {c : Clause n} {v : Fin n} : v ∈ clauseVars c ↔ ∃ l ∈ c, l.var = v := by
  simp only [clauseVars, mem_dedupLits, List.mem_map]
/-- `clauseVars c` has no duplicate variables. -/
theorem nodup_clauseVars {n : Nat} (c : Clause n) : (clauseVars c).Nodup := nodup_dedupLits _
/-- Distinct variables appearing anywhere in a CNF `τ`. -/
def cnfVars {n : Nat} (cnf : CNF n) : List (Fin n) := dedupLits (cnf.flatMap clauseVars)
/-- Membership in `cnfVars cnf`. -/
theorem mem_cnfVars {n : Nat} {cnf : CNF n} {v : Fin n} : v ∈ cnfVars cnf ↔ ∃ c ∈ cnf, ∃ l ∈ c, l.var = v := by
  simp only [cnfVars, mem_dedupLits, List.mem_flatMap, mem_clauseVars]
/-- Canonical non-tautological exact resolution step on pivot `v`: deduplicated union of
`cL \ {⟨v, true⟩}` and `cR \ {⟨v, false⟩}`. -/
def mprResolve {n : Nat} (cL cR : Clause n) (v : Fin n) : Clause n := exactResolvent cL cR v
/-- Membership characterization for `mprResolve`. -/
theorem mem_mprResolve {n : Nat} (cL cR : Clause n) (v : Fin n) (lt : Lit n) : lt ∈ mprResolve cL cR v ↔
      (lt ≠ ⟨v, true⟩ ∧ lt ∈ cL) ∨ (lt ≠ ⟨v, false⟩ ∧ lt ∈ cR) := mem_exactResolvent cL cR v lt
/-- `mprResolve cL cR v` is duplicate-free. -/
theorem nodup_mprResolve {n : Nat} (cL cR : Clause n) (v : Fin n) : (mprResolve cL cR v).Nodup := nodup_dedupLits _
/-- Orientation-aware exact resolution between `D'` (containing `litNeg eLit`) and reason
clause `rC` (containing `eLit`). -/
def mprResolveUnit {n : Nat} (D' rC : Clause n) (eLit : Lit n) : Clause n :=
  if eLit.sign then mprResolve rC D' eLit.var else mprResolve D' rC eLit.var
/-- Membership characterization for `mprResolveUnit`. -/
theorem mem_mprResolveUnit {n : Nat} (D' rC : Clause n) (eLit lt : Lit n) : lt ∈ mprResolveUnit D' rC eLit ↔
      (lt ≠ litNeg eLit ∧ lt ∈ D') ∨ (lt ≠ eLit ∧ lt ∈ rC) := by
  dsimp only [mprResolveUnit]; cases hs : eLit.sign with
  | true =>
    simp only [↓reduceIte, mem_mprResolve]
    have hpos : (⟨eLit.var, true⟩ : Lit n) = eLit := by
      rcases eLit with ⟨v, s⟩; dsimp only at hs; subst hs; rfl
    have hneg : (⟨eLit.var, false⟩ : Lit n) = litNeg eLit := (by simp [litNeg, hs]); rw [hpos, hneg]
    exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_mprResolve]
    have hneg : (⟨eLit.var, true⟩ : Lit n) = litNeg eLit := (by simp [litNeg, hs])
    have hpos : (⟨eLit.var, false⟩ : Lit n) = eLit := by
      rcases eLit with ⟨v, s⟩; dsimp only at hs; subst hs; rfl
    rw [hneg, hpos]
/-- `mprResolveUnit D' rC eLit` is duplicate-free. -/
theorem nodup_mprResolveUnit {n : Nat} (D' rC : Clause n) (eLit : Lit n) : (mprResolveUnit D' rC eLit).Nodup := by
  dsimp only [mprResolveUnit]; split_ifs <;> exact nodup_mprResolve _ _ _
/-- Exact non-tautological resolution proof step (without weakening). -/
inductive ResStep (n : Nat) where
  -- Input axiom clause from the target CNF (deduplicated and non-tautological).
  | axiomClause (c : Clause n)
  -- Exact non-tautological resolution on variable `v` from left (`⟨v, true⟩`) and right (`⟨v, false⟩`).
  | resolve (v : Fin n) (iL iR : Nat) (c : Clause n)
  deriving DecidableEq, Repr
/-- Clause produced by a `ResStep n`. -/
def ResStep.clause {n : Nat} : ResStep n → Clause n
  | .axiomClause c => c
  | .resolve _ _ _ c => c
/-- Local validity of a `ResStep n` relative to `cnf` and previously derived clauses `prev`:
enforces exact resolution, non-tautological conclusions, and duplicate-free clauses. -/
def ResStep.isValid {n : Nat} (cnf : CNF n) (prev : List (Clause n)) : ResStep n → Bool
  | .axiomClause c => !isTautology c && c.Nodup && cnf.any (fun ax => clauseSetEq c ax)
  | .resolve v iL iR c =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR => !isTautology c && c.Nodup && exactResValid cL cR v c
      | _, _ => false
/-- Check validity of a sequence of `ResStep n` steps. -/
def resStepsValid {n : Nat} (cnf : CNF n) : List (Clause n) → List (ResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid cnf prev && resStepsValid cnf (prev ++ [s.clause]) ss
/-- Concatenation law for `resStepsValid`. -/
theorem resStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (Clause n)) (s1 s2 : List (ResStep n)) :
    resStepsValid cnf prev (s1 ++ s2) =
      (resStepsValid cnf prev s1 && resStepsValid cnf (prev ++ s1.map ResStep.clause) s2) := by
  induction s1 generalizing prev with
  | nil => simp [resStepsValid]
  | cons s ss ih =>
    simp only [List.cons_append, resStepsValid, List.map_cons, ih, Bool.and_assoc, List.append_assoc, List.nil_append]
/-- Prefix monotonicity of `resStepsValid`. -/
theorem resStepsValid_take {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (ss : List (ResStep n)) (k : Nat) (hv : resStepsValid cnf prev ss = true) :
    resStepsValid cnf prev (ss.take k) = true := by
  induction k generalizing prev ss with
  | zero => simp [resStepsValid]
  | succ k ih =>
    cases ss with
    | nil => simp [resStepsValid]
    | cons s ss =>
      simp only [List.take_succ_cons, resStepsValid, Bool.and_eq_true] at hv ⊢
      exact ⟨hv.1, ih (prev ++ [s.clause]) ss hv.2⟩
/-- Every clause derived in a valid `ResStep` sequence is non-tautological and duplicate-free. -/
theorem resStepsValid_props {n : Nat} {cnf : CNF n} : ∀ {prev : List (Clause n)} {ss : List (ResStep n)},
      (∀ c ∈ prev, isTautology c = false ∧ c.Nodup) → resStepsValid cnf prev ss = true →
      ∀ s ∈ ss, isTautology s.clause = false ∧ s.clause.Nodup
  | _, [], _, _, s, hs => by cases hs
  | prev, s :: ss, hprev, hv, s', hs' => by
    simp only [resStepsValid, Bool.and_eq_true] at hv
    have hs : isTautology s.clause = false ∧ s.clause.Nodup := by
      cases s with
      | axiomClause c =>
        simp only [ResStep.isValid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv; exact hv.1.1
      | resolve v iL iR c =>
        dsimp only [ResStep.isValid] at hv; rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR <;>
          first | (simp [hL, hR] at hv; done) | skip
        simp only [hL, hR, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv; exact hv.1.1
    rcases List.mem_cons.mp hs' with rfl | hmem
    · exact hs
    · exact resStepsValid_props (fun c hc => by
        rcases List.mem_append.mp hc with h | h
        · exact hprev c h
        · obtain rfl := List.mem_singleton.mp h; exact hs) hv.2 s' hmem
/-- Bundled exact non-tautological resolution refutation of `cnf` deriving `[]`. -/
structure ResProof {n : Nat} (cnf : CNF n) where
  steps : List (ResStep n)
  valid : resStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []
/-- Proof size `π.steps.length` of a `ResProof`. -/
def ResProof.size {n : Nat} {cnf : CNF n} (π : ResProof cnf) : Nat := π.steps.length
/-- Distinct variables appearing in a `ResProof`. -/
def ResProof.vars {n : Nat} {cnf : CNF n} (π : ResProof cnf) : List (Fin n) :=
  dedupLits (π.steps.flatMap (fun s => clauseVars s.clause))
/-- Check whether every literal in `c` has `π`-rank strictly smaller than `k` (`Var^k_π`). -/
def clausePiSmall {n : Nat} (π : VarOrder n) (k : Nat) (c : Clause n) : Bool :=
  c.all (fun lt => decide ((π.toFun lt.var).val < k))
/-- Specification of `clausePiSmall π k c = true`. -/
theorem clausePiSmall_iff {n : Nat} {π : VarOrder n} {k : Nat} {c : Clause n} :
    clausePiSmall π k c = true ↔ ∀ lt ∈ c, (π.toFun lt.var).val < k := by
  simp only [clausePiSmall, List.all_eq_true, decide_eq_true_eq]
/-- `clausePiSmall` is monotone in `k` and downward-closed under clause inclusion. -/
theorem clausePiSmall_mono {n : Nat} {π : VarOrder n} {k₁ k₂ : Nat} {c₁ c₂ : Clause n}
    (hk : k₁ ≤ k₂) (hsub : ∀ lt ∈ c₁, lt ∈ c₂) (hs : clausePiSmall π k₁ c₂ = true) :
    clausePiSmall π k₂ c₁ = true :=
  clausePiSmall_iff.mpr fun lt hlt => Nat.lt_of_lt_of_le (clausePiSmall_iff.mp hs lt (hsub lt hlt)) hk
/-- Accumulated list of resolved variables below each `ResStep` in a sequence. -/
def resStepResolvedVars {n : Nat} (prevV : List (List (Fin n))) : ResStep n → List (Fin n)
  | .axiomClause _ => []
  | .resolve v iL iR _ => v :: (prevV.getD iL [] ++ prevV.getD iR [])
/-- Check that every ancestor resolution variable `u` below `.resolve v iL iR c` satisfies
`(π.toFun v).val < (π.toFun u).val` (`OrderedResProof π.reverse` on `ResStep`). -/
def resStepOrderedDesc {n : Nat} (π : VarOrder n) (prevV : List (List (Fin n))) : ResStep n → Bool
  | .axiomClause _ => true
  | .resolve v iL iR _ =>
      (prevV.getD iL []).all (fun u => decide ((π.toFun v).val < (π.toFun u).val)) &&
      (prevV.getD iR []).all (fun u => decide ((π.toFun v).val < (π.toFun u).val))
/-- Check that for every ancestor variable `u` below `.resolve v iL iR c` with `(π.toFun u).val < k`,
`(π.toFun v).val < (π.toFun u).val` (Definition 3.1 `orderedUpTo π k` condition). -/
def resStepOrderedUpTo {n : Nat} (π : VarOrder n) (k : Nat) (prevV : List (List (Fin n))) : ResStep n → Bool
  | .axiomClause _ => true
  | .resolve v iL iR _ =>
      (prevV.getD iL [] ++ prevV.getD iR []).all
        (fun u => !(decide ((π.toFun u).val < k)) || decide ((π.toFun v).val < (π.toFun u).val))
/-- Sequence check for `resStepOrderedDesc`. -/
def resStepsOrderedDesc {n : Nat} (π : VarOrder n) : List (List (Fin n)) → List (ResStep n) → Bool
  | _, [] => true
  | prevV, s :: ss =>
      resStepOrderedDesc π prevV s &&
      resStepsOrderedDesc π (prevV ++ [resStepResolvedVars prevV s]) ss
/-- Sequence check for `resStepOrderedUpTo π k`. -/
def resStepsOrderedUpTo {n : Nat} (π : VarOrder n) (k : Nat) : List (List (Fin n)) → List (ResStep n) → Bool
  | _, [] => true
  | prevV, s :: ss =>
      resStepOrderedUpTo π k prevV s &&
      resStepsOrderedUpTo π k (prevV ++ [resStepResolvedVars prevV s]) ss
/-- Run `resStepResolvedVars` forward across a list of `ResStep n`. -/
def resResolvedVarsRun {n : Nat} : List (List (Fin n)) → List (ResStep n) → List (List (Fin n))
  | prevV, [] => prevV
  | prevV, s :: ss => resResolvedVarsRun (prevV ++ [resStepResolvedVars prevV s]) ss
/-- Length of `resResolvedVarsRun prevV ss` equals `prevV.length + ss.length`. -/
theorem resResolvedVarsRun_length {n : Nat} (prevV : List (List (Fin n))) (ss : List (ResStep n)) :
    (resResolvedVarsRun prevV ss).length = prevV.length + ss.length := by
  induction ss generalizing prevV with
  | nil => simp [resResolvedVarsRun]
  | cons s ss ih => simp [resResolvedVarsRun, ih]; omega
/-- Prefix invariance for `resResolvedVarsRun`. -/
theorem resResolvedVarsRun_getD_prefix {n : Nat} (prevV : List (List (Fin n)))
    (ss : List (ResStep n)) {i : Nat} (hi : i < prevV.length) :
    (resResolvedVarsRun prevV ss).getD i [] = prevV.getD i [] := by
  induction ss generalizing prevV with
  | nil => rfl
  | cons s ss ih =>
    dsimp only [resResolvedVarsRun]; rw [ih (prevV ++ [resStepResolvedVars prevV s]) (by simp; omega)]
    exact getD_append_left' prevV [resStepResolvedVars prevV s] [] hi
/-- Concatenation law for `resStepsOrderedDesc`. -/
theorem resStepsOrderedDesc_append {n : Nat} (π : VarOrder n) (prevV : List (List (Fin n))) (s₁ s₂ : List (ResStep n)) :
    resStepsOrderedDesc π prevV (s₁ ++ s₂) = (resStepsOrderedDesc π prevV s₁ &&
        resStepsOrderedDesc π (resResolvedVarsRun prevV s₁) s₂) := by
  induction s₁ generalizing prevV with
  | nil => simp [resStepsOrderedDesc, resResolvedVarsRun]
  | cons s ss ih => simp only [List.cons_append, resStepsOrderedDesc, resResolvedVarsRun, ih, Bool.and_assoc]
/-- Concatenation law for `resStepsOrderedUpTo`. -/
theorem resStepsOrderedUpTo_append {n : Nat} (π : VarOrder n) (k : Nat)
    (prevV : List (List (Fin n))) (s₁ s₂ : List (ResStep n)) :
    resStepsOrderedUpTo π k prevV (s₁ ++ s₂) = (resStepsOrderedUpTo π k prevV s₁ &&
        resStepsOrderedUpTo π k (resResolvedVarsRun prevV s₁) s₂) := by
  induction s₁ generalizing prevV with
  | nil => simp [resStepsOrderedUpTo, resResolvedVarsRun]
  | cons s ss ih => simp only [List.cons_append, resStepsOrderedUpTo, resResolvedVarsRun, ih, Bool.and_assoc]
/-- MPR19 `π`-ordered resolution rule on `ResStep n`: every literal in the resolvent `c` has
`π`-rank strictly less than `(π.toFun v).val`. -/
def resStepPiOrdered {n : Nat} (π : VarOrder n) (prev : List (Clause n)) : ResStep n → Bool
  | .axiomClause _ => true
  | .resolve v iL iR c =>
      decide (iL < prev.length && iR < prev.length) &&
      clausePiSmall π (π.toFun v).val c
/-- Sequence check for MPR19 `π`-ordered resolution (`resStepPiOrdered`). -/
def resStepsPiOrdered {n : Nat} (π : VarOrder n) : List (Clause n) → List (ResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => resStepPiOrdered π prev s && resStepsPiOrdered π (prev ++ [s.clause]) ss
/-- Concatenation law for `resStepsPiOrdered`. -/
theorem resStepsPiOrdered_append {n : Nat} (π : VarOrder n) (prev : List (Clause n)) (s₁ s₂ : List (ResStep n)) :
    resStepsPiOrdered π prev (s₁ ++ s₂) = (resStepsPiOrdered π prev s₁ &&
        resStepsPiOrdered π (prev ++ s₁.map ResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [resStepsPiOrdered]
  | cons s ss ih =>
    simp only [List.cons_append, resStepsPiOrdered, List.map_cons, ih, Bool.and_assoc, List.append_assoc]; simp
/-- Step-wise `ResStep` sequence predicate parameterized by a local validity predicate `P`. -/
def resStepsPred {n : Nat} (P : List (Clause n) → ResStep n → Bool) : List (Clause n) → List (ResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => P prev s && resStepsPred P (prev ++ [s.clause]) ss
/-- Concatenation law for `resStepsPred`. -/
theorem resStepsPred_append {n : Nat} (P : List (Clause n) → ResStep n → Bool)
    (prev : List (Clause n)) (s₁ s₂ : List (ResStep n)) :
    resStepsPred P prev (s₁ ++ s₂) =
      (resStepsPred P prev s₁ && resStepsPred P (prev ++ s₁.map ResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [resStepsPred]
  | cons s ss ih =>
    simp only [List.cons_append, resStepsPred, List.map_cons, ih, Bool.and_assoc, List.append_assoc]; simp
/-- Prefix monotonicity of `resStepsPred`. -/
theorem resStepsPred_take {n : Nat} (P : List (Clause n) → ResStep n → Bool)
    (prev : List (Clause n)) (ss : List (ResStep n)) (k : Nat) (h : resStepsPred P prev ss = true) :
    resStepsPred P prev (ss.take k) = true := by
  have h1 : resStepsPred P prev (ss.take k ++ ss.drop k) = true := by simpa [List.take_append_drop] using h
  rw [resStepsPred_append, Bool.and_eq_true] at h1; exact h1.1
/-- Step-wise `DAGResStep` sequence predicate parameterized by a local predicate `P`. -/
def dagStepsPred {n : Nat} (P : List (Clause n) → DAGResStep n → Bool) : List (Clause n) → List (DAGResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => P prev s && dagStepsPred P (prev ++ [s.clause]) ss
/-- Concatenation law for `dagStepsPred`. -/
theorem dagStepsPred_append {n : Nat} (P : List (Clause n) → DAGResStep n → Bool)
    (prev : List (Clause n)) (s₁ s₂ : List (DAGResStep n)) :
    dagStepsPred P prev (s₁ ++ s₂) =
      (dagStepsPred P prev s₁ && dagStepsPred P (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsPred]
  | cons s ss ih =>
    simp only [List.cons_append, dagStepsPred, List.map_cons, ih, Bool.and_assoc, List.append_assoc]; simp
/-- Check Definition 3.1's `orderedUpTo π k` condition on a single `DAGResStep n`. -/
def dagStepOrderedUpTo {n : Nat} (π : VarOrder n) (k : Nat) (prevV : List (List (Fin n))) : DAGResStep n → Bool
  | .axiomClause _ => true
  | .weaken _ _ => true
  | .resolve v iL iR _ =>
      (prevV.getD iL [] ++ prevV.getD iR []).all
        (fun u => !(decide ((π.toFun u).val < k)) || decide ((π.toFun v).val < (π.toFun u).val))
/-- Sequence check for `dagStepOrderedUpTo π k`. -/
def dagStepsOrderedUpTo {n : Nat} (π : VarOrder n) (k : Nat) : List (List (Fin n)) → List (DAGResStep n) → Bool
  | _, [] => true
  | prevV, s :: ss =>
      dagStepOrderedUpTo π k prevV s &&
      dagStepsOrderedUpTo π k (prevV ++ [dagStepResolvedVars prevV s]) ss
/-- Concatenation law for `dagStepsOrderedUpTo`. -/
theorem dagStepsOrderedUpTo_append {n : Nat} (π : VarOrder n) (k : Nat)
    (prevV : List (List (Fin n))) (s₁ s₂ : List (DAGResStep n)) :
    dagStepsOrderedUpTo π k prevV (s₁ ++ s₂) = (dagStepsOrderedUpTo π k prevV s₁ &&
       dagStepsOrderedUpTo π k (dagResolvedVarsRun prevV s₁) s₂) := by
  induction s₁ generalizing prevV with
  | nil => simp [dagStepsOrderedUpTo, dagResolvedVarsRun]
  | cons s ss ih => simp only [List.cons_append, dagStepsOrderedUpTo, dagResolvedVarsRun, ih, Bool.and_assoc]
/-- Append equation for `resResolvedVarsRun`. -/
theorem resResolvedVarsRun_append {n : Nat} (prevV : List (List (Fin n))) (s₁ s₂ : List (ResStep n)) :
    resResolvedVarsRun prevV (s₁ ++ s₂) = resResolvedVarsRun (resResolvedVarsRun prevV s₁) s₂ := by
  induction s₁ generalizing prevV with | nil => rfl | cons _ _ ih => exact ih _
/-- Snoc equation for `resResolvedVarsRun []`. -/
theorem resResolvedVarsRun_snoc {n : Nat} (xs : List (ResStep n)) (st0 : ResStep n) :
    resResolvedVarsRun [] (xs ++ [st0]) =
      resResolvedVarsRun [] xs ++ [resStepResolvedVars (resResolvedVarsRun [] xs) st0] := by
  rw [resResolvedVarsRun_append]; rfl
/-- Prefix monotonicity of `resStepsOrderedDesc`. -/
theorem resStepsOrderedDesc_take {n : Nat} (π : VarOrder n) (prevV : List (List (Fin n)))
    (ss : List (ResStep n)) (k : Nat) :
    resStepsOrderedDesc π prevV ss = true → resStepsOrderedDesc π prevV (ss.take k) = true := by
  intro h
  have h1 : resStepsOrderedDesc π prevV (ss.take k ++ ss.drop k) = true := (by simpa [List.take_append_drop] using h)
  rw [resStepsOrderedDesc_append, Bool.and_eq_true] at h1; exact h1.1
/-- Prefix monotonicity of `resStepsOrderedUpTo`. -/
theorem resStepsOrderedUpTo_take {n : Nat} (π : VarOrder n) (kOrd : Nat)
    (prevV : List (List (Fin n))) (ss : List (ResStep n)) (k : Nat) :
    resStepsOrderedUpTo π kOrd prevV ss = true → resStepsOrderedUpTo π kOrd prevV (ss.take k) = true := by
  intro h
  have h1 : resStepsOrderedUpTo π kOrd prevV (ss.take k ++ ss.drop k) = true := by
    simpa [List.take_append_drop] using h
  rw [resStepsOrderedUpTo_append, Bool.and_eq_true] at h1; exact h1.1
/-- Safe `getElem?` abbreviation for list indexing. -/
abbrev optAt {α : Type} (xs : List α) (i : Nat) : Option α := xs[i]?
/-- Rewrite `xs.getD i d = x` from `xs[i]? = some x`. -/
theorem getD_eq_of_getElem? {α : Type} {xs : List α} {d x : α} {i : Nat} (h : xs[i]? = some x) : xs.getD i d = x := by
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
/-- Rewrite `xs.getD i d = xs[i]` when `i < xs.length`. -/
theorem getD_eq_getElem_of_lt {α : Type} (xs : List α) {d : α} {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := getD_eq_of_getElem? (List.getElem?_eq_getElem hi)
/-- Indexing `(l ++ [x])` at `l.length` returns `x`. -/
theorem getD_singleton_self {α : Type} (l : List α) (x d : α) : (l ++ [x]).getD l.length d = x := by
  rw [getD_append_self]; rfl
/-- Compile a `ResStep n` sequence into `DAGResStep n` using explicit weakening when needed. -/
def resStepToDAGAux {n : Nat} (cnf : CNF n) : List Nat → Nat → List (ResStep n) → List (DAGResStep n)
  | _, _, [] => []
  | idxMap, curLen, .axiomClause c :: ss =>
      match cnf.find? (fun ax => clauseSetEq c ax) with
      | some ax =>
          if c == ax then .axiomClause ax :: resStepToDAGAux cnf (idxMap ++ [curLen]) (curLen + 1) ss
          else .axiomClause ax :: .weaken curLen c :: resStepToDAGAux cnf (idxMap ++ [curLen + 1]) (curLen + 2) ss
      | none => []
  | idxMap, curLen, .resolve v iL iR c :: ss =>
      .resolve v (idxMap.getD iL 0) (idxMap.getD iR 0) c :: resStepToDAGAux cnf (idxMap ++ [curLen]) (curLen + 1) ss
/-- Length bound for `resStepToDAGAux`: at most two `DAGResStep`s per `ResStep`. -/
theorem resStepToDAGAux_length_le {n : Nat} (cnf : CNF n) (idxMap : List Nat) (curLen : Nat) (ss : List (ResStep n)) :
    (resStepToDAGAux cnf idxMap curLen ss).length ≤ 2 * ss.length := by
  induction ss generalizing idxMap curLen with
  | nil => simp [resStepToDAGAux]
  | cons s ss ih =>
    cases s with
    | axiomClause c =>
      dsimp only [resStepToDAGAux]; cases cnf.find? (fun ax => clauseSetEq c ax) with
      | none => simp
      | some _ =>
        dsimp only; split_ifs
        · simp only [List.length_cons]; have := ih (idxMap ++ [curLen]) (curLen + 1); omega
        · simp only [List.length_cons]; have := ih (idxMap ++ [curLen + 1]) (curLen + 2); omega
    | resolve _ _ _ _ =>
      simp only [resStepToDAGAux, List.length_cons]; have := ih (idxMap ++ [curLen]) (curLen + 1); omega
private def ToDAGInv {n : Nat} (reqOrd : Bool) (π : VarOrder n)
    (idxMap : List Nat) (prevR prevD : List (Clause n)) (prevV : List (List (Fin n))) : Prop :=
  idxMap.length = prevR.length ∧ (reqOrd = true → prevV.length = prevD.length) ∧ ∀ i < prevR.length,
    idxMap.getD i 0 < prevD.length ∧ prevD[idxMap.getD i 0]? = prevR[i]? ∧
    (reqOrd = true → ∀ u ∈ prevV.getD (idxMap.getD i 0) [], ∀ lt ∈ prevR.getD i [],
      (π.toFun lt.var).val < (π.toFun u).val)
private theorem toDAGInv_step {n : Nat} {reqOrd : Bool} {π : VarOrder n}
    {idxMap : List Nat} {prevR prevD : List (Clause n)} {prevV : List (List (Fin n))}
    (hI : ToDAGInv reqOrd π idxMap prevR prevD prevV)
    (c : Clause n) (dExtra : List (Clause n)) (vExtra : List (List (Fin n)))
    (newIdx : Nat) (hidx : newIdx < (prevD ++ dExtra).length)
    (hvlen : reqOrd = true → vExtra.length = dExtra.length)
    (hd_eq : optAt (prevD ++ dExtra) newIdx = some c)
    (hord : reqOrd = true → ∀ u ∈ (prevV ++ vExtra).getD newIdx [], ∀ lt ∈ c, (π.toFun lt.var).val < (π.toFun u).val) :
    ToDAGInv reqOrd π (idxMap ++ [newIdx]) (prevR ++ [c]) (prevD ++ dExtra) (prevV ++ vExtra) := by
  refine ⟨by simp [hI.1], fun hr => by simp [hI.2.1 hr, hvlen hr], fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi; by_cases hlt : i < prevR.length
  · rw [getD_append_left' idxMap [newIdx] 0 (hI.1 ▸ hlt)]; obtain ⟨h1, h2, h3⟩ := hI.2.2 i hlt
    refine ⟨by simp only [List.length_append]; omega,
      (by rw [List.getElem?_append_left h1, List.getElem?_append_left hlt, h2]), fun hr u hu lt hlt_m => ?_⟩
    rw [getD_append_left' prevV vExtra [] (hI.2.1 hr ▸ h1)] at hu
    rw [getD_append_left' prevR [c] [] hlt] at hlt_m; exact h3 hr u hu lt hlt_m
  · obtain rfl : i = prevR.length := by omega
    have hg0 : [newIdx].getD 0 0 = newIdx := rfl; rw [← hI.1, getD_append_self, hI.1, hg0]
    refine ⟨hidx,
      (by dsimp only [optAt] at hd_eq; rw [hd_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl),
      fun hr u hu lt hlt_m => ?_⟩
    rw [getD_append_right' prevR [c] [] (Nat.le_refl _), Nat.sub_self] at hlt_m; exact hord hr u hu lt hlt_m
/-- Unified validity, optional `π.reverse`-ordering, and final-clause preservation for `resStepToDAGAux`. -/
theorem resStepToDAGAux_spec {n : Nat} (reqOrd : Bool) (π : VarOrder n) (cnf : CNF n) :
    ∀ (ss : List (ResStep n)) (idxMap : List Nat) (prevR prevD : List (Clause n))
      (prevV : List (List (Fin n))),
      idxMap.length = prevR.length → (reqOrd = true → prevV.length = prevD.length) → (∀ i < prevR.length,
        idxMap.getD i 0 < prevD.length ∧ prevD[idxMap.getD i 0]? = prevR[i]? ∧
        (reqOrd = true → ∀ u ∈ prevV.getD (idxMap.getD i 0) [], ∀ lt ∈ prevR.getD i [],
          (π.toFun lt.var).val < (π.toFun u).val)) →
      resStepsValid cnf prevR ss = true → (reqOrd = true → resStepsPiOrdered π prevR ss = true) →
      let ds := resStepToDAGAux cnf idxMap prevD.length ss
      dagStepsValid cnf prevD ds = true ∧ (reqOrd = true → dagStepsOrdered π.reverse prevV ds = true) ∧
      (∀ hne : ss ≠ [], ∃ hds : ds ≠ [], (ds.getLast hds).clause = (ss.getLast hne).clause) := by
  intro ss; induction ss with
  | nil => intro _ _ _ _ _ _ _ _ _; exact ⟨rfl, (fun _ => rfl), fun h => absurd rfl h⟩
  | cons s ss ih =>
    intro idxMap prevR prevD prevV hLen hVLen hMap hv ho
    have hI : ToDAGInv reqOrd π idxMap prevR prevD prevV := ⟨hLen, hVLen, hMap⟩
    simp only [resStepsValid, Bool.and_eq_true] at hv
    have ho' : reqOrd = true → resStepPiOrdered π prevR s = true ∧
        resStepsPiOrdered π (prevR ++ [s.clause]) ss = true := fun h => by
      have h1 := ho h; simp only [resStepsPiOrdered, Bool.and_eq_true] at h1; exact h1
    have hss_cases : ss = [] ∨ ss ≠ [] := match ss with | [] => Or.inl rfl | _ :: _ => Or.inr (by simp)
    cases s with
    | axiomClause c =>
      have hv1 := hv.1; simp only [ResStep.isValid, Bool.and_eq_true] at hv1
      obtain ⟨ax, hfind, hax_eq⟩ : ∃ ax, cnf.find? (fun x => clauseSetEq c x) = some ax ∧
          clauseSetEq c ax = true := by
        obtain ⟨a, ha, h⟩ := List.any_eq_true.mp hv1.2; cases hf : cnf.find? (fun x => clauseSetEq c x) with
        | none => exact absurd h (List.find?_eq_none.mp hf a ha)
        | some b => exact ⟨b, rfl, List.find?_some hf⟩
      have hax_mem : ax ∈ cnf := List.mem_of_find?_eq_some hfind
      have hsub : ∀ lt ∈ ax, lt ∈ c := fun lt hlt => (clauseSetEq_iff.mp hax_eq lt).mpr hlt
      dsimp only [resStepToDAGAux]; rw [hfind]; by_cases hceq : c = ax
      · simp only [beq_iff_eq.mpr hceq, ↓reduceIte]
        have hstep : (DAGResStep.axiomClause ax).isValid cnf prevD = true := decide_eq_true hax_mem
        have hI1 := toDAGInv_step hI c [ax] [[]] prevD.length (by simp) (fun _ => rfl)
          (by dsimp only [optAt]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hceq]; rfl)
          fun hr u hu => by
            rw [getD_append_right' prevV [[]] [] (by rw [hVLen hr]), hVLen hr, Nat.sub_self] at hu; simp at hu
        have hrec := ih _ _ _ _ hI1.1 hI1.2.1 hI1.2.2 hv.2 (fun h => (ho' h).2); refine ⟨?_, ?_, fun _ => ?_⟩
        · simp only [dagStepsValid, Bool.and_eq_true, hstep, DAGResStep.clause, true_and]
          simpa only [List.length_append, List.length_singleton] using hrec.1
        · intro hr; simp only [dagStepsOrdered, Bool.and_eq_true, dagStepOrdered, dagStepResolvedVars, true_and]
          simpa only [List.length_append, List.length_singleton] using hrec.2.1 hr
        · rcases hss_cases with rfl | hne
          · exact ⟨by simp, by simp [resStepToDAGAux, DAGResStep.clause, ResStep.clause, hceq]⟩
          · obtain ⟨hds, hlast⟩ := hrec.2.2 hne; refine ⟨by simp, ?_⟩
            rw [List.getLast_cons (fun h => hds (by simpa using h))]
            simpa [List.getLast_cons hne, List.length_append] using hlast
      · have hbeq : (c == ax) = false := beq_false_of_ne hceq; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have h1 : (DAGResStep.axiomClause ax).isValid cnf prevD = true := decide_eq_true hax_mem
        have h2 : (DAGResStep.weaken prevD.length c).isValid cnf (prevD ++ [ax]) = true := by
          dsimp only [DAGResStep.isValid]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hsub lt hlt)
        have hI1 := toDAGInv_step hI c [ax, c] [[], []] (prevD.length + 1)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (fun _ => rfl)
          (by dsimp only [optAt]
              rw [List.getElem?_append_right (by omega), show prevD.length + 1 - prevD.length = 1 by omega]; rfl)
          fun hr u hu => by
            rw [getD_append_right' prevV [[], []] [] (by rw [hVLen hr]; omega), hVLen hr,
              show prevD.length + 1 - prevD.length = 1 by omega] at hu; simp at hu
        have hrec := ih _ _ _ _ hI1.1 hI1.2.1 hI1.2.2 hv.2 (fun h => (ho' h).2); refine ⟨?_, ?_, fun _ => ?_⟩
        · simp only [dagStepsValid, Bool.and_eq_true, h1, h2, DAGResStep.clause]
          exact ⟨trivial, by simpa [List.length_append, List.append_assoc] using hrec.1⟩
        · intro hr; simp only [dagStepsOrdered, Bool.and_eq_true, dagStepOrdered, dagStepResolvedVars]
          rw [getD_append_right' prevV [[]] [] (by rw [hVLen hr]), hVLen hr, Nat.sub_self]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, true_and]
          simpa [List.length_append, List.append_assoc] using hrec.2.1 hr
        · rcases hss_cases with rfl | hne
          · exact ⟨by simp, rfl⟩
          · obtain ⟨hds, hlast⟩ := hrec.2.2 hne; refine ⟨by simp, ?_⟩
            rw [List.getLast_cons (by simp), List.getLast_cons (fun h => hds (by simpa using h))]
            simpa [List.getLast_cons hne] using hlast
    | resolve v iL iR c =>
      have hv1 := hv.1; dsimp only [ResStep.isValid] at hv1
      rcases hL : prevR[iL]? with _ | cL <;> rcases hR : prevR[iR]? with _ | cR <;>
        first | (simp [hL, hR] at hv1; done) | skip
      have hltL : iL < prevR.length := (List.getElem?_eq_some_iff.mp hL).1
      have hltR : iR < prevR.length := (List.getElem?_eq_some_iff.mp hR).1
      obtain ⟨jL_lt, hjL_eq, hjL_inv⟩ := hMap iL hltL; obtain ⟨jR_lt, hjR_eq, hjR_inv⟩ := hMap iR hltR
      rw [hL] at hjL_eq; rw [hR] at hjR_eq; simp only [hL, hR, Bool.and_eq_true] at hv1
      have hpiv := exactResValid_pivots hv1.2
      have hstep : (DAGResStep.resolve v (idxMap.getD iL 0) (idxMap.getD iR 0) c).isValid cnf prevD = true :=
        exactResValid_to_dagStep cnf prevD v _ _ c jL_lt jR_lt
          (by rw [getD_eq_of_getElem? hjL_eq, getD_eq_of_getElem? hjR_eq]; exact hv1.2)
      have hstep_ord : reqOrd = true →
          dagStepOrdered π.reverse prevV (.resolve v (idxMap.getD iL 0) (idxMap.getD iR 0) c) = true := fun hr => by
        simp only [dagStepOrdered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        exact ⟨fun u hu =>
            (VarOrder.reverse_lt_iff _ _ _).mpr (hjL_inv hr u hu ⟨v, true⟩ (getD_eq_of_getElem? hL ▸ hpiv.1)),
          fun u hu =>
            (VarOrder.reverse_lt_iff _ _ _).mpr (hjR_inv hr u hu ⟨v, false⟩ (getD_eq_of_getElem? hR ▸ hpiv.2))⟩
      let newV := v :: (prevV.getD (idxMap.getD iL 0) [] ++ prevV.getD (idxMap.getD iR 0) [])
      dsimp only [resStepToDAGAux]; have hI1 := toDAGInv_step hI c [c] [newV] prevD.length (by simp) (fun _ => rfl)
        (by dsimp only [optAt]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
        fun hr u hu lt hlt_m => by
          have ho1 := (ho' hr).1; dsimp only [resStepPiOrdered] at ho1
          simp only [Bool.and_eq_true, clausePiSmall_iff] at ho1
          rw [getD_append_right' prevV [newV] [] (by rw [hVLen hr]), hVLen hr, Nat.sub_self] at hu
          rcases List.mem_cons.mp hu with rfl | hum
          · exact ho1.2 lt hlt_m
          · rcases List.mem_append.mp hum with huL | huR
            · exact Nat.lt_trans (ho1.2 lt hlt_m) (hjL_inv hr u huL ⟨v, true⟩ (getD_eq_of_getElem? hL ▸ hpiv.1))
            · exact Nat.lt_trans (ho1.2 lt hlt_m) (hjR_inv hr u huR ⟨v, false⟩ (getD_eq_of_getElem? hR ▸ hpiv.2))
      have hrec := ih _ _ _ _ hI1.1 hI1.2.1 hI1.2.2 hv.2 (fun h => (ho' h).2); refine ⟨?_, ?_, fun _ => ?_⟩
      · simp only [dagStepsValid, Bool.and_eq_true, hstep, DAGResStep.clause, true_and]
        simpa only [List.length_append, List.length_singleton] using hrec.1
      · intro hr; simp only [dagStepsOrdered, Bool.and_eq_true, hstep_ord hr, dagStepResolvedVars]
        exact ⟨trivial, by simpa only [List.length_append, List.length_singleton] using hrec.2.1 hr⟩
      · rcases hss_cases with rfl | hne
        · exact ⟨by simp, rfl⟩
        · obtain ⟨hds, hlast⟩ := hrec.2.2 hne; refine ⟨by simp, ?_⟩
          rw [List.getLast_cons (fun h => hds (by simpa using h))]
          simpa [List.getLast_cons hne, List.length_append] using hlast
/-- Compile any `ResProof cnf` into a `DAGResProof cnf` of size at most `2 * π.size`. -/
theorem resProof_to_dagRes {n : Nat} {cnf : CNF n} (π : ResProof cnf) : ∃ δ : DAGResProof cnf, δ.size ≤ 2 * π.size := by
  have hsp := resStepToDAGAux_spec false (VarOrder.id n) cnf π.steps [] [] [] []
    rfl (fun h => by cases h) (fun _ h => by simp at h) π.valid (fun h => by cases h)
  obtain ⟨hne, hlast⟩ := hsp.2.2 π.nonempty; refine ⟨⟨resStepToDAGAux cnf [] 0 π.steps, hsp.1, hne, ?_⟩, ?_⟩
  · simp only [List.length_nil] at hlast; rw [hlast]; exact π.last_nil
  · exact resStepToDAGAux_length_le cnf [] 0 π.steps
/-- Choice-free soundness of `ResProof`: any `ResProof cnf` certifies `cnf.Unsatisfiable`. -/
theorem resProof_sound {n : Nat} {cnf : CNF n} (π : ResProof cnf) : cnf.Unsatisfiable := by
  obtain ⟨δ, _⟩ := resProof_to_dagRes π; exact dagRes_sound δ
/-- State for contracting any `DAGResStep` derivation into a non-tautological, weakening-free
`ResStep` sequence while tracking resolved-variable history and source-step provenance. -/
structure ContractDAGState (n : Nat) where
  out : List (ResStep n)
  rv : List (List (Fin n))
  nodeMap : List (Option (Nat × Clause n))
  outSrc : List Nat
/-- Advance `ContractDAGState` by one source step `s` at index `srcIdx`. -/
def contractDAGStep {n : Nat} (st : ContractDAGState n) (srcIdx : Nat) (s : DAGResStep n) : ContractDAGState n :=
  match s with
  | .axiomClause c =>
      let c' := dedupLits c
      if isTautology c' then { st with nodeMap := st.nodeMap ++ [none] }
      else
        { out := st.out ++ [.axiomClause c'], rv := st.rv ++ [[]],
          nodeMap := st.nodeMap ++ [some (st.out.length, c')], outSrc := st.outSrc ++ [srcIdx] }
  | .weaken idx _ => { st with nodeMap := st.nodeMap ++ [st.nodeMap.getD idx none] }
  | .resolve v iL iR c =>
      match st.nodeMap.getD iL none, st.nodeMap.getD iR none with
      | none, none => { st with nodeMap := st.nodeMap ++ [none] }
      | none, some (jR, cR') =>
          if isTautology c then { st with nodeMap := st.nodeMap ++ [none] }
          else { st with nodeMap := st.nodeMap ++ [some (jR, cR')] }
      | some (jL, cL'), none =>
          if isTautology c then { st with nodeMap := st.nodeMap ++ [none] }
          else { st with nodeMap := st.nodeMap ++ [some (jL, cL')] }
      | some (jL, cL'), some (jR, cR') =>
          if !memBool ⟨v, true⟩ cL' then { st with nodeMap := st.nodeMap ++ [some (jL, cL')] }
          else if !memBool ⟨v, false⟩ cR' then { st with nodeMap := st.nodeMap ++ [some (jR, cR')] }
          else
            let c' := mprResolve cL' cR' v
            if isTautology c' then { st with nodeMap := st.nodeMap ++ [none] }
            else
              let newR := v :: (st.rv.getD jL [] ++ st.rv.getD jR [])
              { out := st.out ++ [.resolve v jL jR c'], rv := st.rv ++ [newR],
                nodeMap := st.nodeMap ++ [some (st.out.length, c')], outSrc := st.outSrc ++ [srcIdx] }
/-- Run `contractDAGStep` across a `DAGResStep` list starting at `srcIdx`. -/
def contractDAGRun {n : Nat} (st : ContractDAGState n) (srcIdx : Nat) : List (DAGResStep n) → ContractDAGState n
  | [] => st
  | s :: ss => contractDAGRun (contractDAGStep st srcIdx s) (srcIdx + 1) ss
private theorem clause_no_taut_of_sub {n : Nat} {c₁ c₂ : Clause n}
    (hsub : ∀ l ∈ c₁, l ∈ c₂) (hf : isTautology c₂ = false) : isTautology c₁ = false :=
  isTautology_false_iff.mpr fun l hl hneg =>
    isTautology_false_iff.mp hf l (hsub l hl) (hsub _ hneg)
private theorem taut_side_sub {n : Nat} {cA cB c : Clause n} {la lb : Lit n}
    (ht : isTautology cA = true) (htf : isTautology c = false)
    (hA : ∀ l ∈ cA, l = la ∨ l ∈ c) (hB : ∀ l ∈ cB, l = lb ∨ l ∈ c)
    (hnab : litNeg la = lb) (hne : la ≠ lb) : ∀ l ∈ cB, l ∈ c := by
  rw [isTautology] at ht; obtain ⟨l, hl, hneg⟩ := List.any_eq_true.mp ht; have hnegm := memBool_iff_mpr.mp hneg
  have hlbA : lb ∈ cA := (hA l hl).elim (fun h1 => by subst h1; exact hnab ▸ hnegm) fun hlc =>
    (hA (litNeg l) hnegm).elim (fun h2 => by
      have hllb : l = lb := (litNeg_litNeg l).symm.trans ((congrArg litNeg h2).trans hnab)
      exact hllb ▸ hl) fun hnc => absurd (isTautology_false_iff.mp htf l hlc hnc) (by simp)
  exact fun lt hlt => (hB lt hlt).elim (fun he => he ▸ (hA lb hlbA).elim (fun h1 => absurd h1.symm hne) id) id
/-- Invariant relating a contracted `ResStep` (or dropped tautology `none`) to target clause and resolved vars. -/
def NodeEntryInv {n : Nat} (out : List (ResStep n)) (rv : List (List (Fin n)))
    (tgt : Clause n) (tgtV : List (Fin n)) : Option (Nat × Clause n) → Prop
  | none => isTautology tgt = true
  | some (j, c') =>
      j < out.length ∧ out[j]?.map ResStep.clause = some c' ∧
      isTautology c' = false ∧ c'.Nodup ∧ (∀ l ∈ c', l ∈ tgt) ∧ (∀ u ∈ rv.getD j [], u ∈ tgtV)
/-- Source-provenance invariant linking contracted output step `j` to an earlier DAG step `src < bound`. -/
def SrcEdgeOK {n : Nat} (full : List (DAGResStep n)) (bound : Nat)
    (out : List (ResStep n)) (outSrc : List Nat) (j : Nat) : Prop := ∃ src < bound, outSrc[j]? = some src ∧
    match out[j]?, full[src]? with
    | some (.axiomClause _), some (.axiomClause _) => True
    | some (.resolve v jL jR c'), some (.resolve v' iL iR c₀) =>
        v = v' ∧ jL < j ∧ jR < j ∧ iL < src ∧ iR < src ∧ (∀ l ∈ c', l ∈ c₀) ∧
        (∃ cL' cL₀ sL, out[jL]?.map ResStep.clause = some cL' ∧
          full[iL]? = some sL ∧ sL.clause = cL₀ ∧ ∀ l ∈ cL', l ∈ cL₀) ∧
        (∃ cR' cR₀ sR, out[jR]?.map ResStep.clause = some cR' ∧
          full[iR]? = some sR ∧ sR.clause = cR₀ ∧ ∀ l ∈ cR', l ∈ cR₀)
    | _, _ => False
private theorem srcEdgeOK_ext {n : Nat} {full : List (DAGResStep n)} {bound : Nat}
    {out : List (ResStep n)} {outSrc : List Nat} (hsl : outSrc.length = out.length)
    (extra : List (ResStep n)) (extraS : List Nat) {j : Nat} (hj : j < out.length)
    (hs : SrcEdgeOK full bound out outSrc j) : SrcEdgeOK full (bound + 1) (out ++ extra) (outSrc ++ extraS) j := by
  obtain ⟨src, hslt, hs_eq, hmatch⟩ := hs
  refine ⟨src, Nat.lt_succ_of_lt hslt, by rw [List.getElem?_append_left (hsl ▸ hj)]; exact hs_eq, ?_⟩
  rw [List.getElem?_append_left hj]; rcases hsj : out[j]? with _ | stj
  · rw [hsj] at hmatch; cases full[src]? <;> cases hmatch
  · rcases hfs : full[src]? with _ | fs
    · rw [hsj, hfs] at hmatch; cases stj <;> cases hmatch
    · rw [hsj, hfs] at hmatch; cases stj with
      | axiomClause _ => cases fs <;> first | exact trivial | cases hmatch
      | resolve v jL jR c' =>
        cases fs with
        | axiomClause _ | weaken _ _ => cases hmatch
        | resolve v' iL iR c₀ =>
          obtain ⟨hv', hL, hR, hiL, hiR, hsub, ⟨cL', cL₀, sL, hgL, hfL, hclL, hsL'⟩,
            ⟨cR', cR₀, sR, hgR, hfR, hclR, hsR'⟩⟩ := hmatch
          exact ⟨hv', hL, hR, hiL, hiR, hsub,
            ⟨cL', cL₀, sL, by rw [List.getElem?_append_left (by omega)]; exact hgL, hfL, hclL, hsL'⟩,
            ⟨cR', cR₀, sR, by rw [List.getElem?_append_left (by omega)]; exact hgR, hfR, hclR, hsR'⟩⟩
/-- Inductive invariant preserved by `contractDAGRun`, tracking validity, variable-elimination
orders (`reqDesc`, `reqUp`), step predicate `resPred`, and parent source provenance. -/
structure ContractDAGInv {n : Nat} (π : VarOrder n) (kOrd : Nat)
    (reqDesc reqPred reqUp : Bool) (cnf : CNF n)
    (resPred : List (Clause n) → ResStep n → Bool) (full : List (DAGResStep n))
    (prevC : List (Clause n)) (prevV : List (List (Fin n))) (st : ContractDAGState n) : Prop where
  hml : st.nodeMap.length = prevC.length
  hrv : st.rv = resResolvedVarsRun [] st.out
  hol : st.out.length ≤ prevC.length
  hsl : st.outSrc.length = st.out.length
  hs_lt : ∀ s0 ∈ st.outSrc, s0 < prevC.length
  hpw : List.Pairwise (· < ·) st.outSrc
  hv : resStepsValid cnf [] st.out = true
  hord : reqDesc = true → resStepsOrderedDesc π [] st.out = true
  hpred : reqPred = true → resStepsPred resPred [] st.out = true
  hou : reqUp = true → resStepsOrderedUpTo π kOrd [] st.out = true
  hinv : ∀ i < prevC.length, NodeEntryInv st.out st.rv (prevC.getD i []) (prevV.getD i []) (st.nodeMap.getD i none)
  hsrc : ∀ j < st.out.length, SrcEdgeOK full prevC.length st.out st.outSrc j
private theorem contractDAGInv_noOut {n : Nat} {π : VarOrder n} {kOrd : Nat}
    {reqDesc reqPred reqUp : Bool} {cnf : CNF n}
    {resPred : List (Clause n) → ResStep n → Bool} {full : List (DAGResStep n)}
    {prevC : List (Clause n)} {prevV : List (List (Fin n))} {st : ContractDAGState n}
    (h : ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full prevC prevV st)
    (hvl : prevV.length = prevC.length) (s : DAGResStep n) (opt : Option (Nat × Clause n))
    (hopt : NodeEntryInv st.out st.rv s.clause (dagStepResolvedVars prevV s) opt) :
    ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full (prevC ++ [s.clause])
      (prevV ++ [dagStepResolvedVars prevV s]) { st with nodeMap := st.nodeMap ++ [opt] } :=
  { hml := by simp [h.hml], hrv := h.hrv
    hol := by simp only [List.length_append, List.length_singleton]; exact Nat.le_succ_of_le h.hol
    hsl := h.hsl, hs_lt := fun s0 hs0 => by simp [Nat.lt_succ_of_lt (h.hs_lt s0 hs0)]
    hpw := h.hpw, hv := h.hv, hord := h.hord, hpred := h.hpred, hou := h.hou
    hinv := fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi; by_cases hlt : i < prevC.length
      · rw [getD_append_left' st.nodeMap [opt] none (h.hml ▸ hlt), getD_append_left' prevC [s.clause] [] hlt,
          getD_append_left' prevV [dagStepResolvedVars prevV s] [] (hvl ▸ hlt)]; exact h.hinv i hlt
      · obtain rfl : i = prevC.length := by omega
        rw [← h.hml, getD_append_self, h.hml, getD_append_self,
          getD_append_right' prevV [dagStepResolvedVars prevV s] [] (by rw [hvl]), hvl, Nat.sub_self]
        exact hopt
    hsrc := fun j hj => by
      simpa only [List.append_nil, List.length_append, List.length_singleton] using
        srcEdgeOK_ext h.hsl [] [] hj (h.hsrc j hj) }
private theorem contractDAGInv_push {n : Nat} {π : VarOrder n} {kOrd : Nat} {reqDesc reqPred reqUp : Bool} {cnf : CNF n}
    {resPred : List (Clause n) → ResStep n → Bool} {full : List (DAGResStep n)}
    {prevC : List (Clause n)} {prevV : List (List (Fin n))} {st : ContractDAGState n}
    (h : ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full prevC prevV st)
    (hvl : prevV.length = prevC.length) (s : DAGResStep n) (hfull_eq : full[prevC.length]? = some s)
    (rStep : ResStep n) (newR : List (Fin n)) (hrv_step : newR = resStepResolvedVars st.rv rStep)
    (hr_val : rStep.isValid cnf (st.out.map ResStep.clause) = true)
    (hr_ord : reqDesc = true → resStepOrderedDesc π st.rv rStep = true)
    (hr_pred : reqPred = true → resPred (st.out.map ResStep.clause) rStep = true)
    (hr_up : reqUp = true → resStepOrderedUpTo π kOrd st.rv rStep = true)
    (htf : isTautology rStep.clause = false) (hnd : rStep.clause.Nodup)
    (hcsub : ∀ l ∈ rStep.clause, l ∈ s.clause) (hvsub : ∀ u ∈ newR, u ∈ dagStepResolvedVars prevV s)
    (hsrc_new : match some rStep, some s with
      | some (.axiomClause _), some (.axiomClause _) => True
      | some (.resolve v jL jR c'), some (.resolve v' iL iR c₀) =>
          v = v' ∧ jL < st.out.length ∧ jR < st.out.length ∧ iL < prevC.length ∧ iR < prevC.length ∧
          (∀ l ∈ c', l ∈ c₀) ∧ (∃ cL' cL₀ sL, (optAt (st.out ++ [rStep]) jL).map ResStep.clause = some cL' ∧
            full[iL]? = some sL ∧ sL.clause = cL₀ ∧ ∀ l ∈ cL', l ∈ cL₀) ∧
          (∃ cR' cR₀ sR, (optAt (st.out ++ [rStep]) jR).map ResStep.clause = some cR' ∧
            full[iR]? = some sR ∧ sR.clause = cR₀ ∧ ∀ l ∈ cR', l ∈ cR₀)
      | _, _ => False) :
    ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full (prevC ++ [s.clause])
      (prevV ++ [dagStepResolvedVars prevV s])
      { out := st.out ++ [rStep], rv := st.rv ++ [newR],
        nodeMap := st.nodeMap ++ [some (st.out.length, rStep.clause)], outSrc := st.outSrc ++ [prevC.length] } :=
  have hrv_len : st.rv.length = st.out.length := by rw [h.hrv, resResolvedVarsRun_length, List.length_nil, Nat.zero_add]
  { hml := by simp [h.hml], hrv := by rw [resResolvedVarsRun_snoc, ← h.hrv, hrv_step]
    hol := by simp only [List.length_append, List.length_singleton]; exact Nat.succ_le_succ h.hol
    hsl := by simp [h.hsl]
    hs_lt := fun s0 hs0 => by
      simp only [List.length_append, List.length_singleton]
      exact (List.mem_append.mp hs0).elim (fun h1 => Nat.lt_succ_of_lt (h.hs_lt s0 h1))
        (fun h2 => by rw [List.mem_singleton.mp h2]; exact Nat.lt_succ_self _)
    hpw := List.pairwise_append.mpr ⟨h.hpw, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact h.hs_lt a ha⟩
    hv := by rw [resStepsValid_append, h.hv, Bool.true_and, List.nil_append]; simp [resStepsValid, hr_val]
    hord := fun hd => by
      rw [resStepsOrderedDesc_append, h.hord hd, Bool.true_and, ← h.hrv]; simp [resStepsOrderedDesc, hr_ord hd]
    hpred := fun hh => by
      rw [resStepsPred_append, h.hpred hh, Bool.true_and, List.nil_append]; simp [resStepsPred, hr_pred hh]
    hou := fun hu => by
      rw [resStepsOrderedUpTo_append, h.hou hu, Bool.true_and, ← h.hrv]; simp [resStepsOrderedUpTo, hr_up hu]
    hinv := fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi; by_cases hlt : i < prevC.length
      · rw [getD_append_left' st.nodeMap _ none (h.hml ▸ hlt), getD_append_left' prevC _ [] hlt,
          getD_append_left' prevV _ [] (hvl ▸ hlt)]
        have hi0 := h.hinv i hlt; cases hm : st.nodeMap.getD i none with
        | none => rw [hm] at hi0; exact hi0
        | some p =>
          rcases p with ⟨j, c'⟩; rw [hm] at hi0; dsimp only [NodeEntryInv] at hi0 ⊢
          refine ⟨by simp; omega, ?_, hi0.2.2.1, hi0.2.2.2.1, hi0.2.2.2.2.1, fun u hu => ?_⟩
          · rw [List.getElem?_append_left hi0.1]; exact hi0.2.1
          · rw [getD_append_left' st.rv _ [] (hrv_len ▸ hi0.1)] at hu; exact hi0.2.2.2.2.2 u hu
      · obtain rfl : i = prevC.length := by omega
        rw [← h.hml, getD_append_self, h.hml, getD_append_self]; dsimp only [NodeEntryInv]
        refine ⟨by simp, ?_, htf, hnd, hcsub, fun u hu => ?_⟩
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        · rw [getD_append_right' st.rv [newR] [] (by rw [hrv_len]), hrv_len, Nat.sub_self] at hu
          rw [getD_append_right' prevV [dagStepResolvedVars prevV s] [] (by rw [hvl]), hvl, Nat.sub_self]
          exact hvsub u hu
    hsrc := fun j hj => by
      simp only [List.length_append, List.length_singleton] at hj; by_cases hlt : j < st.out.length
      · simpa only [List.length_append, List.length_singleton] using
          srcEdgeOK_ext h.hsl [rStep] [prevC.length] hlt (h.hsrc j hlt)
      · obtain rfl : j = st.out.length := by omega
        refine ⟨prevC.length, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
        · rw [List.getElem?_append_right (by rw [h.hsl]), h.hsl, Nat.sub_self]; rfl
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hfull_eq]; exact hsrc_new }
private theorem contractDAG_drop_side {n : Nat} {π : VarOrder n} {kOrd : Nat}
    {reqDesc reqPred reqUp : Bool} {cnf : CNF n} {resPred : List (Clause n) → ResStep n → Bool}
    {full : List (DAGResStep n)} {prevC : List (Clause n)} {prevV : List (List (Fin n))}
    {st : ContractDAGState n} (v : Fin n) (iL iR : Nat) (c : Clause n)
    (hvl : prevV.length = prevC.length)
    (h : ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full prevC prevV st)
    (cD cK : Clause n) (vD vK : List (Fin n)) (lD lK : Lit n) (hne : lD ≠ lK) (hn : litNeg lD = lK)
    (hsD : ∀ l ∈ cD, l = lD ∨ l ∈ c) (hsK : ∀ l ∈ cK, l = lK ∨ l ∈ c)
    (hnone : NodeEntryInv st.out st.rv cD vD none) (jK : Nat) (cK' : Clause n)
    (hsome : NodeEntryInv st.out st.rv cK vK (some (jK, cK')))
    (newV : List (Fin n)) (hsubV : ∀ u ∈ st.rv.getD jK [], u ∈ newV)
    (heq_st : contractDAGStep st prevC.length (DAGResStep.resolve v iL iR c) =
      { st with nodeMap := st.nodeMap ++ [if isTautology c then none else some (jK, cK')] })
    (heq_rv : dagStepResolvedVars prevV (DAGResStep.resolve v iL iR c) = newV) :
    ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full
      (prevC ++ [(DAGResStep.resolve v iL iR c).clause])
      (prevV ++ [dagStepResolvedVars prevV (DAGResStep.resolve v iL iR c)])
      (contractDAGStep st prevC.length (DAGResStep.resolve v iL iR c)) := by
  rw [heq_st]; by_cases htc : isTautology c = true
  · simp only [htc, ↓reduceIte]; exact contractDAGInv_noOut h hvl (DAGResStep.resolve v iL iR c) none
      (by simpa [NodeEntryInv, DAGResStep.clause] using htc)
  · have htf := Bool.eq_false_iff.mpr htc; simp only [htf, Bool.false_eq_true, ↓reduceIte]
    exact contractDAGInv_noOut h hvl (DAGResStep.resolve v iL iR c) (some (jK, cK'))
      ⟨hsome.1, hsome.2.1, hsome.2.2.1, hsome.2.2.2.1,
        (fun l hl => taut_side_sub hnone htf hsD hsK hn hne l (hsome.2.2.2.2.1 l hl)),
        fun u hu => heq_rv ▸ hsubV u hu⟩
private theorem contractDAGStep_inv {n : Nat} {π : VarOrder n} {kOrd : Nat} {reqDesc reqPred reqUp : Bool} {cnf : CNF n}
    {dagPred : List (Clause n) → DAGResStep n → Bool} {resPred : List (Clause n) → ResStep n → Bool}
    (hpred_ax : ∀ prevC' c, c ∈ cnf → isTautology (dedupLits c) = false →
      resPred prevC' (.axiomClause (dedupLits c)) = true)
    (hpred_res : ∀ prevC prevC' v iL jL cL cL' iR jR cR cR' c,
      (∀ l ∈ cL', l ∈ cL) → (∀ l ∈ cR', l ∈ cR) → prevC[iL]? = some cL → prevC[iR]? = some cR →
      prevC'[jL]? = some cL' → prevC'[jR]? = some cR' → dagPred prevC (.resolve v iL iR c) = true →
      resPred prevC' (.resolve v jL jR (mprResolve cL' cR' v)) = true)
    {full : List (DAGResStep n)} {prevC : List (Clause n)} {prevV : List (List (Fin n))}
    {st : ContractDAGState n} {s : DAGResStep n}
    (hvl : prevV.length = prevC.length)
    (h : ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full prevC prevV st)
    (hfull_eq : full[prevC.length]? = some s)
    (hfull_p : ∀ i < prevC.length, ∃ s₀, full[i]? = some s₀ ∧ s₀.clause = prevC.getD i [])
    (hdv1 : s.isValid cnf prevC = true) (hdo1 : reqDesc = true → dagStepOrdered π.reverse prevV s = true)
    (hdp1 : reqPred = true → dagPred prevC s = true)
    (hdou1 : reqUp = true → dagStepOrderedUpTo π kOrd prevV s = true) :
    ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full (prevC ++ [s.clause])
      (prevV ++ [dagStepResolvedVars prevV s]) (contractDAGStep st prevC.length s) := by
  cases s with
  | axiomClause c =>
    dsimp only [contractDAGStep]; have hax : c ∈ cnf := of_decide_eq_true hdv1
    by_cases ht : isTautology (dedupLits c) = true
    · simp only [ht, ↓reduceIte]; refine contractDAGInv_noOut h hvl (.axiomClause c) none (by
        dsimp only [NodeEntryInv, DAGResStep.clause]
        by_contra hnt; have := clause_no_taut_of_sub (fun l hl => mem_dedupLits.mp hl) (Bool.eq_false_iff.mpr hnt)
        rw [ht] at this; cases this)
    · have htf := Bool.eq_false_iff.mpr ht; simp only [htf, Bool.false_eq_true, ↓reduceIte]
      refine contractDAGInv_push h hvl (.axiomClause c) hfull_eq (.axiomClause (dedupLits c)) [] rfl
        (by simp only [ResStep.isValid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true]
            exact ⟨⟨htf, nodup_dedupLits c⟩, c, hax, clauseSetEq_iff.mpr fun _ => mem_dedupLits⟩)
        (fun _ => rfl) (fun _ => hpred_ax _ c hax htf) (fun _ => rfl) htf (nodup_dedupLits c)
        (fun l hl => mem_dedupLits.mp hl) (fun _ hu => by cases hu) trivial
  | weaken idx c =>
    dsimp only [contractDAGStep]; dsimp only [DAGResStep.isValid] at hdv1; rcases hg : prevC[idx]? with _ | c₀
    · simp [hg] at hdv1
    · have hlt0 := (List.getElem?_eq_some_iff.mp hg).1; have hc0 : prevC.getD idx [] = c₀ := getD_eq_of_getElem? hg
      have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl => by
        rw [hg] at hdv1; exact of_decide_eq_true (List.all_eq_true.mp hdv1 l hl)
      refine contractDAGInv_noOut h hvl (.weaken idx c) (st.nodeMap.getD idx none) ?_; have hi0 := h.hinv idx hlt0
      cases hm : st.nodeMap.getD idx none with
      | none =>
        rw [hm] at hi0; by_contra hnt
        have := clause_no_taut_of_sub (fun l hl => hsub l (hc0 ▸ hl)) (Bool.eq_false_iff.mpr hnt)
        rw [hi0] at this; cases this
      | some p =>
        rcases p with ⟨j, c'⟩; rw [hm] at hi0; dsimp only [NodeEntryInv] at hi0 ⊢
        exact ⟨hi0.1, hi0.2.1, hi0.2.2.1, hi0.2.2.2.1, fun l hl => hsub l (hc0 ▸ hi0.2.2.2.2.1 l hl), hi0.2.2.2.2.2⟩
  | resolve v iL iR c =>
    dsimp only [DAGResStep.isValid] at hdv1
    rcases hgL : prevC[iL]? with _ | cL <;> rcases hgR : prevC[iR]? with _ | cR <;>
      first | (simp [hgL, hgR] at hdv1; done) | skip
    have hltL := (List.getElem?_eq_some_iff.mp hgL).1; have hltR := (List.getElem?_eq_some_iff.mp hgR).1
    have hcL_eq : prevC.getD iL [] = cL := getD_eq_of_getElem? hgL
    have hcR_eq : prevC.getD iR [] = cR := getD_eq_of_getElem? hgR; rw [hgL, hgR] at hdv1
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hdv1
    obtain ⟨⟨⟨_, _⟩, hsL⟩, hsR⟩ := hdv1; have hiL := h.hinv iL hltL; have hiR := h.hinv iR hltR
    rw [hcL_eq] at hiL; rw [hcR_eq] at hiR; cases hmL : st.nodeMap.getD iL none <;> cases hmR : st.nodeMap.getD iR none
    · rw [hmL] at hiL; rw [hmR] at hiR; dsimp only [contractDAGStep]; rw [hmL, hmR]; dsimp only
      refine contractDAGInv_noOut h hvl (.resolve v iL iR c) none (by
        dsimp only [NodeEntryInv, DAGResStep.clause]; by_contra hnt; have htf := Bool.eq_false_iff.mpr hnt
        have := clause_no_taut_of_sub (taut_side_sub hiL htf hsL hsR rfl (by simp)) htf
        rw [hiR] at this; cases this)
    · rename_i pR; rcases pR with ⟨jR, cR'⟩; rw [hmL] at hiL; rw [hmR] at hiR
      exact contractDAG_drop_side v iL iR c hvl h cL cR _ _ ⟨v, true⟩ ⟨v, false⟩ (by simp) rfl hsL hsR hiL jR cR' hiR
        _ (fun u hu => List.mem_cons_of_mem _ (List.mem_append_right _ (hiR.2.2.2.2.2 u hu)))
        (by dsimp only [contractDAGStep]; rw [hmL, hmR]; dsimp only; split_ifs <;> rfl) rfl
    · rename_i pL; rcases pL with ⟨jL, cL'⟩; rw [hmL] at hiL; rw [hmR] at hiR
      exact contractDAG_drop_side v iL iR c hvl h cR cL _ _ ⟨v, false⟩ ⟨v, true⟩ (by simp) rfl hsR hsL hiR jL cL' hiL
        _ (fun u hu => List.mem_cons_of_mem _ (List.mem_append_left _ (hiL.2.2.2.2.2 u hu)))
        (by dsimp only [contractDAGStep]; rw [hmL, hmR]; dsimp only; split_ifs <;> rfl) rfl
    · rename_i pL pR; rcases pL with ⟨jL, cL'⟩; rcases pR with ⟨jR, cR'⟩
      rw [hmL] at hiL; rw [hmR] at hiR; dsimp only [contractDAGStep]; rw [hmL, hmR]; dsimp only
      by_cases hm1 : memBool ⟨v, true⟩ cL' = false
      · simp only [hm1, Bool.not_false, ↓reduceIte]; have hnin := memBool_false_iff_mpr.mp hm1
        exact contractDAGInv_noOut h hvl (.resolve v iL iR c) (some (jL, cL'))
          ⟨hiL.1, hiL.2.1, hiL.2.2.1, hiL.2.2.2.1,
            (fun l hl => (hsL l (hiL.2.2.2.2.1 l hl)).elim (fun he => absurd (he ▸ hl) hnin) id),
            fun u hu => List.mem_cons_of_mem _ (List.mem_append_left _ (hiL.2.2.2.2.2 u hu))⟩
      · have hm1t := Bool.eq_true_of_not_eq_false hm1; simp only [hm1t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hm2 : memBool ⟨v, false⟩ cR' = false
        · simp only [hm2, Bool.not_false, ↓reduceIte]; have hnin := memBool_false_iff_mpr.mp hm2
          exact contractDAGInv_noOut h hvl (.resolve v iL iR c) (some (jR, cR'))
            ⟨hiR.1, hiR.2.1, hiR.2.2.1, hiR.2.2.2.1,
              (fun l hl => (hsR l (hiR.2.2.2.2.1 l hl)).elim (fun he => absurd (he ▸ hl) hnin) id),
              fun u hu => List.mem_cons_of_mem _ (List.mem_append_right _ (hiR.2.2.2.2.2 u hu))⟩
        · have hm2t := Bool.eq_true_of_not_eq_false hm2; simp only [hm2t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hc'_sub : ∀ l ∈ mprResolve cL' cR' v, l ∈ c := fun l hl =>
            ((mem_mprResolve cL' cR' v l).mp hl).elim
              (fun ⟨hne, hm⟩ => (hsL l (hiL.2.2.2.2.1 l hm)).elim (fun he => absurd he hne) id)
              (fun ⟨hne, hm⟩ => (hsR l (hiR.2.2.2.2.1 l hm)).elim (fun he => absurd he hne) id)
          by_cases htc : isTautology (mprResolve cL' cR' v) = true
          · simp only [htc, ↓reduceIte]; exact contractDAGInv_noOut h hvl _ none (by
              dsimp only [NodeEntryInv, DAGResStep.clause]
              by_contra hnt; have := clause_no_taut_of_sub hc'_sub (Bool.eq_false_iff.mpr hnt)
              rw [htc] at this; cases this)
          · have htf := Bool.eq_false_iff.mpr htc; simp only [htf, Bool.false_eq_true, ↓reduceIte]
            have hex := exactResValid_exactResolvent (memBool_iff_mpr.mp hm1t) (memBool_iff_mpr.mp hm2t)
            obtain ⟨sL, hfL, hsLc⟩ := hfull_p iL hltL; obtain ⟨sR, hfR, hsRc⟩ := hfull_p iR hltR
            refine contractDAGInv_push h hvl (.resolve v iL iR c) hfull_eq
              (.resolve v jL jR (mprResolve cL' cR' v)) (v :: (st.rv.getD jL [] ++ st.rv.getD jR [])) rfl
              (by dsimp only [ResStep.isValid]; rw [List.getElem?_map, List.getElem?_map, hiL.2.1, hiR.2.1]
                  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
                  exact ⟨⟨htf, nodup_mprResolve cL' cR' v⟩, hex⟩)
              (fun hd => by
                have hdo' := hdo1 hd
                simp only [dagStepOrdered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdo'
                simp only [resStepOrderedDesc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
                exact ⟨fun u hu => by rw [← VarOrder.reverse_lt_iff]; exact hdo'.1 u (hiL.2.2.2.2.2 u hu),
                  fun u hu => by rw [← VarOrder.reverse_lt_iff]; exact hdo'.2 u (hiR.2.2.2.2.2 u hu)⟩)
              (fun hp => hpred_res prevC (st.out.map ResStep.clause) v iL jL cL cL' iR jR cR cR' c
                hiL.2.2.2.2.1 hiR.2.2.2.2.1 hgL hgR
                (by rw [List.getElem?_map, hiL.2.1]) (by rw [List.getElem?_map, hiR.2.1]) (hdp1 hp))
              (fun hu => by
                have hdou' := hdou1 hu
                simp only [dagStepOrderedUpTo, resStepOrderedUpTo, List.all_eq_true, Bool.or_eq_true,
                  Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.mem_append] at hdou' ⊢
                exact fun u hum => hum.elim (fun huL => hdou' u (Or.inl (hiL.2.2.2.2.2 u huL)))
                  (fun huR => hdou' u (Or.inr (hiR.2.2.2.2.2 u huR))))
              htf (nodup_mprResolve cL' cR' v) hc'_sub
              (fun u hu => by
                simp only [dagStepResolvedVars, List.mem_cons, List.mem_append] at hu ⊢
                exact hu.elim Or.inl fun h2 => Or.inr (h2.elim
                  (fun hL => Or.inl (hiL.2.2.2.2.2 u hL)) (fun hR => Or.inr (hiR.2.2.2.2.2 u hR))))
              ⟨rfl, hiL.1, hiR.1, hltL, hltR, hc'_sub,
                ⟨cL', cL, sL, by dsimp only [optAt]; rw [List.getElem?_append_left hiL.1]; exact hiL.2.1,
                  hfL, hcL_eq ▸ hsLc, hiL.2.2.2.2.1⟩,
                ⟨cR', cR, sR, by dsimp only [optAt]; rw [List.getElem?_append_left hiR.1]; exact hiR.2.1,
                  hfR, hcR_eq ▸ hsRc, hiR.2.2.2.2.1⟩⟩
/-- Unified correctness theorem for `contractDAGRun`, preserving validity, variable-elimination
orders, monotonic step predicates, and source provenance. -/
theorem contractDAGRun_inv {n : Nat} (π : VarOrder n) (kOrd : Nat) (reqDesc reqPred reqUp : Bool) (cnf : CNF n)
    (dagPred : List (Clause n) → DAGResStep n → Bool) (resPred : List (Clause n) → ResStep n → Bool)
    (hpred_ax : ∀ prevC' c, c ∈ cnf → isTautology (dedupLits c) = false →
      resPred prevC' (.axiomClause (dedupLits c)) = true)
    (hpred_res : ∀ prevC prevC' v iL jL cL cL' iR jR cR cR' c,
      (∀ l ∈ cL', l ∈ cL) → (∀ l ∈ cR', l ∈ cR) → prevC[iL]? = some cL → prevC[iR]? = some cR →
      prevC'[jL]? = some cL' → prevC'[jR]? = some cR' → dagPred prevC (.resolve v iL iR c) = true →
      resPred prevC' (.resolve v jL jR (mprResolve cL' cR' v)) = true)
    (full : List (DAGResStep n)) :
    ∀ (ss : List (DAGResStep n)) (prevC : List (Clause n)) (prevV : List (List (Fin n)))
      (st : ContractDAGState n),
      prevC.length + ss.length ≤ full.length →
      (∀ i < prevC.length, ∃ s₀, full[i]? = some s₀ ∧ s₀.clause = prevC.getD i []) →
      (∀ t (ht : t < ss.length), full[prevC.length + t]? = some (ss[t]'ht)) → prevV.length = prevC.length →
      ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full prevC prevV st → dagStepsValid cnf prevC ss = true →
      (reqDesc = true → dagStepsOrdered π.reverse prevV ss = true) →
      (reqPred = true → dagStepsPred dagPred prevC ss = true) →
      (reqUp = true → dagStepsOrderedUpTo π kOrd prevV ss = true) →
      ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full
        (prevC ++ ss.map DAGResStep.clause) (dagResolvedVarsRun prevV ss)
        (contractDAGRun st prevC.length ss) := by
  intro ss; induction ss with
  | nil =>
    intro _ _ _ _ _ _ _ h _ _ _ _
    simpa only [contractDAGRun, List.map_nil, List.append_nil, dagResolvedVarsRun] using h
  | cons s ss ih =>
    intro prevC prevV st hfl hfull_p hfull_s hvl h hdv hdo hdp hdou; simp only [dagStepsValid, Bool.and_eq_true] at hdv
    have hfull_eq : full[prevC.length]? = some s := by
      have h0 := hfull_s 0 (by simp); simpa [List.getElem_cons_zero] using h0
    have h1 := contractDAGStep_inv hpred_ax hpred_res hvl h hfull_eq hfull_p hdv.1
      (fun hd => ((Bool.and_eq_true _ _).mp (hdo hd)).1)
      (fun hp => ((Bool.and_eq_true _ _).mp (hdp hp)).1)
      (fun hu => ((Bool.and_eq_true _ _).mp (hdou hu)).1)
    have hrec := ih (prevC ++ [s.clause]) (prevV ++ [dagStepResolvedVars prevV s])
      (contractDAGStep st prevC.length s) (by simp at hfl ⊢; omega)
      (fun i hi => by
        simp only [List.length_append, List.length_singleton] at hi; by_cases hlt : i < prevC.length
        · rw [getD_append_left' prevC [s.clause] [] hlt]; exact hfull_p i hlt
        · obtain rfl : i = prevC.length := (by omega)
          rw [getD_append_self]; exact ⟨s, hfull_eq, rfl⟩)
      (fun t ht => by
        have h1' := hfull_s (t + 1) (by simp; omega)
        rw [show prevC.length + (t + 1) = (prevC ++ [s.clause]).length + t by simp; omega] at h1'
        simpa [List.getElem_cons_succ] using h1')
      (by simp [hvl]) h1 hdv.2
      (fun hd => ((Bool.and_eq_true _ _).mp (hdo hd)).2)
      (fun hp => ((Bool.and_eq_true _ _).mp (hdp hp)).2)
      (fun hu => ((Bool.and_eq_true _ _).mp (hdou hu)).2)
    simpa only [contractDAGRun, List.map_cons, List.append_assoc, List.singleton_append,
      List.length_append, List.length_singleton, dagResolvedVarsRun] using hrec
/-- Initial empty `ContractDAGInv` witness. -/
theorem contractDAGInv_empty {n : Nat} (π : VarOrder n) (kOrd : Nat) (reqDesc reqPred reqUp : Bool) (cnf : CNF n)
    (resPred : List (Clause n) → ResStep n → Bool) (full : List (DAGResStep n)) :
    ContractDAGInv π kOrd reqDesc reqPred reqUp cnf resPred full [] [] ⟨[], [], [], []⟩ :=
  { hml := rfl, hrv := rfl, hol := Nat.zero_le _, hsl := rfl,
    hs_lt := (fun _ h => by cases h), hpw := List.Pairwise.nil, hv := rfl,
    hord := (fun _ => rfl), hpred := (fun _ => rfl), hou := (fun _ => rfl),
    hinv := (fun _ h => by cases h), hsrc := (fun _ h => by cases h) }
/-- Contract any general `DAGResProof cnf` into a non-tautological, weakening-free `ResProof cnf`
of size at most `δ.size`. -/
theorem dagRes_to_resProof {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf) : ∃ π : ResProof cnf, π.size ≤ δ.size := by
  have hinv := contractDAGRun_inv (VarOrder.id n) 0 false false false cnf
    (fun _ _ => true) (fun _ _ => true) (by intros; rfl) (by intros; rfl)
    δ.steps δ.steps [] [] ⟨[], [], [], []⟩ (by simp) (fun _ h => by cases h) (fun _ _ => by simp) rfl
    (contractDAGInv_empty _ 0 false false false cnf _ δ.steps)
    δ.valid (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  simp only [List.length_nil, List.nil_append] at hinv; let st' := contractDAGRun ⟨[], [], [], []⟩ 0 δ.steps
  have hpos : 0 < δ.steps.length := List.length_pos_of_ne_nil δ.nonempty
  have hlast_inv := hinv.hinv (δ.steps.length - 1) (by simp; omega)
  have hlast_cl : (δ.steps.map DAGResStep.clause).getD (δ.steps.length - 1) [] = [] := by
    rw [getD_eq_of_getElem? (List.getElem?_eq_getElem (by simp [hpos])), List.getElem_map,
      ← List.getLast_eq_getElem δ.nonempty]; exact δ.last_nil
  rw [hlast_cl] at hlast_inv; cases hm : st'.nodeMap.getD (δ.steps.length - 1) none with
  | none => dsimp only [st'] at hm; rw [hm] at hlast_inv; simp [NodeEntryInv, isTautology] at hlast_inv
  | some p =>
    rcases p with ⟨j, c'⟩; dsimp only [st'] at hm; rw [hm] at hlast_inv
    have hcnil : c' = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by cases hlast_inv.2.2.2.2.1 l hl
    subst hcnil; let pref := st'.out.take (j + 1); have hj_lt : j < st'.out.length := hlast_inv.1
    have hlen : pref.length = j + 1 := by simp only [pref, List.length_take]; omega
    have hne : pref ≠ [] := fun h => by have := congrArg List.length h; rw [hlen] at this; simp at this
    have hval : resStepsValid cnf [] pref = true := resStepsValid_take cnf [] st'.out (j + 1) hinv.hv
    have hlast : (pref.getLast hne).clause = [] := by
      rw [List.getLast_eq_getElem hne]; simp only [pref, hlen, Nat.add_sub_cancel, List.getElem_take]
      have hget := hlast_inv.2.1; rw [List.getElem?_eq_getElem hj_lt, Option.map_some] at hget
      exact Option.some.inj hget
    refine ⟨⟨pref, hval, hne, hlast⟩, ?_⟩; show pref.length ≤ δ.steps.length; rw [hlen]
    have hle_out : st'.out.length ≤ δ.steps.length := by simpa using hinv.hol
    omega

/-! ## Section 2: Positional `(C, t)` Transition Graph & `C_k(S)` Backtracking -/
/-- Solver state `(C, t)` consisting of clause database `db` and newest-first trail `tr`. -/
structure MPRState (n : Nat) where
  db : List (Clause n)
  tr : List (TrailEntry n)
  deriving DecidableEq, Repr
/-- Extract the oldest `k` entries of newest-first trail `tr` (representing prefix `t[≤ k]`). -/
def trailPrefix {n : Nat} (k : Nat) (tr : List (TrailEntry n)) : List (TrailEntry n) := tr.drop (tr.length - k)
/-- `trailPrefix 0 tr = []`. -/
@[simp] theorem trailPrefix_zero {n : Nat} (tr : List (TrailEntry n)) :
    trailPrefix 0 tr = [] := by
  simp [trailPrefix]
/-- `trailPrefix tr.length tr = tr`. -/
@[simp] theorem trailPrefix_full {n : Nat} (tr : List (TrailEntry n)) :
    trailPrefix tr.length tr = tr := by
  simp [trailPrefix]
/-- `trailPrefix` on `e :: rest` recurses to `rest` when `k ≤ rest.length`. -/
theorem trailPrefix_cons_le {n : Nat} {k : Nat} {e : TrailEntry n} {rest : List (TrailEntry n)}
    (hk : k ≤ rest.length) : trailPrefix k (e :: rest) = trailPrefix k rest := by
  dsimp only [trailPrefix]
  rw [List.length_cons, show rest.length + 1 - k = (rest.length - k) + 1 by omega, List.drop_succ_cons]
/-- Length of `trailPrefix k tr` is `min k tr.length`. -/
theorem trailPrefix_length {n : Nat} (k : Nat) (tr : List (TrailEntry n)) :
    (trailPrefix k tr).length = min k tr.length := by
  dsimp only [trailPrefix]; rw [List.length_drop]; omega
/-- Every entry in `trailPrefix k tr` belongs to `tr`. -/
theorem mem_trailPrefix {n : Nat} {k : Nat} {tr : List (TrailEntry n)} {e : TrailEntry n}
    (h : e ∈ trailPrefix k tr) : e ∈ tr := List.mem_of_mem_drop h
/-- Check that every entry in `tr` assigns a distinct variable (`tr` has `Nodup` variables). -/
def trailDistinctVars {n : Nat} : List (TrailEntry n) → Bool
  | [] => true
  | e :: rest => !(trailHasVar rest e.entryLit.var) && trailDistinctVars rest
/-- Variable distinctness implies `(tr.map (fun e => e.entryLit.var)).Nodup`. -/
theorem trailDistinctVars_nodup {n : Nat} : ∀ {tr : List (TrailEntry n)}, trailDistinctVars tr = true →
      (tr.map (fun e => e.entryLit.var)).Nodup
  | [], _ => List.nodup_nil
  | e :: rest, h => by
    simp only [trailDistinctVars, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, trailDistinctVars_nodup h.2⟩; obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
    have hhas := trailHasVar_eq_true.mpr ⟨e', he', heq⟩; rw [hhas] at h; cases h.1
/-- `trailDistinctVars` is preserved on suffixes. -/
theorem trailDistinctVars_tail {n : Nat} {e : TrailEntry n} {rest : List (TrailEntry n)}
    (h : trailDistinctVars (e :: rest) = true) : trailDistinctVars rest = true := by
  simp only [trailDistinctVars, Bool.and_eq_true] at h; exact h.2
/-- If `trailDistinctVars (e :: rest) = true`, then `trailAssign (e :: rest)` agrees with
`trailAssign rest` on every variable assigned by `rest`. -/
theorem trailAssign_cons_of_distinct {n : Nat} {e : TrailEntry n} {rest : List (TrailEntry n)}
    (h : trailDistinctVars (e :: rest) = true) {v : Fin n} {b : Bool}
    (hv : trailAssign rest v = some b) : trailAssign (e :: rest) v = some b := by
  obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some hv
  have hne : v ≠ e.entryLit.var := by
    intro heq
    have hhas : trailHasVar rest e.entryLit.var = true := trailHasVar_eq_true.mpr ⟨e', he', by rw [hl', ← heq]⟩
    simp only [trailDistinctVars, Bool.and_eq_true, Bool.not_eq_true'] at h; rw [hhas] at h; cases h.1
  dsimp only [trailAssign]; rw [assignSet_ne _ hne]; exact hv
/-- Falsification monotonicity along `e :: rest` when `trailDistinctVars (e :: rest) = true`. -/
theorem lit_falsifiedBy_cons_of_distinct {n : Nat} {e : TrailEntry n} {rest : List (TrailEntry n)}
    (h : trailDistinctVars (e :: rest) = true) {l : Lit n}
    (hf : l.falsifiedBy (trailAssign rest) = true) :
    l.falsifiedBy (trailAssign (e :: rest)) = true := by
  dsimp only [Lit.falsifiedBy] at hf ⊢; exact beq_iff_eq.mpr (trailAssign_cons_of_distinct h (beq_iff_eq.mp hf))
/-- Terminal condition for positional CDCL state `S = (C, t)` (Def 2.7):
either `0 ∈ C` or every clause in `C` is satisfied by `t`. -/
def MPRState.isTerminal {n : Nat} (st : MPRState n) : Bool := memBool ([] : Clause n) st.db ||
  st.db.all (fun c => clauseSatisfiedBy c (trailAssign st.tr))
/-- Single reverse-trail backtracking action in `C_k(S)` (Def 2.8):
`none` leaves the clause unchanged; `some (rIdx, nextC)` resolves with `db[rIdx]`. -/
abbrev MPRLearnStep (n : Nat) := Option (Nat × Clause n)
/-- Replay a reverse-trail backtracking chain from newest to oldest along trail `tr`,
matching Definition 2.8's inductive `C_k(S)` construction. -/
def walkMPRLearn {n : Nat} (db : List (Clause n)) :
    List (TrailEntry n) → List (MPRLearnStep n) → Clause n → Option (Clause n)
  | _, [], cur => some cur
  | [], _ :: _, _ => none
  | e :: rest, none :: steps, cur =>
      if e.reason?.isNone || !memBool (litNeg e.entryLit) cur then
        walkMPRLearn db rest steps cur
      else
        none
  | e :: rest, some (rIdx, nextC) :: steps, cur =>
      match e.reason? with
      | none => none
      | some _ =>
          match db[rIdx]? with
          | none => none
          | some rC =>
              if memBool (litNeg e.entryLit) cur &&
                 clauseIsUnitUnder rC (trailAssign rest) e.entryLit &&
                 (nextC == mprResolveUnit cur rC e.entryLit) then
                walkMPRLearn db rest steps nextC
              else
                none
/-- `walkMPRLearn` consumes at most `tr.length` steps. -/
theorem walkMPRLearn_length_le {n : Nat} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)} {steps : List (MPRLearnStep n)} {cur out : Clause n},
      walkMPRLearn db tr steps cur = some out → steps.length ≤ tr.length
  | _, [], _, _, _ => Nat.zero_le _
  | [], _ :: _, _, _, h => by simp [walkMPRLearn] at h
  | e :: rest, none :: steps, cur, out, h => by
    dsimp only [walkMPRLearn] at h; split_ifs at h
    simp only [List.length_cons]; exact Nat.succ_le_succ (walkMPRLearn_length_le h)
  | e :: rest, some (rIdx, nextC) :: steps, cur, out, h => by
    dsimp only [walkMPRLearn] at h; cases hr : e.reason? with
    | none => rw [hr] at h; cases h
    | some _ =>
      rw [hr] at h; dsimp only at h; cases hg : db[rIdx]? with
      | none => rw [hg] at h; cases h
      | some rC =>
        rw [hg] at h; dsimp only at h; split_ifs at h
        simp only [List.length_cons]; exact Nat.succ_le_succ (walkMPRLearn_length_le h)
/-- Semantic soundness of `walkMPRLearn`: any assignment satisfying `db` and `cur` satisfies `out`. -/
theorem walkMPRLearn_sound_eval {n : Nat} {db : List (Clause n)} {a : Assignment n}
    (hdb : ∀ c ∈ db, Clause.eval c a = true) :
    ∀ {tr : List (TrailEntry n)} {steps : List (MPRLearnStep n)} {cur out : Clause n},
      walkMPRLearn db tr steps cur = some out → Clause.eval cur a = true → Clause.eval out a = true
  | _, [], cur, out, h, hc => by simp [walkMPRLearn] at h; cases h; exact hc
  | [], _ :: _, _, _, h, _ => by simp [walkMPRLearn] at h
  | e :: rest, none :: steps, cur, out, h, hc => by
    dsimp only [walkMPRLearn] at h; split_ifs at h
    exact walkMPRLearn_sound_eval hdb h hc
  | e :: rest, some (rIdx, nextC) :: steps, cur, out, h, hc => by
    dsimp only [walkMPRLearn] at h; cases hr : e.reason? with
    | none => rw [hr] at h; cases h
    | some _ =>
      rw [hr] at h; dsimp only at h; cases hg : db[rIdx]? with
      | none => rw [hg] at h; cases h
      | some rC =>
        rw [hg] at h; dsimp only at h; split_ifs at h with hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; have hrC := hdb rC (List.mem_of_getElem? hg)
        have hnext : Clause.eval nextC a = true := by
          rw [hcond.2]; cases hav : a e.entryLit.var == e.entryLit.sign with
          | false =>
            obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff rC a).mp hrC
            have hne : lt ≠ e.entryLit := by
              intro heq; subst heq; dsimp only [Lit.eval] at hev; rw [hev] at hav; cases hav
            exact (Clause.eval_eq_true_iff _ a).mpr
              ⟨lt, (mem_mprResolveUnit cur rC e.entryLit lt).mpr (Or.inr ⟨hne, hlt⟩), hev⟩
          | true =>
            obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff cur a).mp hc
            have hne : lt ≠ litNeg e.entryLit := by
              intro heq; subst heq; rcases e.entryLit with ⟨v, s⟩
              dsimp only [Lit.eval, litNeg] at hev hav; cases s <;> cases h : a v <;> simp_all
            exact (Clause.eval_eq_true_iff _ a).mpr
              ⟨lt, (mem_mprResolveUnit cur rC e.entryLit lt).mpr (Or.inl ⟨hne, hlt⟩), hev⟩
        exact walkMPRLearn_sound_eval hdb h hnext
/-- Witness for learning a clause `learned ∈ C(S)` in Definition 2.8. -/
structure MPRLearnWitness (n : Nat) where
  startIdx : Nat
  steps : List (MPRLearnStep n)
  learned : Clause n
  deriving DecidableEq, Repr
/-- Decidable check that `w` is a valid non-empty backtracking chain in `C(S) = ⋃_{k=1}^r C_k(S)`. -/
def MPRLearnWitness.isValid {n : Nat} (st : MPRState n) (w : MPRLearnWitness n) : Bool := 1 ≤ w.steps.length &&
  match st.db[w.startIdx]? with
  | none => false
  | some c₀ =>
      c₀.falsifiedBy (trailAssign st.tr) &&
      (walkMPRLearn st.db st.tr w.steps (dedupLits c₀) == some w.learned)
/-- Inductive mathematical definition of the backtrack set `C_k(S)` (`k = r + 1` down to `1`),
parameterized by the remaining trail suffix `suf` (`tr = pref ++ suf`). -/
inductive InSuffixCk {n : Nat} (db : List (Clause n)) (tr : List (TrailEntry n)) :
    List (TrailEntry n) → Clause n → Prop
  | base (c₀ : Clause n) (hc : c₀ ∈ db) (hf : c₀.falsifiedBy (trailAssign tr) = true) :
      InSuffixCk db tr tr (dedupLits c₀)
  | skipDec (e : TrailEntry n) (rest : List (TrailEntry n)) (D : Clause n)
      (hd : e.reason? = none) (hprev : InSuffixCk db tr (e :: rest) D) :
      InSuffixCk db tr rest D
  | skipProp (e : TrailEntry n) (rest : List (TrailEntry n)) (D : Clause n)
      (hprop : e.reason?.isSome = true) (hprev : InSuffixCk db tr (e :: rest) D)
      (hnin : litNeg e.entryLit ∉ D) :
      InSuffixCk db tr rest D
  | resolveProp (e : TrailEntry n) (rest : List (TrailEntry n)) (D' rC : Clause n)
      (hprop : e.reason?.isSome = true) (hprev : InSuffixCk db tr (e :: rest) D')
      (hrC : rC ∈ db) (hmem : litNeg e.entryLit ∈ D')
      (hunit : clauseIsUnitUnder rC (trailAssign rest) e.entryLit = true) :
      InSuffixCk db tr rest (mprResolveUnit D' rC e.entryLit)
/-- The backtrack set `C_k(S)` for `1 ≤ k ≤ tr.length + 1`, defined as `InSuffixCk` at `trailPrefix (k - 1) tr`. -/
def InCkSet {n : Nat} (st : MPRState n) (k : Nat) (D : Clause n) : Prop :=
  1 ≤ k ∧ k ≤ st.tr.length + 1 ∧ InSuffixCk st.db st.tr (trailPrefix (k - 1) st.tr) D
/-- Equivalence between explicit `walkMPRLearn` chains and `InSuffixCk`. -/
theorem walkMPRLearn_to_inSuffixCk {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)} :
    ∀ {steps : List (MPRLearnStep n)} {suf : List (TrailEntry n)} {cur out : Clause n},
      InSuffixCk db tr suf cur → walkMPRLearn db suf steps cur = some out → InSuffixCk db tr (suf.drop steps.length) out
  | [], suf, cur, out, hcur, hwalk => by simp only [walkMPRLearn] at hwalk; cases hwalk; simpa using hcur
  | _ :: _, [], _, _, _, hwalk => by simp [walkMPRLearn] at hwalk
  | none :: steps, e :: rest, cur, out, hcur, hwalk => by
    dsimp only [walkMPRLearn] at hwalk; split_ifs at hwalk with hcond
    simp only [List.length_cons, List.drop_succ_cons]; rcases Bool.or_eq_true _ _ |>.mp hcond with hdec | hnin
    · exact walkMPRLearn_to_inSuffixCk
        (InSuffixCk.skipDec e rest cur (Option.isNone_iff_eq_none.mp hdec) hcur) hwalk
    · cases hr : e.reason? with
      | none => exact walkMPRLearn_to_inSuffixCk (InSuffixCk.skipDec e rest cur hr hcur) hwalk
      | some r =>
        exact walkMPRLearn_to_inSuffixCk
          (InSuffixCk.skipProp e rest cur (by simp [hr]) hcur
            (memBool_false_iff_mpr.mp (Bool.eq_false_iff.mpr (by simpa using hnin)))) hwalk
  | some (rIdx, nextC) :: steps, e :: rest, cur, out, hcur, hwalk => by
    dsimp only [walkMPRLearn] at hwalk; cases hr : e.reason? with
    | none => rw [hr] at hwalk; cases hwalk
    | some r =>
      rw [hr] at hwalk; dsimp only at hwalk; cases hg : db[rIdx]? with
      | none => rw [hg] at hwalk; cases hwalk
      | some rC =>
        rw [hg] at hwalk; dsimp only at hwalk; split_ifs at hwalk with hcond
        simp only [Bool.and_eq_true, memBool_iff_mpr, beq_iff_eq] at hcond; rcases hcond with ⟨⟨hc1, hc2⟩, hceq⟩
        rw [hceq] at hwalk; simp only [List.length_cons, List.drop_succ_cons]; exact walkMPRLearn_to_inSuffixCk
          (InSuffixCk.resolveProp e rest cur rC (by simp [hr]) hcur (List.mem_of_getElem? hg) hc1 hc2) hwalk
/-- **Claim 2.9 (`D|_t = 0` for every `D ∈ C_k(S)`):** simultaneously guarantees `D` is
falsified by `trailAssign tr`, non-tautological, and `Nodup`. -/
theorem claim_2_9_inSuffixCk {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)}
    (hd : trailDistinctVars tr = true) :
    ∀ {suf : List (TrailEntry n)} {D : Clause n},
      InSuffixCk db tr suf D → D.falsifiedBy (trailAssign tr) = true ∧ isTautology D = false ∧ D.Nodup ∧
      ∃ pref, tr = pref ++ suf := by
  intro suf D h; induction h with
  | base c₀ _ hf =>
    have hf' : Clause.falsifiedBy (trailAssign tr) (dedupLits c₀) = true :=
      (Clause.falsifiedBy_iff _ _).mpr fun l hl =>
        (Clause.falsifiedBy_iff _ _).mp hf l (mem_dedupLits.mp hl)
    exact ⟨hf', not_isTautology_of_falsifiedBy hf', nodup_dedupLits c₀, [], rfl⟩
  | skipDec e rest D _ _ ih =>
    obtain ⟨hf, ht, hnd, pref, htr⟩ := ih; exact ⟨hf, ht, hnd, pref ++ [e], by simpa [List.append_assoc] using htr⟩
  | skipProp e rest D _ _ _ ih =>
    obtain ⟨hf, ht, hnd, pref, htr⟩ := ih; exact ⟨hf, ht, hnd, pref ++ [e], by simpa [List.append_assoc] using htr⟩
  | resolveProp e rest D' rC _ _ _ _ hunit ih =>
    obtain ⟨hf', _, _, pref, htr⟩ := ih
    have hdist_suf : trailDistinctVars (e :: rest) = true := by
      clear * - hd htr; induction pref generalizing tr with
      | nil => rw [htr] at hd; exact hd
      | cons a as ihp =>
        cases tr with
        | nil => cases htr
        | cons b bs => simp only [List.cons_append, List.cons.injEq] at htr; exact ihp (trailDistinctVars_tail hd) htr.2
    have hagree : ∀ {v : Fin n} {b : Bool},
        trailAssign (e :: rest) v = some b → trailAssign tr v = some b := by
      clear * - hd htr; induction pref generalizing tr with
      | nil => intro v b h; rw [List.nil_append] at htr; rw [htr]; exact h
      | cons a as ihp =>
        cases tr with
        | nil => cases htr
        | cons b' bs =>
          simp only [List.cons_append, List.cons.injEq] at htr; intro v b h
          exact trailAssign_cons_of_distinct hd (ihp (trailDistinctVars_tail hd) htr.2 h)
    have hres_f : (mprResolveUnit D' rC e.entryLit).falsifiedBy (trailAssign tr) = true := by
      refine (Clause.falsifiedBy_iff (trailAssign tr) _).mpr fun lt hlt => ?_
      rcases (mem_mprResolveUnit D' rC e.entryLit lt).mp hlt with ⟨_, hm1⟩ | ⟨hne, hm2⟩
      · exact (Clause.falsifiedBy_iff (trailAssign tr) D').mp hf' lt hm1
      · obtain ⟨_, _, hall⟩ := clauseIsUnitUnder_iff.mp hunit
        rcases hall lt hm2 with rfl | hfr
        · exact absurd rfl hne
        · exact hagree (beq_iff_eq.mp (lit_falsifiedBy_cons_of_distinct hdist_suf hfr))
    exact ⟨hres_f, not_isTautology_of_falsifiedBy hres_f, nodup_mprResolveUnit D' rC e.entryLit,
      pref ++ [e], by simpa [List.append_assoc] using htr⟩
/-- Actions in `Actions(S) = D(S) ∪ U(S) ∪ L(S)` (Definition 2.8). -/
inductive MPRAction (n : Nat) where
  -- Decision `x_i =^d a` on unassigned variable `l.var`.
  | decide (l : Lit n)
  -- Unit propagation `x_i =^u a` from `db[rIdx]`.
  | unitProp (rIdx : Nat) (l : Lit n)
  -- Clause learning `(C, t*)` keeping oldest `backLen` trail entries.
  | learn (w : MPRLearnWitness n) (backLen : Nat)
  deriving DecidableEq, Repr
/-- Basic membership check for `Actions(S)` (prior to Eq. (5) `0 ∈ C(S)` override). -/
def MPRAction.basicValid {n : Nat} (st : MPRState n) : MPRAction n → Bool
  | .decide l => !(trailHasVar st.tr l.var)
  | .unitProp rIdx l =>
      !(trailHasVar st.tr l.var) &&
      match st.db[rIdx]? with
      | none => false
      | some rC => clauseIsUnitUnder rC (trailAssign st.tr) l
  | .learn w backLen =>
      w.isValid st &&
      if w.learned.isEmpty then
        Decidable.decide (backLen = 0)
      else
        !(st.db.any (fun c => clauseSetEq c w.learned)) &&
        Decidable.decide (backLen ≤ st.tr.length) &&
        !(w.learned.falsifiedBy (trailAssign (trailPrefix backLen st.tr)))
/-- Transition function `Transition_S(A)` (Definition 2.8). -/
def MPRAction.apply {n : Nat} (st : MPRState n) : MPRAction n → MPRState n
  | .decide l => { st with tr := ⟨l, currentLevel st.tr + 1, none⟩ :: st.tr }
  | .unitProp rIdx l => { st with tr := ⟨l, currentLevel st.tr, some rIdx⟩ :: st.tr }
  | .learn w backLen =>
      if w.learned.isEmpty then
        { db := st.db ++ [[]], tr := [] }
      else
        { db := st.db ++ [w.learned], tr := trailPrefix backLen st.tr }
private theorem trailDistinctVars_prefix {n : Nat} (k : Nat) :
    ∀ {tr : List (TrailEntry n)}, trailDistinctVars tr = true → trailDistinctVars (trailPrefix k tr) = true
  | [], _ => by simp [trailPrefix, trailDistinctVars]
  | e :: rest, h => by
    by_cases hk : k ≤ rest.length
    · rw [trailPrefix_cons_le hk]; exact trailDistinctVars_prefix k (trailDistinctVars_tail h)
    · have heq : (e :: rest).length - k = 0 := by simp; omega
      dsimp only [trailPrefix]; rw [heq, List.drop_zero]; exact h
/-- Valid transitions preserve `trailDistinctVars`. -/
theorem trailDistinctVars_step {n : Nat} {st : MPRState n} {act : MPRAction n}
    (hd : trailDistinctVars st.tr = true) (hv : act.basicValid st = true) :
    trailDistinctVars (act.apply st).tr = true := by
  cases act with
  | decide l =>
    dsimp only [MPRAction.basicValid, MPRAction.apply] at hv ⊢; simp only [trailDistinctVars, Bool.and_eq_true]
    exact ⟨hv, hd⟩
  | unitProp rIdx l =>
    dsimp only [MPRAction.basicValid, MPRAction.apply] at hv ⊢; simp only [Bool.and_eq_true] at hv
    simp only [trailDistinctVars, Bool.and_eq_true]; exact ⟨hv.1, hd⟩
  | learn w backLen =>
    dsimp only [MPRAction.apply]; split_ifs
    · rfl
    · exact trailDistinctVars_prefix backLen hd

/-! ## Section 3: Cumulative Amendments & `CDCL(A_1, ..., A_r)` (Defs 2.11–2.12) -/
/-- A solver amendment restricting `Actions(S)` on nonterminal states `S`. -/
abbrev Amendment (n : Nat) := MPRState n → MPRAction n → Prop
/-- **`π-D` (Ordered Decision Strategy):** any decision `x_i =^d a` must choose the
`π`-smallest variable not yet appearing on the trail `st.tr`. -/
def amendPiD {n : Nat} (π : VarOrder n) : Amendment n := fun st act => match act with
    | .decide l => ∀ u : Fin n, trailHasVar st.tr u = false → (π.toFun l.var).val ≤ (π.toFun u).val
    | _ => True
/-- **`ALWAYS-C`:** whenever `st.db` contains a clause falsified by `st.tr`, decision and unit
propagation actions are removed. -/
def amendAlwaysC {n : Nat} : Amendment n := fun st act =>
    (∃ c ∈ st.db, c.falsifiedBy (trailAssign st.tr) = true) →
      match act with
      | .learn _ _ => True
      | _ => False
/-- **`ALWAYS-U`:** whenever `st.db` contains a unit clause under `st.tr`, decision actions are removed. -/
def amendAlwaysU {n : Nat} : Amendment n := fun st act =>
    (∃ c ∈ st.db, ∃ l : Lit n, clauseIsUnitUnder c (trailAssign st.tr) l = true) →
      match act with
      | .decide _ => False
      | _ => True
/-- **`ALWAYS-R`:** every learning transition must restart to the empty trail `Λ` (`backLen = 0`). -/
def amendAlwaysR {n : Nat} : Amendment n := fun _ act => match act with
    | .learn _ backLen => backLen = 0
    | _ => True
/-- **`NEVER-R`:** every non-empty learning transition keeps the longest prefix `t*` of `t`
not falsifying the learned clause. -/
def amendNeverR {n : Nat} : Amendment n := fun st act => match act with
    | .learn w backLen =>
        w.learned ≠ [] → ∀ k ≤ st.tr.length, backLen < k →
          w.learned.falsifiedBy (trailAssign (trailPrefix k st.tr)) = true
    | _ => True
/-- **`DECISION-L`:** shrink `C(S) \ C` to `C_1(S) \ C` (`steps.length = st.tr.length`). -/
def amendDecisionL {n : Nat} : Amendment n := fun st act => match act with
    | .learn w _ => w.learned ≠ [] → w.steps.length = st.tr.length
    | _ => True
/-- **`FIRST-L`:** shrink `C(S) \ C` to clauses obtained by a single resolution between a
conflict clause `D ∈ C` and a unit reason clause `C ∈ C`. -/
def amendFirstL {n : Nat} : Amendment n := fun _ act => match act with
    | .learn w _ =>
        w.learned ≠ [] → ∃ k rIdx nextC,
          w.steps.length = k + 1 ∧ (∀ i < k, w.steps[i]? = some none) ∧ w.steps[k]? = some (some (rIdx, nextC))
    | _ => True
/-- Index of the oldest entry strictly after the newest decision on `tr` (`0` if none). -/
def lastDecisionRemaining {n : Nat} : List (TrailEntry n) → Nat
  | [] => 0
  | e :: rest => if e.reason?.isNone then rest.length + 1 else lastDecisionRemaining rest
/-- **`ASSERTING-L`:** shrink `C(S) \ C` to `⋃_{k=1}^s C_k(S)`, where `s` is the last decision position on `t`. -/
def amendAssertingL {n : Nat} : Amendment n := fun st act => match act with
    | .learn w _ => w.learned ≠ [] → st.tr.length - w.steps.length < lastDecisionRemaining st.tr
    | _ => True
/-- **`WIDTH-w`:** every learned clause must have width at most `wBound` (`≤ wBound` distinct literals). -/
def amendWidth {n : Nat} (wBound : Nat) : Amendment n := fun _ act => match act with
    | .learn w _ => clauseWidth w.learned ≤ wBound
    | _ => True
/-- Cumulative conjunction of a finite list of amendments `A_1, ..., A_r`. -/
def combineAmendments {n : Nat} (ams : List (Amendment n)) : Amendment n := fun st act => ∀ am ∈ ams, am st act
/-- Exact `AllowedActions(S)` predicate for `CDCL(A_1, ..., A_r)` (Definitions 2.11–2.12),
enforcing nonterminality, Eq. (5) empty-clause learning priority, and all active amendments. -/
def AllowedAction {n : Nat} (ams : List (Amendment n)) (st : MPRState n) (act : MPRAction n) : Prop :=
  st.isTerminal = false ∧ act.basicValid st = true ∧ combineAmendments ams st act ∧
  (∀ w backLen, act = .learn w backLen → w.learned ≠ [] → ¬ ∃ w0 : MPRLearnWitness n,
      w0.isValid st = true ∧ w0.learned = [] ∧ MPRAction.basicValid st (.learn w0 0) = true)
/-- Execute a list of `MPRAction`s from state `st`. -/
def mprExec {n : Nat} : MPRState n → List (MPRAction n) → MPRState n
  | st, [] => st
  | st, act :: rest => mprExec (act.apply st) rest
/-- Validity of a partial run under `AllowedAction ams` starting from `st`. -/
def mprStepsAllowed {n : Nat} (ams : List (Amendment n)) : MPRState n → List (MPRAction n) → Prop
  | _, [] => True
  | st, act :: rest => AllowedAction ams st act ∧ mprStepsAllowed ams (act.apply st) rest
/-- Concatenation law for `mprExec`. -/
theorem mprExec_append {n : Nat} (st : MPRState n) (s₁ s₂ : List (MPRAction n)) :
    mprExec st (s₁ ++ s₂) = mprExec (mprExec st s₁) s₂ := by
  induction s₁ generalizing st with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, mprExec, ih]
/-- Concatenation law for `mprStepsAllowed`. -/
theorem mprStepsAllowed_append {n : Nat} (ams : List (Amendment n)) (st : MPRState n) (s₁ s₂ : List (MPRAction n)) :
    mprStepsAllowed ams st (s₁ ++ s₂) ↔
      (mprStepsAllowed ams st s₁ ∧ mprStepsAllowed ams (mprExec st s₁) s₂) := by
  induction s₁ generalizing st with
  | nil => simp [mprStepsAllowed, mprExec]
  | cons a rest ih => simp only [List.cons_append, mprStepsAllowed, mprExec, ih, and_assoc]
/-- Valid `CDCL(ams)` refutation of `cnf`: an allowed run from `(cnf, Λ)` ending with `[] ∈ db`. -/
structure MPRCDCLRefutation {n : Nat} (ams : List (Amendment n)) (cnf : CNF n) where
  steps : List (MPRAction n)
  valid : mprStepsAllowed ams { db := cnf, tr := [] } steps
  refuted : ([] : Clause n) ∈ (mprExec { db := cnf, tr := [] } steps).db
/-- Size of a `MPRCDCLRefutation` measured by transition count `steps.length`. -/
def MPRCDCLRefutation.size {n : Nat} {ams : List (Amendment n)} {cnf : CNF n} (R : MPRCDCLRefutation ams cnf) : Nat :=
  R.steps.length
/-- Semantic invariant along `mprStepsAllowed`: every clause added to `db` is entailed by `st.db`. -/
theorem mprStepsAllowed_sound_eval {n : Nat} {ams : List (Amendment n)} {a : Assignment n} :
    ∀ {st : MPRState n} {steps : List (MPRAction n)},
      (∀ c ∈ st.db, Clause.eval c a = true) → mprStepsAllowed ams st steps →
      ∀ c ∈ (mprExec st steps).db, Clause.eval c a = true
  | _, [], hdb, _, c, hc => hdb c hc
  | st, act :: rest, hdb, ⟨hallow, hrest⟩, c, hc => by
    refine mprStepsAllowed_sound_eval (st := act.apply st) (fun d hd => ?_) hrest c hc; cases act with
    | decide _ => exact hdb d hd
    | unitProp _ _ => exact hdb d hd
    | learn w backLen =>
      have hbv := hallow.2.1; dsimp only [MPRAction.basicValid, MPRLearnWitness.isValid] at hbv
      simp only [Bool.and_eq_true] at hbv; cases hg : st.db[w.startIdx]? with
      | none => rw [hg] at hbv; cases hbv.1.2
      | some c₀ =>
        rw [hg] at hbv; dsimp only at hbv; simp only [Bool.and_eq_true, beq_iff_eq] at hbv
        have hc₀ : Clause.eval c₀ a = true := hdb c₀ (List.mem_of_getElem? hg)
        have hded : Clause.eval (dedupLits c₀) a = true := by
          obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c₀ a).mp hc₀
          exact (Clause.eval_eq_true_iff _ a).mpr ⟨lt, mem_dedupLits.mpr hlt, hev⟩
        have hw_eval : Clause.eval w.learned a = true := walkMPRLearn_sound_eval hdb hbv.1.2.2 hded
        dsimp only [MPRAction.apply] at hd; split_ifs at hd with he
        · rcases List.mem_append.mp hd with h1 | h2
          · exact hdb d h1
          · obtain rfl := List.mem_singleton.mp h2; have hnil : w.learned = [] := List.isEmpty_iff.mp he
            simp [hnil] at hw_eval
        · rcases List.mem_append.mp hd with h1 | h2
          · exact hdb d h1
          · obtain rfl := List.mem_singleton.mp h2; exact hw_eval
/-- **Soundness of `CDCL(A_1, ..., A_r)`:** any refutation certifies `CNF.Unsatisfiable cnf`. -/
theorem mprCDCL_sound {n : Nat} {ams : List (Amendment n)} {cnf : CNF n}
    (R : MPRCDCLRefutation ams cnf) : cnf.Unsatisfiable := by
  intro a; cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
    exfalso; have hnil := mprStepsAllowed_sound_eval (st := { db := cnf, tr := [] })
      (fun c hc => (CNF.eval_eq_true_iff cnf a).mp ha c hc) R.valid [] R.refuted
    cases hnil
/-- Word-level soundness of `CDCL(A_1, ..., A_r)` wired to `OptimalProofSystems.unSatWord`. -/
theorem mprCDCL_sound_unSatWord {n : Nat} {ams : List (Amendment n)} {cnf : CNF n} (R : MPRCDCLRefutation ams cnf) :
    unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (mprCDCL_sound R)
/-- Package any family of amendment lists `amFam` as a `CNFProofSystem`. -/
def mprCDCLSystem (amFam : ∀ n : Nat, List (Amendment n)) : CNFProofSystem where
  Proof := fun {n} cnf => MPRCDCLRefutation (amFam n) cnf
  size := MPRCDCLRefutation.size
  sound := mprCDCL_sound
/-- `CDCL(π-D)` packaged as a `CNFProofSystem` for order family `πFam`. -/
def orderedCDCLBaseSystem (πFam : ∀ n : Nat, VarOrder n) : CNFProofSystem :=
  mprCDCLSystem (fun n => [amendPiD (πFam n)])
/-- `CDCL(π-D, DECISION-L)` packaged as a `CNFProofSystem` for order family `πFam`. -/
def orderedCDCLDecisionSystem (πFam : ∀ n : Nat, VarOrder n) : CNFProofSystem :=
  mprCDCLSystem (fun n => [amendPiD (πFam n), amendDecisionL])
/-- `CDCL(π-D, FIRST-L)` packaged as a `CNFProofSystem` for order family `πFam`. -/
def orderedCDCLFirstSystem (πFam : ∀ n : Nat, VarOrder n) : CNFProofSystem :=
  mprCDCLSystem (fun n => [amendPiD (πFam n), amendFirstL])
/-- `CDCL(π-D, WIDTH-w)` packaged as a `CNFProofSystem` for order family `πFam` and bound `wFam`. -/
def orderedCDCLWidthSystem (πFam : ∀ n : Nat, VarOrder n) (wFam : Nat → Nat) : CNFProofSystem :=
  mprCDCLSystem (fun n => [amendPiD (πFam n), amendWidth (wFam n)])
/-- Existential `CDCL(·-D, DECISION-L)` proof system quantifying over variable order `π`. -/
def orderedCDCLDecisionAnySystem : CNFProofSystem where
  Proof := fun {n} cnf => Σ π : VarOrder n, MPRCDCLRefutation [amendPiD π, amendDecisionL] cnf
  size := fun p => p.2.size
  sound := fun p => mprCDCL_sound p.2
/-- Monotonicity of `mprCDCLSystem`: removing an amendment from `ams₁` to `ams₂` yields a
linear-size `p`-simulation (`size ≤ S`). -/
theorem mprCDCL_p_simulates_subset {am₁ am₂ : ∀ n : Nat, List (Amendment n)} (hsub : ∀ n, ∀ a ∈ am₁ n, a ∈ am₂ n) :
    PSimulates (mprCDCLSystem am₁) (mprCDCLSystem am₂) := by
  refine ⟨1, 1, fun {n cnf} R => ?_⟩
  have hmono : ∀ st steps, mprStepsAllowed (am₂ n) st steps → mprStepsAllowed (am₁ n) st steps := by
    intro st steps hv; induction steps generalizing st with
    | nil => trivial
    | cons act rest ih => refine ⟨⟨hv.1.1, hv.1.2.1, fun a ha => hv.1.2.2.1 a (hsub n a ha), hv.1.2.2.2⟩, ih _ hv.2⟩
  refine ⟨⟨R.steps, hmono _ _ R.valid, R.refuted⟩, ?_⟩
  show R.steps.length ≤ 1 * (R.steps.length + cnfSize cnf + n + 2) ^ 1; rw [Nat.pow_one, Nat.one_mul]; omega
/-- `CDCL(π-D)` `p`-simulates `CDCL(π-D, FIRST-L)` trivially (`≤ S` steps). -/
theorem orderedCDCLBase_p_simulates_first (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (orderedCDCLBaseSystem πFam) (orderedCDCLFirstSystem πFam) :=
  mprCDCL_p_simulates_subset (fun n a ha => by
    simp only [List.mem_singleton] at ha; subst ha; exact List.mem_cons_self)

/-! ## Section 4: Symmetric Two-Typed Proof System `π-P₀` (Definition 2.16) -/
/-- A line of `π-P₀`: either a propositional clause (`Sum.inl`) or a trail (`Sum.inr`). -/
abbrev PiP0Line (n : Nat) := Sum (Clause n) (List (TrailEntry n))
/-- Derivation steps in the two-typed calculus `π-P₀` (Definition 2.16). -/
inductive PiP0Step (n : Nat) where
  -- Input CNF axiom clause `C ∈ τ`.
  | axiomClause (c : Clause n)
  -- Empty trail `Λ`.
  | emptyTrail
  -- Decision rule: `t ⊢ [t, x_i =^d a]` for `π`-smallest unassigned variable `x_i`.
  | decideTrail (tIdx : Nat) (v : Fin n) (a : Bool)
  -- Unit propagation rule: `t, C ⊢ [t, x_i =^u a]` where `C|_t = x_i^a`.
  | unitPropTrail (tIdx cIdx : Nat) (l : Lit n)
  -- Symmetric learning rule: `C ∨ x_i^a, D ∨ x_i^{1-a}, t ⊢ C ∨ D`.
  | learnClause (cLIdx cRIdx tIdx : Nat) (piv : Fin n) (a : Bool) (out : Clause n)
  deriving DecidableEq, Repr
/-- Line produced by a `PiP0Step n` given previously derived lines `prev`. -/
def PiP0Step.line {n : Nat} (prev : List (PiP0Line n)) : PiP0Step n → PiP0Line n
  | .axiomClause c => Sum.inl c
  | .emptyTrail => Sum.inr []
  | .decideTrail tIdx v a =>
      match prev[tIdx]? with
      | some (Sum.inr t) => Sum.inr (⟨⟨v, a⟩, currentLevel t + 1, none⟩ :: t)
      | _ => Sum.inr []
  | .unitPropTrail tIdx cIdx l =>
      match prev[tIdx]? with
      | some (Sum.inr t) => Sum.inr (⟨l, currentLevel t, some cIdx⟩ :: t)
      | _ => Sum.inr []
  | .learnClause _ _ _ _ _ out => Sum.inl out
/-- Predicate checking that all variables of `c` other than `piv` appear strictly before `piv`
on newest-first trail `t`, and `⟨piv, a⟩` is assigned on `t`. -/
def trailHasPivotBefore {n : Nat} (t : List (TrailEntry n)) (c : Clause n) (piv : Fin n) (a : Bool) : Bool :=
  match t with
  | [] => false
  | e :: rest =>
      if e.entryLit.var == piv then
        (e.entryLit.sign == a) &&
        c.all (fun lt => decide (lt.var = piv) || trailHasVar rest lt.var)
      else
        trailHasPivotBefore rest c piv a
/-- Specification of `trailHasPivotBefore t c piv a = true`. -/
theorem trailHasPivotBefore_iff {n : Nat} {t : List (TrailEntry n)} {c : Clause n} {piv : Fin n} {a : Bool} :
    trailHasPivotBefore t c piv a = true ↔ ∃ pref e rest, t = pref ++ e :: rest ∧ (∀ e' ∈ pref, e'.entryLit.var ≠ piv) ∧
        e.entryLit = ⟨piv, a⟩ ∧
        ∀ lt ∈ c, lt.var = piv ∨ trailHasVar rest lt.var = true := by
  induction t with
  | nil =>
    simp only [trailHasPivotBefore, reduceCtorEq, false_iff]; rintro ⟨pref, e, rest, h, _⟩; cases pref <;> simp at h
  | cons x xs ih =>
    dsimp only [trailHasPivotBefore]; by_cases hx : x.entryLit.var = piv
    · simp only [beq_iff_eq.mpr hx, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hs, hall⟩; refine ⟨[], x, xs, rfl, (fun _ h => by cases h), ?_, hall⟩
        rcases x with ⟨⟨xv, xsgn⟩, _, _⟩
        dsimp only at hx hs; subst hx; subst hs; rfl
      · rintro ⟨pref, e, rest, h, hpref, he, hall⟩
        cases pref with
        | nil => simp only [List.nil_append, List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by rw [he], hall⟩
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at h; exact absurd hx (h.1 ▸ hpref y List.mem_cons_self)
    · have hx_b : (x.entryLit.var == piv) = false := beq_false_of_ne hx
      simp only [hx_b, Bool.false_eq_true, ↓reduceIte, ih]; constructor
      · rintro ⟨pref, e, rest, h, hpref, he, hall⟩; refine ⟨x :: pref, e, rest, by simp [h], fun e' he' => ?_, he, hall⟩
        rcases List.mem_cons.mp he' with rfl | hm
        · exact hx
        · exact hpref e' hm
      · rintro ⟨pref, e, rest, h, hpref, he, hall⟩
        cases pref with
        | nil => simp only [List.nil_append, List.cons.injEq] at h; exact absurd (h.1 ▸ he ▸ rfl) hx
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ⟨ys, e, rest, h.2, fun e' he' => hpref e' (List.mem_cons_of_mem _ he'), he, hall⟩
/-- Check whether `v` is the `π`-smallest variable unassigned on trail `t`. -/
def isPiSmallestUnassigned {n : Nat} (π : VarOrder n) (t : List (TrailEntry n)) (v : Fin n) : Bool :=
  !(trailHasVar t v) &&
  (List.finRange n).all (fun u => trailHasVar t u || decide ((π.toFun v).val ≤ (π.toFun u).val))
/-- Specification of `isPiSmallestUnassigned π t v = true`. -/
theorem isPiSmallestUnassigned_iff {n : Nat} {π : VarOrder n} {t : List (TrailEntry n)} {v : Fin n} :
    isPiSmallestUnassigned π t v = true ↔ trailHasVar t v = false ∧
      ∀ u : Fin n, trailHasVar t u = false → (π.toFun v).val ≤ (π.toFun u).val := by
  simp only [isPiSmallestUnassigned, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hall⟩; refine ⟨hv, fun u hu => ?_⟩
    rcases hall u (List.mem_finRange u) with h1 | h2
    · rw [hu] at h1; cases h1
    · exact h2
  · rintro ⟨hv, hall⟩; refine ⟨hv, fun u _ => ?_⟩
    cases hu : trailHasVar t u
    · exact Or.inr (hall u hu)
    · exact Or.inl rfl
/-- Local validity of a `PiP0Step n` under variable order `π` and CNF `cnf` relative to
previously derived lines `prev` (Definition 2.16). -/
def PiP0Step.isValid {n : Nat} (π : VarOrder n) (cnf : CNF n) (prev : List (PiP0Line n)) : PiP0Step n → Bool
  | .axiomClause c => !isTautology c && c.Nodup && cnf.any (fun ax => clauseSetEq c ax)
  | .emptyTrail => true
  | .decideTrail tIdx v _ =>
      match prev[tIdx]? with
      | some (Sum.inr t) => isPiSmallestUnassigned π t v
      | _ => false
  | .unitPropTrail tIdx cIdx l =>
      match prev[tIdx]?, prev[cIdx]? with
      | some (Sum.inr t), some (Sum.inl c) => !(trailHasVar t l.var) && clauseIsUnitUnder c (trailAssign t) l
      | _, _ => false
  | .learnClause cLIdx cRIdx tIdx piv a out =>
      match prev[cLIdx]?, prev[cRIdx]?, prev[tIdx]? with
      | some (Sum.inl cL), some (Sum.inl cR), some (Sum.inr t) =>
          !isTautology out && out.Nodup &&
          (if a then exactResValid cL cR piv out else exactResValid cR cL piv out) &&
          out.falsifiedBy (trailAssign t) &&
          trailHasPivotBefore t cL piv a
      | _, _, _ => false
/-- Check validity of a sequence of `PiP0Step n` steps. -/
def piP0StepsValid {n : Nat} (π : VarOrder n) (cnf : CNF n) : List (PiP0Line n) → List (PiP0Step n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid π cnf prev && piP0StepsValid π cnf (prev ++ [s.line prev]) ss
/-- Accumulated lines produced by running a `PiP0Step` sequence from `prev`. -/
def piP0Exec {n : Nat} : List (PiP0Line n) → List (PiP0Step n) → List (PiP0Line n)
  | prev, [] => prev
  | prev, s :: ss => piP0Exec (prev ++ [s.line prev]) ss
/-- Concatenation law for `piP0Exec`. -/
theorem piP0Exec_append {n : Nat} (prev : List (PiP0Line n)) (s₁ s₂ : List (PiP0Step n)) :
    piP0Exec prev (s₁ ++ s₂) = piP0Exec (piP0Exec prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, piP0Exec, ih]
/-- Concatenation law for `piP0StepsValid`. -/
theorem piP0StepsValid_append {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (prev : List (PiP0Line n)) (s₁ s₂ : List (PiP0Step n)) :
    piP0StepsValid π cnf prev (s₁ ++ s₂) =
      (piP0StepsValid π cnf prev s₁ && piP0StepsValid π cnf (piP0Exec prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [piP0StepsValid, piP0Exec]
  | cons s ss ih => simp only [List.cons_append, piP0StepsValid, piP0Exec, ih, Bool.and_assoc]
/-- Prefix monotonicity of `piP0Exec`: lines already in `prev` keep their indices in `piP0Exec`. -/
theorem piP0Exec_getElem?_prefix {n : Nat} :
    ∀ (prev : List (PiP0Line n)) (ss : List (PiP0Step n)) {i : Nat} {x : PiP0Line n},
      prev[i]? = some x →
      let res := piP0Exec prev ss
      res[i]? = some x := by
  intro prev ss i x h; induction ss generalizing prev with
  | nil => exact h
  | cons s ss ih =>
    have hlt : i < prev.length := (List.getElem?_eq_some_iff.mp h).1
    exact ih (prev ++ [s.line prev]) (by rw [List.getElem?_append_left hlt]; exact h)
/-- Bundled `π-P₀` derivation from `cnf`. -/
structure PiP0Deriv {n : Nat} (π : VarOrder n) (cnf : CNF n) where
  steps : List (PiP0Step n)
  valid : piP0StepsValid π cnf [] steps = true
/-- Bundled `π-P₀` refutation deriving `Sum.inl []` from `cnf`. -/
structure PiP0Proof {n : Nat} (π : VarOrder n) (cnf : CNF n) extends PiP0Deriv π cnf where
  refuted : Sum.inl ([] : Clause n) ∈ piP0Exec [] steps
/-- Size of a `PiP0Proof` measured by total line count `steps.length`. -/
def PiP0Proof.size {n : Nat} {π : VarOrder n} {cnf : CNF n} (p : PiP0Proof π cnf) : Nat := p.steps.length
/-- Semantic soundness invariant for `piP0StepsValid`: every derived clause line evaluates to
`true` under any assignment satisfying `cnf`, and every trail line has `trailDistinctVars`. -/
theorem piP0StepsValid_sound_eval {n : Nat} {π : VarOrder n} {cnf : CNF n} {a : Assignment n}
    (ha : CNF.eval cnf a = true) :
    ∀ {prev : List (PiP0Line n)} {steps : List (PiP0Step n)},
      (∀ c, Sum.inl c ∈ prev → Clause.eval c a = true) → (∀ t, Sum.inr t ∈ prev → trailDistinctVars t = true) →
      piP0StepsValid π cnf prev steps = true → (∀ c, Sum.inl c ∈ piP0Exec prev steps → Clause.eval c a = true) ∧
      (∀ t, Sum.inr t ∈ piP0Exec prev steps → trailDistinctVars t = true)
  | prev, [], hcl, htr, _ => ⟨hcl, htr⟩
  | prev, s :: ss, hcl, htr, hv => by
    simp only [piP0StepsValid, Bool.and_eq_true] at hv; have hs := hv.1
    have hline_cl : ∀ c, s.line prev = Sum.inl c → Clause.eval c a = true := by
      intro c hc; cases s with
      | axiomClause c0 =>
        dsimp only [PiP0Step.line] at hc; cases hc
        simp only [PiP0Step.isValid, Bool.and_eq_true, List.any_eq_true] at hs; obtain ⟨ax, hax, heq⟩ := hs.2
        have hax_ev := (CNF.eval_eq_true_iff cnf a).mp ha ax hax; rwa [clauseSetEq_eval heq a]
      | emptyTrail => cases hc
      | decideTrail tIdx _ _ =>
        dsimp only [PiP0Step.line] at hc; rcases h : prev[tIdx]? with _ | (_ | _) <;> rw [h] at hc <;> cases hc
      | unitPropTrail tIdx _ _ =>
        dsimp only [PiP0Step.line] at hc; rcases h : prev[tIdx]? with _ | (_ | _) <;> rw [h] at hc <;> cases hc
      | learnClause cLIdx cRIdx tIdx piv b out =>
        dsimp only [PiP0Step.line] at hc; cases hc
        dsimp only [PiP0Step.isValid] at hs
        rcases hL : prev[cLIdx]? with _ | lL <;> rcases hR : prev[cRIdx]? with _ | lR <;>
          rcases hT : prev[tIdx]? with _ | lT <;>
          first | (simp [hL, hR, hT] at hs; done) | skip
        cases lL with
        | inr _ => simp [hL] at hs
        | inl cL =>
        cases lR with
        | inr _ => simp [hL, hR] at hs
        | inl cR =>
        cases lT with
        | inl _ => simp [hL, hR, hT] at hs
        | inr t =>
          simp only [hL, hR, hT, Bool.and_eq_true] at hs; have heL := hcl cL (List.mem_of_getElem? hL)
          have heR := hcl cR (List.mem_of_getElem? hR); cases hb : b
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs; exact exactResValid_eval_true hs.1.1.2 heR heL
          · simp only [hb, ↓reduceIte] at hs; exact exactResValid_eval_true hs.1.1.2 heL heR
    have hline_tr : ∀ t, s.line prev = Sum.inr t → trailDistinctVars t = true := by
      intro t ht; cases s with
      | axiomClause _ => cases ht
      | emptyTrail => dsimp only [PiP0Step.line] at ht; cases ht; rfl
      | decideTrail tIdx v b =>
        dsimp only [PiP0Step.line] at ht; dsimp only [PiP0Step.isValid] at hs; rcases hT : prev[tIdx]? with _ | lT
        · rw [hT] at hs; cases hs
        · cases lT with
          | inl _ => rw [hT] at hs; cases hs
          | inr t0 =>
            rw [hT] at ht hs; cases ht
            have hdist0 := htr t0 (List.mem_of_getElem? hT)
            simp only [trailDistinctVars, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨(isPiSmallestUnassigned_iff.mp hs).1, hdist0⟩
      | unitPropTrail tIdx cIdx l =>
        dsimp only [PiP0Step.line] at ht; dsimp only [PiP0Step.isValid] at hs
        rcases hT : prev[tIdx]? with _ | lT <;> rcases hC : prev[cIdx]? with _ | lC
        · simp [hT] at hs
        · simp [hT] at hs
        · simp [hT, hC] at hs
        · cases lT with
          | inl _ => simp [hT, hC] at hs
          | inr t0 =>
            cases lC with
            | inr _ => simp [hT, hC] at hs
            | inl c0 =>
              simp only [hT, hC, Bool.and_eq_true] at hs; rw [hT] at ht; cases ht
              have hdist0 := htr t0 (List.mem_of_getElem? hT); exact (Bool.and_eq_true _ _).mpr ⟨hs.1, hdist0⟩
      | learnClause _ _ _ _ _ _ => cases ht
    refine piP0StepsValid_sound_eval ha (prev := prev ++ [s.line prev]) (fun c hc => ?_)
      (fun t ht => ?_) hv.2
    · rcases List.mem_append.mp hc with h1 | h2
      · exact hcl c h1
      · exact hline_cl c (List.mem_singleton.mp h2).symm
    · rcases List.mem_append.mp ht with h1 | h2
      · exact htr t h1
      · exact hline_tr t (List.mem_singleton.mp h2).symm
/-- **Soundness of `π-P₀`:** any `PiP0Proof π cnf` certifies `cnf.Unsatisfiable`. -/
theorem piP0_sound {n : Nat} {π : VarOrder n} {cnf : CNF n} (p : PiP0Proof π cnf) : cnf.Unsatisfiable := by
  intro a; cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
    exfalso
    have hev := (piP0StepsValid_sound_eval ha (fun _ h => by cases h) (fun _ h => by cases h) p.valid).1 [] p.refuted
    cases hev
/-- Word-level soundness of `π-P₀` wired to `OptimalProofSystems.unSatWord`. -/
theorem piP0_sound_unSatWord {n : Nat} {π : VarOrder n} {cnf : CNF n} (p : PiP0Proof π cnf) :
    unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (piP0_sound p)
/-- `π-P₀` packaged as a `CNFProofSystem` for any variable-order family `πFam`. -/
def piP0System (πFam : ∀ n : Nat, VarOrder n) : CNFProofSystem where
  Proof := fun {n} cnf => PiP0Proof (πFam n) cnf
  size := PiP0Proof.size
  sound := piP0_sound

/-! ## Section 5: `ResProof` Backward-Reachability Pruning & Ancestor-Order Toolkit -/
/-- Shared `dagResolvedVarsRun_length` helper. -/
theorem dagResolvedVarsRun_length {n : Nat} (prevV : List (List (Fin n))) (ss : List (DAGResStep n)) :
    (dagResolvedVarsRun prevV ss).length = prevV.length + ss.length := by
  induction ss generalizing prevV with
  | nil => simp [dagResolvedVarsRun]
  | cons _ _ ih => simp [dagResolvedVarsRun, ih]; omega
/-- Shared `dagResolvedVarsRun_getD_prefix` helper. -/
theorem dagResolvedVarsRun_getD_prefix {n : Nat} (prevV : List (List (Fin n)))
    (ss : List (DAGResStep n)) {i : Nat} (hi : i < prevV.length) :
    (dagResolvedVarsRun prevV ss).getD i [] = prevV.getD i [] := by
  induction ss generalizing prevV with
  | nil => rfl
  | cons s ss ih =>
    dsimp only [dagResolvedVarsRun]; rw [ih (prevV ++ [dagStepResolvedVars prevV s]) (by simp; omega)]
    exact getD_append_left' prevV _ [] hi
/-- Shared `dagResolvedVarsRun_append` helper. -/
theorem dagResolvedVarsRun_append {n : Nat} (prevV : List (List (Fin n))) (s₁ s₂ : List (DAGResStep n)) :
    dagResolvedVarsRun prevV (s₁ ++ s₂) = dagResolvedVarsRun (dagResolvedVarsRun prevV s₁) s₂ := by
  induction s₁ generalizing prevV with | nil => rfl | cons _ _ ih => exact ih _
/-- Shared `take_cons_drop` helper. -/
theorem take_cons_drop {α : Type} :
    ∀ (xs : List α) {p : Nat} (hp : p < xs.length), xs.take p ++ (xs[p]'hp) :: xs.drop (p + 1) = xs
  | [], _, hp => by cases hp
  | _ :: _, 0, _ => rfl
  | x :: xs, p + 1, hp => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (take_cons_drop xs (Nat.succ_lt_succ_iff.mp hp))
/-- Shared `dagResolvedVarsRun_take_getD` helper. -/
theorem dagResolvedVarsRun_take_getD {n : Nat} (ss : List (DAGResStep n))
    {p i : Nat} (hp : p < i) (hi : i ≤ ss.length) :
    (dagResolvedVarsRun [] (ss.take i)).getD p [] = (dagResolvedVarsRun [] ss).getD p [] := by
  have hlen : (dagResolvedVarsRun [] (ss.take i)).length = i := by
    rw [dagResolvedVarsRun_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hi]
  have h1 : dagResolvedVarsRun [] ss = dagResolvedVarsRun (dagResolvedVarsRun [] (ss.take i)) (ss.drop i) := by
    rw [← dagResolvedVarsRun_append, List.take_append_drop]
  conv_rhs => rw [h1]
  exact (dagResolvedVarsRun_getD_prefix _ _ (hlen.symm ▸ hp)).symm
/-- Shared `dagResolvedVarsRun_at` helper. -/
theorem dagResolvedVarsRun_at {n : Nat} (ss : List (DAGResStep n)) {p : Nat} (hp : p < ss.length) :
    (dagResolvedVarsRun [] ss).getD p [] = dagStepResolvedVars (dagResolvedVarsRun [] (ss.take p)) (ss[p]'hp) := by
  conv_lhs => rw [(take_cons_drop ss hp).symm, dagResolvedVarsRun_append]
  dsimp only [dagResolvedVarsRun]; have hlen0 : (dagResolvedVarsRun [] (ss.take p)).length = p := by
    rw [dagResolvedVarsRun_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (Nat.le_of_lt hp)]
  rw [dagResolvedVarsRun_getD_prefix _ _ (by simp [hlen0]),
    getD_append_right' _ _ [] (hlen0.symm ▸ Nat.le_refl p), hlen0, Nat.sub_self]; rfl
/-- Shared `resResolvedVarsRun_take_getD` helper. -/
theorem resResolvedVarsRun_take_getD {n : Nat} (ss : List (ResStep n)) {p i : Nat} (hp : p < i) (hi : i ≤ ss.length) :
    (resResolvedVarsRun [] (ss.take i)).getD p [] = (resResolvedVarsRun [] ss).getD p [] := by
  have hlen : (resResolvedVarsRun [] (ss.take i)).length = i := by
    rw [resResolvedVarsRun_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hi]
  have h1 : resResolvedVarsRun [] ss = resResolvedVarsRun (resResolvedVarsRun [] (ss.take i)) (ss.drop i) := by
    rw [← resResolvedVarsRun_append, List.take_append_drop]
  conv_rhs => rw [h1]
  exact (resResolvedVarsRun_getD_prefix _ _ (hlen.symm ▸ hp)).symm
/-- Shared `resResolvedVarsRun_at` helper. -/
theorem resResolvedVarsRun_at {n : Nat} (ss : List (ResStep n)) {p : Nat} (hp : p < ss.length) :
    (resResolvedVarsRun [] ss).getD p [] = resStepResolvedVars (resResolvedVarsRun [] (ss.take p)) (ss[p]'hp) := by
  conv_lhs => rw [(take_cons_drop ss hp).symm, resResolvedVarsRun_append]
  dsimp only [resResolvedVarsRun]; have hlen0 : (resResolvedVarsRun [] (ss.take p)).length = p := by
    rw [resResolvedVarsRun_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (Nat.le_of_lt hp)]
  rw [resResolvedVarsRun_getD_prefix _ _ (by simp [hlen0]),
    getD_append_right' _ _ [] (hlen0.symm ▸ Nat.le_refl p), hlen0, Nat.sub_self]; rfl
/-- Remap parent indices in a single `ResStep` via `f : Nat → Nat`. -/
def remapResStep {n : Nat} (f : Nat → Nat) : ResStep n → ResStep n
  | .axiomClause c => .axiomClause c
  | .resolve v iL iR c => .resolve v (f iL) (f iR) c
/-- Clause produced by `remapResStep` equals that of the original step. -/
theorem remapResStep_clause {n : Nat} (f : Nat → Nat) (s : ResStep n) : (remapResStep f s).clause = s.clause := by
  cases s <;> rfl
/-- Count of indices `< k` selected by boolean mask `mark`. -/
def countPMask (mark : Nat → Bool) (k : Nat) : Nat := (List.range k).countP mark
/-- Base case of `countPMask` at `0`. -/
theorem countPMask_zero (mark : Nat → Bool) : countPMask mark 0 = 0 := rfl
/-- Step law of `countPMask` at `k + 1`. -/
theorem countPMask_succ (mark : Nat → Bool) (k : Nat) :
    countPMask mark (k + 1) = countPMask mark k + (if mark k then 1 else 0) := by
  simp only [countPMask, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]; cases mark k <;> simp
/-- Monotonicity of `countPMask` on `i ≤ j`. -/
theorem countPMask_mono {mark : Nat → Bool} {i j : Nat} (hij : i ≤ j) : countPMask mark i ≤ countPMask mark j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (by rw [countPMask_succ]; omega)
/-- Strict monotonicity of `countPMask` across a marked index `i < j`. -/
theorem countPMask_lt_of_mark {mark : Nat → Bool} {i j : Nat} (hi : i < j) (hm : mark i = true) :
    countPMask mark i < countPMask mark j := by
  have h1 : countPMask mark (i + 1) ≤ countPMask mark j := countPMask_mono hi; rw [countPMask_succ, hm] at h1
  simp at h1; omega
/-- Backward reachability mask (`dcl(targetIdx)`) over a valid `ResStep` sequence: `mark i = true`
iff node `i` has a directed path to `targetIdx`. -/
def resBackwardReach {n : Nat} (steps : List (ResStep n)) (targetIdx : Nat) : Nat → Bool := (steps.zipIdx).foldr
    (fun ⟨s, i⟩ acc =>
      match s with
      | .axiomClause _ => acc
      | .resolve _ iL iR _ => fun k => acc k || (acc i && (k == iL || k == iR)))
    (fun k => k == targetIdx)
/-- Membership specification for `xs.zipIdx k`. -/
theorem mem_zipIdx_spec {α : Type} : ∀ (xs : List α) (k : Nat) (p : α × Nat),
      p ∈ xs.zipIdx k ↔ (k ≤ p.2 ∧ p.2 - k < xs.length ∧ xs[p.2 - k]? = some p.1)
  | [], _, _ => by simp [List.zipIdx]
  | x :: xs, k, p => by
    simp only [List.zipIdx_cons, List.mem_cons]; rw [mem_zipIdx_spec xs (k + 1) p]; constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨Nat.le_refl _, by simp, by simp⟩
      · refine ⟨by omega, by simp; omega, ?_⟩
        have heq : p.2 - k = (p.2 - (k + 1)) + 1 := by omega
        rw [heq, List.getElem?_cons_succ]; exact h3
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · subst heq; simp only [Nat.sub_self, List.getElem?_cons_zero] at h3
        obtain rfl := Option.some.inj h3; exact Or.inl rfl
      · right; refine ⟨hlt, by simp at h2; omega, ?_⟩
        have heq : p.2 - k = (p.2 - (k + 1)) + 1 := by omega
        rw [heq, List.getElem?_cons_succ] at h3; exact h3
/-- Forward and backward closure properties of `resBackwardReach`. -/
theorem resBackwardReach_spec {n : Nat} (steps : List (ResStep n)) (targetIdx : Nat)
    (hbounds : ∀ i < steps.length, match steps[i]? with
      | some (.resolve _ iL iR _) => iL < i ∧ iR < i
      | _ => True) :
    let m := resBackwardReach steps targetIdx
    (m targetIdx = true) ∧ (∀ {i v iL iR c}, i < steps.length → steps[i]? = some (.resolve v iL iR c) →
      m i = true → m iL = true ∧ m iR = true) ∧
    (∀ k, k < steps.length → k ≠ targetIdx → m k = true →
      ∃ i v iL iR c, k < i ∧ i < steps.length ∧ steps[i]? = some (.resolve v iL iR c) ∧
        m i = true ∧ (k = iL ∨ k = iR)) := by
  have hgen : ∀ (es : List (ResStep n × Nat)),
      (∀ p ∈ es, p.2 < steps.length ∧ steps[p.2]? = some p.1) → List.Pairwise (fun a b => a.2 < b.2) es →
      let m := es.foldr
        (fun ⟨s, i⟩ acc =>
          match s with
          | .axiomClause _ => acc
          | .resolve _ iL iR _ => fun x => acc x || (acc i && (x == iL || x == iR)))
        (fun k => k == targetIdx)
      m targetIdx = true ∧ (∀ p ∈ es, match p.1 with
        | .axiomClause _ => True
        | .resolve _ iL iR _ => m p.2 = true → m iL = true ∧ m iR = true) ∧
      (∀ k, m k = true → k = targetIdx ∨ ∃ p ∈ es, ∃ v iL iR c, p.1 = .resolve v iL iR c ∧ m p.2 = true ∧
          (k = iL ∨ k = iR)) := by
    intro es hes hpair; induction es with
    | nil =>
      refine ⟨by simp, fun _ hp => False.elim (List.not_mem_nil hp),
        fun k hk => Or.inl (beq_iff_eq.mp hk)⟩
    | cons p es ih =>
      have hp_lt := (hes p List.mem_cons_self).1; have hp_eq := (hes p List.mem_cons_self).2
      have hih := ih (fun q hq => hes q (List.mem_cons_of_mem _ hq)) (List.Pairwise.of_cons hpair); let acc := es.foldr
        (fun ⟨s, i⟩ acc =>
          match s with
          | .axiomClause _ => acc
          | .resolve _ iL iR _ => fun x => acc x || (acc i && (x == iL || x == iR)))
        (fun k => k == targetIdx)
      have hlt_tail : ∀ q ∈ es, p.2 < q.2 := fun q hq => List.rel_of_pairwise_cons hpair hq
      dsimp only [List.foldr_cons]; cases hs : p.1 with
      | axiomClause c =>
        refine ⟨hih.1, fun q hq => ?_, fun k hk => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hqt
          · simp [hs]
          · exact hih.2.1 q hqt
        · rcases hih.2.2 k hk with rfl | ⟨q, hq, v, iL, iR, c', hqs, hqm, hor⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, v, iL, iR, c', hqs, hqm, hor⟩
      | resolve v iL iR c =>
        have hm_mono : ∀ x, acc x = true →
            (acc x || (acc p.2 && (x == iL || x == iR))) = true := fun x hx => by simp [hx]
        have hpb := hbounds p.2 hp_lt; rw [hp_eq, hs] at hpb; have acc_iff_ge : ∀ x, x ≥ p.2 →
            (acc x || (acc p.2 && (x == iL || x == iR))) = acc x := by
          intro x hx; have hnL : (x == iL) = false := beq_false_of_ne (by omega)
          have hnR : (x == iR) = false := beq_false_of_ne (by omega); simp [hnL, hnR]
        refine ⟨hm_mono _ hih.1, fun q hq => ?_, fun k hk => ?_⟩
        · rcases List.mem_cons.mp hq with hqp | hqt
          · rw [hqp, hs]; dsimp only; intro hm_p
            have hap : acc p.2 = true := by
              change (acc p.2 || (acc p.2 && (p.2 == iL || p.2 == iR))) = true at hm_p
              rwa [acc_iff_ge p.2 (Nat.le_refl _)] at hm_p
            exact ⟨by change (acc iL || (acc p.2 && (iL == iL || iL == iR))) = true; simp [hap],
              by change (acc iR || (acc p.2 && (iR == iL || iR == iR))) = true; simp [hap]⟩
          · cases hqs : q.1 with
            | axiomClause _ => trivial
            | resolve v' iL' iR' c' =>
              intro hmq; have hql : p.2 < q.2 := hlt_tail q hqt
              have haq : acc q.2 = true := by
                change (acc q.2 || (acc p.2 && (q.2 == iL || q.2 == iR))) = true at hmq
                rwa [acc_iff_ge q.2 (Nat.le_of_lt hql)] at hmq
              have hres := hih.2.1 q hqt; rw [hqs] at hres; obtain ⟨h1, h2⟩ := hres haq
              exact ⟨hm_mono _ h1, hm_mono _ h2⟩
        · rcases Bool.or_eq_true _ _ |>.mp hk with hak | hnew
          · rcases hih.2.2 k hak with rfl | ⟨q, hq, v', iL', iR', c', hqs, hqm, hor⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, v', iL', iR', c', hqs, hm_mono _ hqm, hor⟩
          · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hnew
            refine Or.inr ⟨p, List.mem_cons_self, v, iL, iR, c, hs, ?_, hnew.2⟩
            change (acc p.2 || (acc p.2 && (p.2 == iL || p.2 == iR))) = true
            rw [acc_iff_ge p.2 (Nat.le_refl _)]; exact hnew.1
  have hpw : List.Pairwise (fun (a b : ResStep n × Nat) => a.2 < b.2) (steps.zipIdx) := by
    have : ∀ (xs : List (ResStep n)) (k : Nat),
        List.Pairwise (fun (a b : ResStep n × Nat) => a.2 < b.2) (xs.zipIdx k) := by
      intro xs; induction xs with
      | nil => intro _; simp [List.zipIdx]
      | cons s ss ih =>
        intro k; simp only [List.zipIdx_cons, List.pairwise_cons]
        exact ⟨fun b hb => ((mem_zipIdx_spec ss (k + 1) b).mp hb).1, ih (k + 1)⟩
    exact this steps 0
  have hmem : ∀ p ∈ steps.zipIdx, p.2 < steps.length ∧ steps[p.2]? = some p.1 := by
    intro p hp; obtain ⟨_, hlt, heq⟩ := (mem_zipIdx_spec steps 0 p).mp hp; simp only [Nat.sub_zero] at hlt heq
    exact ⟨hlt, heq⟩
  have hr := hgen steps.zipIdx hmem hpw; refine ⟨hr.1, fun {i v iL iR c} hi heq hm => ?_, fun k hk hne hm => ?_⟩
  · have hpi : (ResStep.resolve v iL iR c, i) ∈ steps.zipIdx :=
      (mem_zipIdx_spec steps 0 _).mpr ⟨Nat.zero_le _, hi, by simpa using heq⟩
    exact hr.2.1 _ hpi hm
  · rcases hr.2.2 k hm with rfl | ⟨p, hp, v, iL, iR, c, hps, hpm, hor⟩
    · exact absurd rfl hne
    · obtain ⟨hplt, hpeq⟩ := hmem p hp; have hpb := hbounds p.2 hplt; rw [hpeq, hps] at hpb
      exact ⟨p.2, v, iL, iR, c, by rcases hor with rfl | rfl <;> omega, hplt, hps ▸ hpeq, hpm, hor⟩
/-- Parent index bounds for valid `ResStep` sequences. -/
theorem resStepsValid_parents_lt {n : Nat} {cnf : CNF n} : ∀ {prev : List (Clause n)} {ss : List (ResStep n)} {i : Nat},
      resStepsValid cnf prev ss = true → i < ss.length →
      match ss[i]? with
      | some (.resolve _ iL iR _) => iL < prev.length + i ∧ iR < prev.length + i
      | _ => True
  | _, [], _, _, h => by cases h
  | prev, s :: ss, 0, hv, _ => by
    simp only [resStepsValid, Bool.and_eq_true] at hv; cases s with
    | axiomClause _ => simp
    | resolve v iL iR c =>
      dsimp only [ResStep.isValid] at hv; rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR <;>
        first | (simp [hL, hR] at hv; done) | skip
      exact ⟨(List.getElem?_eq_some_iff.mp hL).1, (List.getElem?_eq_some_iff.mp hR).1⟩
  | prev, s :: ss, i + 1, hv, hi => by
    simp only [resStepsValid, Bool.and_eq_true] at hv; have hrec := resStepsValid_parents_lt hv.2 (by simp at hi; omega)
    simp only [List.getElem?_cons_succ, List.length_append, List.length_singleton] at hrec ⊢; cases hs : ss[i]? with
    | none => trivial
    | some st =>
      rw [hs] at hrec; cases st with
      | axiomClause _ => trivial
      | resolve _ iL iR _ => dsimp only at hrec ⊢; omega
/-- Filter and index-remap a `ResStep` sequence by boolean mask `mark`. -/
def pruneFilterAux {n : Nat} (mark : Nat → Bool) : Nat → List (ResStep n) → List (ResStep n)
  | _, [] => []
  | idx, s :: ss =>
      if mark idx then
        remapResStep (countPMask mark) s :: pruneFilterAux mark (idx + 1) ss
      else
        pruneFilterAux mark (idx + 1) ss
/-- Length relations for `pruneFilterAux`. -/
theorem pruneFilterAux_length {n : Nat} (mark : Nat → Bool) (idx : Nat) (ss : List (ResStep n)) :
    (pruneFilterAux mark idx ss).length ≤ ss.length ∧ countPMask mark (idx + ss.length) =
      countPMask mark idx + (pruneFilterAux mark idx ss).length := by
  induction ss generalizing idx with
  | nil => simp [pruneFilterAux]
  | cons s ss ih =>
    obtain ⟨h1, h2⟩ := ih (idx + 1); dsimp only [pruneFilterAux]; rw [countPMask_succ] at h2
    have hlen : idx + (s :: ss).length = (idx + 1) + ss.length := by simp; omega
    rw [hlen, h2]; split_ifs <;> simp only [List.length_cons] <;> omega
/-- Element lookup in `pruneFilterAux` for marked positions. -/
theorem pruneFilterAux_getElem? {n : Nat} (mark : Nat → Bool) (idx : Nat)
    (ss : List (ResStep n)) {k : Nat} (hk : k < ss.length) (hm : mark (idx + k) = true) :
    let out := pruneFilterAux mark idx ss
    out[countPMask mark (idx + k) - countPMask mark idx]? =
      some (remapResStep (countPMask mark) (ss[k]'hk)) := by
  induction ss generalizing idx k with
  | nil => cases hk
  | cons s ss ih =>
    dsimp only [pruneFilterAux]; cases k with
    | zero => simp only [Nat.add_zero] at hm ⊢; simp [hm]
    | succ k =>
      have hks : k < ss.length := by simp at hk; omega
      have hadd : idx + 1 + k = idx + (k + 1) := by omega
      have hih := ih (idx + 1) hks (hadd ▸ hm); rw [hadd] at hih
      have hmono : countPMask mark (idx + 1) ≤ countPMask mark (idx + (k + 1)) := countPMask_mono (by omega)
      by_cases h0 : mark idx = true
      · simp only [h0, ↓reduceIte]
        have hsucc : countPMask mark (idx + 1) = countPMask mark idx + 1 := (by rw [countPMask_succ, h0]; simp)
        have hsub : countPMask mark (idx + (k + 1)) - countPMask mark idx =
            (countPMask mark (idx + (k + 1)) - countPMask mark (idx + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]; exact hih
      · have h0f : mark idx = false := Bool.eq_false_iff.mpr h0; simp only [h0f, Bool.false_eq_true, ↓reduceIte]
        have hsucc : countPMask mark (idx + 1) = countPMask mark idx := by
          simp only [countPMask_succ, h0f, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [← hsucc]; exact hih
/-- Parametric validity, descending-order, bounded-order, and step-predicate preservation across `pruneFilterAux`. -/
theorem pruneFilterAux_valid_ord {n : Nat} (π : VarOrder n) (kOrd : Nat) (reqDesc reqUp reqPred : Bool) (cnf : CNF n)
    (stepPred : List (Clause n) → ResStep n → Bool)
    (hpred_ax : ∀ prev c, stepPred prev (.axiomClause c) = true)
    (hpred_res : ∀ prev prev' v iL iR jL jR c, prev'[jL]? = prev[iL]? → prev'[jR]? = prev[iR]? →
      stepPred prev (.resolve v iL iR c) = true → stepPred prev' (.resolve v jL jR c) = true)
    (full : List (ResStep n)) (mark : Nat → Bool)
    (hreach : ∀ {i v iL iR c}, i < full.length → full[i]? = some (.resolve v iL iR c) →
      mark i = true → mark iL = true ∧ mark iR = true) :
    ∀ (ss : List (ResStep n)) (prevC prevC' : List (Clause n))
      (prevVF prevVC : List (List (Fin n))),
      prevC.length + ss.length = full.length → (∀ t (ht : t < ss.length), full[prevC.length + t]? = some (ss[t]'ht)) →
      prevC'.length = countPMask mark prevC.length → prevVF.length = prevC.length → prevVC.length = prevC'.length →
      (∀ i < prevC.length, mark i = true → prevC'[countPMask mark i]? = prevC[i]? ∧
        ∀ u ∈ prevVC.getD (countPMask mark i) [], u ∈ prevVF.getD i []) →
      resStepsValid cnf prevC ss = true → (reqDesc = true → resStepsOrderedDesc π prevVF ss = true) →
      (reqUp = true → resStepsOrderedUpTo π kOrd prevVF ss = true) →
      (reqPred = true → resStepsPred stepPred prevC ss = true) →
      let out := pruneFilterAux mark prevC.length ss
      resStepsValid cnf prevC' out = true ∧ (reqDesc = true → resStepsOrderedDesc π prevVC out = true) ∧
      (reqUp = true → resStepsOrderedUpTo π kOrd prevVC out = true) ∧
      (reqPred = true → resStepsPred stepPred prevC' out = true) := by
  intro ss; induction ss with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons s ss ih =>
    intro prevC prevC' prevVF prevVC hfl hfull hlenC hlenVF hlenVC hmap hv hod hou hpr
    simp only [resStepsValid, Bool.and_eq_true] at hv
    have hod' : reqDesc = true → resStepOrderedDesc π prevVF s = true ∧
        resStepsOrderedDesc π (prevVF ++ [resStepResolvedVars prevVF s]) ss = true := fun h => by
      have h1 := hod h; simp only [resStepsOrderedDesc, Bool.and_eq_true] at h1; exact h1
    have hou' : reqUp = true → resStepOrderedUpTo π kOrd prevVF s = true ∧
        resStepsOrderedUpTo π kOrd (prevVF ++ [resStepResolvedVars prevVF s]) ss = true := fun h => by
      have h1 := hou h; simp only [resStepsOrderedUpTo, Bool.and_eq_true] at h1; exact h1
    have hpr' : reqPred = true → stepPred prevC s = true ∧
        resStepsPred stepPred (prevC ++ [s.clause]) ss = true := fun h => by
      have h1 := hpr h; simp only [resStepsPred, Bool.and_eq_true] at h1; exact h1
    have hfull_eq : full[prevC.length]? = some s := by
      have h0 := hfull 0 (by simp); simpa [List.getElem_cons_zero] using h0
    have hfull_tail : ∀ t (ht : t < ss.length),
        full[(prevC ++ [s.clause]).length + t]? = some (ss[t]'ht) := fun t ht => by
      have h1 := hfull (t + 1) (by simp; omega)
      rw [show prevC.length + (t + 1) = (prevC ++ [s.clause]).length + t by simp; omega] at h1
      simpa [List.getElem_cons_succ] using h1
    dsimp only [pruneFilterAux]; by_cases hm0 : mark prevC.length = true
    · simp only [hm0, ↓reduceIte]; let s' := remapResStep (countPMask mark) s
      have hstep_props : s'.isValid cnf prevC' = true ∧ (reqDesc = true → resStepOrderedDesc π prevVC s' = true) ∧
          (reqUp = true → resStepOrderedUpTo π kOrd prevVC s' = true) ∧ (reqPred = true → stepPred prevC' s' = true) ∧
          (∀ u ∈ resStepResolvedVars prevVC s', u ∈ resStepResolvedVars prevVF s) := by
        cases s with
        | axiomClause c =>
          refine ⟨hv.1, (fun _ => rfl), (fun _ => rfl), (fun _ => hpred_ax prevC' c), fun _ h => by cases h⟩
        | resolve v iL iR c =>
          have hv1 := hv.1; dsimp only [ResStep.isValid] at hv1
          rcases hL : prevC[iL]? with _ | cL <;> rcases hR : prevC[iR]? with _ | cR <;>
            first | (simp [hL, hR] at hv1; done) | skip
          have hltL : iL < prevC.length := (List.getElem?_eq_some_iff.mp hL).1
          have hltR : iR < prevC.length := (List.getElem?_eq_some_iff.mp hR).1
          obtain ⟨hmL, hmR⟩ := hreach (by simp at hfl; omega) hfull_eq hm0
          obtain ⟨hcL, hrvL⟩ := hmap iL hltL hmL; obtain ⟨hcR, hrvR⟩ := hmap iR hltR hmR
          have hval_step : s'.isValid cnf prevC' = true := by
            dsimp only [s', remapResStep, ResStep.isValid]; rw [hcL, hcR]; exact hv1
          dsimp only [s', remapResStep, resStepOrderedDesc, resStepOrderedUpTo, resStepResolvedVars]
          refine ⟨hval_step, (fun hd => ?_), (fun hu => ?_), (fun hp => hpred_res prevC prevC'
            v iL iR (countPMask mark iL) (countPMask mark iR) c hcL hcR (hpr' hp).1), fun u hu => ?_⟩
          · have hod1 := (hod' hd).1; dsimp only [resStepOrderedDesc] at hod1
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hod1 ⊢
            exact ⟨fun u hu => hod1.1 u (hrvL u hu), fun u hu => hod1.2 u (hrvR u hu)⟩
          · have hou1 := (hou' hu).1; dsimp only [resStepOrderedUpTo] at hou1
            simp only [List.all_eq_true, List.mem_append, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_true_eq] at hou1 ⊢
            intro u hum; exact hum.elim (fun h1 => hou1 u (Or.inl (hrvL u h1)))
              (fun h2 => hou1 u (Or.inr (hrvR u h2)))
          · rcases List.mem_cons.mp hu with rfl | hmem
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append.mpr
                ((List.mem_append.mp hmem).elim (fun h => Or.inl (hrvL _ h)) (fun h => Or.inr (hrvR _ h))))
      have hlen1 : (prevC' ++ [s'.clause]).length = countPMask mark (prevC ++ [s.clause]).length := by
        simp only [List.length_append, List.length_singleton, hlenC, countPMask_succ, hm0]; simp
      have hrec := ih (prevC ++ [s.clause]) (prevC' ++ [s'.clause])
        (prevVF ++ [resStepResolvedVars prevVF s]) (prevVC ++ [resStepResolvedVars prevVC s'])
        (by simp at hfl ⊢; omega) hfull_tail hlen1 (by simp [hlenVF]) (by simp [hlenVC])
        (fun i hi hmi => by
          simp only [List.length_append, List.length_singleton] at hi; by_cases hlt : i < prevC.length
          · obtain ⟨hc, hrv⟩ := hmap i hlt hmi
            have hcm_lt : countPMask mark i < prevC'.length := hlenC ▸ countPMask_lt_of_mark hlt hmi
            refine ⟨by rw [List.getElem?_append_left hcm_lt, List.getElem?_append_left hlt, hc], fun u hu => ?_⟩
            rw [getD_append_left' prevVC [resStepResolvedVars prevVC s'] [] (hlenVC ▸ hcm_lt)] at hu
            rw [getD_append_left' prevVF [resStepResolvedVars prevVF s] [] (hlenVF ▸ hlt)]; exact hrv u hu
          · obtain rfl : i = prevC.length := by omega
            rw [List.getElem?_append_right (by omega), hlenC, Nat.sub_self,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            refine ⟨by simp only [List.getElem?_cons_zero, Option.some.injEq]; exact remapResStep_clause _ s,
              fun u hu => ?_⟩
            rw [getD_append_right' prevVC _ [] (by rw [hlenVC, hlenC]), hlenVC, hlenC, Nat.sub_self] at hu
            rw [getD_append_right' prevVF _ [] (by rw [hlenVF]), hlenVF, Nat.sub_self]
            exact hstep_props.2.2.2.2 u hu)
        hv.2 (fun h => (hod' h).2) (fun h => (hou' h).2) (fun h => (hpr' h).2)
      refine ⟨by simp only [resStepsValid, Bool.and_eq_true]
                 exact ⟨hstep_props.1, by simpa [List.length_append, List.length_singleton] using hrec.1⟩,
        fun h => by simp only [resStepsOrderedDesc, Bool.and_eq_true]
                    exact ⟨hstep_props.2.1 h, by simpa [List.length_append, List.length_singleton] using hrec.2.1 h⟩,
        fun h => by
          simp only [resStepsOrderedUpTo, Bool.and_eq_true]
          exact ⟨hstep_props.2.2.1 h, by simpa [List.length_append, List.length_singleton] using hrec.2.2.1 h⟩,
        fun h => by
          simp only [resStepsPred, Bool.and_eq_true]
          exact ⟨hstep_props.2.2.2.1 h, by simpa [List.length_append, List.length_singleton] using hrec.2.2.2 h⟩⟩
    · have hmf := Bool.eq_false_iff.mpr hm0; simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      have hlen1 : prevC'.length = countPMask mark (prevC ++ [s.clause]).length := by
        simp only [List.length_append, List.length_singleton, hlenC, countPMask_succ, hmf,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hrec := ih (prevC ++ [s.clause]) prevC' (prevVF ++ [resStepResolvedVars prevVF s]) prevVC
        (by simp at hfl ⊢; omega) hfull_tail hlen1 (by simp [hlenVF]) hlenVC
        (fun i hi hmi => by
          simp only [List.length_append, List.length_singleton] at hi; by_cases hlt : i < prevC.length
          · obtain ⟨hc, hrv⟩ := hmap i hlt hmi; refine ⟨by rw [List.getElem?_append_left hlt, hc], fun u hu => ?_⟩
            rw [getD_append_left' prevVF [resStepResolvedVars prevVF s] [] (hlenVF ▸ hlt)]; exact hrv u hu
          · obtain rfl : i = prevC.length := by omega
            rw [hmf] at hmi; cases hmi)
        hv.2 (fun h => (hod' h).2) (fun h => (hou' h).2) (fun h => (hpr' h).2)
      simpa [List.length_append, List.length_singleton] using hrec
/-- Backward-reachability pruning produces a nonempty connected `ResStep` sequence with
preserved last clause and injective index mapping back into the original sequence. -/
theorem pruneConnected_reaches {n : Nat} (steps : List (ResStep n)) (hne : steps ≠ [])
    (hbounds : ∀ i < steps.length, match steps[i]? with
      | some (.resolve _ iL iR _) => iL < i ∧ iR < i
      | _ => True) :
    let target := steps.length - 1
    let mark := resBackwardReach steps target
    let out := pruneFilterAux mark 0 steps
    ∃ (hout_ne : out ≠ []),
      out.length ≤ steps.length ∧ (out.getLast hout_ne).clause = (steps.getLast hne).clause ∧
      (∀ k < out.length - 1, ∃ m v iL iR c,
        k < m ∧ m < out.length ∧ out[m]? = some (.resolve v iL iR c) ∧ (k = iL ∨ k = iR)) ∧
      (∀ k < out.length, ∃ orig, ∃ (horig : orig < steps.length), mark orig = true ∧ countPMask mark orig = k ∧
        out[k]? = some (remapResStep (countPMask mark) (steps[orig]'horig))) := by
  intro target mark out; have hspec := resBackwardReach_spec steps target hbounds
  have ht_lt : target < steps.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) (by decide)
  have hlen_eq : out.length = countPMask mark steps.length := by
    have h := (pruneFilterAux_length mark 0 steps).2; simpa [countPMask_zero] using h.symm
  have hpos : 0 < out.length := by
    have hlt := countPMask_lt_of_mark ht_lt hspec.1; rw [← hlen_eq] at hlt; exact Nat.zero_lt_of_lt hlt
  have hout_ne : out ≠ [] := List.ne_nil_of_length_pos hpos
  have hlast_idx : countPMask mark target = out.length - 1 := by
    have hmt : mark target = true := hspec.1
    have h1 : countPMask mark steps.length = countPMask mark target + 1 := by
      have : steps.length = target + 1 := by dsimp [target]; omega
      rw [this, countPMask_succ, hmt]; simp
    omega
  have hlast_get : out[out.length - 1]? =
      some (remapResStep (countPMask mark) (steps[target]'ht_lt)) := by
    have h := pruneFilterAux_getElem? mark 0 steps ht_lt (by simpa using hspec.1)
    simpa [countPMask_zero, hlast_idx] using h
  have hlast_cl : (out.getLast hout_ne).clause = (steps.getLast hne).clause := by
    rw [List.getLast_eq_getElem hout_ne, List.getLast_eq_getElem hne]; have h1 := Option.some.inj
      ((List.getElem?_eq_getElem (Nat.sub_lt hpos (by decide))).symm.trans hlast_get)
    have h2 : steps[target]'ht_lt =
        steps[steps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by decide)) := rfl
    rw [h1, h2, remapResStep_clause]
  have hinv_orig : ∀ k < out.length, ∃ orig, ∃ (horig : orig < steps.length), mark orig = true ∧
      countPMask mark orig = k ∧
      out[k]? = some (remapResStep (countPMask mark) (steps[orig]'horig)) := by
    intro k hk
    have hfind : ∃ orig < steps.length, mark orig = true ∧ countPMask mark orig = k := by
      have aux : ∀ m, k < countPMask mark m →
          ∃ orig < m, mark orig = true ∧ countPMask mark orig = k := by
        intro m; induction m with
        | zero => intro h; rw [countPMask_zero] at h; cases h
        | succ m ihm =>
          intro h; rw [countPMask_succ] at h; by_cases hm : mark m = true
          · rw [hm] at h; simp only [↓reduceIte] at h
            by_cases hk_eq : k = countPMask mark m
            · exact ⟨m, Nat.lt_succ_self m, hm, hk_eq.symm⟩
            · obtain ⟨o, ho1, ho2, ho3⟩ := ihm (by omega); exact ⟨o, Nat.lt_succ_of_lt ho1, ho2, ho3⟩
          · have hmf : mark m = false := Bool.eq_false_iff.mpr hm
            simp only [hmf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h; obtain ⟨o, ho1, ho2, ho3⟩ := ihm h
            exact ⟨o, Nat.lt_succ_of_lt ho1, ho2, ho3⟩
      exact aux steps.length (hlen_eq ▸ hk)
    obtain ⟨orig, horig, hm, hcnt⟩ := hfind; have hg := pruneFilterAux_getElem? mark 0 steps horig (by simpa using hm)
    simp only [Nat.zero_add, countPMask_zero, Nat.sub_zero, hcnt] at hg; exact ⟨orig, horig, hm, hcnt, hg⟩
  refine ⟨hout_ne, (pruneFilterAux_length mark 0 steps).1, hlast_cl, ?_, hinv_orig⟩; intro k hk
  obtain ⟨orig, horig, hm, hcnt, _⟩ := hinv_orig k (by omega)
  have hne_t : orig ≠ target := fun heq => by subst heq; omega
  obtain ⟨i, v, iL, iR, c, hki, hi_lt, hi_eq, him, hor⟩ := hspec.2.2 orig horig hne_t hm
  have hlt_m : countPMask mark i < out.length := (by rw [hlen_eq]; exact countPMask_lt_of_mark hi_lt him)
  have hkm : k < countPMask mark i := hcnt ▸ countPMask_lt_of_mark hki hm
  have hmg := pruneFilterAux_getElem? mark 0 steps hi_lt (by simpa using him)
  simp only [Nat.zero_add, countPMask_zero, Nat.sub_zero] at hmg
  have hstep_i : steps[i]'hi_lt = .resolve v iL iR c :=
    Option.some.inj ((List.getElem?_eq_getElem hi_lt).symm.trans hi_eq)
  rw [hstep_i] at hmg; refine ⟨countPMask mark i, v, countPMask mark iL, countPMask mark iR, c, hkm, hlt_m, hmg, ?_⟩
  rcases hor with rfl | rfl <;> [exact Or.inl hcnt.symm; exact Or.inr hcnt.symm]
/-- Step-wise projection of `resStepsValid`. -/
theorem resStepsValid_step_prop {n : Nat} {cnf : CNF n} :
    ∀ {prev : List (Clause n)} {ss : List (ResStep n)} {k : Nat} (hk : k < ss.length),
      resStepsValid cnf prev ss = true → (ss[k]'hk).isValid cnf (prev ++ (ss.take k).map ResStep.clause) = true
  | _, [], _, hk, _ => by cases hk
  | prev, s :: ss, 0, _, hv => by simp only [resStepsValid, Bool.and_eq_true] at hv; simpa using hv.1
  | prev, s :: ss, k + 1, hk, hv => by
    simp only [resStepsValid, Bool.and_eq_true] at hv
    have hrec := resStepsValid_step_prop (prev := prev ++ [s.clause]) (ss := ss)
      (k := k) (by simp at hk; omega) hv.2
    simpa [List.take_succ_cons, List.append_assoc] using hrec
/-- Step-wise projection of `resStepsOrderedDesc`. -/
theorem resStepsOrderedDesc_step_prop {n : Nat} {π : VarOrder n} :
    ∀ {prevV : List (List (Fin n))} {ss : List (ResStep n)} {k : Nat} (hk : k < ss.length),
      resStepsOrderedDesc π prevV ss = true →
      resStepOrderedDesc π (resResolvedVarsRun prevV (ss.take k)) (ss[k]'hk) = true
  | _, [], _, hk, _ => by cases hk
  | prevV, s :: ss, 0, _, ho => by
    simp only [resStepsOrderedDesc, Bool.and_eq_true] at ho; simpa [resResolvedVarsRun] using ho.1
  | prevV, s :: ss, k + 1, hk, ho => by
    simp only [resStepsOrderedDesc, Bool.and_eq_true] at ho
    exact resStepsOrderedDesc_step_prop (prevV := prevV ++ [resStepResolvedVars prevV s])
      (ss := ss) (k := k) (by simp at hk; omega) ho.2
/-- Step-wise projection of `resStepsOrderedUpTo`. -/
theorem resStepsOrderedUpTo_step_prop {n : Nat} {π : VarOrder n} {kOrd : Nat} :
    ∀ {prevV : List (List (Fin n))} {ss : List (ResStep n)} {k : Nat} (hk : k < ss.length),
      resStepsOrderedUpTo π kOrd prevV ss = true →
      resStepOrderedUpTo π kOrd (resResolvedVarsRun prevV (ss.take k)) (ss[k]'hk) = true
  | _, [], _, hk, _ => by cases hk
  | prevV, s :: ss, 0, _, ho => by
    simp only [resStepsOrderedUpTo, Bool.and_eq_true] at ho; simpa [resResolvedVarsRun] using ho.1
  | prevV, s :: ss, k + 1, hk, ho => by
    simp only [resStepsOrderedUpTo, Bool.and_eq_true] at ho
    exact resStepsOrderedUpTo_step_prop (prevV := prevV ++ [resStepResolvedVars prevV s])
      (ss := ss) (k := k) (by simp at hk; omega) ho.2
/-- Every literal `lt` in an internal step `c₀` of a backward-connected refutation is resolved away
by some strictly later step `m > k` whose resolved-variable set contains `v₀`. -/
theorem connected_step_ancestor_pivots {n : Nat} {cnf : CNF n} (steps : List (ResStep n))
    (hv : resStepsValid cnf [] steps = true)
    (hne : steps ≠ [])
    (hlast : (steps.getLast hne).clause = [])
    (hreach : ∀ k < steps.length - 1, ∃ m v iL iR c,
      k < m ∧ m < steps.length ∧ steps[m]? = some (.resolve v iL iR c) ∧ (k = iL ∨ k = iR))
    (k : Nat) (hk : k < steps.length) (v₀ : Fin n) (iL₀ iR₀ : Nat) (c₀ : Clause n)
    (heqk : steps[k]'hk = .resolve v₀ iL₀ iR₀ c₀) (lt : Lit n) (hlt : lt ∈ c₀) :
    ∃ m iL iR c, ∃ (_ : m < steps.length),
      k < m ∧ steps[m]? = some (.resolve lt.var iL iR c) ∧ v₀ ∈ (resResolvedVarsRun [] (steps.take m)).getD iL [] ++
           (resResolvedVarsRun [] (steps.take m)).getD iR [] := by
  have haux : ∀ (dist : Nat) (j : Nat) (hj : j < steps.length),
      steps.length - 1 - j ≤ dist → lt ∈ (steps[j]'hj).clause → (j = k ∨ ∃ wj iLj iRj cj, k < j ∧
          steps[j]? = some (.resolve wj iLj iRj cj) ∧ v₀ ∈ (resResolvedVarsRun [] (steps.take j)).getD iLj [] ++
               (resResolvedVarsRun [] (steps.take j)).getD iRj []) →
      ∃ m iL iR c, ∃ (_ : m < steps.length),
        k < m ∧ steps[m]? = some (.resolve lt.var iL iR c) ∧ v₀ ∈ (resResolvedVarsRun [] (steps.take m)).getD iL [] ++
             (resResolvedVarsRun [] (steps.take m)).getD iR [] := by
    intro dist; induction dist with
    | zero =>
      intro j hj hdist hlt_j _
      have hj_last : j = steps.length - 1 := by omega
      have hcl : (steps[j]'hj).clause = [] := (by rw [List.getLast_eq_getElem hne] at hlast; subst hj_last; exact hlast)
      rw [hcl] at hlt_j; cases hlt_j
    | succ d ih =>
      intro j hj hdist hlt_j hanc; by_cases hj_last : j = steps.length - 1
      · have hcl : (steps[j]'hj).clause = [] := by
          rw [List.getLast_eq_getElem hne] at hlast; subst hj_last; exact hlast
        rw [hcl] at hlt_j; cases hlt_j
      · obtain ⟨m, w, iLm, iRm, cm, hjm, hm_lt, hm_eq, hor⟩ := hreach j (by omega)
        have hb := resStepsValid_parents_lt hv hm_lt; rw [hm_eq] at hb; simp only [List.length_nil, Nat.zero_add] at hb
        have hmv := resStepsValid_step_prop hm_lt hv
        have hm_step : steps[m]'hm_lt = .resolve w iLm iRm cm :=
          Option.some.inj ((List.getElem?_eq_getElem hm_lt).symm.trans hm_eq)
        rw [hm_step] at hmv; dsimp only [ResStep.isValid, List.nil_append] at hmv
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hb.1, List.getElem?_take_of_lt hb.2,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hmv
        simp only [Option.map_some, Bool.and_eq_true] at hmv; have hv₀_in_m :
            v₀ ∈ (resResolvedVarsRun [] (steps.take m)).getD iLm [] ++
                 (resResolvedVarsRun [] (steps.take m)).getD iRm [] := by
          have hv₀_j : v₀ ∈ (resResolvedVarsRun [] (steps.take m)).getD j [] := by
            rw [resResolvedVarsRun_at (steps.take m) (by simp only [List.length_take]; exact Nat.lt_min.mpr ⟨hjm, hj⟩)]
            simp only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjm), List.getElem_take]
            rcases hanc with rfl | ⟨wj, iLj, iRj, cj, _, heqj, hvj⟩
            · rw [heqk]; exact List.mem_cons_self
            · have hsj : steps[j]'hj = .resolve wj iLj iRj cj :=
                Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans heqj)
              rw [hsj]; exact List.mem_cons_of_mem _ hvj
          rcases hor with rfl | rfl
          · exact List.mem_append_left _ hv₀_j
          · exact List.mem_append_right _ hv₀_j
        have hkm : k < m := by
          rcases hanc with rfl | ⟨_, _, _, _, hkj, _, _⟩
          · exact hjm
          · omega
        by_cases hltw : lt.var = w
        · rw [← hltw] at hm_eq; exact ⟨m, iLm, iRm, cm, hm_lt, hkm, hm_eq, hv₀_in_m⟩
        · have hlt_cm : lt ∈ cm := by
            have hne1 : lt ≠ ⟨w, true⟩ := fun h => hltw (congrArg Lit.var h)
            have hne2 : lt ≠ ⟨w, false⟩ := fun h => hltw (congrArg Lit.var h); rcases hor with rfl | rfl
            · exact (exactResValid_mem_iff hmv.2 lt).mpr (Or.inl ⟨hne1, hlt_j⟩)
            · exact (exactResValid_mem_iff hmv.2 lt).mpr (Or.inr ⟨hne2, hlt_j⟩)
          exact ih m hm_lt (by omega) (by rw [hm_step]; exact hlt_cm)
            (Or.inr ⟨w, iLm, iRm, cm, hkm, hm_eq, hv₀_in_m⟩)
  exact haux (steps.length - 1 - k) k hk (Nat.le_refl _) (by rw [heqk]; exact hlt) (Or.inl rfl)
/-- A connected `ResProof` satisfying `resStepsOrderedDesc π` satisfies `resStepsPiOrdered π`. -/
theorem connected_orderedDesc_implies_piOrdered {n : Nat} {π : VarOrder n} {cnf : CNF n} (steps : List (ResStep n))
    (hv : resStepsValid cnf [] steps = true)
    (hne : steps ≠ [])
    (hlast : (steps.getLast hne).clause = [])
    (hreach : ∀ k < steps.length - 1, ∃ m v iL iR c,
      k < m ∧ m < steps.length ∧ steps[m]? = some (.resolve v iL iR c) ∧ (k = iL ∨ k = iR))
    (hod : resStepsOrderedDesc π [] steps = true) :
    resStepsPiOrdered π [] steps = true := by
  have haux : ∀ (prev : List (Clause n)) (ss : List (ResStep n)),
      prev.length + ss.length = steps.length → (∀ t (ht : t < ss.length), steps[prev.length + t]? = some (ss[t]'ht)) →
      resStepsPiOrdered π prev ss = true := by
    intro prev ss hfl hsub; induction ss generalizing prev with
    | nil => rfl
    | cons s ss ih =>
      have hs0 : steps[prev.length]? = some s := by
        have h0 := hsub 0 (by simp); simpa [List.getElem_cons_zero] using h0
      have hlt0 : prev.length < steps.length := by simp at hfl; omega
      have hstep : resStepPiOrdered π prev s = true := by
        cases s with
        | axiomClause _ => rfl
        | resolve v iL iR c =>
          have hb := resStepsValid_parents_lt hv hlt0; rw [hs0] at hb; simp only [List.length_nil, Nat.zero_add] at hb
          dsimp only [resStepPiOrdered]
          have hbd : decide (iL < prev.length && iR < prev.length) = true := by
            simp only [decide_eq_true_eq, Bool.and_eq_true]; exact ⟨by omega, by omega⟩
          refine (Bool.and_eq_true _ _).mpr ⟨hbd, clausePiSmall_iff.mpr fun lt hlt => ?_⟩
          have heq_k : steps[prev.length]'hlt0 = .resolve v iL iR c :=
            Option.some.inj ((List.getElem?_eq_getElem hlt0).symm.trans hs0)
          obtain ⟨m, iLm, iRm, cm, hm_lt, _, hm_eq, hv_in_m⟩ :=
            connected_step_ancestor_pivots steps hv hne hlast hreach prev.length hlt0 v iL iR c
              heq_k lt hlt
          have hod_m := resStepsOrderedDesc_step_prop hm_lt hod
          have hm_step : steps[m]'hm_lt = .resolve lt.var iLm iRm cm :=
            Option.some.inj ((List.getElem?_eq_getElem hm_lt).symm.trans hm_eq)
          rw [hm_step] at hod_m; dsimp only [resStepOrderedDesc] at hod_m
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hod_m
          rcases List.mem_append.mp hv_in_m with hL | hR
          · exact hod_m.1 v hL
          · exact hod_m.2 v hR
      simp only [resStepsPiOrdered, Bool.and_eq_true]
      refine ⟨hstep, ih (prev ++ [s.clause]) (by simp at hfl ⊢; omega) (fun t ht => ?_)⟩
      have h1 := hsub (t + 1) (by simp; omega)
      rw [show prev.length + (t + 1) = (prev ++ [s.clause]).length + t by simp; omega] at h1
      simpa [List.getElem_cons_succ] using h1
  exact haux [] steps (by simp) (fun t ht => by simp)
/-- A connected `ResProof` satisfies `resStepsOrderedUpTo π (n - 1)` implies `resStepsPiOrdered π`. -/
theorem connected_orderedUpTo_pred_to_piOrdered {n : Nat} {π : VarOrder n} {cnf : CNF n} (steps : List (ResStep n))
    (hv : resStepsValid cnf [] steps = true)
    (hne : steps ≠ [])
    (hlast : (steps.getLast hne).clause = [])
    (hreach : ∀ k < steps.length - 1, ∃ m v iL iR c,
      k < m ∧ m < steps.length ∧ steps[m]? = some (.resolve v iL iR c) ∧ (k = iL ∨ k = iR))
    (hou : resStepsOrderedUpTo π (n - 1) [] steps = true) :
    resStepsPiOrdered π [] steps = true := by
  have hstep_nt : ∀ {i : Nat} (hi : i < steps.length),
      isTautology (steps[i]'hi).clause = false := by
    intro i hi; have hsi := resStepsValid_step_prop hi hv; cases hs : steps[i]'hi with
    | axiomClause c =>
      rw [hs] at hsi; simp only [ResStep.isValid, Bool.and_eq_true, Bool.not_eq_true'] at hsi; exact hsi.1.1
    | resolve v iL iR c =>
      have hb := resStepsValid_parents_lt hv hi; rw [List.getElem?_eq_getElem hi, hs] at hb
      simp only [List.length_nil, Nat.zero_add] at hb
      rw [hs] at hsi; dsimp only [ResStep.isValid, List.nil_append] at hsi
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hb.1, List.getElem?_take_of_lt hb.2,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hsi
      simp only [Option.map_some, Bool.and_eq_true, Bool.not_eq_true'] at hsi; exact hsi.1.1
  have haux : ∀ (prev : List (Clause n)) (ss : List (ResStep n)),
      prev.length + ss.length = steps.length → (∀ t (ht : t < ss.length), steps[prev.length + t]? = some (ss[t]'ht)) →
      resStepsPiOrdered π prev ss = true := by
    intro prev ss hfl hsub; induction ss generalizing prev with
    | nil => rfl
    | cons s ss ih =>
      have hs0 : steps[prev.length]? = some s := by
        have h0 := hsub 0 (by simp); simpa [List.getElem_cons_zero] using h0
      have hlt0 : prev.length < steps.length := by simp at hfl; omega
      have hstep : resStepPiOrdered π prev s = true := by
        cases s with
        | axiomClause _ => rfl
        | resolve v iL iR c =>
          have hb := resStepsValid_parents_lt hv hlt0; rw [hs0] at hb; simp only [List.length_nil, Nat.zero_add] at hb
          dsimp only [resStepPiOrdered]
          have hbd : decide (iL < prev.length && iR < prev.length) = true := by
            simp only [decide_eq_true_eq, Bool.and_eq_true]; exact ⟨by omega, by omega⟩
          refine (Bool.and_eq_true _ _).mpr ⟨hbd, clausePiSmall_iff.mpr fun lt hlt => ?_⟩
          by_cases hlt_max : (π.toFun v).val < n - 1
          · have heq_k : steps[prev.length]'hlt0 = .resolve v iL iR c :=
              Option.some.inj ((List.getElem?_eq_getElem hlt0).symm.trans hs0)
            obtain ⟨m, iLm, iRm, cm, hm_lt, _, hm_eq, hv_in_m⟩ :=
              connected_step_ancestor_pivots steps hv hne hlast hreach prev.length hlt0
                v iL iR c heq_k lt hlt
            have hou_m := resStepsOrderedUpTo_step_prop hm_lt hou
            have hm_step : steps[m]'hm_lt = .resolve lt.var iLm iRm cm :=
              Option.some.inj ((List.getElem?_eq_getElem hm_lt).symm.trans hm_eq)
            rw [hm_step] at hou_m; dsimp only [resStepOrderedUpTo] at hou_m
            simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, decide_eq_false_iff_not] at hou_m
            rcases hou_m v hv_in_m with hge | hltv
            · exact absurd hlt_max hge
            · exact hltv
          · have hv_val : (π.toFun v).val = n - 1 := by
              have := (π.toFun v).isLt; omega
            have hsk := resStepsValid_step_prop hlt0 hv
            have heq_k : steps[prev.length]'hlt0 = .resolve v iL iR c :=
              Option.some.inj ((List.getElem?_eq_getElem hlt0).symm.trans hs0)
            rw [heq_k] at hsk; dsimp only [ResStep.isValid, List.nil_append] at hsk
            rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hb.1, List.getElem?_take_of_lt hb.2,
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hsk
            simp only [Option.map_some, Bool.and_eq_true] at hsk; have hpiv := exactResValid_pivots hsk.2
            have hntL := hstep_nt (by omega : iL < steps.length); have hntR := hstep_nt (by omega : iR < steps.length)
            have hlt_ne : lt.var ≠ v := by
              intro hveq; rcases (exactResValid_mem_iff hsk.2 lt).mp hlt with ⟨hneL, hmL⟩ | ⟨hneR, hmR⟩
              · rcases lt with ⟨lv, ls⟩
                dsimp only at hveq; cases ls
                · exact absurd (isTautology_false_iff.mp hntL ⟨v, false⟩ (hveq ▸ hmL) hpiv.1)
                    (by simp)
                · exact hneL (by simp [hveq])
              · rcases lt with ⟨lv, ls⟩
                dsimp only at hveq; cases ls
                · exact hneR (by simp [hveq])
                · exact absurd (isTautology_false_iff.mp hntR ⟨v, true⟩ (hveq ▸ hmR) hpiv.2)
                    (by simp)
            have hval_ne : (π.toFun lt.var).val ≠ (π.toFun v).val := fun h =>
              hlt_ne (by
                have heq_fin : π.toFun lt.var = π.toFun v := Fin.ext h
                calc lt.var = π.invFun (π.toFun lt.var) := (π.left_inv _).symm
                  _ = π.invFun (π.toFun v) := congrArg π.invFun heq_fin
                  _ = v := π.left_inv _)
            have := (π.toFun lt.var).isLt; omega
      simp only [resStepsPiOrdered, Bool.and_eq_true]
      refine ⟨hstep, ih (prev ++ [s.clause]) (by simp at hfl ⊢; omega) (fun t ht => ?_)⟩
      have h1 := hsub (t + 1) (by simp; omega)
      rw [show prev.length + (t + 1) = (prev ++ [s.clause]).length + t by simp; omega] at h1
      simpa [List.getElem_cons_succ] using h1
  exact haux [] steps (by simp) (fun t ht => by simp)
/-- In a connected `resStepsOrderedUpTo π k` derivation, resolving a pivot `< k` yields a `k`-small
resolvent from two `k`-small parents. -/
theorem kSmall_resolve_lt {n : Nat} {π : VarOrder n} {k : Nat} {cnf : CNF n} (steps : List (ResStep n))
    (hv : resStepsValid cnf [] steps = true)
    (hne : steps ≠ [])
    (hlast : (steps.getLast hne).clause = [])
    (hreach : ∀ m < steps.length - 1, ∃ p v iL iR c,
      m < p ∧ p < steps.length ∧ steps[p]? = some (.resolve v iL iR c) ∧ (m = iL ∨ m = iR))
    (hou : resStepsOrderedUpTo π k [] steps = true)
    {i : Nat} (hi : i < steps.length) {v : Fin n} {iL iR : Nat} {c : Clause n}
    (heqi : steps[i]'hi = .resolve v iL iR c) (hvlt : (π.toFun v).val < k) :
    clausePiSmall π k c = true ∧ ∃ (hiL : iL < steps.length) (hiR : iR < steps.length),
      clausePiSmall π k (steps[iL]'hiL).clause = true ∧
      clausePiSmall π k (steps[iR]'hiR).clause = true := by
  have hi_eq : steps[i]? = some (.resolve v iL iR c) := (List.getElem?_eq_getElem hi).trans (congrArg some heqi)
  have hb := resStepsValid_parents_lt hv hi; rw [hi_eq] at hb; simp only [List.length_nil, Nat.zero_add] at hb
  have hc_small : clausePiSmall π k c = true := by
    refine clausePiSmall_iff.mpr fun lt hlt => ?_
    obtain ⟨m, iLm, iRm, cm, hm_lt, _, hm_eq, hv_in_m⟩ :=
      connected_step_ancestor_pivots steps hv hne hlast hreach i hi v iL iR c heqi lt hlt
    have hou_m := resStepsOrderedUpTo_step_prop hm_lt hou
    have hm_step : steps[m]'hm_lt = .resolve lt.var iLm iRm cm :=
      Option.some.inj ((List.getElem?_eq_getElem hm_lt).symm.trans hm_eq)
    rw [hm_step] at hou_m; dsimp only [resStepOrderedUpTo] at hou_m
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hou_m
    rcases hou_m v hv_in_m with hge | hltv
    · exact absurd hvlt hge
    · exact Nat.lt_trans hltv hvlt
  have hsi := resStepsValid_step_prop hi hv; rw [heqi] at hsi; dsimp only [ResStep.isValid, List.nil_append] at hsi
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hb.1, List.getElem?_take_of_lt hb.2,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hsi
  simp only [Option.map_some, Bool.and_eq_true] at hsi
  refine ⟨hc_small, by omega, by omega,
    clausePiSmall_iff.mpr fun lt hlt => ?_, clausePiSmall_iff.mpr fun lt hlt => ?_⟩
  · by_cases heqv : lt = ⟨v, true⟩
    · subst heqv; exact hvlt
    · exact clausePiSmall_iff.mp hc_small lt ((exactResValid_mem_iff hsi.2 lt).mpr (Or.inl ⟨heqv, hlt⟩))
  · by_cases heqv : lt = ⟨v, false⟩
    · subst heqv; exact hvlt
    · exact clausePiSmall_iff.mp hc_small lt ((exactResValid_mem_iff hsi.2 lt).mpr (Or.inr ⟨heqv, hlt⟩))
/-- In a connected `resStepsOrderedUpTo π k` derivation, a `k`-small parent forces pivot `< k`
and `k`-small sibling and resolvent. -/
theorem kSmall_parent_implies {n : Nat} {π : VarOrder n} {k : Nat} {cnf : CNF n} (steps : List (ResStep n))
    (hv : resStepsValid cnf [] steps = true)
    (hne : steps ≠ [])
    (hlast : (steps.getLast hne).clause = [])
    (hreach : ∀ m < steps.length - 1, ∃ p v iL iR c,
      m < p ∧ p < steps.length ∧ steps[p]? = some (.resolve v iL iR c) ∧ (m = iL ∨ m = iR))
    (hou : resStepsOrderedUpTo π k [] steps = true)
    {i : Nat} (hi : i < steps.length) {v : Fin n} {iL iR : Nat} {c : Clause n}
    (heqi : steps[i]'hi = .resolve v iL iR c)
    (hpar : (∃ (hiL : iL < steps.length), clausePiSmall π k (steps[iL]'hiL).clause = true) ∨
            (∃ (hiR : iR < steps.length), clausePiSmall π k (steps[iR]'hiR).clause = true)) :
    (π.toFun v).val < k ∧ clausePiSmall π k c = true ∧ ∃ (hiL : iL < steps.length) (hiR : iR < steps.length),
      clausePiSmall π k (steps[iL]'hiL).clause = true ∧
      clausePiSmall π k (steps[iR]'hiR).clause = true := by
  have hi_eq : steps[i]? = some (.resolve v iL iR c) := (List.getElem?_eq_getElem hi).trans (congrArg some heqi)
  have hb := resStepsValid_parents_lt hv hi; rw [hi_eq] at hb; simp only [List.length_nil, Nat.zero_add] at hb
  have hsi := resStepsValid_step_prop hi hv; rw [heqi] at hsi; dsimp only [ResStep.isValid, List.nil_append] at hsi
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hb.1, List.getElem?_take_of_lt hb.2,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hsi
  simp only [Option.map_some, Bool.and_eq_true] at hsi; have hpiv := exactResValid_pivots hsi.2
  have hvlt : (π.toFun v).val < k := by
    rcases hpar with ⟨_, hsL⟩ | ⟨_, hsR⟩
    · exact clausePiSmall_iff.mp hsL ⟨v, true⟩ hpiv.1
    · exact clausePiSmall_iff.mp hsR ⟨v, false⟩ hpiv.2
  exact ⟨hvlt, kSmall_resolve_lt steps hv hne hlast hreach hou hi heqi hvlt⟩

/-! ## Section 6: Shared Clause, Trail-Learning, & Masking Toolkits -/
/-- Shared `clauseSetEq_symm` helper. -/
theorem clauseSetEq_symm {n : Nat} {c₁ c₂ : Clause n} (h : clauseSetEq c₁ c₂ = true) : clauseSetEq c₂ c₁ = true :=
  clauseSetEq_iff.mpr fun l => (clauseSetEq_iff.mp h l).symm
/-- Shared `clauseSetEq_trans` helper. -/
theorem clauseSetEq_trans {n : Nat} {c₁ c₂ c₃ : Clause n}
    (h12 : clauseSetEq c₁ c₂ = true) (h23 : clauseSetEq c₂ c₃ = true) :
    clauseSetEq c₁ c₃ = true :=
  clauseSetEq_iff.mpr fun l => (clauseSetEq_iff.mp h12 l).trans (clauseSetEq_iff.mp h23 l)
/-- Shared `isTautology_congr` helper. -/
theorem isTautology_congr {n : Nat} {c₁ c₂ : Clause n} (h : clauseSetEq c₁ c₂ = true) :
    isTautology c₁ = isTautology c₂ := by
  have heq := clauseSetEq_iff.mp h; cases h1 : isTautology c₁ <;> cases h2 : isTautology c₂
  · rfl
  · exfalso; rw [isTautology] at h2; obtain ⟨l, hl, hng⟩ := List.any_eq_true.mp h2
    exact absurd ((heq (litNeg l)).mpr (memBool_iff_mpr.mp hng))
      (isTautology_false_iff.mp h1 l ((heq l).mpr hl))
  · exfalso; rw [isTautology] at h1; obtain ⟨l, hl, hng⟩ := List.any_eq_true.mp h1
    exact absurd ((heq (litNeg l)).mp (memBool_iff_mpr.mp hng))
      (isTautology_false_iff.mp h2 l ((heq l).mp hl))
  · rfl
/-- Shared `trailAssign_of_mem_distinct` helper. -/
theorem trailAssign_of_mem_distinct {n : Nat} : ∀ {tr : List (TrailEntry n)}, trailDistinctVars tr = true →
      ∀ {e : TrailEntry n}, e ∈ tr → trailAssign tr e.entryLit.var = some e.entryLit.sign
  | [], _, _, he => by cases he
  | _ :: _, hd, _, he => by
    rcases List.mem_cons.mp he with rfl | hm
    · dsimp only [trailAssign]; exact assignSet_self _ _ _
    · exact trailAssign_cons_of_distinct hd (trailAssign_of_mem_distinct (trailDistinctVars_tail hd) hm)
/-- Shared `trailDistinctVars_drop` helper. -/
theorem trailDistinctVars_drop {n : Nat} :
    ∀ (k : Nat) {tr : List (TrailEntry n)}, trailDistinctVars tr = true → trailDistinctVars (tr.drop k) = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | k + 1, _ :: _, h => trailDistinctVars_drop k (trailDistinctVars_tail h)
/-- Shared `trailAssign_drop_agree` helper. -/
theorem trailAssign_drop_agree {n : Nat} : ∀ (k : Nat) {tr : List (TrailEntry n)}, trailDistinctVars tr = true →
      ∀ {v : Fin n} {b : Bool}, trailAssign (tr.drop k) v = some b → trailAssign tr v = some b
  | 0, _, _, _, _, h => h
  | _ + 1, [], _, _, _, h => by simp [trailAssign, emptyAssign] at h
  | k + 1, _ :: _, hd, _, _, h =>
      trailAssign_cons_of_distinct hd (trailAssign_drop_agree k (trailDistinctVars_tail hd) h)
/-- Shared `lit_falsifiedBy_drop` helper. -/
theorem lit_falsifiedBy_drop {n : Nat} (k : Nat) {tr : List (TrailEntry n)}
    (hd : trailDistinctVars tr = true) {lt : Lit n}
    (hf : lt.falsifiedBy (trailAssign (tr.drop k)) = true) : lt.falsifiedBy (trailAssign tr) = true :=
  beq_iff_eq.mpr (trailAssign_drop_agree k hd (beq_iff_eq.mp hf))
/-- Shared `trailAssign_drop_mono` helper. -/
theorem trailAssign_drop_mono {n : Nat} {tr : List (TrailEntry n)}
    (hd : trailDistinctVars tr = true) {i j : Nat} (hij : i ≤ j) {lt : Lit n}
    (hf : lt.falsifiedBy (trailAssign (tr.drop j)) = true) :
    lt.falsifiedBy (trailAssign (tr.drop i)) = true := by
  have heq : tr.drop j = (tr.drop i).drop (j - i) := (by rw [List.drop_drop, show i + (j - i) = j by omega])
  rw [heq] at hf; exact lit_falsifiedBy_drop (j - i) (trailDistinctVars_drop i hd) hf
/-- Shared `not_isTautology_of_clauseIsUnitUnder` helper. -/
theorem not_isTautology_of_clauseIsUnitUnder {n : Nat} {c : Clause n} {ρ : PartialAssign n}
    {l : Lit n} (hu : clauseIsUnitUnder c ρ l = true) : isTautology c = false := by
  obtain ⟨_, hln, hall⟩ := clauseIsUnitUnder_iff.mp hu; refine isTautology_false_iff.mpr fun lt hlt hneg => ?_
  rcases hall lt hlt with rfl | hf1 <;> rcases hall (litNeg lt) hneg with he2 | hf2
  · cases lt with | mk _ s => cases s <;> cases he2
  · have := beq_iff_eq.mp hf2; dsimp only [litNeg] at this; rw [hln] at this; cases this
  · have := beq_iff_eq.mp hf1; rw [← he2] at hln; dsimp only [litNeg] at hln; rw [hln] at this; cases this
  · have h1 := beq_iff_eq.mp hf1; have h2 := beq_iff_eq.mp hf2
    dsimp only [litNeg] at h2; rw [h1] at h2; cases lt.sign <;> simp at h2
/-- Shared `cnf_length_le_cnfSize` helper. -/
theorem cnf_length_le_cnfSize {n : Nat} : ∀ cnf : CNF n, cnf.length ≤ cnfSize cnf
  | [] => Nat.zero_le _
  | _ :: cs => by dsimp only [cnfSize, List.length_cons]; have := cnf_length_le_cnfSize cs; omega
/-- Shared `mprExec_db_cons_or_mem` helper. -/
theorem mprExec_db_cons_or_mem {n : Nat} {st : MPRState n} {act : MPRAction n} {c : Clause n}
    (hc : c ∈ (act.apply st).db) : c ∈ st.db ∨ (∃ w backLen, act = .learn w backLen ∧
      ((w.learned = [] ∧ c = []) ∨ (w.learned ≠ [] ∧ c = w.learned))) := by
  cases act with
  | decide _ => exact Or.inl hc
  | unitProp _ _ => exact Or.inl hc
  | learn w backLen =>
    dsimp only [MPRAction.apply] at hc; split_ifs at hc with hne
    · rcases List.mem_append.mp hc with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨w, backLen, rfl, Or.inl ⟨List.isEmpty_iff.mp hne, List.mem_singleton.mp h2⟩⟩
    · rcases List.mem_append.mp hc with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨w, backLen, rfl, Or.inr ⟨fun hn => by simp [hn] at hne, List.mem_singleton.mp h2⟩⟩
/-- Trail invariant preserved along every allowed step of `CDCL(π-D, ...)` (`Lemma 3.6` base). -/
def OrdTrailInv {n : Nat} (π : VarOrder n) (tr : List (TrailEntry n)) : Prop := trailDistinctVars tr = true ∧
  ∀ pref e rest, tr = pref ++ e :: rest → e.reason? = none →
    ∀ u : Fin n, trailHasVar rest u = false → (π.toFun e.entryLit.var).val ≤ (π.toFun u).val
/-- Every step valid under `amendPiD π` preserves `OrdTrailInv π st.tr`. -/
theorem ordCDCL_step_ordTrailInv {n : Nat} {π : VarOrder n} {st : MPRState n} {act : MPRAction n}
    (hinv : OrdTrailInv π st.tr) (hbv : act.basicValid st = true) (hpid : amendPiD π st act) :
    OrdTrailInv π (act.apply st).tr := by
  refine ⟨trailDistinctVars_step hinv.1 hbv, ?_⟩; cases act with
  | decide _ =>
    intro pref e rest heq hdec u hu; cases pref with
    | nil =>
      simp only [MPRAction.apply, List.nil_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq; exact hpid u hu
    | cons _ ys =>
      simp only [MPRAction.apply, List.cons_append, List.cons.injEq] at heq; exact hinv.2 ys e rest heq.2 hdec u hu
  | unitProp _ _ =>
    intro pref e rest heq hdec u hu; cases pref with
    | nil => simp only [MPRAction.apply, List.nil_append, List.cons.injEq] at heq; rw [← heq.1] at hdec; simp at hdec
    | cons _ ys =>
      simp only [MPRAction.apply, List.cons_append, List.cons.injEq] at heq; exact hinv.2 ys e rest heq.2 hdec u hu
  | learn _ backLen =>
    dsimp only [MPRAction.apply]; split_ifs
    · intro pref _ _ heq; cases pref <;> cases heq
    · intro pref e rest heq hdec u hu; dsimp only [trailPrefix] at heq
      exact hinv.2 (st.tr.take (st.tr.length - backLen) ++ pref) e rest
        (by rw [List.append_assoc, ← heq, List.take_append_drop]) hdec u hu
/-- **Lemma 3.6 (MPR19 §3.2):** if `tr` satisfies `OrdTrailInv π tr`, any decision entry `e` strictly
older than entry `e'` (`e' ∈ pref` where `tr = pref ++ e :: rest`) satisfies `π(e.var) < π(e'.var)`. -/
theorem ordTrail_decision_lt {n : Nat} {π : VarOrder n} {tr : List (TrailEntry n)}
    (hinv : OrdTrailInv π tr) {pref : List (TrailEntry n)} {e : TrailEntry n} {rest : List (TrailEntry n)}
    (htr : tr = pref ++ e :: rest) (hdec : e.reason? = none) {e' : TrailEntry n} (he' : e' ∈ pref) :
    (π.toFun e.entryLit.var).val < (π.toFun e'.entryLit.var).val := by
  have hnd := trailDistinctVars_nodup hinv.1; rw [htr, List.map_append, List.map_cons] at hnd
  have he_nin : e'.entryLit.var ≠ e.entryLit.var ∧
      trailHasVar rest e'.entryLit.var = false := by
    obtain ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd
    have hmap : e'.entryLit.var ∈ pref.map (fun x => x.entryLit.var) := List.mem_map.mpr ⟨e', he', rfl⟩
    have hnin := hdisj e'.entryLit.var hmap; simp only [List.mem_cons] at hnin
    refine ⟨fun h => hnin e.entryLit.var (Or.inl rfl) h, ?_⟩; cases hh : trailHasVar rest e'.entryLit.var with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hxv⟩ := trailHasVar_eq_true.mp hh
      exact absurd hxv.symm (hnin x.entryLit.var (Or.inr (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  have hle := hinv.2 pref e rest htr hdec e'.entryLit.var he_nin.2
  have hne_val : (π.toFun e.entryLit.var).val ≠ (π.toFun e'.entryLit.var).val := fun hv => by
    have hinj := congrArg π.invFun (Fin.ext hv); rw [π.left_inv, π.left_inv] at hinj; exact he_nin.1 hinj.symm
  exact Nat.lt_of_le_of_ne hle hne_val
/-- Shared `findClauseIdx` helper. -/
def findClauseIdx {n : Nat} : List (ResStep n) → Clause n → Nat
  | [], _ => 0
  | s :: ss, c => if clauseSetEq s.clause c then 0 else findClauseIdx ss c + 1
/-- Shared `findClauseIdx_spec` helper. -/
theorem findClauseIdx_spec {n : Nat} {c : Clause n} :
    ∀ {acc : List (ResStep n)}, (∃ s ∈ acc, clauseSetEq s.clause c = true) → findClauseIdx acc c < acc.length ∧
      ∃ s, acc[findClauseIdx acc c]? = some s ∧ clauseSetEq s.clause c = true
  | [], ⟨_, hs, _⟩ => by cases hs
  | s :: ss, h => by
    dsimp only [findClauseIdx]; by_cases hc : clauseSetEq s.clause c = true
    · simp only [hc, ↓reduceIte, List.length_cons]; exact ⟨Nat.zero_lt_succ _, s, rfl, hc⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hss : ∃ s' ∈ ss, clauseSetEq s'.clause c = true := by
        obtain ⟨s', hm', hcm'⟩ := h
        rcases List.mem_cons.mp hm' with rfl | hm; exact absurd hcm' hc; exact ⟨s', hm, hcm'⟩
      obtain ⟨hlt, s', hg, hcs⟩ := findClauseIdx_spec hss; exact ⟨Nat.succ_lt_succ hlt, s', hg, hcs⟩
/-- Shared `zipIdxFrom` helper. -/
def zipIdxFrom {α : Type} (base : Nat) : List α → List (α × Nat)
  | [] => []
  | a :: as => (a, base) :: zipIdxFrom (base + 1) as
/-- Shared `mem_zipIdxFrom` helper. -/
theorem mem_zipIdxFrom {α : Type} : ∀ (base : Nat) (xs : List α) {p : α × Nat},
      p ∈ zipIdxFrom base xs → base ≤ p.2 ∧ p.2 < base + xs.length ∧ xs[p.2 - base]? = some p.1
  | _, [], _, h => by cases h
  | base, _ :: as, (_, k), h => by
    dsimp only [zipIdxFrom] at h; rcases List.mem_cons.mp h with heq | hm
    · cases heq; exact ⟨Nat.le_refl _, by simp, by simp⟩
    · obtain ⟨h1, h2, h3⟩ := mem_zipIdxFrom (base + 1) as hm
      refine ⟨Nat.le_trans (Nat.le_succ _) h1, by simp only [List.length_cons]; omega, ?_⟩
      rw [show k - base = (k - (base + 1)) + 1 by omega]; simpa using h3
/-- Shared `mem_zipIdxFrom_of_getElem?` helper. -/
theorem mem_zipIdxFrom_of_getElem? {α : Type} : ∀ (base : Nat) (xs : List α) {i : Nat} {x : α},
      xs[i]? = some x → (x, base + i) ∈ zipIdxFrom base xs
  | _, [], _, _, h => by simp at h
  | _, _ :: _, 0, _, h => by simp only [List.getElem?_cons_zero] at h; cases h; simp [zipIdxFrom]
  | base, _ :: as, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h; have := mem_zipIdxFrom_of_getElem? (base + 1) as h
    rw [show base + 1 + i = base + (i + 1) by omega] at this; exact List.mem_cons_of_mem _ this
/-- Shared `zipIdxFrom_drop` helper. -/
theorem zipIdxFrom_drop {α : Type} :
    ∀ (k base : Nat) (xs : List α), (zipIdxFrom base xs).drop k = zipIdxFrom (base + k) (xs.drop k)
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | k + 1, base, _ :: as => by
    simp only [zipIdxFrom, List.drop_succ_cons, zipIdxFrom_drop k (base + 1) as, Nat.add_assoc, Nat.add_comm 1 k]
/-- Shared `zipIdxFrom_length` helper. -/
theorem zipIdxFrom_length {α : Type} (base : Nat) : ∀ xs : List α, (zipIdxFrom base xs).length = xs.length
  | [] => rfl
  | _ :: as => by simp [zipIdxFrom, zipIdxFrom_length]
/-- Shared `foldClause` helper. -/
def foldClause {n : Nat} (uCl : Nat → Option (Clause n)) : List (TrailEntry n × Nat) → Clause n → Clause n
  | [], cur => cur
  | (e, idx) :: rest, cur =>
      let next := match uCl idx with
        | some uC => if memBool (litNeg e.entryLit) cur then mprResolveUnit cur uC e.entryLit else cur
        | none => cur
      foldClause uCl rest next
/-- Shared `foldClause_congr` helper. -/
theorem foldClause_congr {n : Nat} (uCl : Nat → Option (Clause n)) :
    ∀ (rem : List (TrailEntry n × Nat)) {c₁ c₂ : Clause n},
      clauseSetEq c₁ c₂ = true → clauseSetEq (foldClause uCl rem c₁) (foldClause uCl rem c₂) = true
  | [], _, _, h => h
  | (e, idx) :: rest, c₁, c₂, h => by
    dsimp only [foldClause]; cases hu : uCl idx with
    | none => exact foldClause_congr uCl rest h
    | some uC =>
      have hmem : memBool (litNeg e.entryLit) c₁ = memBool (litNeg e.entryLit) c₂ := by
        cases h1 : memBool (litNeg e.entryLit) c₁ <;> cases h2 : memBool (litNeg e.entryLit) c₂
        · rfl
        · exfalso; have h2' := (clauseSetEq_iff.mp h _).mpr (memBool_iff_mpr.mp h2)
          have hm1 := memBool_iff_mpr.mpr h2'; rw [hm1] at h1; cases h1
        · exfalso; have h1' := (clauseSetEq_iff.mp h _).mp (memBool_iff_mpr.mp h1)
          have hm2 := memBool_iff_mpr.mpr h1'; rw [hm2] at h2; cases h2
        · rfl
      rw [hmem]; split_ifs
      · refine foldClause_congr uCl rest (clauseSetEq_iff.mpr fun lt => ?_)
        simp only [mem_mprResolveUnit, clauseSetEq_iff.mp h lt]
      · exact foldClause_congr uCl rest h
/-- Shared `foldClause_uCl_congr` helper. -/
theorem foldClause_uCl_congr {n : Nat} {u₁ u₂ : Nat → Option (Clause n)} :
    ∀ (rem : List (TrailEntry n × Nat)) (c : Clause n),
      (∀ p ∈ rem, (u₁ p.2 = none ∧ u₂ p.2 = none) ∨
        (∃ a b, u₁ p.2 = some a ∧ u₂ p.2 = some b ∧ clauseSetEq a b = true)) →
      clauseSetEq (foldClause u₁ rem c) (foldClause u₂ rem c) = true
  | [], _, _ => clauseSetEq_iff.mpr fun _ => Iff.rfl
  | (e, idx) :: rest, c, h => by
    dsimp only [foldClause]; have hr : ∀ p ∈ rest, _ := fun p hp => h p (List.mem_cons_of_mem _ hp)
    rcases h (e, idx) List.mem_cons_self with ⟨hn1, hn2⟩ | ⟨a, b, ha, hb, heq⟩
    · rw [hn1, hn2]; exact foldClause_uCl_congr rest c hr
    · rw [ha, hb]; dsimp only; split_ifs
      · exact clauseSetEq_trans (foldClause_congr u₁ rest (clauseSetEq_iff.mpr fun lt => by
          simp only [mem_mprResolveUnit, clauseSetEq_iff.mp heq lt]))
          (foldClause_uCl_congr rest (mprResolveUnit c b e.entryLit) hr)
      · exact foldClause_uCl_congr rest c hr
/-- Shared `foldClause_append_dist` helper. -/
theorem foldClause_append_dist {n : Nat} (uCl : Nat → Option (Clause n)) :
    ∀ (rem : List (TrailEntry n × Nat)) (c₁ c₂ : Clause n),
      clauseSetEq (foldClause uCl rem (c₁ ++ c₂))
        (foldClause uCl rem c₁ ++ foldClause uCl rem c₂) = true
  | [], _, _ => clauseSetEq_iff.mpr fun _ => Iff.rfl
  | (e, idx) :: rest, c₁, c₂ => by
    dsimp only [foldClause]; cases hu : uCl idx with
    | none => exact foldClause_append_dist uCl rest c₁ c₂
    | some uC =>
      have heq1 : clauseSetEq
          (if memBool (litNeg e.entryLit) (c₁ ++ c₂) = true then mprResolveUnit (c₁ ++ c₂) uC e.entryLit else c₁ ++ c₂)
          ((if memBool (litNeg e.entryLit) c₁ = true then mprResolveUnit c₁ uC e.entryLit else c₁) ++
           (if memBool (litNeg e.entryLit) c₂ = true then mprResolveUnit c₂ uC e.entryLit else c₂)) = true := by
        by_cases hm1 : memBool (litNeg e.entryLit) c₁ = true <;>
          by_cases hm2 : memBool (litNeg e.entryLit) c₂ = true
        · have hm12 : memBool (litNeg e.entryLit) (c₁ ++ c₂) = true :=
            memBool_iff_mpr.mpr (List.mem_append_left _ (memBool_iff_mpr.mp hm1))
          simp only [hm12, hm1, hm2, ↓reduceIte, clauseSetEq_iff, List.mem_append, mem_mprResolveUnit]; tauto
        · have hm12 : memBool (litNeg e.entryLit) (c₁ ++ c₂) = true :=
            memBool_iff_mpr.mpr (List.mem_append_left _ (memBool_iff_mpr.mp hm1))
          have hm2f := Bool.eq_false_iff.mpr hm2; have hnin2 := memBool_false_iff_mpr.mp hm2f
          simp only [hm12, hm1, hm2f, Bool.false_eq_true, ↓reduceIte, clauseSetEq_iff,
            List.mem_append, mem_mprResolveUnit]
          intro lt; constructor
          · rintro (⟨hn, h1 | h2'⟩ | h2)
            · exact Or.inl (Or.inl ⟨hn, h1⟩)
            · exact Or.inr h2'
            · exact Or.inl (Or.inr h2)
          · rintro ((⟨hn, h1⟩ | h2) | h2')
            · exact Or.inl ⟨hn, Or.inl h1⟩
            · exact Or.inr h2
            · exact Or.inl ⟨fun he => hnin2 (he ▸ h2'), Or.inr h2'⟩
        · have hm12 : memBool (litNeg e.entryLit) (c₁ ++ c₂) = true :=
            memBool_iff_mpr.mpr (List.mem_append_right _ (memBool_iff_mpr.mp hm2))
          have hm1f := Bool.eq_false_iff.mpr hm1; have hnin1 := memBool_false_iff_mpr.mp hm1f
          simp only [hm12, hm1f, hm2, Bool.false_eq_true, ↓reduceIte, clauseSetEq_iff,
            List.mem_append, mem_mprResolveUnit]
          intro lt; constructor
          · rintro (⟨hn, h1 | h2'⟩ | h2)
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨hn, h2'⟩)
            · exact Or.inr (Or.inr h2)
          · rintro (h1 | (⟨hn, h2'⟩ | h2))
            · exact Or.inl ⟨fun he => hnin1 (he ▸ h1), Or.inl h1⟩
            · exact Or.inl ⟨hn, Or.inr h2'⟩
            · exact Or.inr h2
        · have hm1f := Bool.eq_false_iff.mpr hm1; have hm2f := Bool.eq_false_iff.mpr hm2
          have hm12 : memBool (litNeg e.entryLit) (c₁ ++ c₂) = false := memBool_false_iff_mpr.mpr (fun hm => by
            rcases List.mem_append.mp hm with h1 | h2
            exact hm1 (memBool_iff_mpr.mpr h1); exact hm2 (memBool_iff_mpr.mpr h2))
          simp only [hm12, hm1f, hm2f, Bool.false_eq_true, ↓reduceIte]; exact clauseSetEq_iff.mpr fun _ => Iff.rfl
      exact clauseSetEq_trans (foldClause_congr uCl rest heq1) (foldClause_append_dist uCl rest _ _)
/-- Shared `foldClause_filter_ne` helper. -/
theorem foldClause_filter_ne {n : Nat} (uCl : Nat → Option (Clause n)) (pivLit : Lit n) :
    ∀ (rem : List (TrailEntry n × Nat)) (cur : Clause n),
      (∀ p ∈ rem, litNeg p.1.entryLit ≠ pivLit ∧ ∀ uC, uCl p.2 = some uC → pivLit ∉ uC) →
      clauseSetEq (foldClause uCl rem (cur.filter (fun lt => decide (lt ≠ pivLit))))
        ((foldClause uCl rem cur).filter (fun lt => decide (lt ≠ pivLit))) = true
  | [], _, _ => clauseSetEq_iff.mpr fun _ => Iff.rfl
  | (e, idx) :: rest, cur, h => by
    have hp := h (e, idx) List.mem_cons_self; have hr := foldClause_filter_ne uCl pivLit rest
    dsimp only [foldClause]; cases hu : uCl idx with
    | none => exact hr cur (fun p hm => h p (List.mem_cons_of_mem _ hm))
    | some uC =>
      have hnin : pivLit ∉ uC := hp.2 uC hu; by_cases hm : memBool (litNeg e.entryLit) cur = true
      · have hmf : memBool (litNeg e.entryLit) (cur.filter (fun lt => decide (lt ≠ pivLit))) = true :=
          memBool_iff_mpr.mpr (List.mem_filter.mpr ⟨memBool_iff_mpr.mp hm, decide_eq_true hp.1⟩)
        simp only [hm, hmf, ↓reduceIte]
        have heq : clauseSetEq (mprResolveUnit (cur.filter (fun lt => decide (lt ≠ pivLit))) uC e.entryLit)
            ((mprResolveUnit cur uC e.entryLit).filter (fun lt => decide (lt ≠ pivLit))) = true :=
          clauseSetEq_iff.mpr fun lt => by
            simp only [mem_mprResolveUnit, List.mem_filter, decide_eq_true_eq]; constructor
            · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
              · exact ⟨Or.inl ⟨h1, h2⟩, h3⟩
              · exact ⟨Or.inr ⟨h1, h2⟩, fun heq => hnin (heq ▸ h2)⟩
            · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), hne⟩
              · exact Or.inl ⟨h1, ⟨h2, hne⟩⟩
              · exact Or.inr ⟨h1, h2⟩
        exact clauseSetEq_trans (foldClause_congr uCl rest heq)
          (hr (mprResolveUnit cur uC e.entryLit) (fun p hm' => h p (List.mem_cons_of_mem _ hm')))
      · have hmf_c := Bool.eq_false_iff.mpr hm
        have hmf : memBool (litNeg e.entryLit) (cur.filter (fun lt => decide (lt ≠ pivLit))) = false :=
          memBool_false_iff_mpr.mpr fun hm' =>
            hm (memBool_iff_mpr.mpr (List.mem_filter.mp hm').1)
        simp only [hmf_c, hmf, Bool.false_eq_true, ↓reduceIte]
        exact hr cur (fun p hm' => h p (List.mem_cons_of_mem _ hm'))
/-- Shared `foldClause_noop` helper. -/
theorem foldClause_noop {n : Nat} (uCl : Nat → Option (Clause n)) :
    ∀ (rem : List (TrailEntry n × Nat)) (cur : Clause n),
      (∀ p ∈ rem, uCl p.2 = none ∨ litNeg p.1.entryLit ∉ cur) → foldClause uCl rem cur = cur
  | [], cur, _ => rfl
  | (e, idx) :: rest, cur, h => by
    dsimp only [foldClause]; rcases h (e, idx) List.mem_cons_self with hnone | hnin
    · rw [hnone]; exact foldClause_noop uCl rest cur (fun p hp => h p (List.mem_cons_of_mem _ hp))
    · cases hu : uCl idx with
      | none => exact foldClause_noop uCl rest cur (fun p hp => h p (List.mem_cons_of_mem _ hp))
      | some _ =>
        rw [memBool_false_iff_mpr.mpr hnin]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact foldClause_noop uCl rest cur (fun p hp => h p (List.mem_cons_of_mem _ hp))
/-- Shared `foldClause_used_elim` helper. -/
theorem foldClause_used_elim {n : Nat} (uCl : Nat → Option (Clause n)) (target : Lit n) :
    ∀ (rem : List (TrailEntry n × Nat)) (cur : Clause n),
      (∃ q ∈ rem, litNeg q.1.entryLit = target ∧ uCl q.2 ≠ none) → (∀ q ∈ rem, ∀ uC, uCl q.2 = some uC → target ∉ uC) →
      target ∉ foldClause uCl rem cur
  | [], _, ⟨_, h, _⟩, _ => by cases h
  | (e, idx) :: rest, cur, hex, hnin => by
    dsimp only [foldClause]; by_cases htg : litNeg e.entryLit = target
    · cases hu : uCl idx with
      | none =>
        obtain ⟨q, hq, hqt, hqu⟩ := hex; rcases List.mem_cons.mp hq with rfl | hm
        · exact absurd hu hqu
        · exact foldClause_used_elim uCl target rest cur ⟨q, hm, hqt, hqu⟩
            (fun q' hm' => hnin q' (List.mem_cons_of_mem _ hm'))
      | some uC =>
        have hnu := hnin (e, idx) List.mem_cons_self uC hu
        have hnot : target ∉ (if memBool (litNeg e.entryLit) cur = true then
            mprResolveUnit cur uC e.entryLit else cur) := by
          split_ifs with hm
          · intro hin; rcases (mem_mprResolveUnit cur uC e.entryLit target).mp hin with ⟨h1, _⟩ | ⟨_, h2⟩
            exact absurd htg.symm h1; exact hnu h2
          · rw [← htg]; exact memBool_false_iff_mpr.mp (Bool.eq_false_iff.mpr hm)
        have hstay : ∀ (r : List (TrailEntry n × Nat)) (c : Clause n),
            (∀ q ∈ r, ∀ uC, uCl q.2 = some uC → target ∉ uC) →
            target ∉ c → target ∉ foldClause uCl r c := by
          intro r; induction r with
          | nil => exact fun _ _ hn => hn
          | cons p rs ihr =>
            intro c hnr hn; dsimp only [foldClause]; cases hur : uCl p.2 with
            | none => exact ihr c (fun q hm => hnr q (List.mem_cons_of_mem _ hm)) hn
            | some uC' =>
              refine ihr _ (fun q hm => hnr q (List.mem_cons_of_mem _ hm)) ?_; split_ifs
              · intro hin; rcases (mem_mprResolveUnit c uC' p.1.entryLit target).mp hin with ⟨_, h1⟩ | ⟨_, h2⟩
                exact hn h1; exact hnr p List.mem_cons_self uC' hur h2
              · exact hn
        exact hstay rest _ (fun q hm => hnin q (List.mem_cons_of_mem _ hm)) hnot
    · obtain ⟨q, hq, hqt, hqu⟩ := hex
      rcases List.mem_cons.mp hq with rfl | hm
      · exact absurd hqt htg
      · exact foldClause_used_elim uCl target rest _ ⟨q, hm, hqt, hqu⟩
          (fun q' hm' => hnin q' (List.mem_cons_of_mem _ hm'))
/-- Shared `foldClause_mem_of_nin_var` helper. -/
theorem foldClause_mem_of_nin_var {n : Nat} (uCl : Nat → Option (Clause n)) (l : Lit n) :
    ∀ (rem : List (TrailEntry n × Nat)) (cur : Clause n),
      l ∈ cur → (∀ p ∈ rem, p.1.entryLit.var ≠ l.var) → l ∈ foldClause uCl rem cur
  | [], _, hl, _ => hl
  | (e, idx) :: rest, cur, hl, hne => by
    dsimp only [foldClause]
    have hne0 : litNeg e.entryLit ≠ l := fun he =>
      hne (e, idx) List.mem_cons_self (by rw [← he]; rfl)
    have hnext : l ∈ (match uCl idx with
        | some uC => if memBool (litNeg e.entryLit) cur then mprResolveUnit cur uC e.entryLit else cur
        | none => cur) := by
      cases uCl idx with
      | none => exact hl
      | some uC => split_ifs; exact (mem_mprResolveUnit cur uC e.entryLit l).mpr (Or.inl ⟨hne0.symm, hl⟩); exact hl
    exact foldClause_mem_of_nin_var uCl l rest _ hnext (fun p hm => hne p (List.mem_cons_of_mem _ hm))
/-- Shared `foldClause_mem_cases` helper. -/
theorem foldClause_mem_cases {n : Nat} (uCl : Nat → Option (Clause n)) :
    ∀ (rem : List (TrailEntry n × Nat)) (cur : Clause n) {lt : Lit n},
      lt ∈ foldClause uCl rem cur → (lt ∈ cur ∧ ∀ q ∈ rem, uCl q.2 ≠ none → lt ≠ litNeg q.1.entryLit) ∨
      (∃ q ∈ rem, ∃ uC, uCl q.2 = some uC ∧ lt ∈ uC ∧ lt ≠ q.1.entryLit)
  | [], _, _, hlt => Or.inl ⟨hlt, fun _ hm => by cases hm⟩
  | (e, idx) :: rest, cur, lt, hlt => by
    dsimp only [foldClause] at hlt; cases hu : uCl idx with
    | none =>
      rw [hu] at hlt; rcases foldClause_mem_cases uCl rest cur hlt with ⟨hc, hno⟩ | ⟨q, hq, uC, hqu, hm, hne⟩
      · refine Or.inl ⟨hc, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hmr
        · intro h; exact absurd hu h
        · exact hno q hmr
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, uC, hqu, hm, hne⟩
    | some uC =>
      rw [hu] at hlt; dsimp only at hlt; by_cases hm_neg : memBool (litNeg e.entryLit) cur = true
      · simp only [hm_neg, ↓reduceIte] at hlt
        rcases foldClause_mem_cases uCl rest (mprResolveUnit cur uC e.entryLit) hlt with
          ⟨hnext, hno⟩ | ⟨q, hq, uC', hqu, hm', hne⟩
        · rcases (mem_mprResolveUnit cur uC e.entryLit lt).mp hnext with ⟨hne0, hc⟩ | ⟨hne0, huC⟩
          · refine Or.inl ⟨hc, fun q hq hqn => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hmr; exact hne0; exact hno q hmr hqn
          · exact Or.inr ⟨(e, idx), List.mem_cons_self, uC, hu, huC, hne0⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, uC', hqu, hm', hne⟩
      · have hnf : memBool (litNeg e.entryLit) cur = false := Bool.eq_false_iff.mpr hm_neg
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hlt
        rcases foldClause_mem_cases uCl rest cur hlt with ⟨hc, hno⟩ | ⟨q, hq, uC', hqu, hm', hne⟩
        · refine Or.inl ⟨hc, fun q hq hqn => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hmr
          · intro heq; have heq' : litNeg e.entryLit ∈ cur := heq ▸ hc
            have hm := memBool_iff_mpr.mpr heq'; rw [hm] at hnf; cases hnf
          · exact hno q hmr hqn
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, uC', hqu, hm', hne⟩
/-- Shared `walkMPRLearn_mem_var` helper. -/
theorem walkMPRLearn_mem_var {n : Nat} {db : CNF n} :
    ∀ {tr : List (TrailEntry n)} {steps : List (MPRLearnStep n)} {cur out : Clause n},
      walkMPRLearn db tr steps cur = some out → ∀ lt ∈ out, lt ∈ cur ∨ ∃ e ∈ tr, lt.var = e.entryLit.var
  | _, [], cur, out, hw, lt, hlt => by simp only [walkMPRLearn] at hw; cases hw; exact Or.inl hlt
  | [], _ :: _, _, _, hw, _, _ => by simp [walkMPRLearn] at hw
  | e :: rest, none :: ss, cur, out, hw, lt, hlt => by
    dsimp only [walkMPRLearn] at hw; split_ifs at hw
    rcases walkMPRLearn_mem_var hw lt hlt with h1 | ⟨e', he', hv'⟩
    · exact Or.inl h1
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hv'⟩
  | e :: rest, some (rIdx, nextC) :: ss, cur, out, hw, lt, hlt => by
    dsimp only [walkMPRLearn] at hw; cases hr : e.reason? with
    | none => rw [hr] at hw; cases hw
    | some _ =>
      rw [hr] at hw; dsimp only at hw; cases hg : db[rIdx]? with
      | none => rw [hg] at hw; cases hw
      | some rC =>
        rw [hg] at hw; dsimp only at hw; split_ifs at hw with hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases walkMPRLearn_mem_var hw lt hlt with hm_nxt | ⟨e', he', hv'⟩
        · rw [hcond.2] at hm_nxt
          rcases (mem_mprResolveUnit cur rC e.entryLit lt).mp hm_nxt with ⟨_, hc⟩ | ⟨_, hrC⟩
          · exact Or.inl hc
          · obtain ⟨_, _, hall⟩ := clauseIsUnitUnder_iff.mp hcond.1.2
            rcases hall lt hrC with rfl | hf
            · exact Or.inr ⟨e, List.mem_cons_self, rfl⟩
            · obtain ⟨e', he', hle'⟩ := mem_litNeg_of_falsifiedBy_trail hf
              exact Or.inr ⟨e', List.mem_cons_of_mem _ he', by rw [hle']; rfl⟩
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hv'⟩
/-- Shared `walk_mem_out_decision` helper. -/
theorem walk_mem_out_decision {n : Nat} {db : CNF n} :
    ∀ {tr : List (TrailEntry n)} {steps : List (MPRLearnStep n)} {cur out : Clause n},
      trailDistinctVars tr = true → walkMPRLearn db tr steps cur = some out →
      ∀ {d : Nat} (_hdm : d < steps.length) (hdtr : d < tr.length),
        litNeg (tr[d]'hdtr).entryLit ∈ out → steps[d]? = some none ∧ (tr[d]'hdtr).reason? = none
  | _, [], _, _, _, _, _, hdm, _ => by cases hdm
  | [], _ :: _, _, _, _, hw, _, _, _ => by simp [walkMPRLearn] at hw
  | e :: rest, st :: ss, cur, out, hd, hw, 0, _, _ => by
    intro hin
    have hnin_rest : ∀ e' ∈ rest, (litNeg e.entryLit).var ≠ e'.entryLit.var := fun e' he' heq => by
      have hhas : trailHasVar rest e.entryLit.var = true :=
        trailHasVar_eq_true.mpr ⟨e', he', by simpa [litNeg] using heq.symm⟩
      simp only [trailDistinctVars, Bool.and_eq_true, Bool.not_eq_true'] at hd; rw [hhas] at hd; cases hd.1
    cases st with
    | none =>
      dsimp only [walkMPRLearn] at hw; split_ifs at hw with hcond
      refine ⟨rfl, ?_⟩; rcases Bool.or_eq_true _ _ |>.mp hcond with hnone | hnin
      · exact Option.isNone_iff_eq_none.mp hnone
      · exfalso
        have hnf : memBool (litNeg e.entryLit) cur = false := by
          cases hb : memBool (litNeg e.entryLit) cur; rfl; simp [hb] at hnin
        have hnc : litNeg e.entryLit ∉ cur := memBool_false_iff_mpr.mp hnf
        rcases walkMPRLearn_mem_var hw _ hin with h1 | ⟨e', he', hv'⟩
        · exact hnc h1
        · exact hnin_rest e' he' hv'
    | some p =>
      rcases p with ⟨rIdx, nextC⟩; dsimp only [walkMPRLearn] at hw
      cases hr : e.reason? with
      | none => rw [hr] at hw; cases hw
      | some _ =>
        rw [hr] at hw; dsimp only at hw; cases hg : db[rIdx]? with
        | none => rw [hg] at hw; cases hw
        | some rC =>
          rw [hg] at hw; dsimp only at hw; split_ifs at hw with hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; have htf := not_isTautology_of_clauseIsUnitUnder hcond.1.2
          have hpe := (clauseIsUnitUnder_iff.mp hcond.1.2).1
          have hnin_nxt : litNeg e.entryLit ∉ nextC := fun hm => by
            rw [hcond.2] at hm; rcases (mem_mprResolveUnit cur rC e.entryLit (litNeg e.entryLit)).mp hm with
              ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1 rfl
            · exact isTautology_false_iff.mp htf e.entryLit hpe h2
          exfalso; rcases walkMPRLearn_mem_var hw _ hin with h1 | ⟨e', he', hv'⟩
          · exact hnin_nxt h1
          · exact hnin_rest e' he' hv'
  | e :: rest, st :: ss, cur, out, hd, hw, d + 1, hdm, hdtr => by
    intro hin; have hdr := trailDistinctVars_tail hd; have hdm' : d < ss.length := Nat.lt_of_succ_lt_succ hdm
    have hdtr' : d < rest.length := Nat.lt_of_succ_lt_succ hdtr; cases st with
    | none =>
      dsimp only [walkMPRLearn] at hw; split_ifs at hw
      exact walk_mem_out_decision hdr hw hdm' hdtr' hin
    | some p =>
      rcases p with ⟨rIdx, nextC⟩; dsimp only [walkMPRLearn] at hw
      cases hr : e.reason? with
      | none => rw [hr] at hw; cases hw
      | some _ =>
        rw [hr] at hw; dsimp only at hw; cases hg : db[rIdx]? with
        | none => rw [hg] at hw; cases hw
        | some rC =>
          rw [hg] at hw; dsimp only at hw; split_ifs at hw
          exact walk_mem_out_decision hdr hw hdm' hdtr' hin
/-- Shared `walk_step_mem_out_of_used` helper. -/
theorem walk_step_mem_out_of_used {n : Nat} {db : CNF n} :
    ∀ {tr : List (TrailEntry n)} {steps : List (MPRLearnStep n)} {cur out : Clause n},
      trailDistinctVars tr = true → walkMPRLearn db tr steps cur = some out →
      ∀ (j : Nat) (rIdx : Nat) (nextC : Clause n), steps[j]? = some (some (rIdx, nextC)) →
        ∃ e rC, tr[j]? = some e ∧ db[rIdx]? = some rC ∧
          e.reason?.isSome = true ∧ clauseIsUnitUnder rC (trailAssign (tr.drop (j + 1))) e.entryLit = true ∧
          (∀ lt ∈ rC, lt ≠ e.entryLit → (∀ q, j < q → q < steps.length → (∃ p, steps[q]? = some (some p)) →
              ∀ eq, tr[q]? = some eq → lt ≠ litNeg eq.entryLit) →
            lt ∈ out)
  | _, [], _, _, _, _, _, _, _, h => by simp at h
  | [], _ :: _, _, _, _, hw, _, _, _, _ => by simp [walkMPRLearn] at hw
  | e :: rest, st :: ss, cur, out, hd, hw, 0, rIdx, nextC, hst => by
    cases hst; dsimp only [walkMPRLearn] at hw
    cases hr : e.reason? with
    | none => rw [hr] at hw; cases hw
    | some _ =>
      rw [hr] at hw; dsimp only at hw; cases hg : db[rIdx]? with
      | none => rw [hg] at hw; cases hw
      | some rC =>
        rw [hg] at hw; dsimp only at hw; split_ifs at hw with hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        refine ⟨e, rC, rfl, rfl, by simp [hr], hcond.1.2, fun lt hlt hne hno => ?_⟩
        have hlt_nxt : lt ∈ nextC := hcond.2 ▸ (mem_mprResolveUnit cur rC e.entryLit lt).mpr
          (Or.inr ⟨hne, hlt⟩)
        have hkeep : ∀ {tr' : List (TrailEntry n)} {ss' : List (MPRLearnStep n)} {c' : Clause n}
            (off : Nat), walkMPRLearn db tr' ss' c' = some out → lt ∈ c' →
            (∀ q' < ss'.length, (∃ p, ss'[q']? = some (some p)) → ∀ eq, tr'[q']? = some eq → lt ≠ litNeg eq.entryLit) →
            lt ∈ out := by
          intro tr' ss'; induction ss' generalizing tr' with
          | nil => intro c' _ hw' hmem _; simp only [walkMPRLearn] at hw'; cases hw'; exact hmem
          | cons s1 ss1 ih1 =>
            intro c' off hw' hmem hq1; cases tr' with
            | nil => simp [walkMPRLearn] at hw'
            | cons e1 rest1 =>
              cases s1 with
              | none =>
                dsimp only [walkMPRLearn] at hw'; split_ifs at hw'
                exact ih1 (off + 1) hw' hmem (fun q' hql => hq1 (q' + 1) (Nat.succ_lt_succ hql))
              | some p1 =>
                rcases p1 with ⟨r1, n1⟩; dsimp only [walkMPRLearn] at hw'
                cases hr1 : e1.reason? with
                | none => rw [hr1] at hw'; cases hw'
                | some _ =>
                  rw [hr1] at hw'; dsimp only at hw'; cases hg1 : db[r1]? with
                  | none => rw [hg1] at hw'; cases hw'
                  | some rC1 =>
                    rw [hg1] at hw'; dsimp only at hw'; split_ifs at hw' with hc1
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                    have hne1 := hq1 0 (Nat.zero_lt_succ _) ⟨(r1, n1), rfl⟩ e1 rfl
                    have hm1 : lt ∈ n1 := hc1.2 ▸ (mem_mprResolveUnit c' rC1 e1.entryLit lt).mpr (Or.inl ⟨hne1, hmem⟩)
                    exact ih1 (off + 1) hw' hm1
                      (fun q' hql => hq1 (q' + 1) (Nat.succ_lt_succ hql))
        refine hkeep 1 hw hlt_nxt (fun q' hql hp eq heq =>
          hno (q' + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hql) hp eq heq)
  | e :: rest, st :: ss, cur, out, hd, hw, j + 1, rIdx, nextC, hst => by
    have hdr := trailDistinctVars_tail hd; cases st with
    | none =>
      dsimp only [walkMPRLearn] at hw; split_ifs at hw
      obtain ⟨e', rC, he', hr', hrs, hu, hrec⟩ := walk_step_mem_out_of_used hdr hw j rIdx nextC hst
      exact ⟨e', rC, he', hr', hrs, hu, fun lt hlt hne hno => hrec lt hlt hne (fun q hq hqm hp =>
        hno (q + 1) (Nat.succ_lt_succ hq) (Nat.succ_lt_succ hqm) hp)⟩
    | some p =>
      rcases p with ⟨r0, n0⟩; dsimp only [walkMPRLearn] at hw
      cases hr0 : e.reason? with
      | none => rw [hr0] at hw; cases hw
      | some _ =>
        rw [hr0] at hw; dsimp only at hw; cases hg0 : db[r0]? with
        | none => rw [hg0] at hw; cases hw
        | some _ =>
          rw [hg0] at hw; dsimp only at hw; split_ifs at hw
          obtain ⟨e', rC, he', hr', hrs, hu, hrec⟩ := walk_step_mem_out_of_used hdr hw j rIdx nextC hst
          exact ⟨e', rC, he', hr', hrs, hu, fun lt hlt hne hno => hrec lt hlt hne (fun q hq hqm hp =>
            hno (q + 1) (Nat.succ_lt_succ hq) (Nat.succ_lt_succ hqm) hp)⟩
/-- Shared `trail_drop_gt_nin` helper. -/
theorem trail_drop_gt_nin {n : Nat} : ∀ {tr : List (TrailEntry n)}, trailDistinctVars tr = true →
      ∀ {i k : Nat}, i < k → ∀ (ei ek : TrailEntry n), tr[i]? = some ei → tr[k]? = some ek →
        ek.entryLit.var ≠ ei.entryLit.var
  | [], _, _, _, _, _, _, _, hi => by cases hi
  | _ :: _, _, _, 0, hlt, _, _, _, _ => by cases hlt
  | e :: rest, hd, 0, _ + 1, _, ei, ek, hi, hk => by
    cases hi; intro heq
    simp only [List.getElem?_cons_succ] at hk
    have hhas : trailHasVar rest e.entryLit.var = true := trailHasVar_eq_true.mpr ⟨ek, List.mem_of_getElem? hk, heq⟩
    simp only [trailDistinctVars, Bool.and_eq_true, Bool.not_eq_true'] at hd; rw [hhas] at hd; cases hd.1
  | _ :: _, hd, _ + 1, _ + 1, hlt, ei, ek, hi, hk =>
      trail_drop_gt_nin (trailDistinctVars_tail hd) (Nat.lt_of_succ_lt_succ hlt) ei ek hi hk
/-- Shared `lit_falsifiedBy_drop_var_ne` helper. -/
theorem lit_falsifiedBy_drop_var_ne {n : Nat} {tr : List (TrailEntry n)}
    (hd : trailDistinctVars tr = true) {i j : Nat} (hij : i < j) {ei : TrailEntry n}
    (hi : tr[i]? = some ei) {lt : Lit n}
    (hf : lt.falsifiedBy (trailAssign (tr.drop j)) = true) : lt.var ≠ ei.entryLit.var := by
  obtain ⟨ex, hex, hexl⟩ := mem_litNeg_of_falsifiedBy_trail hf; obtain ⟨t, htl, htx⟩ := List.getElem_of_mem hex
  have hk_get : tr[j + t]? = some ex := by
    rw [List.getElem_drop] at htx
    have hlt_tr : j + t < tr.length := by simp only [List.length_drop] at htl; omega
    rw [List.getElem?_eq_getElem hlt_tr, htx]
  have hne := trail_drop_gt_nin hd (by omega : i < j + t) ei ex hi hk_get; intro heqv; apply hne; rw [← heqv, hexl]; rfl
/-- Shared `foldClause_drop_falsified` helper. -/
theorem foldClause_drop_falsified {n : Nat} (tr : List (TrailEntry n)) (hd : trailDistinctVars tr = true)
    (j : Nat) (piv : Lit n) (uCl : Nat → Option (Clause n)) :
    ∀ (rem : List (TrailEntry n × Nat)) (cur : Clause n),
      (∀ p ∈ rem, j ≤ p.2 ∧ tr[p.2]? = some p.1) → (∀ p ∈ rem, ∀ uC, uCl p.2 = some uC →
        ∀ lt ∈ uC, lt = p.1.entryLit ∨ lt.falsifiedBy (trailAssign (tr.drop (p.2 + 1))) = true) →
      (∀ lt ∈ cur, lt = piv ∨ lt.falsifiedBy (trailAssign (tr.drop j)) = true) →
      ∀ lt ∈ foldClause uCl rem cur, lt = piv ∨ lt.falsifiedBy (trailAssign (tr.drop j)) = true := by
  intro rem; induction rem with
  | nil => exact fun _ _ _ hcur _ hlt => hcur _ hlt
  | cons p rest ih =>
    intro cur hrem hu hcur lt hlt
    have hdr_rest : ∀ q ∈ rest, j ≤ q.2 ∧ tr[q.2]? = some q.1 := fun q hm => hrem q (List.mem_cons_of_mem _ hm)
    have hu_rest : ∀ q ∈ rest, ∀ uC, uCl q.2 = some uC → _ := fun q hm => hu q (List.mem_cons_of_mem _ hm)
    dsimp only [foldClause] at hlt; cases hup : uCl p.2 with
    | none => rw [hup] at hlt; exact ih cur hdr_rest hu_rest hcur lt hlt
    | some uC =>
      rw [hup] at hlt; dsimp only at hlt; refine ih _ hdr_rest hu_rest (fun y hy => ?_) lt hlt; split_ifs at hy
      · rcases (mem_mprResolveUnit cur uC p.1.entryLit y).mp hy with ⟨_, hc⟩ | ⟨hne, hu_m⟩
        · exact hcur y hc
        · rcases hu p List.mem_cons_self uC hup y hu_m with rfl | hf
          · exact absurd rfl hne
          · exact Or.inr (trailAssign_drop_mono hd (Nat.le_trans (hrem p List.mem_cons_self).1 (Nat.le_succ _)) hf)
      · exact hcur y hy
/-- Shared `countPMask_le_of_imp` helper. -/
theorem countPMask_le_of_imp {p q : Nat → Bool} :
    ∀ m, (∀ i < m, p i = true → q i = true) → countPMask p m ≤ countPMask q m
  | 0, _ => Nat.le_refl 0
  | m + 1, himp => by
    rw [countPMask_succ, countPMask_succ]
    have hrec := countPMask_le_of_imp m (fun i hi h => himp i (Nat.lt_succ_of_lt hi) h)
    have hm := himp m (Nat.lt_succ_self m); cases hp : p m <;> cases hq : q m <;> (simp_all; try omega)
/-- Shared `countPMask_le` helper. -/
theorem countPMask_le (mark : Nat → Bool) : ∀ m : Nat, countPMask mark m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by rw [countPMask_succ]; have := countPMask_le mark m; cases mark m <;> simp <;> omega
/-- Shared `exactResValid_iff` helper. -/
theorem exactResValid_iff {n : Nat} {cL cR : Clause n} {v : Fin n} {c : Clause n} :
    exactResValid cL cR v c = true ↔ ⟨v, true⟩ ∈ cL ∧ ⟨v, false⟩ ∈ cR ∧
      ∀ lt : Lit n, lt ∈ c ↔ (lt ≠ ⟨v, true⟩ ∧ lt ∈ cL) ∨ (lt ≠ ⟨v, false⟩ ∧ lt ∈ cR) := by
  constructor
  · intro hv; exact ⟨(exactResValid_pivots hv).1, (exactResValid_pivots hv).2, exactResValid_mem_iff hv⟩
  · rintro ⟨hL, hR, hm⟩
    simp only [exactResValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨⟨hL, hR⟩, fun lt h => ?_⟩, fun lt h => ?_⟩, fun lt h => (hm lt).mp h⟩
    · exact if he : lt = ⟨v, true⟩ then Or.inl he else Or.inr ((hm lt).mpr (Or.inl ⟨he, h⟩))
    · exact if he : lt = ⟨v, false⟩ then Or.inl he else Or.inr ((hm lt).mpr (Or.inr ⟨he, h⟩))
/-- Shared `findAxClause` helper. -/
def findAxClause {n : Nat} (cnf : CNF n) (c : Clause n) : Clause n := (cnf.find? (clauseSetEq c)).getD c
/-- Shared `findAxClause_spec` helper. -/
theorem findAxClause_spec {n : Nat} {cnf : CNF n} {c : Clause n} (h : cnf.any (fun ax => clauseSetEq c ax) = true) :
    findAxClause cnf c ∈ cnf ∧ clauseSetEq c (findAxClause cnf c) = true := by
  dsimp only [findAxClause]; cases hf : cnf.find? (clauseSetEq c) with
  | none => rw [List.any_eq_true] at h; obtain ⟨a, ha, heq⟩ := h; exact False.elim (List.find?_eq_none.mp hf a ha heq)
  | some a => exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩
/-- Shared `length_filter_range_eq_countPMask` helper. -/
theorem length_filter_range_eq_countPMask (mark : Nat → Bool) :
    ∀ m : Nat, ((List.range m).filter mark).length = countPMask mark m
  | 0 => rfl
  | m + 1 => by
    rw [countPMask_succ, List.range_succ, List.filter_append, List.length_append,
      length_filter_range_eq_countPMask mark m]
    cases hm : mark m <;> simp [hm]
/-- Shared `countPMask_le_of_rel` helper. -/
theorem countPMask_le_of_rel (mark : Nat → Bool) (mA mB : Nat) (R : Nat → Nat → Prop)
    (hex : ∀ i < mA, mark i = true → ∃ y < mB, R i y) (hinj : ∀ i₁ i₂ y, R i₁ y → R i₂ y → i₁ = i₂) :
    countPMask mark mA ≤ mB := by
  have hdec : ∀ (xs zs : List Nat), xs.Nodup → zs.Nodup → (∀ x ∈ xs, ∃ y ∈ zs, R x y) → xs.length ≤ zs.length := by
    intro xs; induction xs with
    | nil => intro _ _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro zs hxnd hznd hrel; obtain ⟨y, hyz, hrxy⟩ := hrel x List.mem_cons_self
      have hlen := ih (zs.erase y) (List.nodup_cons.mp hxnd).2 (hznd.erase y) fun x' hx' => by
        obtain ⟨y', hy'z, hrx'y'⟩ := hrel x' (List.mem_cons_of_mem _ hx')
        have hne_x : x' ≠ x := fun he => (List.nodup_cons.mp hxnd).1 (he ▸ hx'); exact ⟨y', List.mem_erase_of_ne
          (fun he => hne_x (hinj x' x y (by rw [← he]; exact hrx'y') hrxy)) |>.mpr hy'z, hrx'y'⟩
      have hmem_len : (zs.erase y).length + 1 = zs.length := by
        rw [List.length_erase_of_mem hyz]; have := List.length_pos_of_mem hyz; omega
      simp only [List.length_cons]; omega
  simpa [length_filter_range_eq_countPMask, List.length_range] using
    hdec ((List.range mA).filter mark) (List.range mB) (List.nodup_range.filter mark) List.nodup_range fun x hx => by
        simp only [List.mem_filter, List.mem_range] at hx
        obtain ⟨y, hy, hxy⟩ := hex x hx.1 hx.2; exact ⟨y, List.mem_range.mpr hy, hxy⟩
/-- Shared `compressMaskedAux` helper. -/
def compressMaskedAux {α β : Type} (mark : Nat → Bool) (f : Nat → α → β) : Nat → List α → List β → List β
  | _, [], acc => acc
  | idx, x :: xs, acc => compressMaskedAux mark f (idx + 1) xs (if mark idx then acc ++ [f idx x] else acc)
/-- Shared `compressMaskedAux_props` helper. -/
theorem compressMaskedAux_props {α β : Type} (mark : Nat → Bool) (f : Nat → α → β) (full : List α) :
    let out := compressMaskedAux mark f 0 full []; out.length = countPMask mark full.length ∧
    (∀ i (hi : i < full.length), mark i = true → out[countPMask mark i]? = some (f i (full[i]'hi))) ∧
    (∀ j < out.length, ∃ i, ∃ (hi : i < full.length),
      mark i = true ∧ countPMask mark i = j ∧ out[j]? = some (f i (full[i]'hi))) := by
  have hgen : ∀ (ss : List α) (acc : List β) (idx : Nat),
      idx + ss.length = full.length → (∀ t (ht : t < ss.length), full[idx + t]? = some (ss[t]'ht)) →
      acc.length = countPMask mark idx → (∀ i (_hi : i < idx) (hif : i < full.length), mark i = true →
        acc[countPMask mark i]? = some (f i (full[i]'hif))) →
      (∀ j < acc.length, ∃ i, ∃ (_hi : i < idx) (hif : i < full.length),
        mark i = true ∧ countPMask mark i = j ∧ acc[j]? = some (f i (full[i]'hif))) →
      let out := compressMaskedAux mark f idx ss acc; out.length = countPMask mark full.length ∧
      (∀ i (hi : i < full.length), mark i = true → out[countPMask mark i]? = some (f i (full[i]'hi))) ∧
      (∀ j < out.length, ∃ i, ∃ (hi : i < full.length),
        mark i = true ∧ countPMask mark i = j ∧ out[j]? = some (f i (full[i]'hi))) := by
    intro ss; induction ss with
    | nil =>
      intro acc idx hsum _ hlen hfwd hbwd; simp only [List.length_nil, Nat.add_zero] at hsum; subst hsum
      exact ⟨hlen, fun i hi hm => hfwd i hi hi hm, fun j hj =>
        let ⟨i, _, hif, hm, hcm, hg⟩ := hbwd j hj; ⟨i, hif, hm, hcm, hg⟩⟩
    | cons s ss ih =>
      intro acc idx hsum hsub hlen hfwd hbwd; have hidx_lt : idx < full.length := by simp at hsum; omega
      have hs_eq : full[idx]'hidx_lt = s := by
        have h0 := hsub 0 (by simp)
        rw [Nat.add_zero, List.getElem_cons_zero, List.getElem?_eq_getElem hidx_lt] at h0; exact Option.some.inj h0
      let acc1 := if mark idx then acc ++ [f idx s] else acc
      have hlen1 : acc1.length = countPMask mark (idx + 1) := by
        dsimp only [acc1]; rw [countPMask_succ]; cases mark idx <;> simp [hlen]
      refine ih acc1 (idx + 1) (by simp at hsum ⊢; omega) (fun t ht => by
        have h := hsub (t + 1) (by simp; omega)
        rw [show idx + (t + 1) = (idx + 1) + t by omega] at h; simpa [List.getElem_cons_succ] using h)
        hlen1 (fun i hi hif hmi => by
          by_cases hlt : i < idx
          · have hcm := hlen ▸ countPMask_lt_of_mark hlt hmi; have h0 := hfwd i hlt hif hmi; dsimp only [acc1]
            cases mark idx <;> [exact h0; simpa [List.getElem?_append_left hcm] using h0]
          · obtain rfl : i = idx := by omega
            dsimp only [acc1]; simp only [hmi, ↓reduceIte]
            rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, hs_eq])
        (fun j hj => by
          by_cases hlt : j < acc.length
          · obtain ⟨i, hi, hif, hmi, hcm, hget⟩ := hbwd j hlt; refine ⟨i, Nat.lt_succ_of_lt hi, hif, hmi, hcm, ?_⟩
            dsimp only [acc1]; cases mark idx <;> [exact hget; simpa [List.getElem?_append_left hlt] using hget]
          · dsimp only [acc1] at hj ⊢; cases hm : mark idx
            · rw [hm] at hj; exact absurd hj hlt
            · simp only [hm, ↓reduceIte, List.length_append, List.length_singleton] at hj ⊢
              obtain rfl : j = acc.length := by omega
              refine ⟨idx, Nat.lt_succ_self _, hidx_lt, hm, hlen.symm, ?_⟩
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, hs_eq])
  exact hgen full [] 0 (Nat.zero_add _) (fun _ _ => by simp) rfl (fun _ h => by cases h) (fun _ h => by cases h)
end PNP.OrderedDecisionCDCLCore

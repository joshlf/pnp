/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CDCLClauseLearning1UIPCore

/-!
# Merge Resolution Proof Systems (`RMA`, `RML`, `LRMA`, `LRML`, `REL`, `LREML`) & CDCL Simulation

This module formalizes the merge-based resolution proof systems of Vinyals, Li, Fleming,
Kolokolova, and Ganesh (*SAT 2023*, `https://doi.org/10.4230/LIPIcs.SAT.2023.27`; full preprint
`arXiv:2304.09422v1`, `https://doi.org/10.48550/arXiv.2304.09422`), Andrews' tree-like merge
resolution theorem (`[And68]`, Appendix A), CDCL asserting/`1`-empowering/`1UIP` foundations
(`Section 2.1`), and the linear-overhead simulation of general DAG Resolution (`Section 4`):

1. **Exact Non-Tautological Resolution, Merges, & Input-Structured Proof Systems (`Sections 1–2`):**
   - `ClauseSubset`, `IsNonTaut`, `exactResolve`, `IsExactResolveEither`, `IsMergePremises`.
   - `InputStep`, `InputDeriv`, `InputDeriv.IsStronglyRegular`, `InputDeriv.LastIsMerge`,
     `InputDeriv.HasMerge`, `InputStructDeriv`.
   - Full hierarchy of `CNFProofSystem`s (`rmaSystem`, `rmlSystem`, `lrmaSystem`, `lrmlSystem`,
     `relSystem`, `lremlSystem`, `exactGeneralRMASystem`, `rmlWeakSystem`) with choice-free
     soundness and zero-overhead inclusions (`Figure 1`).
2. **CDCL Eager-UP Quiescence, `1`-Empowering, & `1UIP` Merge Lemma (`Section 3`):**
   - `TrailEagerUPWF`: enforces `IsUPQuiescentAssign` prior to every decision step, paired with
     `vlfk23_e1_nonquiescent_counterexample` on `F = {(x_0 ∨ x_1), (¬x_1)}`.
   - `lemma_2_1_asserting_implies_oneEmpowering`: inline proof of `[PD08, Prop 2]`.
   - `lemma_2_2_empowering_resolvent_is_merge` & `empowering_deriv_hasMerge`: inline `[AFT11, Lem 8]`.
   - `lemma_2_3_firstUIP_is_merge` & `eagerUP_1UIP_cdcl_to_lreml`: `1UIP` conflict derivations are
     strongly regular input derivations ending in a merge.
3. **Linear-Overhead Simulation of `DAGRes` (`Section 4`, `Theorem 4.2`, `Corollary 4.4`, `[VLFK23-E2]`):**
   - `vlfk23_e2_tautology_counterexample` on `F = {¬x}`, `A = y ∨ ¬y`, `B = ⊥`.
   - `observation_4_1_inputClosure_stronglyRegular` & `lemma_4_3_absorbed_parents_inputDeriv`
     (reversing `upCloseAssign` under non-tautological `A ∨ B`).
   - `corollary_4_4_lreml_simulates_dagRes` & `theorem_4_2_rml_and_lrml_simulates_dagRes`:
     every `L`-step `DAGResProof` compiles into `LREML`/`LRML`/`RML` of length `≤ (2 * n + 1) * L + n`.
   (Inline `[And68]` Appendix A `ResTree → TreeMerge` appears alongside Section 6 in
   `PNP.MergeResolutionHierarchy`.)
-/

set_option autoImplicit false

namespace PNP.MergeResolutionCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.CDCLClauseLearning1UIPCore

/-! ## Section 1: Exact Non-Tautological Resolution, Merges, & Soundness -/

/-- Literal-set inclusion between clauses (`c₁ ⊆ c₂`). -/
def ClauseSubset {n : Nat} (c₁ c₂ : Clause n) : Prop :=
  ∀ l ∈ c₁, l ∈ c₂

/-- Decidable check for literal-set inclusion (`c₁ ⊆ c₂`). -/
def clauseSubsetBool {n : Nat} (c₁ c₂ : Clause n) : Bool :=
  c₁.all (fun l => memBool l c₂)

/-- Equivalence between `clauseSubsetBool c₁ c₂ = true` and `ClauseSubset c₁ c₂`. -/
theorem clauseSubsetBool_iff {n : Nat} {c₁ c₂ : Clause n} :
    clauseSubsetBool c₁ c₂ = true ↔ ClauseSubset c₁ c₂ := by
  simp only [clauseSubsetBool, ClauseSubset, List.all_eq_true]
  constructor
  · intro h l hl
    have hm := h l hl
    simp only [memBool, List.any_eq_true, decide_eq_true_eq] at hm
    obtain ⟨x, hx, heq⟩ := hm
    exact heq ▸ hx
  · intro h l hl
    simp only [memBool, List.any_eq_true, decide_eq_true_eq]
    exact ⟨l, h l hl, rfl⟩

/-- Reflexivity of `ClauseSubset`. -/
theorem clauseSubset_refl {n : Nat} (c : Clause n) : ClauseSubset c c :=
  fun _ h => h

/-- Transitivity of `ClauseSubset`. -/
theorem clauseSubset_trans {n : Nat} {c₁ c₂ c₃ : Clause n}
    (h12 : ClauseSubset c₁ c₂) (h23 : ClauseSubset c₂ c₃) : ClauseSubset c₁ c₃ :=
  fun l hl => h23 l (h12 l hl)

/-- Predicate stating that clause `c` contains a complementary pair `l` and `litNeg l`. -/
def HasCompPair {n : Nat} (c : Clause n) : Prop :=
  ∃ l ∈ c, litNeg l ∈ c

/-- Predicate stating that clause `c` is non-tautological (no complementary literals). -/
def IsNonTaut {n : Nat} (c : Clause n) : Prop :=
  ¬ HasCompPair c

/-- Decidable check for non-tautological clauses. -/
def isNonTautBool {n : Nat} (c : Clause n) : Bool :=
  !(c.any (fun l => memBool (litNeg l) c))

private theorem memBool_eq_true_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  simp only [memBool, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- Equivalence between `isNonTautBool c = true` and `IsNonTaut c`. -/
theorem isNonTautBool_iff {n : Nat} {c : Clause n} :
    isNonTautBool c = true ↔ IsNonTaut c := by
  simp only [isNonTautBool, IsNonTaut, HasCompPair, Bool.not_eq_true',
    List.any_eq_false, memBool_eq_true_iff]
  constructor
  · intro h ⟨l, hl, hneg⟩
    exact absurd hneg (by simpa using h l hl)
  · intro h l hl hneg
    exact h ⟨l, hl, by simpa using hneg⟩

/-- Variable-distinctness of `dedupLits c` for any non-tautological clause `c`. -/
theorem nodup_vars_dedupLits_of_isNonTaut {n : Nat} {c : Clause n}
    (hnt : IsNonTaut c) : ((dedupLits c).map Lit.var).Nodup := by
  have hnd := nodup_dedupLits c
  cases hdup : findDupVarPair? (dedupLits c) with
  | none =>
      have hspec := findDupVarPair_spec_pub hnd
      rw [hdup] at hspec
      exact hspec
  | some p =>
      exfalso
      have hspec := findDupVarPair_spec_pub hnd
      rw [hdup] at hspec
      rcases p with ⟨l₁, l₂⟩
      obtain ⟨hl1, hl2, hvar, hne⟩ := hspec
      have h1 : l₁ ∈ c := mem_dedupLits.mp hl1
      have h2 : l₂ ∈ c := mem_dedupLits.mp hl2
      have hneg : l₂ = litNeg l₁ := by
        rcases l₁ with ⟨v1, s1⟩
        rcases l₂ with ⟨v2, s2⟩
        dsimp only at hvar
        subst hvar
        cases s1 <;> cases s2 <;> simp [litNeg] at hne ⊢
      exact hnt ⟨l₁, h1, hneg ▸ h2⟩

/-- Exact deduplicated resolvent of `c₁` (with `⟨v, true⟩`) and `c₂` (with `⟨v, false⟩`)
eliminating only the pivot literals `⟨v, true⟩` from `c₁` and `⟨v, false⟩` from `c₂`. -/
def exactResolve {n : Nat} (c₁ c₂ : Clause n) (v : Fin n) : Clause n :=
  dedupLits ((c₁.filter (fun l => decide (l ≠ ⟨v, true⟩))) ++
    (c₂.filter (fun l => decide (l ≠ ⟨v, false⟩))))

/-- Membership characterization for `exactResolve`. -/
theorem mem_exactResolve {n : Nat} {c₁ c₂ : Clause n} {v : Fin n} {l : Lit n} :
    l ∈ exactResolve c₁ c₂ v ↔
      (l ∈ c₁ ∧ l ≠ ⟨v, true⟩) ∨ (l ∈ c₂ ∧ l ≠ ⟨v, false⟩) := by
  dsimp only [exactResolve]
  rw [mem_dedupLits, List.mem_append, List.mem_filter, List.mem_filter,
    decide_eq_true_eq, decide_eq_true_eq]

/-- `exactResolve c₁ c₂ v` has no duplicate literals. -/
theorem nodup_exactResolve {n : Nat} (c₁ c₂ : Clause n) (v : Fin n) :
    (exactResolve c₁ c₂ v).Nodup :=
  nodup_dedupLits _

/-- On non-tautological premises containing opposite literals of `v`, `exactResolve` agrees in
membership with `resolveOnVar`. -/
theorem mem_exactResolve_iff_mem_resolveOnVar {n : Nat} {c₁ c₂ : Clause n} {v : Fin n}
    (h1 : IsNonTaut c₁) (h2 : IsNonTaut c₂)
    (hp : (⟨v, true⟩ : Lit n) ∈ c₁) (hn : (⟨v, false⟩ : Lit n) ∈ c₂) (l : Lit n) :
    l ∈ exactResolve c₁ c₂ v ↔ l ∈ resolveOnVar c₁ c₂ v := by
  rw [mem_exactResolve, mem_resolveOnVar]
  constructor
  · rintro (⟨hl1, hne⟩ | ⟨hl2, hne⟩)
    · refine ⟨Or.inl hl1, fun hvar => ?_⟩
      rcases l with ⟨lv, ls⟩; dsimp only at hvar; subst hvar
      cases ls
      · exact h1 ⟨⟨lv, true⟩, hp, hl1⟩
      · exact hne rfl
    · refine ⟨Or.inr hl2, fun hvar => ?_⟩
      rcases l with ⟨lv, ls⟩; dsimp only at hvar; subst hvar
      cases ls
      · exact hne rfl
      · exact h2 ⟨⟨lv, false⟩, hn, hl2⟩
  · rintro ⟨hl1 | hl2, hvar⟩
    · exact Or.inl ⟨hl1, fun heq => hvar (by rw [heq])⟩
    · exact Or.inr ⟨hl2, fun heq => hvar (by rw [heq])⟩

/-- Proposition stating that `c` is obtained by exact ordered resolution of `c₁` (`⟨v, true⟩`)
and `c₂` (`⟨v, false⟩`) over pivot `v`. -/
def IsExactResolve {n : Nat} (c₁ c₂ : Clause n) (v : Fin n) (c : Clause n) : Prop :=
  (⟨v, true⟩ : Lit n) ∈ c₁ ∧
  (⟨v, false⟩ : Lit n) ∈ c₂ ∧
  ∀ l : Lit n, l ∈ c ↔ (l ∈ c₁ ∧ l ≠ ⟨v, true⟩) ∨ (l ∈ c₂ ∧ l ≠ ⟨v, false⟩)

/-- Unordered exact resolution: `c` is the exact resolvent of `(c₁, c₂)` or `(c₂, c₁)` on `v`. -/
def IsExactResolveEither {n : Nat} (c₁ c₂ : Clause n) (v : Fin n) (c : Clause n) : Prop :=
  IsExactResolve c₁ c₂ v c ∨ IsExactResolve c₂ c₁ v c

/-- Decidable check for `IsExactResolveEither c₁ c₂ v c`. -/
def isExactResolveEitherBool {n : Nat} (c₁ c₂ : Clause n) (v : Fin n) (c : Clause n) : Bool :=
  (memBool ⟨v, true⟩ c₁ && memBool ⟨v, false⟩ c₂ &&
    clauseSubsetBool c (exactResolve c₁ c₂ v) && clauseSubsetBool (exactResolve c₁ c₂ v) c) ||
  (memBool ⟨v, true⟩ c₂ && memBool ⟨v, false⟩ c₁ &&
    clauseSubsetBool c (exactResolve c₂ c₁ v) && clauseSubsetBool (exactResolve c₂ c₁ v) c)

/-- Equivalence between `isExactResolveEitherBool` and `IsExactResolveEither`. -/
theorem isExactResolveEitherBool_iff {n : Nat} {c₁ c₂ : Clause n} {v : Fin n} {c : Clause n} :
    isExactResolveEitherBool c₁ c₂ v c = true ↔ IsExactResolveEither c₁ c₂ v c := by
  simp only [isExactResolveEitherBool, Bool.or_eq_true, Bool.and_eq_true,
    memBool_eq_true_iff, clauseSubsetBool_iff, IsExactResolveEither, IsExactResolve]
  constructor
  · rintro (⟨⟨⟨h1, h2⟩, hs1⟩, hs2⟩ | ⟨⟨⟨h1, h2⟩, hs1⟩, hs2⟩)
    · exact Or.inl ⟨h1, h2, fun l => ⟨fun hl => mem_exactResolve.mp (hs1 l hl),
        fun hl => hs2 l (mem_exactResolve.mpr hl)⟩⟩
    · exact Or.inr ⟨h1, h2, fun l => ⟨fun hl => mem_exactResolve.mp (hs1 l hl),
        fun hl => hs2 l (mem_exactResolve.mpr hl)⟩⟩
  · rintro (⟨h1, h2, hiff⟩ | ⟨h1, h2, hiff⟩)
    · exact Or.inl ⟨⟨⟨h1, h2⟩, fun l hl => mem_exactResolve.mpr ((hiff l).mp hl)⟩,
        fun l hl => (hiff l).mpr (mem_exactResolve.mp hl)⟩
    · exact Or.inr ⟨⟨⟨h1, h2⟩, fun l hl => mem_exactResolve.mpr ((hiff l).mp hl)⟩,
        fun l hl => (hiff l).mpr (mem_exactResolve.mp hl)⟩

/-- `exactResolve c₁ c₂ v` satisfies `IsExactResolve` whenever `⟨v, true⟩ ∈ c₁` and `⟨v, false⟩ ∈ c₂`. -/
theorem exactResolve_spec {n : Nat} {c₁ c₂ : Clause n} {v : Fin n}
    (hp : (⟨v, true⟩ : Lit n) ∈ c₁) (hn : (⟨v, false⟩ : Lit n) ∈ c₂) :
    IsExactResolve c₁ c₂ v (exactResolve c₁ c₂ v) :=
  ⟨hp, hn, fun _ => mem_exactResolve⟩

/-- Semantic soundness of `IsExactResolve`: any assignment satisfying `c₁` and `c₂` satisfies `c`. -/
theorem isExactResolve_sound {n : Nat} {c₁ c₂ c : Clause n} {v : Fin n}
    (hr : IsExactResolve c₁ c₂ v c) {a : Assignment n}
    (h1 : Clause.eval c₁ a = true) (h2 : Clause.eval c₂ a = true) :
    Clause.eval c a = true := by
  cases hav : a v with
  | false =>
      obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff c₁ a).mp h1
      have hne : l ≠ ⟨v, true⟩ := fun heq => by
        rw [heq] at hev; simp [Lit.eval, hav] at hev
      exact (Clause.eval_eq_true_iff c a).mpr ⟨l, (hr.2.2 l).mpr (Or.inl ⟨hl, hne⟩), hev⟩
  | true =>
      obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff c₂ a).mp h2
      have hne : l ≠ ⟨v, false⟩ := fun heq => by
        rw [heq] at hev; simp [Lit.eval, hav] at hev
      exact (Clause.eval_eq_true_iff c a).mpr ⟨l, (hr.2.2 l).mpr (Or.inr ⟨hl, hne⟩), hev⟩

/-- Semantic soundness of `IsExactResolveEither`. -/
theorem isExactResolveEither_sound {n : Nat} {c₁ c₂ c : Clause n} {v : Fin n}
    (hr : IsExactResolveEither c₁ c₂ v c) {a : Assignment n}
    (h1 : Clause.eval c₁ a = true) (h2 : Clause.eval c₂ a = true) :
    Clause.eval c a = true := by
  rcases hr with h | h
  · exact isExactResolve_sound h h1 h2
  · exact isExactResolve_sound h h2 h1

/-- Merge predicate for resolution premises `(c₁, c₂)` on pivot `v`: there exists a common
non-pivot literal shared by both `c₁` and `c₂`. -/
def IsMergePremises {n : Nat} (c₁ c₂ : Clause n) (v : Fin n) : Prop :=
  ∃ l : Lit n, l ∈ c₁ ∧ l ∈ c₂ ∧ l ≠ ⟨v, true⟩ ∧ l ≠ ⟨v, false⟩

/-- Decidable check for `IsMergePremises`. -/
def isMergePremisesBool {n : Nat} (c₁ c₂ : Clause n) (v : Fin n) : Bool :=
  c₁.any (fun l => memBool l c₂ && decide (l ≠ ⟨v, true⟩) && decide (l ≠ ⟨v, false⟩))

/-- Equivalence between `isMergePremisesBool` and `IsMergePremises`. -/
theorem isMergePremisesBool_iff {n : Nat} {c₁ c₂ : Clause n} {v : Fin n} :
    isMergePremisesBool c₁ c₂ v = true ↔ IsMergePremises c₁ c₂ v := by
  simp only [isMergePremisesBool, IsMergePremises, List.any_eq_true, Bool.and_eq_true,
    memBool_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl1, ⟨⟨hl2, hne1⟩, hne2⟩⟩
    exact ⟨l, hl1, hl2, hne1, hne2⟩
  · rintro ⟨l, hl1, hl2, hne1, hne2⟩
    exact ⟨l, hl1, ⟨⟨hl2, hne1⟩, hne2⟩⟩

/-- Symmetry of `IsMergePremises`. -/
theorem isMergePremises_symm {n : Nat} {c₁ c₂ : Clause n} {v : Fin n}
    (h : IsMergePremises c₁ c₂ v) : IsMergePremises c₂ c₁ v := by
  obtain ⟨l, h1, h2, ht, hf⟩ := h
  exact ⟨l, h2, h1, ht, hf⟩

/-- On non-tautological clauses, any common literal distinct from `⟨v, true⟩` and `⟨v, false⟩`
must have variable `l.var ≠ v` (when `v` appears with opposite signs in `c₁` and `c₂`). -/
theorem merge_lit_var_ne {n : Nat} {c₁ c₂ : Clause n} {v : Fin n}
    (_hnt1 : IsNonTaut c₁) (_hnt2 : IsNonTaut c₂)
    (_hp : (⟨v, true⟩ : Lit n) ∈ c₁) (_hn : (⟨v, false⟩ : Lit n) ∈ c₂)
    {l : Lit n} (_h1 : l ∈ c₁) (_h2 : l ∈ c₂) (ht : l ≠ ⟨v, true⟩) (hf : l ≠ ⟨v, false⟩) :
    l.var ≠ v := by
  intro hvar
  rcases l with ⟨lv, ls⟩
  dsimp only at hvar
  subst hvar
  cases ls with
  | false => exact hf rfl
  | true => exact ht rfl

/-! ## Section 2: Input Derivations, Merge Systems, & Zero-Overhead Embeddings -/

/-- A single step along an input resolution derivation: resolve current spine clause with axiom
clause `side` over `pivot` to obtain `conclusion`. -/
structure InputStep (n : Nat) where
  side : Clause n
  pivot : Fin n
  conclusion : Clause n
  deriving DecidableEq, Repr

/-- An input resolution derivation (`top` resolved sequentially against `steps`). -/
structure InputDeriv (n : Nat) where
  top : Clause n
  steps : List (InputStep n)
  deriving DecidableEq, Repr

/-- Number of resolution inferences in an `InputDeriv`. -/
def InputDeriv.len {n : Nat} (ι : InputDeriv n) : Nat :=
  ι.steps.length

/-- Final derived clause of an `InputDeriv`. -/
def InputDeriv.final {n : Nat} (ι : InputDeriv n) : Clause n :=
  match ι.steps.getLast? with
  | none => ι.top
  | some s => s.conclusion

/-- List of all spine clauses along `ι`, starting at `ι.top`. -/
def InputDeriv.spine {n : Nat} (ι : InputDeriv n) : List (Clause n) :=
  ι.top :: ι.steps.map InputStep.conclusion

/-- List of all axiom occurrences (topmost plus side premises) used by `ι`. -/
def InputDeriv.axiomsUsed {n : Nat} (ι : InputDeriv n) : List (Clause n) :=
  ι.top :: ι.steps.map InputStep.side

/-- Check validity of an `InputStep` list starting from spine clause `cur` using database `db`. -/
def inputStepsValid {n : Nat} (db : List (Clause n)) : Clause n → List (InputStep n) → Prop
  | _, [] => True
  | cur, s :: ss =>
      s.side ∈ db ∧ IsNonTaut s.side ∧
      IsExactResolveEither cur s.side s.pivot s.conclusion ∧
      IsNonTaut s.conclusion ∧
      inputStepsValid db s.conclusion ss

/-- An `InputDeriv` is valid from database `db` if its topmost axiom and every side axiom belong
to `db`, every axiom and resolvent is non-tautological, and each step is exact resolution. -/
def InputDeriv.ValidFrom {n : Nat} (db : List (Clause n)) (ι : InputDeriv n) : Prop :=
  ι.top ∈ db ∧ IsNonTaut ι.top ∧ inputStepsValid db ι.top ι.steps

/-- Monotonicity of `inputStepsValid` under database inclusion. -/
theorem inputStepsValid_mono {n : Nat} {db₁ db₂ : List (Clause n)}
    (hsub : ∀ c ∈ db₁, c ∈ db₂) :
    ∀ {cur : Clause n} {ss : List (InputStep n)},
      inputStepsValid db₁ cur ss → inputStepsValid db₂ cur ss
  | _, [], _ => trivial
  | _, _ :: _, h =>
      ⟨hsub _ h.1, h.2.1, h.2.2.1, h.2.2.2.1, inputStepsValid_mono hsub h.2.2.2.2⟩

/-- Monotonicity of `InputDeriv.ValidFrom` under database inclusion. -/
theorem inputDeriv_validFrom_mono {n : Nat} {db₁ db₂ : List (Clause n)}
    (hsub : ∀ c ∈ db₁, c ∈ db₂) {ι : InputDeriv n} (hv : ι.ValidFrom db₁) :
    ι.ValidFrom db₂ :=
  ⟨hsub _ hv.1, hv.2.1, inputStepsValid_mono hsub hv.2.2⟩

private theorem getLast?_map_getD_cons {α β : Type} (f : α → β) (s₁ s₂ : α) (ss : List α)
    (a b : β) :
    ((s₁ :: s₂ :: ss).getLast?.map f).getD a =
      ((s₂ :: ss).getLast?.map f).getD b := by
  have hne : s₂ :: ss ≠ [] := List.cons_ne_nil _ _
  have h1 : (s₁ :: s₂ :: ss).getLast? = some ((s₂ :: ss).getLast hne) := by
    rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne]
  have h2 : (s₂ :: ss).getLast? = some ((s₂ :: ss).getLast hne) :=
    List.getLast?_eq_some_getLast hne
  rw [h1, h2]
  rfl

/-- Soundness of `inputStepsValid`: every assignment satisfying `db` and `cur` satisfies all spine
clauses (and in particular the final clause). -/
theorem inputStepsValid_sound {n : Nat} {db : List (Clause n)} {a : Assignment n}
    (hdb : ∀ c ∈ db, Clause.eval c a = true) :
    ∀ {cur : Clause n} {ss : List (InputStep n)},
      inputStepsValid db cur ss →
      Clause.eval cur a = true →
      Clause.eval ((ss.getLast?.map InputStep.conclusion).getD cur) a = true
  | cur, [], _, hcur => hcur
  | cur, s :: ss, hv, hcur => by
      have hside := hdb s.side hv.1
      have hconcl := isExactResolveEither_sound hv.2.2.1 hcur hside
      have hih := inputStepsValid_sound hdb hv.2.2.2.2 hconcl
      cases ss with
      | nil => exact hconcl
      | cons s' ss' =>
          rw [getLast?_map_getD_cons InputStep.conclusion s s' ss' cur s.conclusion]
          exact hih

/-- Soundness of `InputDeriv.ValidFrom`: any model of `db` satisfies `ι.final`. -/
theorem inputDeriv_sound {n : Nat} {db : List (Clause n)} {ι : InputDeriv n}
    (hv : ι.ValidFrom db) {a : Assignment n} (hdb : ∀ c ∈ db, Clause.eval c a = true) :
    Clause.eval ι.final a = true := by
  have htop := hdb ι.top hv.1
  have h := inputStepsValid_sound hdb hv.2.2 htop
  dsimp only [InputDeriv.final]
  cases hlast : ι.steps.getLast? with
  | none =>
      rw [hlast] at h
      exact h
  | some s =>
      rw [hlast] at h
      exact h

/-- `ι.HasMergeFrom cur ss` holds if at least one step in `ss` resolves premises sharing a
non-pivot literal. -/
def inputStepsHasMerge {n : Nat} : Clause n → List (InputStep n) → Prop
  | _, [] => False
  | cur, s :: ss => IsMergePremises cur s.side s.pivot ∨ inputStepsHasMerge s.conclusion ss

/-- Predicate stating that `ι` contains at least one merge step. -/
def InputDeriv.HasMerge {n : Nat} (ι : InputDeriv n) : Prop :=
  inputStepsHasMerge ι.top ι.steps

/-- Predicate stating that the final step of `ι` is a merge (`ι.steps ≠ []`). -/
def inputStepsLastIsMerge {n : Nat} : Clause n → List (InputStep n) → Prop
  | _, [] => False
  | cur, [s] => IsMergePremises cur s.side s.pivot
  | _, s :: s' :: ss => inputStepsLastIsMerge s.conclusion (s' :: ss)

/-- Predicate stating that `ι` has at least one step and its final step is a merge. -/
def InputDeriv.LastIsMerge {n : Nat} (ι : InputDeriv n) : Prop :=
  inputStepsLastIsMerge ι.top ι.steps

/-- Any derivation whose last step is a merge contains a merge step (`HasMerge`). -/
theorem inputDeriv_hasMerge_of_lastIsMerge {n : Nat} {ι : InputDeriv n}
    (hl : ι.LastIsMerge) : ι.HasMerge := by
  dsimp only [InputDeriv.LastIsMerge] at hl
  dsimp only [InputDeriv.HasMerge]
  suffices h : ∀ (cur : Clause n) (ss : List (InputStep n)),
      inputStepsLastIsMerge cur ss → inputStepsHasMerge cur ss from h ι.top ι.steps hl
  intro cur ss
  induction ss generalizing cur with
  | nil => intro h; cases h
  | cons s ss ih =>
      intro h
      cases ss with
      | nil => exact Or.inl h
      | cons s' ss' => exact Or.inr (ih s.conclusion h)

/-- Predicate stating that variable `v` does not appear in clause `c`. -/
def VarNotInClause {n : Nat} (v : Fin n) (c : Clause n) : Prop :=
  ∀ l ∈ c, l.var ≠ v

/-- Strong regularity on a step tail: for every step `i`, `pivot_i` is absent from all derived
clauses `conclusion_j` (`i ≤ j`). -/
def inputStepsStronglyRegular {n : Nat} : List (InputStep n) → Prop
  | [] => True
  | s :: ss =>
      VarNotInClause s.pivot s.conclusion ∧
      (∀ s' ∈ ss, VarNotInClause s.pivot s'.conclusion) ∧
      inputStepsStronglyRegular ss

/-- An `InputDeriv` is strongly regular (`Definition 3.8`) if for every resolution step `i`,
its pivot variable `v_i` never appears in any subsequent clause along the derivation. -/
def InputDeriv.IsStronglyRegular {n : Nat} (ι : InputDeriv n) : Prop :=
  inputStepsStronglyRegular ι.steps

private theorem inputStepsValid_prev_exact {n : Nat} {db : List (Clause n)} :
    ∀ (ss' : List (InputStep n)) (cur' : Clause n) (idx : Nat)
      (hidx : idx < ss'.length),
      inputStepsValid db cur' ss' →
      IsExactResolveEither
        (if _h0 : idx = 0 then cur' else (ss'[idx - 1]'(by omega)).conclusion)
        ss'[idx].side ss'[idx].pivot ss'[idx].conclusion
  | [], _, _, h, _ => by cases h
  | a :: as, cur', 0, _, hval => by
      simpa using hval.2.2.1
  | a :: as, cur', k + 1, hidx, hval => by
      have hrec := inputStepsValid_prev_exact as a.conclusion k (Nat.lt_of_succ_lt_succ hidx) hval.2.2.2.2
      cases k with
      | zero => simpa using hrec
      | succ k' => simpa using hrec

/-- In a valid strongly regular derivation, every step `i` prevents `s_i.pivot` from appearing
in any later side axiom `s_j.side` (`i < j`). -/
theorem stronglyRegular_pivot_not_in_later_side {n : Nat} {db : List (Clause n)} :
    ∀ {cur : Clause n} {ss : List (InputStep n)},
      inputStepsValid db cur ss →
      inputStepsStronglyRegular ss →
      ∀ i j, (hi : i < ss.length) → (hj : j < ss.length) → i < j →
        VarNotInClause ss[i].pivot ss[j].side := by
  intro cur ss
  induction ss generalizing cur with
  | nil => intro _ _ i _ hi; cases hi
  | cons s ss ih =>
      intro hv hsr i j hi hj hij l hl hvar
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              have hj' : j' < ss.length := Nat.lt_of_succ_lt_succ hj
              have hconcl_no : VarNotInClause s.pivot ss[j'].conclusion :=
                hsr.2.1 ss[j'] (List.getElem_mem hj')
              let prevC : Clause n :=
                if h0 : j' = 0 then s.conclusion else (ss[j' - 1]'(by omega)).conclusion
              have hprev_no : VarNotInClause s.pivot prevC := by
                dsimp only [prevC]
                split_ifs with h0
                · exact hsr.1
                · have hlt_k : j' - 1 < ss.length := by omega
                  exact hsr.2.1 ss[j' - 1] (List.getElem_mem hlt_k)
              have hres := inputStepsValid_prev_exact ss s.conclusion j' hj' hv.2.2.2.2
              by_cases hpiv : ss[j'].pivot = s.pivot
              · have hprev_has : ∃ l0 ∈ prevC, l0.var = s.pivot := by
                  dsimp only [prevC]
                  rcases hres with hL | hR
                  · exact ⟨⟨ss[j'].pivot, true⟩, hL.1, hpiv⟩
                  · exact ⟨⟨ss[j'].pivot, false⟩, hR.2.1, hpiv⟩
                obtain ⟨l0, hl0, hlv⟩ := hprev_has
                exact hprev_no l0 hl0 hlv
              · have hl_ne_piv : l.var ≠ ss[j'].pivot := by
                  rw [hvar]; exact fun h => hpiv h.symm
                have hl_in_concl : l ∈ ss[j'].conclusion := by
                  rcases hres with hL | hR
                  · exact (hL.2.2 l).mpr (Or.inr ⟨hl, fun heq => hl_ne_piv (by rw [heq])⟩)
                  · exact (hR.2.2 l).mpr (Or.inl ⟨hl, fun heq => hl_ne_piv (by rw [heq])⟩)
                exact hconcl_no l hl_in_concl hvar
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              exact ih hv.2.2.2.2 hsr.2.2 i' j' (Nat.lt_of_succ_lt_succ hi)
                (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij) l hl hvar

/-- Append preserves `inputStepsValid`. -/
theorem inputStepsValid_append {n : Nat} {db : List (Clause n)} :
    ∀ {cur : Clause n} {s₁ s₂ : List (InputStep n)},
      inputStepsValid db cur s₁ →
      inputStepsValid db ((s₁.getLast?.map InputStep.conclusion).getD cur) s₂ →
      inputStepsValid db cur (s₁ ++ s₂)
  | cur, [], s₂, _, hv2 => hv2
  | cur, s :: s₁, s₂, hv1, hv2 => by
      refine ⟨hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, ?_⟩
      apply inputStepsValid_append hv1.2.2.2.2
      cases s₁ with
      | nil => exact hv2
      | cons a as =>
          rw [← getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]
          exact hv2

/-- An input-structured derivation (`blocks` run sequentially, each lemma appended to `db`). -/
structure InputStructDeriv (n : Nat) where
  blocks : List (InputDeriv n)
  deriving DecidableEq, Repr

/-- Total resolution step count across all blocks of an `InputStructDeriv`. -/
def InputStructDeriv.size {n : Nat} (d : InputStructDeriv n) : Nat :=
  (d.blocks.map InputDeriv.len).sum

/-- Database produced after executing the first `k` blocks (or all `blocks`) starting from `db`. -/
def execBlocksDB {n : Nat} (db : List (Clause n)) : List (InputDeriv n) → List (Clause n)
  | [] => db
  | ι :: rest => execBlocksDB (db ++ [ι.final]) rest

/-- Every clause in `db` remains in `execBlocksDB db bs`. -/
theorem mem_execBlocksDB_of_mem {n : Nat} :
    ∀ {db : List (Clause n)} (bs : List (InputDeriv n)) {c : Clause n},
      c ∈ db → c ∈ execBlocksDB db bs
  | _, [], _, hc => hc
  | _, _ :: bs, _, hc => mem_execBlocksDB_of_mem bs (List.mem_append_left _ hc)

/-- Validity of all blocks in an input-structured derivation starting from `db`, requiring
`[prop]` condition `P curDB ι` on every non-final lemma block. -/
def inputStructBlocksValid {n : Nat} (P : List (Clause n) → InputDeriv n → Prop) :
    List (Clause n) → List (InputDeriv n) → Prop
  | _, [] => True
  | db, [ι] => ι.ValidFrom db
  | db, ι :: ι' :: rest =>
      ι.ValidFrom db ∧ P db ι ∧ inputStructBlocksValid P (db ++ [ι.final]) (ι' :: rest)

/-- Final clause produced by an input-structured derivation (`[]` for refutations). -/
def InputStructDeriv.finalClause {n : Nat} (d : InputStructDeriv n) : Clause n :=
  match d.blocks.getLast? with
  | none => []
  | some ι => ι.final

/-- Soundness of `inputStructBlocksValid`: any assignment satisfying `db` satisfies every block's
final clause when `d.blocks ≠ []`. -/
theorem inputStructBlocksValid_sound {n : Nat} {P : List (Clause n) → InputDeriv n → Prop}
    {a : Assignment n} :
    ∀ {db : List (Clause n)} {bs : List (InputDeriv n)},
      (∀ c ∈ db, Clause.eval c a = true) →
      inputStructBlocksValid P db bs →
      ∀ hne : bs ≠ [], Clause.eval (bs.getLast hne).final a = true
  | _, [], _, _, hne => absurd rfl hne
  | db, [ι], hdb, hv, _ => inputDeriv_sound hv hdb
  | db, ι :: ι' :: rest, hdb, hv, _ => by
      have hfin := inputDeriv_sound hv.1 hdb
      have hdb' : ∀ c ∈ db ++ [ι.final], Clause.eval c a = true := by
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact hdb c h
        · obtain rfl := List.mem_singleton.mp h; exact hfin
      exact inputStructBlocksValid_sound hdb' hv.2.2 (List.cons_ne_nil _ _)

/-- Generic refutation parameterized by lemma admissibility predicate `P : db → ι → Prop`. -/
structure InputStructRefutation {n : Nat} (P : List (Clause n) → InputDeriv n → Prop)
    (cnf : CNF n) where
  deriv : InputStructDeriv n
  nonempty : deriv.blocks ≠ []
  valid : inputStructBlocksValid P cnf deriv.blocks
  refuted : (deriv.blocks.getLast nonempty).final = []

/-- Soundness of any `InputStructRefutation P cnf`. -/
theorem inputStructRefutation_sound {n : Nat} {P : List (Clause n) → InputDeriv n → Prop}
    {cnf : CNF n} (π : InputStructRefutation P cnf) : CNF.Unsatisfiable cnf := by
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      exfalso
      have hfin := inputStructBlocksValid_sound
        (fun c hc => (CNF.eval_eq_true_iff cnf a).mp ha c hc) π.valid π.nonempty
      rw [π.refuted] at hfin
      cases hfin

/-- Monotonicity: tightening `P₁ → P₂` embeds `InputStructRefutation P₁` into `P₂` with identical size. -/
def inputStructRefutation_mono {n : Nat} {P₁ P₂ : List (Clause n) → InputDeriv n → Prop}
    (himp : ∀ db ι, ι.ValidFrom db → P₁ db ι → P₂ db ι)
    {cnf : CNF n} (π : InputStructRefutation P₁ cnf) : InputStructRefutation P₂ cnf where
  deriv := π.deriv
  nonempty := π.nonempty
  valid := by
    suffices h : ∀ (db : List (Clause n)) (bs : List (InputDeriv n)),
        inputStructBlocksValid P₁ db bs → inputStructBlocksValid P₂ db bs from
      h cnf π.deriv.blocks π.valid
    intro db bs
    induction bs generalizing db with
    | nil => intro _; trivial
    | cons ι rest ih =>
        intro hv
        cases rest with
        | nil => exact hv
        | cons ι' rest' => exact ⟨hv.1, himp db ι hv.1 hv.2.1, ih (db ++ [ι.final]) hv.2.2⟩
  refuted := π.refuted

/-- Lemma admissibility for **`RMA`** (`Definition 3.5`): derivation contains at least one merge. -/
def RMAAdmissible {n : Nat} (_ : List (Clause n)) (ι : InputDeriv n) : Prop :=
  ι.HasMerge

/-- Lemma admissibility for **`RML`** (`Definition 3.4`): last inference is a merge. -/
def RMLAdmissible {n : Nat} (_ : List (Clause n)) (ι : InputDeriv n) : Prop :=
  ι.LastIsMerge

/-- Lemma admissibility for **`LRMA`** (`Definition 3.8`): strongly regular and contains a merge. -/
def LRMAAdmissible {n : Nat} (_ : List (Clause n)) (ι : InputDeriv n) : Prop :=
  ι.IsStronglyRegular ∧ ι.HasMerge

/-- Lemma admissibility for **`LRML`** (`Definition 3.8`): strongly regular and last step is a merge. -/
def LRMLAdmissible {n : Nat} (_ : List (Clause n)) (ι : InputDeriv n) : Prop :=
  ι.IsStronglyRegular ∧ ι.LastIsMerge

/-- Lemma admissibility for **`REL`** (`Definition 3.6`): derived lemma is `1`-empowering wrt `db`. -/
def RELAdmissible {n : Nat} (db : List (Clause n)) (ι : InputDeriv n) : Prop :=
  ∃ l ∈ ι.final, IsOneEmpowering db ι.final l

/-- Lemma admissibility for **`LREML`** (`Definition 3.9`): strongly regular, last step is a merge,
and derived lemma is `1`-empowering wrt `db` (`LRML ∧ REL`). -/
def LREMLAdmissible {n : Nat} (db : List (Clause n)) (ι : InputDeriv n) : Prop :=
  LRMLAdmissible db ι ∧ RELAdmissible db ι

/-- `RMA` refutation (`InputStructRefutation RMAAdmissible`). -/
abbrev RMARefutation {n : Nat} (cnf : CNF n) := InputStructRefutation RMAAdmissible cnf

/-- `RML` refutation (`InputStructRefutation RMLAdmissible`). -/
abbrev RMLRefutation {n : Nat} (cnf : CNF n) := InputStructRefutation RMLAdmissible cnf

/-- `LRMA` refutation (`InputStructRefutation LRMAAdmissible`). -/
abbrev LRMARefutation {n : Nat} (cnf : CNF n) := InputStructRefutation LRMAAdmissible cnf

/-- `LRML` refutation (`InputStructRefutation LRMLAdmissible`). -/
abbrev LRMLRefutation {n : Nat} (cnf : CNF n) := InputStructRefutation LRMLAdmissible cnf

/-- `REL` refutation (`InputStructRefutation RELAdmissible`). -/
abbrev RELRefutation {n : Nat} (cnf : CNF n) := InputStructRefutation RELAdmissible cnf

/-- `LREML` refutation requiring every block (including the final refuting block if nonempty)
to be strongly regular (`Definition 3.8`: "every derivation in the sequence is strongly regular"). -/
structure LREMLRefutation {n : Nat} (cnf : CNF n) where
  deriv : InputStructDeriv n
  nonempty : deriv.blocks ≠ []
  valid : inputStructBlocksValid LREMLAdmissible cnf deriv.blocks
  allSR : ∀ ι ∈ deriv.blocks, ι.IsStronglyRegular
  refuted : (deriv.blocks.getLast nonempty).final = []

/-- Also require strong regularity on the final block in `LRMA` (`LRMAStrongRefutation`) and
`LRML` (`LRMLStrongRefutation`), matching Definition 3.8 literally. -/
structure LRMAStrongRefutation {n : Nat} (cnf : CNF n) where
  deriv : InputStructDeriv n
  nonempty : deriv.blocks ≠ []
  valid : inputStructBlocksValid LRMAAdmissible cnf deriv.blocks
  allSR : ∀ ι ∈ deriv.blocks, ι.IsStronglyRegular
  refuted : (deriv.blocks.getLast nonempty).final = []

/-- Locally strongly regular `RML` (`LRML`) refutation with every block strongly regular. -/
structure LRMLStrongRefutation {n : Nat} (cnf : CNF n) where
  deriv : InputStructDeriv n
  nonempty : deriv.blocks ≠ []
  valid : inputStructBlocksValid LRMLAdmissible cnf deriv.blocks
  allSR : ∀ ι ∈ deriv.blocks, ι.IsStronglyRegular
  refuted : (deriv.blocks.getLast nonempty).final = []

/-- Clean DAG resolution step without weakening (`axiom` or `exactResolve`), used for general
`RMA` DAGs where every reused derived node has a merge ancestor. -/
inductive ExactDAGNode (n : Nat) where
  | axiomNode (c : Clause n)
  | resolveNode (iL iR : Nat) (pivot : Fin n) (c : Clause n)
  deriving DecidableEq, Repr

/-- Extract the clause derived at an `ExactDAGNode`. -/
def ExactDAGNode.clause {n : Nat} : ExactDAGNode n → Clause n
  | .axiomNode c => c
  | .resolveNode _ _ _ c => c

/-- Check if an `ExactDAGNode` is a resolution step whose parents share a non-pivot literal. -/
def exactNodeIsMerge {n : Nat} (nodes : List (ExactDAGNode n)) : ExactDAGNode n → Prop
  | .axiomNode _ => False
  | .resolveNode iL iR v _ =>
      ∃ nL nR, nodes[iL]? = some nL ∧ nodes[iR]? = some nR ∧ IsMergePremises nL.clause nR.clause v

/-- Reachability (`u` is an ancestor of `v`) in a list of `ExactDAGNode`s. -/
inductive ExactDAGAncestor {n : Nat} (nodes : List (ExactDAGNode n)) : Nat → Nat → Prop where
  | refl (i : Nat) : i < nodes.length → ExactDAGAncestor nodes i i
  | stepL {a iL iR j : Nat} {v : Fin n} {c : Clause n} :
      j < nodes.length → nodes[j]? = some (.resolveNode iL iR v c) →
      ExactDAGAncestor nodes a iL → ExactDAGAncestor nodes a j
  | stepR {a iL iR j : Nat} {v : Fin n} {c : Clause n} :
      j < nodes.length → nodes[j]? = some (.resolveNode iL iR v c) →
      ExactDAGAncestor nodes a iR → ExactDAGAncestor nodes a j

/-- Validity of a prefix/list of `ExactDAGNode`s against `cnf`. -/
def exactDAGNodesValid {n : Nat} (cnf : CNF n) (nodes : List (ExactDAGNode n)) : Prop :=
  ∀ j, (hj : j < nodes.length) →
    match nodes[j] with
    | .axiomNode c => c ∈ cnf ∧ IsNonTaut c
    | .resolveNode iL iR v c =>
        iL < j ∧ iR < j ∧
        ∃ nL nR, nodes[iL]? = some nL ∧ nodes[iR]? = some nR ∧
          IsExactResolve nL.clause nR.clause v c ∧ IsNonTaut c

/-- Number of direct consumer steps referencing node index `i` in `nodes`. -/
def exactDAGOutdegree {n : Nat} (nodes : List (ExactDAGNode n)) (i : Nat) : Nat :=
  nodes.countP (fun nd => match nd with
    | .axiomNode _ => false
    | .resolveNode iL iR _ _ => decide (iL = i) || decide (iR = i))

/-- Generalized DAG-based **`RMA`** (`VLFK23`, p. 6): every derived node (`resolveNode`) with
outdegree `≥ 2` has an ancestor that is a merge step. -/
structure ExactGeneralRMADAG {n : Nat} (cnf : CNF n) where
  nodes : List (ExactDAGNode n)
  valid : exactDAGNodesValid cnf nodes
  nonempty : nodes ≠ []
  last_nil : (nodes.getLast nonempty).clause = []
  reused_has_merge_ancestor :
    ∀ i, (hi : i < nodes.length) →
      (∃ iL iR v c, nodes[i] = .resolveNode iL iR v c) →
      2 ≤ exactDAGOutdegree nodes i →
      ∃ m, ExactDAGAncestor nodes m i ∧
        ∃ nd, nodes[m]? = some nd ∧ exactNodeIsMerge nodes nd

/-- Soundness of `exactDAGNodesValid`: any model of `cnf` satisfies every node in `nodes`. -/
theorem exactDAGNodesValid_sound {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hv : exactDAGNodesValid cnf nodes) {a : Assignment n}
    (ha : CNF.eval cnf a = true) :
    ∀ j, (hj : j < nodes.length) → Clause.eval nodes[j].clause a = true := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj
      have hspec := hv j hj
      cases hnd : nodes[j] with
      | axiomNode c =>
          rw [hnd] at hspec
          exact (CNF.eval_eq_true_iff cnf a).mp ha c hspec.1
      | resolveNode iL iR v c =>
          rw [hnd] at hspec
          obtain ⟨hLi, hRi, nL, nR, hnL, hnR, hres, _⟩ := hspec
          have hiL_lt : iL < nodes.length := Nat.lt_trans hLi hj
          have hiR_lt : iR < nodes.length := Nat.lt_trans hRi hj
          have hL : Clause.eval nL.clause a = true := by
            have := ih iL hLi hiL_lt
            have heq : nodes[iL] = nL := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hiL_lt, hnL])
            rwa [← heq]
          have hR : Clause.eval nR.clause a = true := by
            have := ih iR hRi hiR_lt
            have heq : nodes[iR] = nR := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hiR_lt, hnR])
            rwa [← heq]
          exact isExactResolve_sound hres hL hR

/-- Soundness of `ExactGeneralRMADAG`. -/
theorem exactGeneralRMADAG_sound {n : Nat} {cnf : CNF n} (π : ExactGeneralRMADAG cnf) :
    CNF.Unsatisfiable cnf := by
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      exfalso
      have hpos : 0 < π.nodes.length := List.length_pos_of_ne_nil π.nonempty
      have hlast := exactDAGNodesValid_sound π.valid ha (π.nodes.length - 1)
        (Nat.sub_lt hpos Nat.one_pos)
      have heq : π.nodes[π.nodes.length - 1] = π.nodes.getLast π.nonempty := by
        rw [List.getLast_eq_getElem]
      rw [heq, π.last_nil] at hlast
      cases hlast

/-- `RML + Weakening` refutation (`Corollary 5.11`): allows weakening an axiom or previously
derived lemma to a superset clause as a block's initial step, or resolving with `weaken`. -/
structure RMLWeakBlock (n : Nat) where
  weakFrom? : Option (Clause n)
  deriv : InputDeriv n
  deriving DecidableEq, Repr

/-- Validity of an `RMLWeakBlock` list: each block may weaken one clause from `db` to `deriv.top`
before running a merge-ended input derivation. -/
def rmlWeakBlocksValid {n : Nat} : List (Clause n) → List (RMLWeakBlock n) → Prop
  | _, [] => True
  | db, [b] =>
      (match b.weakFrom? with
       | none => b.deriv.ValidFrom db
       | some c₀ => c₀ ∈ db ∧ ClauseSubset c₀ b.deriv.top ∧ IsNonTaut b.deriv.top ∧
           inputStepsValid db b.deriv.top b.deriv.steps)
  | db, b :: b' :: rest =>
      (match b.weakFrom? with
       | none => b.deriv.ValidFrom db
       | some c₀ => c₀ ∈ db ∧ ClauseSubset c₀ b.deriv.top ∧ IsNonTaut b.deriv.top ∧
           inputStepsValid db b.deriv.top b.deriv.steps) ∧
      b.deriv.LastIsMerge ∧
      rmlWeakBlocksValid (db ++ [b.deriv.final]) (b' :: rest)

/-- `RML` with weakening refutation (`Corollary 5.11`). -/
structure RMLWeakRefutation {n : Nat} (cnf : CNF n) where
  blocks : List (RMLWeakBlock n)
  nonempty : blocks ≠ []
  valid : rmlWeakBlocksValid cnf blocks
  refuted : (blocks.getLast nonempty).deriv.final = []

/-- Step count of an `RMLWeakRefutation` (resolution inferences plus weakening operations). -/
def RMLWeakRefutation.size {n : Nat} {cnf : CNF n} (π : RMLWeakRefutation cnf) : Nat :=
  (π.blocks.map (fun b => b.deriv.len + if b.weakFrom?.isSome then 1 else 0)).sum

/-- Soundness of `RMLWeakRefutation`. -/
theorem rmlWeakRefutation_sound {n : Nat} {cnf : CNF n} (π : RMLWeakRefutation cnf) :
    CNF.Unsatisfiable cnf := by
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      exfalso
      have hsound : ∀ (db : List (Clause n)) (bs : List (RMLWeakBlock n)),
          (∀ c ∈ db, Clause.eval c a = true) → rmlWeakBlocksValid db bs →
          ∀ hne : bs ≠ [], Clause.eval (bs.getLast hne).deriv.final a = true := by
        intro db bs
        induction bs generalizing db with
        | nil => intro _ _ hne; exact absurd rfl hne
        | cons b bs ih =>
            intro hdb hv _
            have hstep : Clause.eval b.deriv.final a = true := by
              have hbv : match b.weakFrom? with
                | none => b.deriv.ValidFrom db
                | some c₀ => c₀ ∈ db ∧ ClauseSubset c₀ b.deriv.top ∧ IsNonTaut b.deriv.top ∧
                    inputStepsValid db b.deriv.top b.deriv.steps := by
                cases bs <;> [exact hv; exact hv.1]
              cases hw : b.weakFrom? with
              | none => rw [hw] at hbv; exact inputDeriv_sound hbv hdb
              | some c₀ =>
                  rw [hw] at hbv
                  obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff c₀ a).mp (hdb c₀ hbv.1)
                  have hfin := inputStepsValid_sound hdb hbv.2.2.2
                    ((Clause.eval_eq_true_iff b.deriv.top a).mpr ⟨l, hbv.2.1 l hl, hev⟩)
                  dsimp only [InputDeriv.final]
                  cases hlast : b.deriv.steps.getLast? with
                  | none => rw [hlast] at hfin; exact hfin
                  | some _ => rw [hlast] at hfin; exact hfin
            cases bs with
            | nil => exact hstep
            | cons b' rest =>
                have hdb' : ∀ c ∈ db ++ [b.deriv.final], Clause.eval c a = true := fun c hc =>
                  (List.mem_append.mp hc).elim (hdb c) (fun h => List.mem_singleton.mp h ▸ hstep)
                exact ih (db ++ [b.deriv.final]) hdb' hv.2.2 (List.cons_ne_nil _ _)
      have hfin := hsound cnf π.blocks (fun c hc => (CNF.eval_eq_true_iff cnf a).mp ha c hc)
        π.valid π.nonempty
      rw [π.refuted] at hfin
      cases hfin

/-- `RMA` packaged as a `CNFProofSystem`. -/
def rmaSystem : CNFProofSystem where
  Proof := RMARefutation
  size := fun π => π.deriv.size
  sound := inputStructRefutation_sound

/-- `RML` packaged as a `CNFProofSystem`. -/
def rmlSystem : CNFProofSystem where
  Proof := RMLRefutation
  size := fun π => π.deriv.size
  sound := inputStructRefutation_sound

/-- `LRMA` packaged as a `CNFProofSystem`. -/
def lrmaSystem : CNFProofSystem where
  Proof := LRMAStrongRefutation
  size := fun π => π.deriv.size
  sound := fun π => inputStructRefutation_sound
    (⟨π.deriv, π.nonempty, π.valid, π.refuted⟩ : LRMARefutation _)

/-- `LRML` packaged as a `CNFProofSystem`. -/
def lrmlSystem : CNFProofSystem where
  Proof := LRMLStrongRefutation
  size := fun π => π.deriv.size
  sound := fun π => inputStructRefutation_sound
    (⟨π.deriv, π.nonempty, π.valid, π.refuted⟩ : LRMLRefutation _)

/-- `REL` packaged as a `CNFProofSystem`. -/
def relSystem : CNFProofSystem where
  Proof := RELRefutation
  size := fun π => π.deriv.size
  sound := inputStructRefutation_sound

/-- `LREML` packaged as a `CNFProofSystem`. -/
def lremlSystem : CNFProofSystem where
  Proof := LREMLRefutation
  size := fun π => π.deriv.size
  sound := fun π => inputStructRefutation_sound
    (inputStructRefutation_mono (fun _ _ _ h => h.1.2)
      (⟨π.deriv, π.nonempty, π.valid, π.refuted⟩ : InputStructRefutation LREMLAdmissible _))

/-- Generalized DAG-based `RMA` packaged as a `CNFProofSystem`. -/
def exactGeneralRMASystem : CNFProofSystem where
  Proof := ExactGeneralRMADAG
  size := fun π => π.nodes.length
  sound := exactGeneralRMADAG_sound

/-- `RML + Weakening` packaged as a `CNFProofSystem`. -/
def rmlWeakSystem : CNFProofSystem where
  Proof := RMLWeakRefutation
  size := RMLWeakRefutation.size
  sound := rmlWeakRefutation_sound

/-- Zero-overhead embedding `RML → RMA`. -/
def rmlToRMA {n : Nat} {cnf : CNF n} (π : RMLRefutation cnf) : RMARefutation cnf :=
  inputStructRefutation_mono (fun _ _ _ h => inputDeriv_hasMerge_of_lastIsMerge h) π

/-- Zero-overhead embedding `LRML → RML`. -/
def lrmlToRML {n : Nat} {cnf : CNF n} (π : LRMLStrongRefutation cnf) : RMLRefutation cnf :=
  inputStructRefutation_mono (fun _ _ _ h => h.2)
    ⟨π.deriv, π.nonempty, π.valid, π.refuted⟩

/-- Zero-overhead embedding `LRML → LRMA`. -/
def lrmlToLRMA {n : Nat} {cnf : CNF n} (π : LRMLStrongRefutation cnf) : LRMAStrongRefutation cnf where
  deriv := π.deriv
  nonempty := π.nonempty
  valid := (inputStructRefutation_mono
    (fun _ _ _ h => ⟨h.1, inputDeriv_hasMerge_of_lastIsMerge h.2⟩)
    (⟨π.deriv, π.nonempty, π.valid, π.refuted⟩ : LRMLRefutation cnf)).valid
  allSR := π.allSR
  refuted := π.refuted

/-- Zero-overhead embedding `LRMA → RMA`. -/
def lrmaToRMA {n : Nat} {cnf : CNF n} (π : LRMAStrongRefutation cnf) : RMARefutation cnf :=
  inputStructRefutation_mono (fun _ _ _ h => h.2)
    ⟨π.deriv, π.nonempty, π.valid, π.refuted⟩

/-- Zero-overhead embedding `LREML → LRML`. -/
def lremlToLRML {n : Nat} {cnf : CNF n} (π : LREMLRefutation cnf) : LRMLStrongRefutation cnf where
  deriv := π.deriv
  nonempty := π.nonempty
  valid := (inputStructRefutation_mono (fun _ _ _ h => h.1)
    (⟨π.deriv, π.nonempty, π.valid, π.refuted⟩ : InputStructRefutation LREMLAdmissible cnf)).valid
  allSR := π.allSR
  refuted := π.refuted

/-- Zero-overhead embedding `LREML → REL`. -/
def lremlToREL {n : Nat} {cnf : CNF n} (π : LREMLRefutation cnf) : RELRefutation cnf :=
  inputStructRefutation_mono (fun _ _ _ h => h.2)
    ⟨π.deriv, π.nonempty, π.valid, π.refuted⟩

/-! ### Compiling `InputStructDeriv` to `DAGResProof` (`O(cnf.length + blocks + size)`) -/

private structure MergeDAGBuild {n : Nat} (cnf : CNF n) (db : List (Clause n)) where
  steps : List (DAGResStep n)
  clauses : List (Clause n)
  len_eq : clauses.length = steps.length
  clauses_eq : clauses = steps.map DAGResStep.clause
  valid : dagStepsValid cnf [] steps = true
  dbMem : ∀ c ∈ db, ∃ idx : Nat, idx < steps.length ∧ clauses[idx]? = some c

private theorem dagStepsValid_append_local {n : Nat} {cnf : CNF n} {s₁ s₂ : List (DAGResStep n)} :
    ∀ {prev : List (Clause n)},
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp [dagStepsValid]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc,
        List.append_assoc, List.nil_append]

private theorem mergeDAGPush {n : Nat} {cnf : CNF n} {db : List (Clause n)}
    (b : MergeDAGBuild cnf db) (s : DAGResStep n) (hs : s.isValid cnf b.clauses = true) :
    ∃ b' : MergeDAGBuild cnf db,
      b'.steps.length = b.steps.length + 1 ∧
      b'.clauses[b.steps.length]? = some s.clause ∧
      (∀ c ∈ db, ∃ idx : Nat, idx < b'.steps.length ∧ b'.clauses[idx]? = some c) := by
  let b' : MergeDAGBuild cnf db :=
    { steps := b.steps ++ [s]
      clauses := b.clauses ++ [s.clause]
      len_eq := by simp [b.len_eq]
      clauses_eq := by simp [b.clauses_eq]
      valid := by
        rw [dagStepsValid_append_local, b.valid, Bool.true_and, List.nil_append, ← b.clauses_eq]
        simp [dagStepsValid, hs]
      dbMem := fun c hc => by
        obtain ⟨idx, hlt, hcl⟩ := b.dbMem c hc
        refine ⟨idx, by simp; omega, ?_⟩
        rw [List.getElem?_append_left (by rw [b.len_eq]; exact hlt)]
        exact hcl }
  refine ⟨b', by simp [b'], ?_, b'.dbMem⟩
  dsimp only [b']
  rw [List.getElem?_append_right (by rw [b.len_eq])]
  simp [b.len_eq]

private theorem initMergeDAGBuild {n : Nat} (cnf : CNF n) :
    ∀ pref : CNF n, (∀ c ∈ pref, c ∈ cnf) →
      ∃ b : MergeDAGBuild cnf pref, b.steps.length = pref.length
  | [], _ => ⟨{
      steps := []
      clauses := []
      len_eq := rfl
      clauses_eq := rfl
      valid := rfl
      dbMem := fun _ h => by cases h }, rfl⟩
  | c :: cs, hsub => by
      obtain ⟨b0, hlen0⟩ := initMergeDAGBuild cnf cs (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
      have hvalid : (DAGResStep.axiomClause c).isValid cnf b0.clauses = true := by
        dsimp only [DAGResStep.isValid]
        exact decide_eq_true (hsub c List.mem_cons_self)
      obtain ⟨b1, hlen1, hcl1, hdb1⟩ := mergeDAGPush b0 (.axiomClause c) hvalid
      refine ⟨{
        steps := b1.steps
        clauses := b1.clauses
        len_eq := b1.len_eq
        clauses_eq := b1.clauses_eq
        valid := b1.valid
        dbMem := fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hm
          · exact ⟨b0.steps.length, by omega, hcl1⟩
          · exact hdb1 d hm }, by rw [hlen1, hlen0]; rfl⟩

private theorem resolve_step_isValid {n : Nat} {cnf : CNF n} {cls : List (Clause n)}
    {iL iR : Nat} {cL cR c : Clause n} {v : Fin n}
    (hL : cls[iL]? = some cL) (hR : cls[iR]? = some cR) (hr : IsExactResolve cL cR v c) :
    (DAGResStep.resolve v iL iR c).isValid cnf cls = true := by
  dsimp only [DAGResStep.isValid]; rw [hL, hR]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨hr.1, hr.2.1⟩, fun lt h => ?_⟩, fun lt h => ?_⟩
  · exact (em (lt = ⟨v, true⟩)).imp id (fun he => (hr.2.2 lt).mpr (Or.inl ⟨h, he⟩))
  · exact (em (lt = ⟨v, false⟩)).imp id (fun he => (hr.2.2 lt).mpr (Or.inr ⟨h, he⟩))

private theorem compileInputStepsToDAG {n : Nat} {cnf : CNF n} {db : List (Clause n)} :
    ∀ {cur : Clause n} {ss : List (InputStep n)} (b : MergeDAGBuild cnf db) (curIdx : Nat),
      curIdx < b.steps.length →
      b.clauses[curIdx]? = some cur →
      inputStepsValid db cur ss →
      ∃ b' : MergeDAGBuild cnf db, ∃ outIdx : Nat,
        b'.steps.length ≤ b.steps.length + ss.length ∧
        outIdx < b'.steps.length ∧
        b'.clauses[outIdx]? = some ((ss.getLast?.map InputStep.conclusion).getD cur)
  | cur, [], b, curIdx, hlt, hcl, _ =>
      ⟨b, curIdx, Nat.le_refl _, hlt, hcl⟩
  | cur, s :: ss, b, curIdx, hlt, hcl, hv => by
      obtain ⟨sideIdx, hside_lt, hside_cl⟩ := b.dbMem s.side hv.1
      have hstep : ∃ st : DAGResStep n, st.isValid cnf b.clauses = true ∧ st.clause = s.conclusion :=
        hv.2.2.1.elim
          (fun hL => ⟨_, resolve_step_isValid hcl hside_cl hL, rfl⟩)
          (fun hR => ⟨_, resolve_step_isValid hside_cl hcl hR, rfl⟩)
      obtain ⟨st, hst_v, hst_c⟩ := hstep
      obtain ⟨b1, hlen1, hcl1, _⟩ := mergeDAGPush b st hst_v
      have hnext_lt : b.steps.length < b1.steps.length := by omega
      have hnext_cl : b1.clauses[b.steps.length]? = some s.conclusion := by
        rwa [hst_c] at hcl1
      obtain ⟨b2, outIdx, hlen2, hout_lt, hout_cl⟩ :=
        compileInputStepsToDAG b1 b.steps.length hnext_lt hnext_cl hv.2.2.2.2
      have htail_eq : ((s :: ss).getLast?.map InputStep.conclusion).getD cur =
          (ss.getLast?.map InputStep.conclusion).getD s.conclusion := by
        cases ss with
        | nil => rfl
        | cons a as =>
            exact getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion
      rw [htail_eq]
      exact ⟨b2, outIdx, by simp only [List.length_cons]; omega, hout_lt, hout_cl⟩

private theorem compileInputBlocksToDAG {n : Nat} {cnf : CNF n}
    {P : List (Clause n) → InputDeriv n → Prop} :
    ∀ (db : List (Clause n)) (bs : List (InputDeriv n)) (b : MergeDAGBuild cnf db),
      inputStructBlocksValid P db bs →
      ∀ hne : bs ≠ [],
        ∃ b' : MergeDAGBuild cnf (execBlocksDB db bs),
          b'.steps.length ≤ b.steps.length + (bs.map InputDeriv.len).sum ∧
          ∃ outIdx : Nat, outIdx < b'.steps.length ∧
            b'.clauses[outIdx]? = some (bs.getLast hne).final
  | _, [], _, _, hne => absurd rfl hne
  | db, ι :: bs, b, hv, _ => by
      have hiv : ι.ValidFrom db := by
        cases bs with
        | nil => exact hv
        | cons _ _ => exact hv.1
      obtain ⟨topIdx, htop_lt, htop_cl⟩ := b.dbMem ι.top hiv.1
      obtain ⟨b1, outIdx1, hlen1, hout1_lt, hout1_cl⟩ :=
        compileInputStepsToDAG b topIdx htop_lt htop_cl hiv.2.2
      have hfin1 : b1.clauses[outIdx1]? = some ι.final := by
        dsimp only [InputDeriv.final]
        cases hl : ι.steps.getLast? with
        | none => rw [hl] at hout1_cl; exact hout1_cl
        | some s => rw [hl] at hout1_cl; exact hout1_cl
      let b1' : MergeDAGBuild cnf (db ++ [ι.final]) :=
        { steps := b1.steps
          clauses := b1.clauses
          len_eq := b1.len_eq
          clauses_eq := b1.clauses_eq
          valid := b1.valid
          dbMem := fun c hc => by
            rcases List.mem_append.mp hc with h | h
            · exact b1.dbMem c h
            · obtain rfl := List.mem_singleton.mp h
              exact ⟨outIdx1, hout1_lt, hfin1⟩ }
      cases bs with
      | nil =>
          refine ⟨b1', ?_, outIdx1, hout1_lt, hfin1⟩
          simpa [execBlocksDB, InputDeriv.len] using hlen1
      | cons ι' rest =>
          obtain ⟨b2, hlen2, outIdx2, hout2_lt, hout2_cl⟩ :=
            compileInputBlocksToDAG (db ++ [ι.final]) (ι' :: rest) b1' hv.2.2 (List.cons_ne_nil _ _)
          refine ⟨b2, ?_, outIdx2, hout2_lt, hout2_cl⟩
          dsimp only [b1'] at hlen2
          simp only [List.map_cons, List.sum_cons, InputDeriv.len] at hlen2 ⊢
          omega

/-- Compile any `InputStructRefutation P cnf` to a `DAGResProof cnf` of size at most
`cnf.length + π.deriv.size + 1`. -/
theorem inputStructRefutation_to_dagRes {n : Nat} {P : List (Clause n) → InputDeriv n → Prop}
    {cnf : CNF n} (π : InputStructRefutation P cnf) :
    ∃ δ : DAGResProof cnf, δ.size ≤ cnf.length + π.deriv.size + 1 := by
  obtain ⟨b0, hlen0⟩ := initMergeDAGBuild cnf cnf (fun _ h => h)
  obtain ⟨b1, hlen1, nilIdx, hnil_lt, hnil_cl⟩ :=
    compileInputBlocksToDAG cnf π.deriv.blocks b0 π.valid π.nonempty
  rw [π.refuted] at hnil_cl
  have hweak : (DAGResStep.weaken nilIdx []).isValid cnf b1.clauses = true := by
    dsimp only [DAGResStep.isValid]; rw [hnil_cl]; rfl
  obtain ⟨b2, hlen2, hcl2, _⟩ := mergeDAGPush b1 (.weaken nilIdx []) hweak
  have hne : b2.steps ≠ [] := fun h => by
    have hz : b2.steps.length = 0 := by rw [h]; rfl
    omega
  have hlast : (b2.steps.getLast hne).clause = [] := by
    rw [List.getLast_eq_getElem]
    have hcl_last : b2.clauses[b2.steps.length - 1]? = some [] := by
      have : b2.steps.length - 1 = b1.steps.length := by omega
      rw [this]; exact hcl2
    have hidx : b2.steps.length - 1 < b2.clauses.length := by rw [b2.len_eq]; omega
    have hmap := b2.clauses_eq
    have heq1 : b2.clauses[b2.steps.length - 1] = [] := Option.some.inj (by
      rw [← List.getElem?_eq_getElem hidx]; exact hcl_last)
    have hcl_at : b2.clauses[b2.steps.length - 1] =
        (b2.steps[b2.steps.length - 1]'(by omega)).clause := by
      have hlen_lt : b2.steps.length - 1 < b2.steps.length := by omega
      simp only [b2.clauses_eq, List.getElem_map]
    rw [← hcl_at, heq1]
  refine ⟨⟨b2.steps, b2.valid, hne, hlast⟩, ?_⟩
  dsimp only [DAGResProof.size, InputStructDeriv.size]
  omega

/-- `DAGRes` polynomially simulates `rmaSystem` (`PSimulates dagResSystem rmaSystem`). -/
theorem dagRes_p_simulates_rma : PSimulates dagResSystem rmaSystem := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨δ, hsz⟩ := inputStructRefutation_to_dagRes π
  refine ⟨δ, Nat.le_trans hsz ?_⟩
  have hcnf : cnf.length ≤ cnfSize cnf := by
    clear hsz π δ
    induction cnf with
    | nil => exact Nat.le_refl 0
    | cons c cs ih => simp only [cnfSize, List.length_cons]; omega
  show cnf.length + π.deriv.size + 1 ≤ 1 * (π.deriv.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-! ## Section 3: CDCL Eager-UP Quiescence, `Lemmas 2.1–2.3`, & `[VLFK23-E1]` -/

/-- Eager unit-propagation trail well-formedness (`VLFK23`, Section 2.1): in addition to
`trailWF db tr = true`, every decision entry on `tr` occurs only when the preceding trail
assignment is unit-propagation quiescent (`IsUPQuiescentAssign db (trailAssign rest)`). -/
def TrailEagerUPWF {n : Nat} (db : List (Clause n)) (tr : List (TrailEntry n)) : Prop :=
  trailWF db tr = true ∧
  ∀ pref e rest, tr = pref ++ e :: rest → e.reason? = none →
    IsUPQuiescentAssign db (trailAssign rest)

/-- Suffix preservation for `TrailEagerUPWF`. -/
theorem trailEagerUPWF_tail {n : Nat} {db : List (Clause n)} {e : TrailEntry n}
    {rest : List (TrailEntry n)} (h : TrailEagerUPWF db (e :: rest)) :
    TrailEagerUPWF db rest := by
  refine ⟨trailWF_tail h.1, fun pref e' rest' heq hreas => ?_⟩
  exact h.2 (e :: pref) e' rest' (by rw [heq]; rfl) hreas

/-- **`[VLFK23-E1]` Non-Quiescent Trail Counterexample:**
On `n = 2`, `F = {(x_0 ∨ x_1), (¬x_1)}`, a non-eager trail deciding `x_0 = false` passes
`trailWF` and makes `(x_0)` asserting (`isAssertingClause tr 1 0 [⟨0, true⟩] = true`), yet `(x_0)`
is already `UPAbsorbed` by `F` (not `1`-empowering). -/
theorem vlfk23_e1_nonquiescent_counterexample :
    let F : CNF 2 := [[⟨0, true⟩, ⟨1, true⟩], [⟨1, false⟩]]
    let tr : List (TrailEntry 2) := [⟨⟨0, false⟩, 1, none⟩]
    let C : Clause 2 := [⟨0, true⟩]
    trailWF F tr = true ∧
    isAssertingClause tr 1 0 C = true ∧
    UPAbsorbed F C ∧
    (∀ l ∈ C, ¬ IsOneEmpowering F C l) := by
  intro F tr C
  have hsol : ∀ ρ : PartialAssign 2, IsUPQuiescentAssign F ρ →
      ρ 1 = some false ∧ ρ 0 = some true := by
    intro ρ hq
    have hf1 := hq.1 [⟨0, true⟩, ⟨1, true⟩] (by simp [F])
    have hf2 := hq.1 [⟨1, false⟩] (by simp [F])
    have h1 : ρ 1 = some false := by
      cases h1v : ρ 1 with
      | none =>
          obtain ⟨p, hp, hne, _⟩ :=
            hq.2 [⟨1, false⟩] (by simp [F]) ⟨1, false⟩ (by simp) h1v
          simp at hp; exact absurd hp hne
      | some b =>
          cases b with
          | true => simp [Clause.falsifiedBy, Lit.falsifiedBy, h1v] at hf2
          | false => rfl
    refine ⟨h1, ?_⟩
    cases h0v : ρ 0 with
    | none =>
        obtain ⟨p, hp, hne, hnf⟩ :=
          hq.2 [⟨0, true⟩, ⟨1, true⟩] (by simp [F]) ⟨0, true⟩ (by simp) h0v
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hp'] at hnf
          simp [Lit.falsifiedBy, h1] at hnf
    | some b0 =>
        cases b0 with
        | true => rfl
        | false => simp [Clause.falsifiedBy, Lit.falsifiedBy, h0v, h1] at hf1
  have hup : UPAbsorbed F C := by
    refine ⟨fun ρ hq => ?_, fun lt hlt ρ hq _ => ?_⟩
    · have h0 := (hsol ρ hq).2
      simp [C, Clause.falsifiedBy, Lit.falsifiedBy, h0]
    · rw [List.mem_singleton.mp hlt]
      exact (hsol ρ hq).2
  exact ⟨by decide, by decide, hup, fun l hl h1e =>
    ((upAbsorbed_iff_absorbed_and_not_empowering.mp hup).2 l hl) h1e⟩

private theorem trailWF_append_suffix {n : Nat} {db : List (Clause n)} :
    ∀ (p s : List (TrailEntry n)), trailWF db (p ++ s) = true → trailWF db s = true
  | [], _, h => h
  | _ :: ps, s, h => trailWF_append_suffix ps s (trailWF_tail h)

private theorem trail_prefix_ge_level {n : Nat} {db : List (Clause n)} (ed : TrailEntry n)
    (rest : List (TrailEntry n)) :
    ∀ a : List (TrailEntry n), trailWF db (a ++ ed :: rest) = true →
      ∀ x ∈ a, ed.level ≤ x.level
  | [], _, _, hx => by cases hx
  | y :: ys, hwa, x, hx => by
      have hwa' : trailWF db (y :: (ys ++ ed :: rest)) = true := by
        simpa only [List.cons_append] using hwa
      have hed_in : ed ∈ ys ++ ed :: rest := List.mem_append_right _ List.mem_cons_self
      have hed_le := trailWF_le_currentLevel (trailWF_tail hwa') ed hed_in
      have hy_ge : ed.level ≤ y.level := by
        cases hyr : y.reason? <;>
          simp only [trailWF, hyr, Bool.and_eq_true, decide_eq_true_eq] at hwa' <;> omega
      rcases List.mem_cons.mp hx with rfl | hxm
      · exact hy_ge
      · exact trail_prefix_ge_level ed rest ys (trailWF_tail hwa') x hxm

private theorem trailAssign_eq_some_of_mem {n : Nat} {db : List (Clause n)} :
    ∀ {rs : List (TrailEntry n)} {x : TrailEntry n},
      trailWF db rs = true → x ∈ rs → trailAssign rs x.entryLit.var = some x.entryLit.sign
  | [], _, _, h => by cases h
  | z :: zs, x, hwf, hx => by
      rcases List.mem_cons.mp hx with rfl | hzm
      · exact assignSet_self _ _ _
      · have hnd := trailWF_nodup hwf
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        have hne : x.entryLit.var ≠ z.entryLit.var := fun h => hnd.1 ⟨x, hzm, h⟩
        dsimp only [trailAssign]
        rw [assignSet_ne _ hne]
        exact trailAssign_eq_some_of_mem (trailWF_tail hwf) hzm

private theorem exists_decision_at_level {n : Nat} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)} {L : Nat},
      trailWF db tr = true → 0 < L → L ≤ currentLevel tr →
      ∃ pref e rest, tr = pref ++ e :: rest ∧ e.level = L ∧ e.reason? = none ∧
        (∀ e' ∈ rest, e'.level < L)
  | [], _, _, _, hle => by simp [currentLevel] at hle; omega
  | e :: rest, L, hwf, hL, hle => by
      by_cases hgt : L < e.level
      · have hrest_le : L ≤ currentLevel rest := by
          cases hr : e.reason? <;>
            simp only [trailWF, hr, Bool.and_eq_true, decide_eq_true_eq] at hwf <;> omega
        obtain ⟨pref, ed, r, heq, hlvl, hreas, hlt⟩ :=
          exists_decision_at_level (trailWF_tail hwf) hL hrest_le
        exact ⟨e :: pref, ed, r, by rw [heq]; rfl, hlvl, hreas, hlt⟩
      · have he_eq : e.level = L := by dsimp only [currentLevel] at hle; omega
        cases hr : e.reason? with
        | none =>
            simp only [trailWF, hr, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hwf
            exact ⟨[], e, rest, rfl, he_eq, hr, fun e' he' => he_eq ▸ hwf.1.2.2 e' he'⟩
        | some _ =>
            have hrest_le : L ≤ currentLevel rest := by
              simp only [trailWF, hr, Bool.and_eq_true, decide_eq_true_eq] at hwf; omega
            obtain ⟨pref, ed, r, heq, hlvl, hreas, hlt⟩ :=
              exists_decision_at_level (trailWF_tail hwf) hL hrest_le
            exact ⟨e :: pref, ed, r, by rw [heq]; rfl, hlvl, hreas, hlt⟩

private theorem lit_falsifiedBy_rest_of_lt {n : Nat} {db : List (Clause n)}
    {tr p1 rest1 : List (TrailEntry n)} {ed : TrailEntry n} {L : Nat}
    (hwf : trailWF db tr = true) (heq : tr = p1 ++ ed :: rest1)
    (hlvl : ed.level = L) (_hlt1 : ∀ e' ∈ rest1, e'.level < L)
    {q : Lit n} (hqf : q.falsifiedBy (trailAssign tr) = true)
    (hlt_q : trailVarLevel tr q.var < L) :
    q.falsifiedBy (trailAssign rest1) = true := by
  obtain ⟨eq_, heq_mem, heq_lit⟩ := mem_litNeg_of_falsifiedBy_trail hqf
  have hvar : eq_.entryLit.var = q.var := by rw [heq_lit]; rfl
  have heq_lvl := trailVarLevel_of_mem hwf eq_ heq_mem
  rw [hvar] at heq_lvl
  have heq_lt : eq_.level < L := by omega
  have hin : eq_ ∈ rest1 := by
    have heq_mem' : eq_ ∈ p1 ++ ed :: rest1 := heq ▸ heq_mem
    have hwf' : trailWF db (p1 ++ ed :: rest1) = true := heq ▸ hwf
    rcases List.mem_append.mp heq_mem' with hp | ht
    · have hge := trail_prefix_ge_level ed rest1 p1 hwf' eq_ hp
      rw [hlvl] at hge; omega
    · rcases List.mem_cons.mp ht with rfl | hr1
      · omega
      · exact hr1
  have hwf_r : trailWF db rest1 = true :=
    trailWF_tail (trailWF_append_suffix p1 (ed :: rest1) (heq ▸ hwf))
  have hass := trailAssign_eq_some_of_mem hwf_r hin
  dsimp only [Lit.falsifiedBy]
  rw [← hvar, hass]
  have hsg : eq_.entryLit.sign = !q.sign := by
    have := congrArg Lit.sign heq_lit; simpa [litNeg] using this
  rw [hsg]; exact beq_self_eq_true _

private theorem trailAssign_rest_none_of_lvl {n : Nat} {db : List (Clause n)}
    {tr p1 rest1 : List (TrailEntry n)} {ed : TrailEntry n} {L : Nat}
    (hwf : trailWF db tr = true) (heq : tr = p1 ++ ed :: rest1)
    (hlt1 : ∀ e' ∈ rest1, e'.level < L) {v : Fin n}
    (hvl : trailVarLevel tr v = L) :
    trailAssign rest1 v = none := by
  cases hh : trailHasVar rest1 v with
  | false => exact trailAssign_none_of_not_hasVar hh
  | true =>
      exfalso
      obtain ⟨e', he', hv'⟩ := trailHasVar_eq_true.mp hh
      have he'_in : e' ∈ p1 ++ ed :: rest1 :=
        List.mem_append_right _ (List.mem_cons_of_mem _ he')
      have he'_lvl := trailVarLevel_of_mem (heq ▸ hwf) e' he'_in
      rw [← heq, hv', hvl] at he'_lvl
      have := hlt1 e' he'; omega

private theorem isNonTaut_of_falsifiedBy {n : Nat} {ρ : PartialAssign n} {c : Clause n}
    (hcf : Clause.falsifiedBy ρ c = true) : IsNonTaut c := by
  intro ⟨l, hl1, hl2⟩
  have h1 := (Clause.falsifiedBy_iff ρ c).mp hcf l hl1
  have h2 := (Clause.falsifiedBy_iff ρ c).mp hcf (litNeg l) hl2
  dsimp only [litNeg] at h2
  rw [h1] at h2
  cases hs : l.sign <;> simp [hs] at h2

private theorem isNonTaut_of_isUnitReason {n : Nat} {db : List (Clause n)}
    {rest : List (TrailEntry n)} {u : Lit n} {rIdx : Nat} {rC : Clause n}
    (hunit : isUnitReason db rest u rIdx = true) (hg : db[rIdx]? = some rC) :
    IsNonTaut rC := by
  intro ⟨l, hl1, hl2⟩
  dsimp only [isUnitReason] at hunit
  rw [hg] at hunit
  simp only [Bool.and_eq_true, Bool.not_eq_true', memBool_eq_true_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at hunit
  have hnin := hunit.1.2
  rcases hunit.2 l hl1 with rfl | hf1
  · rcases hunit.2 (litNeg l) hl2 with hneg_eq | hf2
    · rcases l with ⟨v, s⟩; cases s <;> cases hneg_eq
    · have := trailHasVar_of_falsifiedBy hf2; rw [litNeg_var, hnin] at this; cases this
  · rcases hunit.2 (litNeg l) hl2 with hneg_eq | hf2
    · have hveq : l.var = u.var := by rw [← hneg_eq]; rfl
      have := trailHasVar_of_falsifiedBy hf1; rw [hveq, hnin] at this; cases this
    · have h1 := beq_iff_eq.mp hf1
      have h2 := beq_iff_eq.mp hf2
      dsimp only [litNeg] at h2
      rw [h1] at h2
      cases hs : l.sign <;> simp [hs] at h2

private theorem resolveOnVar_to_isExactResolve_dir {n : Nat} {c1 c2 res : Clause n} {v : Fin n}
    (h1 : IsNonTaut c1) (h2 : IsNonTaut c2) (hp : (⟨v, true⟩ : Lit n) ∈ c1)
    (hn : (⟨v, false⟩ : Lit n) ∈ c2)
    (hmem : ∀ l : Lit n, l ∈ res ↔ (l ∈ c1 ∨ l ∈ c2) ∧ l.var ≠ v) :
    IsExactResolve c1 c2 v res := by
  refine ⟨hp, hn, fun l => ?_⟩
  rw [hmem l]
  constructor
  · rintro ⟨hm | hm, hv⟩
    · exact Or.inl ⟨hm, fun he => hv (by rw [he])⟩
    · exact Or.inr ⟨hm, fun he => hv (by rw [he])⟩
  · rintro (⟨hm, hne⟩ | ⟨hm, hne⟩) <;> refine ⟨by tauto, fun hv => ?_⟩ <;>
      rcases l with ⟨lv, ls⟩ <;> dsimp only at hv <;> subst hv
    · cases ls <;> [exact h1 ⟨⟨_, true⟩, hp, hm⟩; exact hne rfl]
    · cases ls <;> [exact hne rfl; exact h2 ⟨⟨_, false⟩, hn, hm⟩]

private theorem resolveOnVar_to_isExactResolveEither {n : Nat} {cur rC : Clause n}
    (hnt_cur : IsNonTaut cur) (hnt_rC : IsNonTaut rC) {u : Lit n}
    (hneg : litNeg u ∈ cur) (hmem : u ∈ rC) :
    IsExactResolveEither cur rC u.var (resolveOnVar cur rC u.var) := by
  rcases u with ⟨uv, us⟩; dsimp only at hneg hmem ⊢
  cases us
  · exact Or.inl (resolveOnVar_to_isExactResolve_dir hnt_cur hnt_rC
      (by simpa [litNeg] using hneg) hmem (fun _ => mem_resolveOnVar))
  · exact Or.inr (resolveOnVar_to_isExactResolve_dir hnt_rC hnt_cur
      hmem (by simpa [litNeg] using hneg) (fun l => by rw [mem_resolveOnVar]; tauto))

private theorem clause_falsifiedBy_tail_of_not_litNeg {n : Nat}
    {e : TrailEntry n} {rest : List (TrailEntry n)} {cur : Clause n}
    (hcf : Clause.falsifiedBy (trailAssign (e :: rest)) cur = true)
    (hnot : litNeg e.entryLit ∉ cur) :
    (∀ lt ∈ cur, lt.var ≠ e.entryLit.var) ∧
      Clause.falsifiedBy (trailAssign rest) cur = true := by
  have hno : ∀ lt ∈ cur, lt.var ≠ e.entryLit.var := by
    intro lt hlt hv
    have hf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt
    dsimp only [trailAssign] at hf
    rw [hv, assignSet_self] at hf
    rcases lt with ⟨lv, ls⟩; rcases e with ⟨⟨ev, es⟩, _, _⟩
    dsimp only at hv hf; subst hv
    cases ls <;> cases es <;> simp at hf <;> exact hnot (by simpa [litNeg] using hlt)
  refine ⟨hno, (Clause.falsifiedBy_iff (trailAssign rest) cur).mpr fun lt hlt => ?_⟩
  have hf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt
  dsimp only [trailAssign] at hf
  rwa [assignSet_ne _ (hno lt hlt)] at hf

/-- **`Lemma 2.1` (`[PD08, Prop 2]` inline via `[VLFK23-E1]`):**
On any eager-UP well-formed trail `tr`, every `IsAbsorbed db C` clause that is asserting at
`(assertLvl, bjLevel)` is `1`-empowering (`IsOneEmpowering db C uipLit`) on its unique
level-`assertLvl` literal. -/
theorem lemma_2_1_asserting_implies_oneEmpowering {n : Nat} {db : List (Clause n)}
    {tr : List (TrailEntry n)} {assertLvl bjLevel : Nat} {C : Clause n}
    (heager : TrailEagerUPWF db tr)
    (habs : IsAbsorbed db C)
    (hass : isAssertingClause tr assertLvl bjLevel C = true) :
    ∃ uipLit ∈ C, IsOneEmpowering db C uipLit := by
  obtain ⟨hpos, hle_cur, _, hcf, hlen1, hall⟩ :=
    (isAssertingClause_iff tr assertLvl bjLevel C).mp hass
  obtain ⟨pref, ed, rest, heq, hlvl, hreas, hrest_lt⟩ :=
    exists_decision_at_level heager.1 hpos hle_cur
  have hquies : IsUPQuiescentAssign db (trailAssign rest) :=
    heager.2 pref ed rest heq hreas
  have hfilt : ∃ uipLit,
      C.filter (fun lt => decide (trailVarLevel tr lt.var = assertLvl)) = [uipLit] := by
    cases hf : C.filter (fun lt => decide (trailVarLevel tr lt.var = assertLvl)) with
    | nil => rw [hf] at hlen1; simp at hlen1
    | cons u rs =>
        cases rs with
        | nil => exact ⟨u, rfl⟩
        | cons _ _ => rw [hf] at hlen1; simp at hlen1
  obtain ⟨uipLit, huip_filt⟩ := hfilt
  have huip_mem_f : uipLit ∈ C.filter (fun lt => decide (trailVarLevel tr lt.var = assertLvl)) := by
    rw [huip_filt]; exact List.mem_cons_self
  obtain ⟨huip_mem, huip_lvl_b⟩ := List.mem_filter.mp huip_mem_f
  have huip_lvl : trailVarLevel tr uipLit.var = assertLvl := of_decide_eq_true huip_lvl_b
  refine ⟨uipLit, huip_mem, habs, huip_mem, fun hfor => ?_⟩
  have huip_none := trailAssign_rest_none_of_lvl heager.1 heq hrest_lt huip_lvl
  have hother : ∀ p ∈ C, p ≠ uipLit → p.falsifiedBy (trailAssign rest) = true := by
    intro p hp hne
    have hp_neq : trailVarLevel tr p.var ≠ assertLvl := by
      intro hpeq
      have hpm : p ∈ C.filter (fun lt => decide (trailVarLevel tr lt.var = assertLvl)) :=
        List.mem_filter.mpr ⟨hp, decide_eq_true hpeq⟩
      rw [huip_filt, List.mem_singleton] at hpm
      exact hne hpm
    have hp_bj := (hall p hp).elim (fun h => absurd h hp_neq) id
    have hpf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign tr) C).mp hcf p hp)
    exact lit_falsifiedBy_rest_of_lt heager.1 heq hlvl hrest_lt hpf (by omega)
  have hforced := hfor (trailAssign rest) hquies hother
  rw [huip_none] at hforced
  cases hforced

private theorem lemma_2_2_left {n : Nat} {db : List (Clause n)}
    {c₁ c₂ c : Clause n} {v : Fin n} (hnt1 : IsNonTaut c₁) (ha1 : UPAbsorbed db c₁)
    (ha2 : UPAbsorbed db c₂) (hres : IsExactResolve c₁ c₂ v c)
    {lt : Lit n} (hemp : IsOneEmpowering db c lt) (h1 : lt ∈ c₁) (hne1 : lt ≠ ⟨v, true⟩) :
    IsMergePremises c₁ c₂ v := by
  have hne2 : lt ≠ ⟨v, false⟩ := fun heq => hemp.2.2 fun ρ hq hall => by
    subst heq
    refine ha1.2 ⟨v, false⟩ h1 ρ hq fun p hp hnp => ?_
    by_cases hpv : p = ⟨v, true⟩
    · have hv_f : ρ v = some false := ha2.2 ⟨v, false⟩ hres.2.1 ρ hq fun q hq2 hnq =>
        hall q ((hres.2.2 q).mpr (Or.inr ⟨hq2, hnq⟩)) hnq
      have h1f : c₁.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ c₁).mpr fun q hq1 =>
        if hqv : q = ⟨v, true⟩ then hqv ▸ hv_f else beq_iff_eq.mp (hall q ((hres.2.2 q).mpr
          (Or.inl ⟨hq1, hqv⟩))
            (fun he => hnt1 ⟨⟨v, true⟩, hres.1, by simpa [litNeg, ← he] using hq1⟩))
      exact False.elim (by rw [ha1.1 ρ hq] at h1f; cases h1f)
    · exact hall p ((hres.2.2 p).mpr (Or.inl ⟨hp, hpv⟩)) hnp
  exact (em (lt ∈ c₂)).elim (fun h2 => ⟨lt, h1, h2, hne1, hne2⟩) fun h2 => False.elim <|
    hemp.2.2 fun ρ hq hall =>
      have hv_f : ρ v = some false := ha2.2 ⟨v, false⟩ hres.2.1 ρ hq fun p hp hnp =>
        hall p ((hres.2.2 p).mpr (Or.inr ⟨hp, hnp⟩)) (fun he => h2 (he ▸ hp))
      ha1.2 lt h1 ρ hq fun p hp hnp =>
        if hpv : p = ⟨v, true⟩ then by rw [hpv]; simp [Lit.falsifiedBy, hv_f]
        else hall p ((hres.2.2 p).mpr (Or.inl ⟨hp, hpv⟩)) hnp

private theorem lemma_2_2_right {n : Nat} {db : List (Clause n)}
    {c₁ c₂ c : Clause n} {v : Fin n} (hnt2 : IsNonTaut c₂) (ha1 : UPAbsorbed db c₁)
    (ha2 : UPAbsorbed db c₂) (hres : IsExactResolve c₁ c₂ v c)
    {lt : Lit n} (hemp : IsOneEmpowering db c lt) (h2 : lt ∈ c₂) (hne2 : lt ≠ ⟨v, false⟩) :
    IsMergePremises c₁ c₂ v := by
  have hne1 : lt ≠ ⟨v, true⟩ := fun heq => hemp.2.2 fun ρ hq hall => by
    subst heq
    refine ha2.2 ⟨v, true⟩ h2 ρ hq fun p hp hnp => ?_
    by_cases hpv : p = ⟨v, false⟩
    · have hv_t : ρ v = some true := ha1.2 ⟨v, true⟩ hres.1 ρ hq fun q hq1 hnq =>
        hall q ((hres.2.2 q).mpr (Or.inl ⟨hq1, hnq⟩)) hnq
      have h2f : c₂.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ c₂).mpr fun q hq2 =>
        if hqv : q = ⟨v, false⟩ then hqv ▸ hv_t else beq_iff_eq.mp (hall q ((hres.2.2 q).mpr
          (Or.inr ⟨hq2, hqv⟩))
            (fun he => hnt2 ⟨⟨v, false⟩, hres.2.1, by simpa [litNeg, ← he] using hq2⟩))
      exact False.elim (by rw [ha2.1 ρ hq] at h2f; cases h2f)
    · exact hall p ((hres.2.2 p).mpr (Or.inr ⟨hp, hpv⟩)) hnp
  exact (em (lt ∈ c₁)).elim (fun h1 => ⟨lt, h1, h2, hne1, hne2⟩) fun h1 => False.elim <|
    hemp.2.2 fun ρ hq hall =>
      have hv_t : ρ v = some true := ha1.2 ⟨v, true⟩ hres.1 ρ hq fun p hp hnp =>
        hall p ((hres.2.2 p).mpr (Or.inl ⟨hp, hnp⟩)) (fun he => h1 (he ▸ hp))
      ha2.2 lt h2 ρ hq fun p hp hnp =>
        if hpv : p = ⟨v, false⟩ then by rw [hpv]; simp [Lit.falsifiedBy, hv_t]
        else hall p ((hres.2.2 p).mpr (Or.inr ⟨hp, hpv⟩)) hnp

/-- **`Lemma 2.2` (`[AFT11, Lemma 8]` inline):**
If both non-tautological premises `c₁` and `c₂` are `UPAbsorbed db`, yet their exact resolvent `c`
over `v` is `1`-empowering (`IsOneEmpowering db c lt`), then `(c₁, c₂)` is a merge
(`IsMergePremises c₁ c₂ v`). -/
theorem lemma_2_2_empowering_resolvent_is_merge {n : Nat} {db : List (Clause n)}
    {c₁ c₂ c : Clause n} {v : Fin n}
    (hnt1 : IsNonTaut c₁) (hnt2 : IsNonTaut c₂)
    (ha1 : UPAbsorbed db c₁) (ha2 : UPAbsorbed db c₂)
    (hres : IsExactResolve c₁ c₂ v c)
    {lt : Lit n} (hemp : IsOneEmpowering db c lt) :
    IsMergePremises c₁ c₂ v := by
  rcases (hres.2.2 lt).mp hemp.2.1 with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
  · exact lemma_2_2_left hnt1 ha1 ha2 hres hemp h1 hne1
  · exact lemma_2_2_right hnt2 ha1 ha2 hres hemp h2 hne2

/-- Unordered variant of `Lemma 2.2` for `IsExactResolveEither`. -/
theorem lemma_2_2_empowering_resolvent_is_merge_either {n : Nat} {db : List (Clause n)}
    {c₁ c₂ c : Clause n} {v : Fin n}
    (hnt1 : IsNonTaut c₁) (hnt2 : IsNonTaut c₂)
    (ha1 : UPAbsorbed db c₁) (ha2 : UPAbsorbed db c₂)
    (hres : IsExactResolveEither c₁ c₂ v c)
    {lt : Lit n} (hemp : IsOneEmpowering db c lt) :
    IsMergePremises c₁ c₂ v := by
  rcases hres with h | h
  · exact lemma_2_2_empowering_resolvent_is_merge hnt1 hnt2 ha1 ha2 h hemp
  · exact isMergePremises_symm (lemma_2_2_empowering_resolvent_is_merge hnt2 hnt1 ha2 ha1 h hemp)

/-- Corollary of `Lemma 2.2`: any `InputDeriv` from `db` whose final clause is `1`-empowering
contains at least one merge step (`Observation 3.7`: `REL → RMA`). -/
theorem empowering_deriv_hasMerge {n : Nat} {db : List (Clause n)} {ι : InputDeriv n}
    (hv : ι.ValidFrom db) {lt : Lit n} (hemp : IsOneEmpowering db ι.final lt) :
    ι.HasMerge := by
  by_contra hno
  have hup : ∀ (cur : Clause n) (ss : List (InputStep n)),
      IsNonTaut cur → inputStepsValid db cur ss → ¬ inputStepsHasMerge cur ss →
      UPAbsorbed db cur →
      UPAbsorbed db ((ss.getLast?.map InputStep.conclusion).getD cur) := by
    intro cur ss
    induction ss generalizing cur with
    | nil => intro _ _ _ h; exact h
    | cons s ss ih =>
        intro hnt_cur hvs hnom hcur
        have hside : UPAbsorbed db s.side := upAbsorbed_of_mem hvs.1
        have hnotm : ¬ IsMergePremises cur s.side s.pivot := fun hm => hnom (Or.inl hm)
        have hnotm_tail : ¬ inputStepsHasMerge s.conclusion ss := fun hm => hnom (Or.inr hm)
        have habs_next : IsAbsorbed db s.conclusion := by
          rcases hvs.2.2.1 with hL | hR
          · exact resolve_not_falsified hcur hside hL.1 hL.2.1
              (fun l hl => by
                by_cases he : l = ⟨s.pivot, true⟩
                · exact Or.inl he
                · exact Or.inr ((hL.2.2 l).mpr (Or.inl ⟨hl, he⟩)))
              (fun l hl => by
                by_cases he : l = ⟨s.pivot, false⟩
                · exact Or.inl he
                · exact Or.inr ((hL.2.2 l).mpr (Or.inr ⟨hl, he⟩)))
          · exact resolve_not_falsified hside hcur hR.1 hR.2.1
              (fun l hl => by
                by_cases he : l = ⟨s.pivot, true⟩
                · exact Or.inl he
                · exact Or.inr ((hR.2.2 l).mpr (Or.inl ⟨hl, he⟩)))
              (fun l hl => by
                by_cases he : l = ⟨s.pivot, false⟩
                · exact Or.inl he
                · exact Or.inr ((hR.2.2 l).mpr (Or.inr ⟨hl, he⟩)))
        have hnot1e : ∀ l ∈ s.conclusion, ¬ IsOneEmpowering db s.conclusion l := fun l _ h1e =>
          hnotm (lemma_2_2_empowering_resolvent_is_merge_either hnt_cur hvs.2.1 hcur hside
            hvs.2.2.1 h1e)
        have hup_next : UPAbsorbed db s.conclusion :=
          upAbsorbed_iff_absorbed_and_not_empowering.mpr ⟨habs_next, hnot1e⟩
        have hres := ih s.conclusion hvs.2.2.2.1 hvs.2.2.2.2 hnotm_tail hup_next
        cases ss with
        | nil => exact hup_next
        | cons a as =>
            rw [getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]
            exact hres
  have hup_fin := hup ι.top ι.steps hv.2.1 hv.2.2 hno (upAbsorbed_of_mem hv.1)
  have hfin_eq : ((ι.steps.getLast?.map InputStep.conclusion).getD ι.top) = ι.final := by
    dsimp only [InputDeriv.final]; cases ι.steps.getLast? <;> rfl
  rw [hfin_eq] at hup_fin
  exact ((upAbsorbed_iff_absorbed_and_not_empowering.mp hup_fin).2 lt hemp.2.1) hemp

/-- **`Observation 3.7`:** Every `REL` refutation is an `RMA` refutation with `0` overhead. -/
def relToRMA {n : Nat} {cnf : CNF n} (π : RELRefutation cnf) : RMARefutation cnf :=
  inputStructRefutation_mono (fun _ _ hv ⟨_, _, hemp⟩ => empowering_deriv_hasMerge hv hemp) π

/-! ### `Lemma 2.3` (`1UIP` is a Merge) & Eager-UP CDCL `→ LREML` -/

private theorem eagerUP_reason_has_two_at_L {n : Nat} {db : List (Clause n)}
    {pref : List (TrailEntry n)} {e : TrailEntry n} {rest : List (TrailEntry n)}
    {rIdx : Nat} {rC : Clause n} {L : Nat}
    (heager : TrailEagerUPWF db (pref ++ e :: rest))
    (hr : e.reason? = some rIdx) (hget : db[rIdx]? = some rC)
    (hlvl : e.level = L) (hL : 0 < L) :
    ∃ q ∈ rC, q ≠ e.entryLit ∧ trailVarLevel (e :: rest) q.var = L := by
  have hwf_all := heager.1
  have hwf_suf : trailWF db (e :: rest) = true := trailWF_append_suffix pref (e :: rest) hwf_all
  have hle_cur : L ≤ currentLevel (pref ++ e :: rest) :=
    hlvl ▸ trailWF_le_currentLevel hwf_all e (List.mem_append_right pref List.mem_cons_self)
  obtain ⟨p1, ed, rest1, heq1, hlvl1, hreas1, hlt1⟩ :=
    exists_decision_at_level hwf_all hL hle_cur
  have hquies : IsUPQuiescentAssign db (trailAssign rest1) := heager.2 p1 ed rest1 heq1 hreas1
  have hunit : isUnitReason db rest e.entryLit rIdx = true := by
    simp only [trailWF, hr, Bool.and_eq_true] at hwf_suf; exact hwf_suf.1.2.2
  dsimp only [isUnitReason] at hunit; rw [hget] at hunit
  simp only [Bool.and_eq_true, Bool.not_eq_true', memBool_eq_true_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at hunit
  obtain ⟨⟨hmem_e, hnin_e⟩, hall_rC⟩ := hunit
  by_contra hno
  push Not at hno
  have hsub_rest1 : ∀ q ∈ rC, q ≠ e.entryLit → q.falsifiedBy (trailAssign rest1) = true := by
    intro q hq hne
    rcases hall_rC q hq with rfl | hf
    · exact absurd rfl hne
    · obtain ⟨eq_, heq_mem, heq_lit⟩ := mem_litNeg_of_falsifiedBy_trail hf
      have hvar_eq : eq_.entryLit.var = q.var := by rw [heq_lit]; rfl
      have hne_e : e.entryLit.var ≠ q.var := fun hv => by
        have := trailHasVar_eq_true.mpr ⟨eq_, heq_mem, hv ▸ hvar_eq⟩
        rw [this] at hnin_e; cases hnin_e
      have hqlvl : trailVarLevel (pref ++ e :: rest) q.var < L := by
        have hle_e : trailVarLevel (e :: rest) q.var ≤ L := by
          rw [trailVarLevel_cons_ne e rest hne_e, ← hvar_eq,
            trailVarLevel_of_mem (trailWF_tail hwf_suf) eq_ heq_mem]
          have hc := trailWF_le_currentLevel hwf_suf eq_ (List.mem_cons_of_mem _ heq_mem)
          dsimp only [currentLevel] at hc
          simp only [trailWF, hr, Bool.and_eq_true, decide_eq_true_eq] at hwf_suf; omega
        have hlt_s := Nat.lt_of_le_of_ne hle_e (hno q hq hne)
        have h_all : trailVarLevel (pref ++ e :: rest) q.var = trailVarLevel (e :: rest) q.var := by
          rw [← hvar_eq, trailVarLevel_of_mem hwf_all eq_
              (List.mem_append_right pref (List.mem_cons_of_mem _ heq_mem)),
            ← trailVarLevel_of_mem hwf_suf eq_ (List.mem_cons_of_mem _ heq_mem), hvar_eq]
        rwa [h_all]
      have hqf_all : q.falsifiedBy (trailAssign (pref ++ e :: rest)) = true := by
        have hass := trailAssign_eq_some_of_mem hwf_all
          (List.mem_append_right pref (List.mem_cons_of_mem _ heq_mem))
        dsimp only [Lit.falsifiedBy]; rw [← hvar_eq, hass]
        have hsg : eq_.entryLit.sign = !q.sign := by
          have := congrArg Lit.sign heq_lit; simpa [litNeg] using this
        rw [hsg]; exact beq_self_eq_true _
      exact lit_falsifiedBy_rest_of_lt hwf_all heq1 hlvl1 hlt1 hqf_all hqlvl
  have he_lvl_all : trailVarLevel (pref ++ e :: rest) e.entryLit.var = L := by
    rw [trailVarLevel_of_mem hwf_all e (List.mem_append_right pref List.mem_cons_self), hlvl]
  have he_none1 := trailAssign_rest_none_of_lvl hwf_all heq1 hlt1 he_lvl_all
  obtain ⟨p, hp_mem, hp_ne, hp_nf⟩ :=
    hquies.2 rC (List.mem_of_getElem? hget) e.entryLit hmem_e he_none1
  rw [hsub_rest1 p hp_mem hp_ne] at hp_nf
  cases hp_nf

/-- Extract a strongly regular `InputDeriv n` matching `extract1UIPActions db L suf cur`. -/
def extract1UIPInputDeriv {n : Nat} (db : List (Clause n)) (L : Nat)
    (suf : List (TrailEntry n)) (cur : Clause n) : InputDeriv n :=
  ⟨cur, go suf cur⟩
where
  go : List (TrailEntry n) → Clause n → List (InputStep n)
    | [], _ => []
    | e :: rest, cur' =>
        if decide ((cur'.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length ≤ 1)
        then []
        else if memBool (litNeg e.entryLit) cur' then
          match e.reason? with
          | none => []
          | some rIdx =>
              match db[rIdx]? with
              | none => []
              | some rC =>
                  let nextC := resolveOnVar cur' rC e.entryLit.var
                  ⟨rC, e.entryLit.var, nextC⟩ :: go rest nextC
        else
          go rest cur'

private theorem extract1UIPInputDeriv_steps_falsified {n : Nat} {db : List (Clause n)} (L : Nat) :
    ∀ {suf : List (TrailEntry n)} {cur : Clause n},
      trailWF db suf = true →
      Clause.falsifiedBy (trailAssign suf) cur = true →
      ∀ q ∈ (extract1UIPInputDeriv db L suf cur).steps,
        Clause.falsifiedBy (trailAssign suf) q.conclusion = true
  | [], _, _, _, q, hq => by simp [extract1UIPInputDeriv, extract1UIPInputDeriv.go] at hq
  | e :: rest, cur, hwf, hcf, q, hq => by
      dsimp only [extract1UIPInputDeriv, extract1UIPInputDeriv.go] at hq
      split_ifs at hq with hstop hneg
      · cases hq
      · cases hr : e.reason? with
        | none => simp only [hr] at hq; cases hq
        | some rIdx =>
            simp only [hr] at hq
            cases hg : db[rIdx]? with
            | none => simp only [hg] at hq; cases hq
            | some rC =>
                simp only [hg] at hq
                have hunit : isUnitReason db rest e.entryLit rIdx = true := by
                  simp only [trailWF, hr, Bool.and_eq_true] at hwf; exact hwf.1.2.2
                have hstep := resolveOnVar_step_valid hwf hcf hg hunit (memBool_eq_true_iff.mp hneg)
                rcases List.mem_cons.mp hq with rfl | htail
                · exact clause_falsifiedBy_cons hwf hstep.2.2
                · exact clause_falsifiedBy_cons hwf
                    (extract1UIPInputDeriv_steps_falsified L (trailWF_tail hwf) hstep.2.2 q htail)
      · have hnot : litNeg e.entryLit ∉ cur := fun hm =>
          absurd (memBool_eq_true_iff.mpr hm) hneg
        exact clause_falsifiedBy_cons hwf
          (extract1UIPInputDeriv_steps_falsified L (trailWF_tail hwf)
            (clause_falsifiedBy_tail_of_not_litNeg hcf hnot).2 q hq)

private theorem nodup_filter_ge2_two {α : Type} {xs : List α} (hnd : xs.Nodup) {p : α → Bool}
    (hgt : 1 < (xs.filter p).length) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ p x = true ∧ p y = true := by
  rcases hfilt : xs.filter p with _ | ⟨x, _ | ⟨y, ftail⟩⟩
  · rw [hfilt] at hgt; simp at hgt
  · rw [hfilt] at hgt; simp at hgt
  · have hnd_f : (x :: y :: ftail).Nodup := by rw [← hfilt]; exact hnd.filter p
    have hxy : x ≠ y := fun h => (List.nodup_cons.mp hnd_f).1 (by rw [h]; exact List.mem_cons_self)
    have hfx := List.mem_filter.mp (by rw [hfilt]; exact List.mem_cons_self : x ∈ xs.filter p)
    have hfy := List.mem_filter.mp
      (by rw [hfilt]; exact List.mem_cons_of_mem _ List.mem_cons_self : y ∈ xs.filter p)
    exact ⟨x, hfx.1, y, hfy.1, hxy, hfx.2, hfy.2⟩

private theorem inputStepsValid_preserves_isAbsorbed {n : Nat} {db : List (Clause n)} :
    ∀ {cur : Clause n} {ss : List (InputStep n)},
      inputStepsValid db cur ss → IsAbsorbed db cur →
      IsAbsorbed db ((ss.getLast?.map InputStep.conclusion).getD cur)
  | _, [], _, ha => ha
  | cur, s :: ss, hv, ha => by
      have hside_up : UPAbsorbed db s.side := upAbsorbed_of_mem hv.1
      have hnext : IsAbsorbed db s.conclusion := fun ρ' hq' => by
        cases hcfn : s.conclusion.falsifiedBy ρ' with
        | false => rfl
        | true =>
            exfalso
            have hall_n := (Clause.falsifiedBy_iff ρ' s.conclusion).mp hcfn
            rcases hv.2.2.1 with hL' | hR'
            · have hv_f := hside_up.2 ⟨s.pivot, false⟩ hL'.2.1 ρ' hq' fun p hp hne =>
                beq_iff_eq.mpr (hall_n p ((hL'.2.2 p).mpr (Or.inr ⟨hp, hne⟩)))
              have hcf_cur : cur.falsifiedBy ρ' = true :=
                (Clause.falsifiedBy_iff ρ' cur).mpr fun p hp => by
                  by_cases hpe : p = ⟨s.pivot, true⟩
                  · rw [hpe]; exact hv_f
                  · exact hall_n p ((hL'.2.2 p).mpr (Or.inl ⟨hp, hpe⟩))
              rw [ha ρ' hq'] at hcf_cur; cases hcf_cur
            · have hv_t := hside_up.2 ⟨s.pivot, true⟩ hR'.1 ρ' hq' fun p hp hne =>
                beq_iff_eq.mpr (hall_n p ((hR'.2.2 p).mpr (Or.inl ⟨hp, hne⟩)))
              have hcf_cur : cur.falsifiedBy ρ' = true :=
                (Clause.falsifiedBy_iff ρ' cur).mpr fun p hp => by
                  by_cases hpe : p = ⟨s.pivot, false⟩
                  · rw [hpe]; exact hv_t
                  · exact hall_n p ((hR'.2.2 p).mpr (Or.inr ⟨hp, hpe⟩))
              rw [ha ρ' hq'] at hcf_cur; cases hcf_cur
      have hih := inputStepsValid_preserves_isAbsorbed hv.2.2.2.2 hnext
      cases ss with
      | nil => exact hnext
      | cons s' ss' =>
          rw [getLast?_map_getD_cons InputStep.conclusion s s' ss' cur s.conclusion]
          exact hih

private theorem extract1UIPInputDeriv_steps_no_var {n : Nat} {db : List (Clause n)} (L : Nat)
    {e : TrailEntry n} {rest : List (TrailEntry n)} {cur : Clause n}
    (hwf : trailWF db (e :: rest) = true) (hcf : Clause.falsifiedBy (trailAssign rest) cur = true) :
    ∀ q ∈ (extract1UIPInputDeriv db L rest cur).steps, VarNotInClause e.entryLit.var q.conclusion := by
  intro q hq lt hlt heqv
  have hqf := extract1UIPInputDeriv_steps_falsified L (trailWF_tail hwf) hcf q hq
  have hltf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign rest) q.conclusion).mp hqf lt hlt)
  have hhas := trailHasVar_of_falsifiedBy hltf
  have hnin : trailHasVar rest e.entryLit.var = false := by
    simp only [trailWF, Bool.and_eq_true, Bool.not_eq_true'] at hwf; exact hwf.1.1
  rw [heqv, hnin] at hhas; cases hhas

private theorem eq_head_of_trailVarLevel_ge {n : Nat} {db : List (Clause n)}
    {e : TrailEntry n} {rest : List (TrailEntry n)} {cur : Clause n} {L : Nat}
    (hwf : trailWF db (e :: rest) = true)
    (hcf : Clause.falsifiedBy (trailAssign (e :: rest)) cur = true)
    (hrest_lt : ∀ e' ∈ rest, e'.level < L) {x : Lit n} (hx : x ∈ cur)
    (hxl : trailVarLevel (e :: rest) x.var = L) : x = litNeg e.entryLit := by
  obtain ⟨ex, hex, hlit⟩ := mem_litNeg_of_falsifiedBy_trail (beq_iff_eq.mpr
    ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf x hx))
  have hvx : ex.entryLit.var = x.var := by rw [hlit]; rfl
  have hex_lvl := trailVarLevel_of_mem hwf ex hex
  rw [hvx, hxl] at hex_lvl
  rcases List.mem_cons.mp hex with rfl | hm
  · rcases x with ⟨xv, xs⟩; rcases ex with ⟨⟨ev, es⟩, _, _⟩
    cases xs <;> cases es <;> simp_all [litNeg]
  · exact absurd (hex_lvl ▸ hrest_lt ex hm) (Nat.lt_irrefl _)

private theorem extract1UIPInputDeriv_steps_valid_sr {n : Nat} {db : List (Clause n)}
    {tr : List (TrailEntry n)} (heager : TrailEagerUPWF db tr) {L : Nat} (hL : 0 < L) :
    ∀ {pref suf : List (TrailEntry n)} {cur : Clause n},
      tr = pref ++ suf →
      cur.Nodup →
      IsNonTaut cur →
      Clause.falsifiedBy (trailAssign suf) cur = true →
      (∀ lt ∈ cur, trailVarLevel suf lt.var ≤ L) →
      1 ≤ (cur.filter (fun lt => decide (trailVarLevel suf lt.var = L))).length →
      let ι := extract1UIPInputDeriv db L suf cur
      inputStepsValid db cur ι.steps ∧
      inputStepsStronglyRegular ι.steps ∧
      ι.final = (extract1UIPActions db L suf cur).2 ∧
      (1 < (cur.filter (fun lt => decide (trailVarLevel suf lt.var = L))).length →
        ∃ e rest, suf = e :: rest ∧
          (∀ q ∈ ι.steps, VarNotInClause e.entryLit.var q.conclusion) ∧
          ι.LastIsMerge) := by
  intro pref suf
  induction suf generalizing pref with
  | nil =>
      intro cur _ _ _ hcf _ hcnt
      have hnil := (Clause.falsifiedBy_emptyAssign_iff cur).mp hcf
      subst hnil; simp at hcnt
  | cons e rest ih =>
      intro cur heq hnd hnt hcf hle hcnt
      have hwf_suf : trailWF db (e :: rest) = true :=
        trailWF_append_suffix pref (e :: rest) (heq ▸ heager.1)
      dsimp only [extract1UIPInputDeriv, extract1UIPInputDeriv.go, extract1UIPActions]
      by_cases hstop :
          (cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length ≤ 1
      · simp only [decide_eq_true hstop, ↓reduceIte]
        exact ⟨trivial, trivial, rfl, fun hgt => by omega⟩
      · have hgt1 :
            1 < (cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length := by
          omega
        simp only [decide_eq_false (by omega : ¬ ((cur.filter (fun lt =>
          decide (trailVarLevel (e :: rest) lt.var = L))).length ≤ 1))]
        by_cases hneg : litNeg e.entryLit ∈ cur
        · simp only [memBool_eq_true_iff.mpr hneg, ↓reduceIte]
          have he_lvl : e.level = L := by
            have hle_e : e.level ≤ L := by
              have h1 := hle (litNeg e.entryLit) hneg; rwa [litNeg_var, trailVarLevel_cons_self] at h1
            by_contra hlt_e
            have hrest_lt : ∀ e' ∈ rest, e'.level < L := fun e' he' => by
              have := trailWF_le_currentLevel hwf_suf e' (List.mem_cons_of_mem _ he')
              dsimp only [currentLevel] at this; omega
            obtain ⟨x, hx, _, _, _, hpx, _⟩ := nodup_filter_ge2_two hnd hgt1
            obtain ⟨ex, hex, hxl⟩ := mem_litNeg_of_falsifiedBy_trail (beq_iff_eq.mpr
              ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf x hx))
            have hex_lvl := trailVarLevel_of_mem hwf_suf ex hex
            have : ex.entryLit.var = x.var := by rw [hxl]; rfl
            rw [this, of_decide_eq_true hpx] at hex_lvl
            rcases List.mem_cons.mp hex with rfl | hm
            · omega
            · exact absurd (hex_lvl ▸ hrest_lt ex hm) (Nat.lt_irrefl _)
          cases hr : e.reason? with
          | none =>
              exfalso
              have hwf_orig := hwf_suf
              simp only [trailWF, hr, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf_suf
              have hrest_lt : ∀ e' ∈ rest, e'.level < L := fun e' he' => he_lvl ▸ hwf_suf.1.2.2 e' he'
              obtain ⟨x, hx, y, hy, hxy, hpx, hpy⟩ := nodup_filter_ge2_two hnd hgt1
              have h1 := eq_head_of_trailVarLevel_ge hwf_orig hcf hrest_lt hx (of_decide_eq_true hpx)
              have h2 := eq_head_of_trailVarLevel_ge hwf_orig hcf hrest_lt hy (of_decide_eq_true hpy)
              exact hxy (h1.trans h2.symm)
          | some rIdx =>
              have hunit : isUnitReason db rest e.entryLit rIdx = true := by
                simp only [trailWF, hr, Bool.and_eq_true] at hwf_suf; exact hwf_suf.1.2.2
              cases hg : db[rIdx]? with
              | none => dsimp [isUnitReason] at hunit; rw [hg] at hunit; cases hunit
              | some rC =>
                  have hstep := resolveOnVar_step_valid hwf_suf hcf hg hunit hneg
                  let nextC := resolveOnVar cur rC e.entryLit.var
                  have hnt_rC := isNonTaut_of_isUnitReason hunit hg
                  have hnt_next := isNonTaut_of_falsifiedBy hstep.2.2
                  have hr_mem : e.entryLit ∈ rC := by
                    dsimp [isUnitReason] at hunit; rw [hg] at hunit
                    simp only [Bool.and_eq_true, memBool_eq_true_iff] at hunit; exact hunit.1.1
                  have hres_exact := resolveOnVar_to_isExactResolveEither hnt hnt_rC hneg hr_mem
                  have hle_next : ∀ lt ∈ nextC, trailVarLevel rest lt.var ≤ L := fun lt _ => by
                    have he_c : e.level = currentLevel rest := by
                      simp only [trailWF, hr, Bool.and_eq_true, decide_eq_true_eq] at hwf_suf
                      exact hwf_suf.1.2.1.1
                    have := trailVarLevel_le_currentLevel (trailWF_tail hwf_suf) lt.var; omega
                  have hcnt_next :
                      1 ≤ (nextC.filter (fun lt => decide (trailVarLevel rest lt.var = L))).length := by
                    obtain ⟨x, hfx, y, hfy, hxy, hpx, hpy⟩ := nodup_filter_ge2_two hnd hgt1
                    have hne_one : x.var ≠ e.entryLit.var ∨ y.var ≠ e.entryLit.var := by
                      by_cases hx : x.var = e.entryLit.var
                      · by_cases hy : y.var = e.entryLit.var
                        · exfalso
                          have hxf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf x hfx
                          have hyf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf y hfy
                          dsimp only [trailAssign] at hxf hyf
                          rw [hx, assignSet_self] at hxf; rw [hy, assignSet_self] at hyf
                          rcases x with ⟨xv, xs⟩; rcases y with ⟨yv, ys⟩
                          dsimp only at hx hy; subst hx hy
                          simp only [Option.some.injEq] at hxf hyf
                          exact hxy (by cases xs <;> cases ys <;> simp_all)
                        · exact Or.inr hy
                      · exact Or.inl hx
                    rcases hne_one with hne | hne
                    · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem_resolveOnVar.mpr ⟨Or.inl hfx, hne⟩,
                        decide_eq_true (by rw [← trailVarLevel_cons_ne e rest hne.symm, of_decide_eq_true hpx])⟩)
                    · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem_resolveOnVar.mpr ⟨Or.inl hfy, hne⟩,
                        decide_eq_true (by rw [← trailVarLevel_cons_ne e rest hne.symm, of_decide_eq_true hpy])⟩)
                  have hih := ih (pref := pref ++ [e]) (cur := nextC)
                    (by rw [heq, List.append_assoc, List.singleton_append])
                    (nodup_resolveOnVar _ _ _) hnt_next hstep.2.2 hle_next hcnt_next
                  have hnin_next : VarNotInClause e.entryLit.var nextC := fun lt hlt heq_v =>
                    absurd heq_v (of_decide_eq_true (List.all_eq_true.mp hstep.2.1 lt hlt))
                  have hnin_rest := extract1UIPInputDeriv_steps_no_var L hwf_suf hstep.2.2
                  have hstep_valid : inputStepsValid db cur
                      (⟨rC, e.entryLit.var, nextC⟩ :: (extract1UIPInputDeriv db L rest nextC).steps) :=
                    ⟨List.mem_of_getElem? hg, hnt_rC, hres_exact, hnt_next, hih.1⟩
                  have hsr_steps : inputStepsStronglyRegular
                      (⟨rC, e.entryLit.var, nextC⟩ :: (extract1UIPInputDeriv db L rest nextC).steps) :=
                    ⟨hnin_next, hnin_rest, hih.2.1⟩
                  have hfin_eq : (⟨cur, ⟨rC, e.entryLit.var, nextC⟩ ::
                      (extract1UIPInputDeriv db L rest nextC).steps⟩ : InputDeriv n).final =
                      (some nextC :: (extract1UIPActions db L rest nextC).1,
                        (extract1UIPActions db L rest nextC).2).2 := by
                    have hact := hih.2.2.1; dsimp only [InputDeriv.final] at hact ⊢
                    cases htail : (extract1UIPInputDeriv db L rest nextC).steps with
                    | nil => rw [htail] at hact; exact hact
                    | cons s' ss' => rw [htail] at hact; rw [List.getLast?_cons_cons]; exact hact
                  have hlast_merge : inputStepsLastIsMerge cur
                      (⟨rC, e.entryLit.var, nextC⟩ :: (extract1UIPInputDeriv db L rest nextC).steps) := by
                    by_cases hgt_next :
                        1 < (nextC.filter (fun lt => decide (trailVarLevel rest lt.var = L))).length
                    · obtain ⟨e', rest', _, _, hlast'⟩ := hih.2.2.2 hgt_next
                      cases hs_eq : (extract1UIPInputDeriv db L rest nextC).steps with
                      | nil =>
                          dsimp only [InputDeriv.LastIsMerge] at hlast'
                          rw [hs_eq] at hlast'; cases hlast'
                      | cons s1 ss1 =>
                          dsimp only [inputStepsLastIsMerge, InputDeriv.LastIsMerge] at hlast' ⊢
                          rw [hs_eq] at hlast'; exact hlast'
                    · have hle_1 :
                          (nextC.filter (fun lt => decide (trailVarLevel rest lt.var = L))).length ≤ 1 := by
                        omega
                      have hnil_go : (extract1UIPInputDeriv db L rest nextC).steps = [] := by
                        cases rest with
                        | nil => rfl
                        | cons er rfs =>
                            simp [extract1UIPInputDeriv, extract1UIPInputDeriv.go,
                              decide_eq_true (hle_1 : _ ≤ 1)]
                      rw [hnil_go]; dsimp only [inputStepsLastIsMerge]
                      obtain ⟨x, hx, y, hy, hxy, hpx, hpy⟩ := nodup_filter_ge2_two hnd hgt1
                      obtain ⟨p₁, hp1_mem, hp1_ne, hp1_lvl⟩ : ∃ p₁ ∈ cur, p₁ ≠ litNeg e.entryLit ∧
                          trailVarLevel (e :: rest) p₁.var = L :=
                        if heqx : x = litNeg e.entryLit
                        then ⟨y, hy, fun h => hxy (heqx.trans h.symm), of_decide_eq_true hpy⟩
                        else ⟨x, hx, heqx, of_decide_eq_true hpx⟩
                      have hp1_var : p₁.var ≠ e.entryLit.var := fun hv => by
                        have hxf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf p₁ hp1_mem
                        dsimp only [trailAssign] at hxf; rw [hv, assignSet_self] at hxf
                        rcases p₁ with ⟨pv, ps⟩; rcases e with ⟨⟨ev, es⟩, _, _⟩
                        dsimp only [litNeg] at hv hxf hp1_ne; subst hv
                        cases ps <;> cases es <;> simp at hxf <;> exact hp1_ne rfl
                      obtain ⟨p₂, hp2_mem, hp2_ne, hp2_lvl⟩ :=
                        eagerUP_reason_has_two_at_L (heq ▸ heager) hr hg he_lvl hL
                      have hp2_var : p₂.var ≠ e.entryLit.var := fun hv => by
                        dsimp [isUnitReason] at hunit; rw [hg] at hunit
                        simp only [Bool.and_eq_true, Bool.not_eq_true', memBool_eq_true_iff,
                          List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hunit
                        rcases hunit.2 p₂ hp2_mem with rfl | hpf
                        · exact hp2_ne rfl
                        · have := trailHasVar_of_falsifiedBy hpf; rw [hv, hunit.1.2] at this; cases this
                      have h1f : p₁ ∈ nextC.filter (fun lt => decide (trailVarLevel rest lt.var = L)) :=
                        List.mem_filter.mpr ⟨mem_resolveOnVar.mpr ⟨Or.inl hp1_mem, hp1_var⟩,
                          decide_eq_true (by rw [← trailVarLevel_cons_ne e rest hp1_var.symm]; exact hp1_lvl)⟩
                      have h2f : p₂ ∈ nextC.filter (fun lt => decide (trailVarLevel rest lt.var = L)) :=
                        List.mem_filter.mpr ⟨mem_resolveOnVar.mpr ⟨Or.inr hp2_mem, hp2_var⟩,
                          decide_eq_true (by rw [← trailVarLevel_cons_ne e rest hp2_var.symm]; exact hp2_lvl)⟩
                      have hp12 : p₁ = p₂ := by
                        rcases hf : nextC.filter (fun lt => decide (trailVarLevel rest lt.var = L)) with
                          _ | ⟨a, _ | ⟨b, c⟩⟩
                        · rw [hf] at h1f; cases h1f
                        · rw [hf, List.mem_singleton] at h1f h2f; exact h1f.trans h2f.symm
                        · rw [hf] at hle_1; simp at hle_1
                      subst hp12
                      exact ⟨p₁, hp1_mem, hp2_mem, fun he => hp1_var (by rw [he]),
                        fun he => hp1_var (by rw [he])⟩
                  simp only [Bool.false_eq_true, ↓reduceIte, hg]
                  refine ⟨hstep_valid, hsr_steps, hfin_eq, fun _ => ⟨e, rest, rfl, ?_, hlast_merge⟩⟩
                  intro q hq
                  rcases List.mem_cons.mp hq with rfl | htl <;> [exact hnin_next; exact hnin_rest q htl]
        · have hmb_false : memBool (litNeg e.entryLit) cur = false :=
            Bool.eq_false_iff.mpr fun hm => hneg (memBool_eq_true_iff.mp hm)
          simp only [hmb_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hno_v, hcf_rest⟩ := clause_falsifiedBy_tail_of_not_litNeg hcf hneg
          have hle_rest : ∀ lt ∈ cur, trailVarLevel rest lt.var ≤ L := fun lt hlt => by
            rw [← trailVarLevel_cons_ne e rest (hno_v lt hlt).symm]; exact hle lt hlt
          have hfilt_eq : cur.filter (fun lt => decide (trailVarLevel rest lt.var = L)) =
              cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)) := by
            have hgen : ∀ cs : Clause n, (∀ lt ∈ cs, lt.var ≠ e.entryLit.var) →
                cs.filter (fun lt => decide (trailVarLevel rest lt.var = L)) =
                cs.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)) := by
              intro cs hcs; induction cs with
              | nil => rfl
              | cons x xs ihx =>
                  dsimp only [List.filter]
                  rw [trailVarLevel_cons_ne e rest (hcs x List.mem_cons_self).symm,
                    ihx (fun z hz => hcs z (List.mem_cons_of_mem _ hz))]
            exact hgen cur hno_v
          have hih := ih (pref := pref ++ [e]) (cur := cur)
            (by rw [heq, List.append_assoc, List.singleton_append]) hnd hnt hcf_rest hle_rest
            (by rw [hfilt_eq]; exact hcnt)
          refine ⟨hih.1, hih.2.1, hih.2.2.1, fun _ => ?_⟩
          obtain ⟨_, _, _, _, hlast'⟩ := hih.2.2.2 (by rw [hfilt_eq]; exact hgt1)
          exact ⟨e, rest, rfl, extract1UIPInputDeriv_steps_no_var L hwf_suf hcf_rest, hlast'⟩

private theorem eagerUP_conflict_has_two_at_L {n : Nat} {db : List (Clause n)}
    {tr : List (TrailEntry n)} (heager : TrailEagerUPWF db tr) {c₀ : Clause n}
    (hc_mem : c₀ ∈ db) (hcf : Clause.falsifiedBy (trailAssign tr) c₀ = true)
    {L : Nat} (hL_eq : maxLitLevel tr (dedupLits c₀) = L) (hL : 0 < L) :
    1 < ((dedupLits c₀).filter (fun lt => decide (trailVarLevel tr lt.var = L))).length := by
  obtain ⟨u, hu_mem, hu_lvl0⟩ := exists_lit_at_maxLitLevel (hL_eq ▸ hL)
  have hu_lvl : trailVarLevel tr u.var = L := hL_eq ▸ hu_lvl0
  have hle_cur : L ≤ currentLevel tr := by
    obtain ⟨eu, heu, hul⟩ := mem_litNeg_of_falsifiedBy_trail (beq_iff_eq.mpr
      ((Clause.falsifiedBy_iff (trailAssign tr) c₀).mp hcf u (mem_dedupLits.mp hu_mem)))
    have := trailWF_le_currentLevel heager.1 eu heu
    have heul := trailVarLevel_of_mem heager.1 eu heu
    have hvar : eu.entryLit.var = u.var := by rw [hul]; rfl
    rw [← hu_lvl, ← hvar, heul]; exact this
  obtain ⟨p1, ed, rest1, heq1, hlvl1, hreas1, hlt1⟩ :=
    exists_decision_at_level heager.1 hL hle_cur
  have hquies : IsUPQuiescentAssign db (trailAssign rest1) := heager.2 p1 ed rest1 heq1 hreas1
  by_contra hle1
  have hcnt1 : ((dedupLits c₀).filter (fun lt => decide (trailVarLevel tr lt.var = L))).length ≤ 1 := by
    omega
  have hu_uniq : ∀ q ∈ c₀, trailVarLevel tr q.var = L → q = u := by
    intro q hq hql
    have hqm : q ∈ (dedupLits c₀).filter (fun lt => decide (trailVarLevel tr lt.var = L)) :=
      List.mem_filter.mpr ⟨mem_dedupLits.mpr hq, decide_eq_true hql⟩
    have hum : u ∈ (dedupLits c₀).filter (fun lt => decide (trailVarLevel tr lt.var = L)) :=
      List.mem_filter.mpr ⟨hu_mem, decide_eq_true hu_lvl⟩
    cases hf : (dedupLits c₀).filter (fun lt => decide (trailVarLevel tr lt.var = L)) with
    | nil => rw [hf] at hqm; cases hqm
    | cons a rs =>
        cases rs with
        | nil => rw [hf, List.mem_singleton] at hqm hum; exact hqm.trans hum.symm
        | cons _ _ => rw [hf] at hcnt1; simp at hcnt1
  have hu_none1 := trailAssign_rest_none_of_lvl heager.1 heq1 hlt1 hu_lvl
  have hother : ∀ q ∈ c₀, q ≠ u → q.falsifiedBy (trailAssign rest1) = true := by
    intro q hq hne
    have hqf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign tr) c₀).mp hcf q hq)
    have hle_q : trailVarLevel tr q.var ≤ L := by
      rw [← hL_eq]; exact trailVarLevel_le_maxLitLevel (mem_dedupLits.mpr hq)
    have hne_q : trailVarLevel tr q.var ≠ L := fun heql => hne (hu_uniq q hq heql)
    exact lit_falsifiedBy_rest_of_lt heager.1 heq1 hlvl1 hlt1 hqf (Nat.lt_of_le_of_ne hle_q hne_q)
  obtain ⟨p, hp_mem, hp_ne, hp_nf⟩ :=
    hquies.2 c₀ hc_mem u (mem_dedupLits.mp hu_mem) hu_none1
  rw [hother p hp_mem hp_ne] at hp_nf
  cases hp_nf

/-- **`Lemma 2.3` (`1UIP` is a merge):**
On any eager-UP well-formed trail `tr`, any conflict clause `c₀ ∈ db` falsified by `tr` at
level `L = maxLitLevel tr (dedupLits c₀) > 0` yields a valid strongly regular `InputDeriv`
starting at `c₀` whose last step is a merge (`LastIsMerge`) and whose derived `1UIP` clause is
`1`-empowering (`RELAdmissible db ι`) — hence `LREMLAdmissible db ι`. -/
theorem lemma_2_3_firstUIP_is_merge {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)}
    (heager : TrailEagerUPWF db tr) {c₀ : Clause n} (hc_mem : c₀ ∈ db)
    (hcf : Clause.falsifiedBy (trailAssign tr) c₀ = true)
    (hL : 0 < maxLitLevel tr (dedupLits c₀)) :
    let L := maxLitLevel tr (dedupLits c₀)
    let learned := (extract1UIPActions db L tr (dedupLits c₀)).2
    let raw := extract1UIPInputDeriv db L tr (dedupLits c₀)
    let ι : InputDeriv n := ⟨c₀, raw.steps⟩
    ι.ValidFrom db ∧ ι.IsStronglyRegular ∧ ι.LastIsMerge ∧ ι.final = learned ∧
    (∃ uipLit ∈ learned, IsOneEmpowering db learned uipLit) := by
  intro L learned raw ι
  have hnt_c0 := isNonTaut_of_falsifiedBy hcf
  have hnt_ded : IsNonTaut (dedupLits c₀) := fun ⟨l, hl1, hl2⟩ =>
    hnt_c0 ⟨l, mem_dedupLits.mp hl1, mem_dedupLits.mp hl2⟩
  have hded_f : Clause.falsifiedBy (trailAssign tr) (dedupLits c₀) = true :=
    (Clause.falsifiedBy_iff (trailAssign tr) (dedupLits c₀)).mpr fun l hl =>
      (Clause.falsifiedBy_iff (trailAssign tr) c₀).mp hcf l (mem_dedupLits.mp hl)
  have hgt1 := eagerUP_conflict_has_two_at_L heager hc_mem hcf rfl hL
  have hspec := extract1UIPInputDeriv_steps_valid_sr heager hL (pref := []) (suf := tr) rfl
    (nodup_dedupLits c₀) hnt_ded hded_f (fun _ hlt => trailVarLevel_le_maxLitLevel hlt) (by omega)
  obtain ⟨_, _, _, _, hlast'⟩ := hspec.2.2.2 hgt1
  have hvalid_c0 : inputStepsValid db c₀ raw.steps := by
    cases hst : raw.steps with
    | nil => trivial
    | cons s ss =>
        have hv := hspec.1; rw [hst] at hv
        refine ⟨hv.1, hv.2.1, ?_, hv.2.2.2.1, hv.2.2.2.2⟩
        rcases hv.2.2.1 with hL' | hR'
        · left; refine ⟨mem_dedupLits.mp hL'.1, hL'.2.1, fun l => ?_⟩
          rw [hL'.2.2 l]; simp only [mem_dedupLits]
        · right; refine ⟨hR'.1, mem_dedupLits.mp hR'.2.1, fun l => ?_⟩
          rw [hR'.2.2 l]; simp only [mem_dedupLits]
  have hlast_c0 : inputStepsLastIsMerge c₀ raw.steps := by
    cases hst : raw.steps with
    | nil =>
        dsimp only [InputDeriv.LastIsMerge] at hlast'; rw [hst] at hlast'; cases hlast'
    | cons s ss =>
        cases ss with
        | nil =>
            dsimp only [InputDeriv.LastIsMerge, inputStepsLastIsMerge] at hlast' ⊢
            rw [hst] at hlast'
            obtain ⟨l, hl1, hl2, h1, h2⟩ := hlast'
            exact ⟨l, mem_dedupLits.mp hl1, hl2, h1, h2⟩
        | cons s' ss' =>
            dsimp only [InputDeriv.LastIsMerge, inputStepsLastIsMerge] at hlast' ⊢
            rw [hst] at hlast'; exact hlast'
  have hfin_c0 : ι.final = learned := by
    cases hst : raw.steps with
    | nil =>
        dsimp only [InputDeriv.LastIsMerge] at hlast'; rw [hst] at hlast'; cases hlast'
    | cons s ss =>
        have hfe := hspec.2.2.1
        dsimp only [InputDeriv.final] at hfe ⊢
        rw [hst] at hfe ⊢
        cases hgl : (s :: ss).getLast? with
        | none => simp at hgl
        | some _ => rw [hgl] at hfe; exact hfe
  have hwalk := extract1UIPActions_valid heager.1 hL (pref := []) (suf := tr) rfl
    (nodup_dedupLits c₀) hded_f (fun _ hlt => trailVarLevel_le_maxLitLevel hlt) (by omega)
  have habs_learned : IsAbsorbed db learned := by
    intro ρ hq
    cases hcf_l : learned.falsifiedBy ρ with
    | false => rfl
    | true =>
        exfalso
        have habs_fin := inputStepsValid_preserves_isAbsorbed hvalid_c0
          (isAbsorbed_of_upAbsorbed (upAbsorbed_of_mem hc_mem))
        have hfin_raw : ((raw.steps.getLast?.map InputStep.conclusion).getD c₀) = learned := by
          rw [← hfin_c0]
          dsimp only [ι, InputDeriv.final]
          cases raw.steps.getLast? <;> rfl
        rw [hfin_raw] at habs_fin
        rw [habs_fin ρ hq] at hcf_l; cases hcf_l
  obtain ⟨uip, huip_m, huip_emp⟩ :=
    lemma_2_1_asserting_implies_oneEmpowering heager habs_learned hwalk.2
  exact ⟨⟨hc_mem, hnt_c0, hvalid_c0⟩, hspec.2.1, hlast_c0, hfin_c0, uip, huip_m, huip_emp⟩

/-- Extract a strongly regular `InputDeriv` deriving `[]` at decision level `0`. -/
def extractEmptyLevel0InputDeriv {n : Nat} (db : List (Clause n))
    (suf : List (TrailEntry n)) (cur : Clause n) : List (InputStep n) :=
  match suf with
  | [] => []
  | e :: rest =>
      if memBool (litNeg e.entryLit) cur then
        match e.reason? with
        | none => []
        | some rIdx =>
            match db[rIdx]? with
            | none => []
            | some rC =>
                let nextC := resolveOnVar cur rC e.entryLit.var
                ⟨rC, e.entryLit.var, nextC⟩ :: extractEmptyLevel0InputDeriv db rest nextC
      else
        extractEmptyLevel0InputDeriv db rest cur

private theorem extractEmptyLevel0InputDeriv_falsified {n : Nat} {db : List (Clause n)} :
    ∀ {suf : List (TrailEntry n)} {cur : Clause n},
      trailWF db suf = true →
      Clause.falsifiedBy (trailAssign suf) cur = true →
      ∀ q ∈ extractEmptyLevel0InputDeriv db suf cur,
        Clause.falsifiedBy (trailAssign suf) q.conclusion = true
  | [], _, _, _, q, hq => by simp [extractEmptyLevel0InputDeriv] at hq
  | e :: rest, cur, hwf, hcf, q, hq => by
      dsimp only [extractEmptyLevel0InputDeriv] at hq
      split_ifs at hq with hneg
      · cases hr : e.reason? with
        | none => simp only [hr] at hq; cases hq
        | some rIdx =>
            simp only [hr] at hq
            cases hg : db[rIdx]? with
            | none => simp only [hg] at hq; cases hq
            | some rC =>
                simp only [hg] at hq
                have hunit : isUnitReason db rest e.entryLit rIdx = true := by
                  simp only [trailWF, hr, Bool.and_eq_true] at hwf; exact hwf.1.2.2
                have hstep := resolveOnVar_step_valid hwf hcf hg hunit (memBool_eq_true_iff.mp hneg)
                rcases List.mem_cons.mp hq with rfl | htl
                · exact clause_falsifiedBy_cons hwf hstep.2.2
                · exact clause_falsifiedBy_cons hwf
                    (extractEmptyLevel0InputDeriv_falsified (trailWF_tail hwf) hstep.2.2 q htl)
      · have hnot : litNeg e.entryLit ∉ cur := fun hm =>
          absurd (memBool_eq_true_iff.mpr hm) hneg
        exact clause_falsifiedBy_cons hwf
          (extractEmptyLevel0InputDeriv_falsified (trailWF_tail hwf)
            (clause_falsifiedBy_tail_of_not_litNeg hcf hnot).2 q hq)

private theorem extractEmptyLevel0InputDeriv_valid_sr {n : Nat} {db : List (Clause n)}
    {tr : List (TrailEntry n)} (hwf_tr : trailWF db tr = true) :
    ∀ {pref suf : List (TrailEntry n)} {cur : Clause n},
      tr = pref ++ suf →
      cur.Nodup →
      IsNonTaut cur →
      Clause.falsifiedBy (trailAssign suf) cur = true →
      (∀ lt ∈ cur, trailVarLevel suf lt.var = 0) →
      let ss := extractEmptyLevel0InputDeriv db suf cur
      inputStepsValid db cur ss ∧
      inputStepsStronglyRegular ss ∧
      ((ss.getLast?.map InputStep.conclusion).getD cur) = [] := by
  intro pref suf
  induction suf generalizing pref with
  | nil =>
      intro cur _ _ _ hcf _
      have hnil := (Clause.falsifiedBy_emptyAssign_iff cur).mp hcf
      subst hnil; exact ⟨trivial, trivial, rfl⟩
  | cons e rest ih =>
      intro cur heq hnd hnt hcf hzero
      have hwf_suf : trailWF db (e :: rest) = true :=
        trailWF_append_suffix pref (e :: rest) (heq ▸ hwf_tr)
      dsimp only [extractEmptyLevel0InputDeriv]
      by_cases hneg : litNeg e.entryLit ∈ cur
      · have he_zero : e.level = 0 := by
          have hz := hzero (litNeg e.entryLit) hneg
          rwa [litNeg_var, trailVarLevel_cons_self] at hz
        cases hr : e.reason? with
        | none =>
            exfalso; simp only [trailWF, hr, Bool.and_eq_true, decide_eq_true_eq] at hwf_suf; omega
        | some rIdx =>
            have hunit : isUnitReason db rest e.entryLit rIdx = true := by
              simp only [trailWF, hr, Bool.and_eq_true] at hwf_suf; exact hwf_suf.1.2.2
            cases hg : db[rIdx]? with
            | none => dsimp [isUnitReason] at hunit; rw [hg] at hunit; cases hunit
            | some rC =>
                have hstep := resolveOnVar_step_valid hwf_suf hcf hg hunit hneg
                let nextC := resolveOnVar cur rC e.entryLit.var
                have hnt_rC := isNonTaut_of_isUnitReason hunit hg
                have hnt_next := isNonTaut_of_falsifiedBy hstep.2.2
                have hr_mem : e.entryLit ∈ rC := by
                  dsimp [isUnitReason] at hunit; rw [hg] at hunit
                  simp only [Bool.and_eq_true, memBool_eq_true_iff] at hunit; exact hunit.1.1
                have hres_exact := resolveOnVar_to_isExactResolveEither hnt hnt_rC hneg hr_mem
                have hzero_next : ∀ lt ∈ nextC, trailVarLevel rest lt.var = 0 := fun lt hlt => by
                  have hf := (Clause.falsifiedBy_iff (trailAssign rest) nextC).mp hstep.2.2 lt hlt
                  obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some hf
                  have hv' : e'.entryLit.var = lt.var := by rw [hl']
                  have he'l := trailVarLevel_of_mem (trailWF_tail hwf_suf) e' he'
                  have hc := trailWF_le_currentLevel hwf_suf e' (List.mem_cons_of_mem _ he')
                  dsimp only [currentLevel] at hc; rw [← hv', he'l]; omega
                have hih := ih (pref := pref ++ [e]) (cur := nextC)
                  (by rw [heq, List.append_assoc, List.singleton_append])
                  (nodup_resolveOnVar _ _ _) hnt_next hstep.2.2 hzero_next
                have hnin_next : VarNotInClause e.entryLit.var nextC := fun lt hlt hv =>
                  absurd hv (of_decide_eq_true (List.all_eq_true.mp hstep.2.1 lt hlt))
                have hnin_rest : ∀ q ∈ extractEmptyLevel0InputDeriv db rest nextC,
                    VarNotInClause e.entryLit.var q.conclusion := by
                  intro q hq lt hlt heqv
                  have hqf := extractEmptyLevel0InputDeriv_falsified (trailWF_tail hwf_suf) hstep.2.2 q hq
                  have hltf := beq_iff_eq.mpr
                    ((Clause.falsifiedBy_iff (trailAssign rest) q.conclusion).mp hqf lt hlt)
                  have hhas := trailHasVar_of_falsifiedBy hltf
                  have hnin : trailHasVar rest e.entryLit.var = false := by
                    simp only [trailWF, Bool.and_eq_true, Bool.not_eq_true'] at hwf_suf; exact hwf_suf.1.1
                  rw [heqv, hnin] at hhas; cases hhas
                simp only [memBool_eq_true_iff.mpr hneg, ↓reduceIte, hg]
                refine ⟨⟨List.mem_of_getElem? hg, hnt_rC, hres_exact, hnt_next, hih.1⟩,
                  ⟨hnin_next, hnin_rest, hih.2.1⟩, ?_⟩
                cases htail : extractEmptyLevel0InputDeriv db rest nextC with
                | nil => have h3 := hih.2.2; rw [htail] at h3; exact h3
                | cons s' ss' =>
                    have h3 := hih.2.2; rw [htail] at h3
                    rw [getLast?_map_getD_cons InputStep.conclusion ⟨rC, e.entryLit.var, nextC⟩
                      s' ss' cur nextC]
                    exact h3
      · have hmb_false : memBool (litNeg e.entryLit) cur = false := by
          cases hm : memBool (litNeg e.entryLit) cur with
          | false => rfl
          | true => exact absurd (memBool_eq_true_iff.mp hm) hneg
        simp only [hmb_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hno_v, hcf_rest⟩ := clause_falsifiedBy_tail_of_not_litNeg hcf hneg
        have hzero_rest : ∀ lt ∈ cur, trailVarLevel rest lt.var = 0 := fun lt hlt => by
          rw [← trailVarLevel_cons_ne e rest (hno_v lt hlt).symm]; exact hzero lt hlt
        exact ih (pref := pref ++ [e]) (cur := cur)
          (by rw [heq, List.append_assoc, List.singleton_append]) hnd hnt hcf_rest hzero_rest

/-- Predicate asserting that every reachable state along a CDCL step sequence maintains eager-UP
trail well-formedness (`TrailEagerUPWF st.db st.tr`). -/
def AlwaysEagerUPTrail {n : Nat} : CDCLState n → List (CDCLStep n) → Prop
  | _, [] => True
  | st, s :: ss => TrailEagerUPWF st.db st.tr ∧ AlwaysEagerUPTrail (s.apply st) ss

/-- Predicate asserting that decisions occur only at UP quiescence and every `.learn1UIP` step is
immediately followed by a `.restart` (matching `CDCLRestartsEquivDAGRes`). -/
def EagerUPRestartTrace {n : Nat} : CDCLState n → List (CDCLStep n) → Prop
  | _, [] => True
  | st, (.decide l) :: ss =>
      IsUPQuiescentAssign st.db (trailAssign st.tr) ∧
      EagerUPRestartTrace ((CDCLStep.decide l).apply st) ss
  | st, (.learn1UIP sIdx act lr aLvl bLvl) :: (.restart) :: ss =>
      EagerUPRestartTrace
        ((CDCLStep.restart).apply ((CDCLStep.learn1UIP sIdx act lr aLvl bLvl).apply st)) ss
  | _, (.learn1UIP _ _ _ _ _) :: _ => False
  | st, s :: ss => EagerUPRestartTrace (s.apply st) ss

/-- Predicate asserting that every conflict learning step in `steps` matches `firstUIPScheme`
(deriving its learned clause by `extract1UIPActions` or `extractEmptyLevel0Actions`). -/
def UsesFirstUIPLearning {n : Nat} : CDCLState n → List (CDCLStep n) → Prop
  | _, [] => True
  | st, s :: ss =>
      (match s with
       | .learn1UIP startIdx actions learned _ _ =>
           ∃ c₀, st.db[startIdx]? = some c₀ ∧
             0 < maxLitLevel st.tr (dedupLits c₀) ∧
             actions =
               (extract1UIPActions st.db (maxLitLevel st.tr (dedupLits c₀)) st.tr (dedupLits c₀)).1 ∧
             learned =
               (extract1UIPActions st.db (maxLitLevel st.tr (dedupLits c₀)) st.tr (dedupLits c₀)).2
       | .closeAtLevel0 startIdx actions =>
           ∃ c₀, st.db[startIdx]? = some c₀ ∧
             maxLitLevel st.tr (dedupLits c₀) = 0 ∧
             actions = (extractEmptyLevel0Actions st.db st.tr (dedupLits c₀)).1
       | _ => True) ∧
      UsesFirstUIPLearning (s.apply st) ss

private theorem extract1UIPInputDeriv_len_le {n : Nat} (db : List (Clause n)) (L : Nat) :
    ∀ (rf : List (TrailEntry n)) (cur : Clause n),
      (extract1UIPInputDeriv db L rf cur).steps.length ≤ rf.length
  | [], _ => Nat.le_refl 0
  | er :: rfs, cur => by
      dsimp only [extract1UIPInputDeriv, extract1UIPInputDeriv.go]
      split_ifs
      · exact Nat.zero_le _
      · cases hr : er.reason? with
        | none => exact Nat.zero_le _
        | some rI =>
            dsimp only
            cases db[rI]? with
            | none => dsimp only; exact Nat.zero_le _
            | some _ =>
                dsimp only
                simp only [List.length_cons]
                exact Nat.succ_le_succ (extract1UIPInputDeriv_len_le db L rfs _)
      · exact Nat.le_trans (extract1UIPInputDeriv_len_le db L rfs cur) (Nat.le_succ _)

private theorem extractEmptyLevel0InputDeriv_len_le {n : Nat} (db : List (Clause n)) :
    ∀ (rf : List (TrailEntry n)) (cur : Clause n),
      (extractEmptyLevel0InputDeriv db rf cur).length ≤ rf.length
  | [], _ => Nat.le_refl 0
  | er :: rfs, cur => by
      dsimp only [extractEmptyLevel0InputDeriv]
      split_ifs
      · cases hr : er.reason? with
        | none => exact Nat.zero_le _
        | some rI =>
            dsimp only
            cases db[rI]? with
            | none => dsimp only; exact Nat.zero_le _
            | some _ =>
                dsimp only
                simp only [List.length_cons]
                exact Nat.succ_le_succ (extractEmptyLevel0InputDeriv_len_le db rfs _)
      · exact Nat.le_trans (extractEmptyLevel0InputDeriv_len_le db rfs cur) (Nat.le_succ _)

private theorem trailEagerUPWF_nonlearn_step {n : Nat}
    {st : CDCLState n} {s : CDCLStep n}
    (heager : TrailEagerUPWF st.db st.tr) (hv : s.isValid st = true)
    (heag : match s with | .decide _ => IsUPQuiescentAssign st.db (trailAssign st.tr) | _ => True)
    (hnl : match s with
      | .learn1UIP _ _ _ _ _ => False
      | .closeAtLevel0 _ _ => False
      | _ => True) :
    TrailEagerUPWF (s.apply st).db (s.apply st).tr := by
  refine ⟨trailWF_step heager.1 hv, ?_⟩
  cases s with
  | decide l =>
      intro pref e rest heq hreas
      dsimp only [CDCLStep.apply] at heq
      cases pref with
      | nil => cases heq; exact heag
      | cons _ xs =>
          rw [List.cons_append] at heq
          injection heq with _ htail
          exact heager.2 xs e rest htail hreas
  | unitProp rIdx l =>
      intro pref e rest heq hreas
      dsimp only [CDCLStep.apply] at heq
      cases pref with
      | nil => cases heq; cases hreas
      | cons _ xs =>
          rw [List.cons_append] at heq
          injection heq with _ htail
          exact heager.2 xs e rest htail hreas
  | learn1UIP _ _ _ _ _ => cases hnl
  | closeAtLevel0 _ _ => cases hnl
  | restart =>
      intro pref e rest heq
      cases pref <;> cases heq

private theorem build_1uip_block {n : Nat} {st : CDCLState n}
    {startIdx : Nat} {learned : Clause n} {c₀ : Clause n}
    (heager : TrailEagerUPWF st.db st.tr) (hg : st.db[startIdx]? = some c₀)
    (hcf : Clause.falsifiedBy (trailAssign st.tr) c₀ = true)
    (hL : 0 < maxLitLevel st.tr (dedupLits c₀))
    (hlr : learned = (extract1UIPActions st.db (maxLitLevel st.tr (dedupLits c₀)) st.tr (dedupLits c₀)).2) :
    let ι : InputDeriv n :=
      ⟨c₀, (extract1UIPInputDeriv st.db (maxLitLevel st.tr (dedupLits c₀)) st.tr (dedupLits c₀)).steps⟩
    ι.ValidFrom st.db ∧ ι.IsStronglyRegular ∧ ι.LastIsMerge ∧ ι.final = learned ∧
    LREMLAdmissible st.db ι ∧ ι.len ≤ n := by
  intro ι
  have hlem := lemma_2_3_firstUIP_is_merge heager (List.mem_of_getElem? hg) hcf hL
  have hι_fin : ι.final = learned := hlr ▸ hlem.2.2.2.1
  have hι_emp : ∃ uip ∈ ι.final, IsOneEmpowering st.db ι.final uip := by
    rw [hι_fin]; exact hlr ▸ hlem.2.2.2.2
  have h1 := extract1UIPInputDeriv_len_le st.db (maxLitLevel st.tr (dedupLits c₀)) st.tr (dedupLits c₀)
  have h2 := trail_length_le_of_nodup (trailWF_nodup heager.1)
  have hlen : ι.len ≤ n := by dsimp only [ι, InputDeriv.len]; omega
  exact ⟨hlem.1, hlem.2.1, hlem.2.2.1, hι_fin, ⟨⟨hlem.2.1, hlem.2.2.1⟩, hι_emp⟩, hlen⟩

private theorem build_level0_block {n : Nat} {st : CDCLState n}
    {startIdx : Nat} {c₀ : Clause n}
    (heager : TrailEagerUPWF st.db st.tr) (hg : st.db[startIdx]? = some c₀)
    (hcf : Clause.falsifiedBy (trailAssign st.tr) c₀ = true)
    (hL0 : maxLitLevel st.tr (dedupLits c₀) = 0) :
    let ι0 : InputDeriv n := ⟨c₀, extractEmptyLevel0InputDeriv st.db st.tr (dedupLits c₀)⟩
    ι0.ValidFrom st.db ∧ ι0.IsStronglyRegular ∧ ι0.final = [] ∧ ι0.len ≤ n := by
  intro ι0
  have hnt_c0 := isNonTaut_of_falsifiedBy hcf
  have hnt_ded : IsNonTaut (dedupLits c₀) := fun ⟨l, hl1, hl2⟩ =>
    hnt_c0 ⟨l, mem_dedupLits.mp hl1, mem_dedupLits.mp hl2⟩
  have hded_f : Clause.falsifiedBy (trailAssign st.tr) (dedupLits c₀) = true :=
    (Clause.falsifiedBy_iff (trailAssign st.tr) (dedupLits c₀)).mpr fun l hl =>
      (Clause.falsifiedBy_iff (trailAssign st.tr) c₀).mp hcf l (mem_dedupLits.mp hl)
  have hzero : ∀ lt ∈ dedupLits c₀, trailVarLevel st.tr lt.var = 0 := fun lt hlt => by
    have := trailVarLevel_le_maxLitLevel (tr := st.tr) hlt; omega
  have hspec := extractEmptyLevel0InputDeriv_valid_sr heager.1 (pref := []) (suf := st.tr) rfl
    (nodup_dedupLits c₀) hnt_ded hded_f hzero
  let ss0 := extractEmptyLevel0InputDeriv st.db st.tr (dedupLits c₀)
  have hvalid0 : inputStepsValid st.db c₀ ss0 := by
    dsimp only [ss0]
    cases hst : extractEmptyLevel0InputDeriv st.db st.tr (dedupLits c₀) with
    | nil => trivial
    | cons s' ss' =>
        have hv0 := hspec.1; rw [hst] at hv0
        refine ⟨hv0.1, hv0.2.1, ?_, hv0.2.2.2.1, hv0.2.2.2.2⟩
        rcases hv0.2.2.1 with hL' | hR'
        · left; refine ⟨mem_dedupLits.mp hL'.1, hL'.2.1, fun l => ?_⟩
          rw [hL'.2.2 l]; simp [mem_dedupLits]
        · right; refine ⟨hR'.1, mem_dedupLits.mp hR'.2.1, fun l => ?_⟩
          rw [hR'.2.2 l]; simp [mem_dedupLits]
  have hfin0 : ι0.final = [] := by
    dsimp only [ι0, InputDeriv.final]
    cases hst : extractEmptyLevel0InputDeriv st.db st.tr (dedupLits c₀) with
    | nil =>
        have h3 := hspec.2.2; rw [hst] at h3
        dsimp only [Option.map, Option.getD] at h3
        cases hc0 : c₀ with
        | nil => rfl
        | cons x xs =>
            exfalso
            have h3' : dedupLits (x :: xs) = [] := by simpa [hc0] using h3
            have hx : x ∈ dedupLits (x :: xs) := mem_dedupLits.mpr List.mem_cons_self
            rw [h3'] at hx; cases hx
    | cons s' ss' =>
        have h3 := hspec.2.2; rw [hst] at h3
        cases hgl : (s' :: ss').getLast? with
        | none => simp at hgl
        | some _ => rw [hgl] at h3; exact h3
  have h1 := extractEmptyLevel0InputDeriv_len_le st.db st.tr (dedupLits c₀)
  have h2 := trail_length_le_of_nodup (trailWF_nodup heager.1)
  have hlen0 : ι0.len ≤ n := by dsimp only [ι0, InputDeriv.len]; omega
  exact ⟨⟨List.mem_of_getElem? hg, hnt_c0, hvalid0⟩, hspec.2.1, hfin0, hlen0⟩

private theorem lremlNilWitness {n : Nat} {st : CDCLState n} (href : [] ∈ (cdclExec st []).db) :
    ∃ bs : List (InputDeriv n), ∃ hne : bs ≠ [],
      inputStructBlocksValid LREMLAdmissible st.db bs ∧ (∀ ι ∈ bs, ι.IsStronglyRegular) ∧
      (bs.getLast hne).final = [] ∧
      (bs.map InputDeriv.len).sum ≤ ([] : List (CDCLStep n)).length * n :=
  ⟨[⟨[], []⟩], List.cons_ne_nil _ _, ⟨href, (fun ⟨_, hl, _⟩ => by cases hl), trivial⟩,
    fun _ hι => List.mem_singleton.mp hι ▸ trivial, rfl, Nat.zero_le _⟩

private theorem lreml_cons_learn1UIP {n : Nat} {st st' : CDCLState n} {k m : Nat}
    {startIdx : Nat} {learned c₀ : Clause n}
    (heager : TrailEagerUPWF st.db st.tr) (hg : st.db[startIdx]? = some c₀)
    (hcf : Clause.falsifiedBy (trailAssign st.tr) c₀ = true)
    (hL : 0 < maxLitLevel st.tr (dedupLits c₀))
    (hlr : learned =
      (extract1UIPActions st.db (maxLitLevel st.tr (dedupLits c₀)) st.tr (dedupLits c₀)).2)
    (hdb' : st'.db = st.db ++ [learned])
    (htail : ∃ bs : List (InputDeriv n), ∃ hne : bs ≠ [],
      inputStructBlocksValid LREMLAdmissible st'.db bs ∧ (∀ ι ∈ bs, ι.IsStronglyRegular) ∧
      (bs.getLast hne).final = [] ∧ (bs.map InputDeriv.len).sum ≤ k * n)
    (hkm : k + 1 ≤ m) :
    ∃ bs : List (InputDeriv n), ∃ hne : bs ≠ [],
      inputStructBlocksValid LREMLAdmissible st.db bs ∧ (∀ ι ∈ bs, ι.IsStronglyRegular) ∧
      (bs.getLast hne).final = [] ∧ (bs.map InputDeriv.len).sum ≤ m * n := by
  have hb := build_1uip_block heager hg hcf hL hlr
  let ι : InputDeriv n :=
    ⟨c₀, (extract1UIPInputDeriv st.db (maxLitLevel st.tr (dedupLits c₀))
      st.tr (dedupLits c₀)).steps⟩
  obtain ⟨bs, hne, hbsv, hsr, hfin, hlen⟩ := htail
  cases bs with
  | nil => exact absurd rfl hne
  | cons ι' rest =>
      have hbsv' : inputStructBlocksValid LREMLAdmissible (st.db ++ [ι.final]) (ι' :: rest) := by
        rw [hb.2.2.2.1, ← hdb']; exact hbsv
      refine ⟨ι :: ι' :: rest, List.cons_ne_nil _ _, ⟨hb.1, hb.2.2.2.2.1, hbsv'⟩, ?_, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hm <;> [exact hb.2.1; exact hsr x hm]
      · simpa [List.getLast_cons] using hfin
      · have hι_len : ι.len ≤ n := hb.2.2.2.2.2
        have hmul : (k + 1) * n ≤ m * n := Nat.mul_le_mul_right n hkm
        rw [Nat.succ_mul] at hmul
        simp only [List.map_cons, List.sum_cons, List.map_cons] at hlen ⊢
        omega

private theorem lreml_level0_block {n : Nat} {st : CDCLState n} {m : Nat}
    {startIdx : Nat} {c₀ : Clause n}
    (heager : TrailEagerUPWF st.db st.tr) (hg : st.db[startIdx]? = some c₀)
    (hcf : Clause.falsifiedBy (trailAssign st.tr) c₀ = true)
    (hL0 : maxLitLevel st.tr (dedupLits c₀) = 0)
    (hm : 1 ≤ m) :
    ∃ bs : List (InputDeriv n), ∃ hne : bs ≠ [],
      inputStructBlocksValid LREMLAdmissible st.db bs ∧ (∀ ι ∈ bs, ι.IsStronglyRegular) ∧
      (bs.getLast hne).final = [] ∧ (bs.map InputDeriv.len).sum ≤ m * n := by
  have hb0 := build_level0_block heager hg hcf hL0
  let ι0 : InputDeriv n := ⟨c₀, extractEmptyLevel0InputDeriv st.db st.tr (dedupLits c₀)⟩
  refine ⟨[ι0], List.cons_ne_nil _ _, hb0.1,
    fun x hx => List.mem_singleton.mp hx ▸ hb0.2.1, hb0.2.2.1, ?_⟩
  have hlen0 : ι0.len ≤ n := hb0.2.2.2
  have hmn : 1 * n ≤ m * n := Nat.mul_le_mul_right n hm
  simp only [List.map_singleton, List.sum_singleton]; omega

private theorem compile1UIP_alwaysEager_to_lreml {n : Nat} :
    ∀ (st : CDCLState n) (steps : List (CDCLStep n)),
      AlwaysEagerUPTrail st steps → cdclStepsValid st steps = true →
      UsesFirstUIPLearning st steps → [] ∈ (cdclExec st steps).db →
      ∃ bs : List (InputDeriv n), ∃ hne : bs ≠ [],
        inputStructBlocksValid LREMLAdmissible st.db bs ∧ (∀ ι ∈ bs, ι.IsStronglyRegular) ∧
        (bs.getLast hne).final = [] ∧ (bs.map InputDeriv.len).sum ≤ steps.length * n := by
  intro st steps
  induction steps generalizing st with
  | nil => intro _ _ _ href; exact lremlNilWitness href
  | cons s ss ih =>
      intro heag hv h1uip href
      simp only [cdclStepsValid, Bool.and_eq_true] at hv
      have heager := heag.1
      cases s with
      | decide _ | unitProp _ _ | restart =>
          obtain ⟨bs, hne, hbsv, hsr, hfin, hlen⟩ := ih _ heag.2 hv.2 h1uip.2 href
          exact ⟨bs, hne, hbsv, hsr, hfin, Nat.le_trans hlen (by simp [Nat.succ_mul])⟩
      | learn1UIP startIdx actions learned assertLvl bjLevel =>
          obtain ⟨c₀, hg, hL, _, hlr_eq⟩ := h1uip.1
          have hcf : Clause.falsifiedBy (trailAssign st.tr) c₀ = true := by
            dsimp [CDCLStep.isValid] at hv; rw [hg] at hv
            simp only [Bool.and_eq_true] at hv; exact hv.1.1.1
          exact lreml_cons_learn1UIP heager hg hcf hL hlr_eq rfl
            (ih _ heag.2 hv.2 h1uip.2 href) (Nat.le_refl _)
      | closeAtLevel0 startIdx _ =>
          obtain ⟨c₀, hg, hL0, _⟩ := h1uip.1
          have hcf : Clause.falsifiedBy (trailAssign st.tr) c₀ = true := by
            dsimp [CDCLStep.isValid] at hv; rw [hg] at hv
            simp only [Bool.and_eq_true] at hv; exact hv.1.1
          exact lreml_level0_block heager hg hcf hL0 (by simp)

private theorem compile1UIP_restartTrace_to_lreml {n : Nat} :
    ∀ (k : Nat) (st : CDCLState n) (steps : List (CDCLStep n)),
      steps.length ≤ k → TrailEagerUPWF st.db st.tr → EagerUPRestartTrace st steps →
      cdclStepsValid st steps = true → UsesFirstUIPLearning st steps →
      [] ∈ (cdclExec st steps).db →
      ∃ bs : List (InputDeriv n), ∃ hne : bs ≠ [],
        inputStructBlocksValid LREMLAdmissible st.db bs ∧ (∀ ι ∈ bs, ι.IsStronglyRegular) ∧
        (bs.getLast hne).final = [] ∧ (bs.map InputDeriv.len).sum ≤ steps.length * n
  | 0, st, [], _, _, _, _, _, href => lremlNilWitness href
  | 0, _, _ :: _, hk, _, _, _, _, _ => by cases hk
  | k + 1, st, [], _, _, _, _, _, href => lremlNilWitness href
  | k + 1, st, s :: ss, hk, heager, htr, hv, h1uip, href => by
      simp only [cdclStepsValid, Bool.and_eq_true] at hv
      cases s with
      | decide _ =>
          have heag' := trailEagerUPWF_nonlearn_step heager hv.1 htr.1 trivial
          obtain ⟨bs, hne, hbsv, hsr, hfin, hlen⟩ :=
            compile1UIP_restartTrace_to_lreml k _ ss
              (by simp at hk; omega) heag' htr.2 hv.2 h1uip.2 href
          exact ⟨bs, hne, hbsv, hsr, hfin, Nat.le_trans hlen (by simp [Nat.succ_mul])⟩
      | unitProp _ _ | restart =>
          have heag' := trailEagerUPWF_nonlearn_step heager hv.1 trivial trivial
          obtain ⟨bs, hne, hbsv, hsr, hfin, hlen⟩ :=
            compile1UIP_restartTrace_to_lreml k _ ss
              (by simp at hk; omega) heag' htr hv.2 h1uip.2 href
          exact ⟨bs, hne, hbsv, hsr, hfin, Nat.le_trans hlen (by simp [Nat.succ_mul])⟩
      | closeAtLevel0 startIdx _ =>
          obtain ⟨c₀, hg, hL0, _⟩ := h1uip.1
          have hcf : Clause.falsifiedBy (trailAssign st.tr) c₀ = true := by
            dsimp [CDCLStep.isValid] at hv; rw [hg] at hv
            simp only [Bool.and_eq_true] at hv; exact hv.1.1
          exact lreml_level0_block heager hg hcf hL0 (by simp)
      | learn1UIP startIdx actions learned assertLvl bjLevel =>
          cases ss with
          | nil => cases htr
          | cons s2 rest =>
              cases s2 with
              | decide _ | unitProp _ _ | learn1UIP _ _ _ _ _ | closeAtLevel0 _ _ => cases htr
              | restart =>
                  obtain ⟨c₀, hg, hL, _, hlr_eq⟩ := h1uip.1
                  have hcf : Clause.falsifiedBy (trailAssign st.tr) c₀ = true := by
                    dsimp [CDCLStep.isValid] at hv; rw [hg] at hv
                    simp only [Bool.and_eq_true] at hv; exact hv.1.1.1
                  simp only [cdclStepsValid, Bool.and_eq_true] at hv
                  have heag_rst : TrailEagerUPWF
                      ((CDCLStep.restart).apply ((CDCLStep.learn1UIP startIdx
                        actions learned assertLvl bjLevel).apply st)).db
                      ((CDCLStep.restart).apply ((CDCLStep.learn1UIP startIdx
                        actions learned assertLvl bjLevel).apply st)).tr :=
                    ⟨trailWF_step (trailWF_step heager.1 hv.1) hv.2.1,
                      fun p _ _ heq => by cases p <;> cases heq⟩
                  exact lreml_cons_learn1UIP heager hg hcf hL hlr_eq rfl
                    (compile1UIP_restartTrace_to_lreml k _ rest
                      (by simp at hk; omega) heag_rst htr hv.2.2 h1uip.2.2 href)
                    (by simp)

/-- **Eager-UP `1UIP` CDCL `→ LREML` Embedding (`AlwaysEagerUPTrail`):**
Any `CDCLRefutation cnf` whose decisions satisfy eager-UP quiescence along all reachable trails
and whose conflict learning uses `firstUIPScheme` compiles constructively into an
`LREMLRefutation cnf` of size at most `π.steps.length * n`. -/
theorem eagerUP_1UIP_cdcl_to_lreml {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf)
    (heag : AlwaysEagerUPTrail { db := cnf, tr := [] } π.steps)
    (h1uip : UsesFirstUIPLearning { db := cnf, tr := [] } π.steps) :
    ∃ π' : LREMLRefutation cnf, π'.deriv.size ≤ π.steps.length * n := by
  obtain ⟨bs, hne, hbsv, hsr, hfin, hlen⟩ :=
    compile1UIP_alwaysEager_to_lreml { db := cnf, tr := [] } π.steps heag π.valid h1uip π.refuted
  exact ⟨⟨⟨bs⟩, hne, hbsv, hsr, hfin⟩, hlen⟩

/-- **Restart-Based Eager-UP `1UIP` CDCL `→ LREML` Embedding:**
When decisions satisfy `IsUPQuiescentAssign` and each `.learn1UIP` is followed by `.restart`
(`EagerUPRestartTrace`), no backjump trail assumption is needed: `CDCLRefutation cnf` compiles
constructively into an `LREMLRefutation cnf` of size at most `π.steps.length * n`. -/
theorem eagerUP_restarts_1UIP_cdcl_to_lreml {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf)
    (heag : EagerUPRestartTrace { db := cnf, tr := [] } π.steps)
    (h1uip : UsesFirstUIPLearning { db := cnf, tr := [] } π.steps) :
    ∃ π' : LREMLRefutation cnf, π'.deriv.size ≤ π.steps.length * n := by
  have heag0 : TrailEagerUPWF cnf [] := ⟨rfl, fun pref _ _ heq => by cases pref <;> cases heq⟩
  obtain ⟨bs, hne, hbsv, hsr, hfin, hlen⟩ :=
    compile1UIP_restartTrace_to_lreml π.steps.length { db := cnf, tr := [] } π.steps
      (Nat.le_refl _) heag0 heag π.valid h1uip π.refuted
  exact ⟨⟨⟨bs⟩, hne, hbsv, hsr, hfin⟩, hlen⟩

/-! ## Section 4: Linear-Overhead Simulation of General DAG Resolution (`Section 4`, `[VLFK23-E2]`) -/

/-- **`[VLFK23-E2]` Tautology Counterexample to Unqualified `Lemma 4.3`:**
On `F = {¬x}`, `A = (y ∨ ¬y)`, `B = ⊥`: both `A ∨ x` and `B ∨ ¬x` are `UPAbsorbed` by `F`
(since `A ∨ x` is tautological and `B ∨ ¬x = (¬x) ∈ F`), yet **NO** valid `InputDeriv` from `F`
can derive any `C' ⊆ A ∨ B = (y ∨ ¬y)` (`IsNonTaut (A ++ B)` is essential). -/
theorem vlfk23_e2_tautology_counterexample :
    let F : CNF 2 := [[⟨0, false⟩]]
    let A : Clause 2 := [⟨1, true⟩, ⟨1, false⟩]
    let B : Clause 2 := []
    UPAbsorbed F (A ++ [⟨0, true⟩]) ∧
    UPAbsorbed F (B ++ [⟨0, false⟩]) ∧
    (¬ ∃ ι : InputDeriv 2, ι.ValidFrom F ∧ ClauseSubset ι.final (A ++ B)) := by
  intro F A B
  refine ⟨upAbsorbed_of_tautology (l₁ := ⟨1, true⟩) (l₂ := ⟨1, false⟩)
      (by simp [A]) (by simp [A]) rfl (by decide),
    upAbsorbed_of_mem (by simp [F, B]), fun ⟨ι, hiv, hsub⟩ => ?_⟩
  have hsteps_nil : ∀ {cur : Clause 2} {ss : List (InputStep 2)},
      cur = [⟨0, false⟩] → inputStepsValid F cur ss → ss = [] := by
    intro cur ss hcur hvs
    cases ss with
    | nil => rfl
    | cons s _ =>
        exfalso
        have hs : s.side = [⟨0, false⟩] := by simpa [F] using hvs.1
        dsimp only [inputStepsValid] at hvs; rw [hcur, hs] at hvs
        rcases hvs.2.2.1 with h | h <;> cases congrArg Lit.sign (List.mem_singleton.mp h.1)
  have htop : ι.top = [⟨0, false⟩] := by simpa [F] using hiv.1
  have hfin : ι.final = [⟨0, false⟩] := by simp [InputDeriv.final, hsteps_nil htop hiv.2.2, htop]
  have hmem := hsub ⟨0, false⟩ (by rw [hfin]; exact List.mem_cons_self)
  simp [A, B] at hmem

private theorem findUnitLitInAssign_some_local {n : Nat} {ρ : PartialAssign n} {c : Clause n} :
    ∀ {rem : Clause n} {lt : Lit n},
      (∀ p ∈ rem, p ∈ c) → findUnitLitInAssign? ρ c rem = some lt →
      lt ∈ c ∧ ρ lt.var = none ∧ ∀ p ∈ c, p ≠ lt → p.falsifiedBy ρ = true
  | [], _, _, h => by cases h
  | x :: xs, lt, hsub, h => by
      dsimp only [findUnitLitInAssign?] at h
      cases hxv : ρ x.var with
      | some _ =>
          rw [hxv] at h
          exact findUnitLitInAssign_some_local (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) h
      | none =>
          rw [hxv] at h
          cases hall : c.all (fun p => decide (p = x) || p.falsifiedBy ρ) with
          | true =>
              rw [hall] at h; cases h
              refine ⟨hsub x List.mem_cons_self, hxv, fun p hp hne => ?_⟩
              have hpx := (List.all_eq_true.mp hall) p hp
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hpx
              exact hpx.elim (fun heq => absurd heq hne) id
          | false =>
              rw [hall] at h
              exact findUnitLitInAssign_some_local (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) h

private theorem findUnitAssign_some_local {n : Nat} :
    ∀ {db : List (Clause n)} {ρ : PartialAssign n} {lt : Lit n},
      findUnitAssign? db ρ = some lt →
      ∃ c ∈ db, lt ∈ c ∧ ρ lt.var = none ∧ ∀ p ∈ c, p ≠ lt → p.falsifiedBy ρ = true
  | [], _, _, h => by cases h
  | c :: cs, ρ, lt, h => by
      dsimp only [findUnitAssign?] at h
      cases hf : findUnitLitInAssign? ρ c c with
      | some _ =>
          rw [hf] at h; cases h
          obtain ⟨h1, h2, h3⟩ := findUnitLitInAssign_some_local (fun _ hp => hp) hf
          exact ⟨c, List.mem_cons_self, h1, h2, h3⟩
      | none =>
          rw [hf] at h
          obtain ⟨d, hd, h1, h2, h3⟩ := findUnitAssign_some_local h
          exact ⟨d, List.mem_cons_of_mem _ hd, h1, h2, h3⟩

private theorem isNonTaut_of_nodup_vars {n : Nat} {ls : List (Lit n)}
    (hnd : (ls.map Lit.var).Nodup) : IsNonTaut ls := by
  intro ⟨l, hl1, hl2⟩
  induction ls with
  | nil => cases hl1
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp hl1 with rfl | h1 <;> rcases List.mem_cons.mp hl2 with h2 | h2
      · rcases l with ⟨_, s⟩; cases s <;> cases h2
      · exact hnd.1 ⟨litNeg l, h2, litNeg_var l⟩
      · exact hnd.1 ⟨l, h1, by rw [← h2]; exact (litNeg_var l).symm⟩
      · exact ih hnd.2 h1 h2

private theorem seedAssign_falsifies_mem {n : Nat} :
    ∀ {ls : List (Lit n)} {l : Lit n},
      (ls.map Lit.var).Nodup → l.falsifiedBy (seedAssign ls) = true → l ∈ ls
  | [], _, _, hf => by simp [Lit.falsifiedBy, seedAssign, emptyAssign] at hf
  | x :: xs, l, hnd, hf => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      dsimp only [Lit.falsifiedBy, seedAssign] at hf
      by_cases hv : l.var = x.var
      · rw [hv, assignSet_self] at hf
        rcases l with ⟨lv, ls'⟩; rcases x with ⟨xv, xs'⟩; dsimp only at hv; subst hv
        have heq : ls' = xs' := by cases ls' <;> cases xs' <;> simp at hf ⊢
        subst heq; exact List.mem_cons_self
      · rw [assignSet_ne _ hv] at hf
        exact List.mem_cons_of_mem _ (seedAssign_falsifies_mem hnd.2 hf)

private theorem nodup_vars_seedAssign_none {n : Nat} :
    ∀ {ls : List (Lit n)} {v : Fin n},
      seedAssign ls v = none → v ∉ ls.map Lit.var
  | [], _, _ => fun h => by cases h
  | x :: xs, v, hnone => fun hm => by
      dsimp only [seedAssign] at hnone
      by_cases hv : v = x.var
      · subst hv; rw [assignSet_self] at hnone; cases hnone
      · rw [assignSet_ne _ hv] at hnone
        rcases List.mem_map.mp hm with ⟨l, hl, hlv⟩
        rcases List.mem_cons.mp hl with rfl | hxs
        · exact hv hlv.symm
        · exact nodup_vars_seedAssign_none hnone (List.mem_map.mpr ⟨l, hxs, hlv⟩)

private theorem seedAssign_cons_litNeg {n : Nat} (ls : List (Lit n)) (lt : Lit n) :
    seedAssign (litNeg lt :: ls) = assignSet (seedAssign ls) lt.var lt.sign := by
  funext w; dsimp only [seedAssign, litNeg]; cases lt.sign <;> simp

private theorem length_le_n_of_nodup_vars {n : Nat} {ls : List (Lit n)}
    (hnd : (ls.map Lit.var).Nodup) : ls.length ≤ n := by
  have hle := nodup_length_le_of_subset (ls.map Lit.var) (List.finRange n) hnd
    (fun v _ => List.mem_finRange v)
  rwa [List.length_map, List.length_finRange] at hle

private theorem exactResolve_subset_curLits {n : Nat} {cL cR curLits : Clause n} {v : Fin n}
    (hL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ curLits)
    (hR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ curLits) :
    ClauseSubset (exactResolve cL cR v) curLits := by
  intro l hl; rw [mem_exactResolve] at hl
  rcases hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
  · exact (hL l h1).elim (fun h => absurd h hne) id
  · exact (hR l h2).elim (fun h => absurd h hne) id

private theorem isNonTaut_unitClause {n : Nat} {ρ : PartialAssign n} {c : Clause n} {lt : Lit n}
    (hnone : ρ lt.var = none) (hall : ∀ p ∈ c, p ≠ lt → p.falsifiedBy ρ = true) :
    IsNonTaut c := fun ⟨q, hq1, hq2⟩ => by
  by_cases h1 : q = lt
  · subst h1
    have hf2 := hall (litNeg q) hq2 (fun h => by rcases q with ⟨_, s⟩; cases s <;> cases h)
    dsimp only [Lit.falsifiedBy] at hf2; rw [litNeg_var, hnone] at hf2; cases hf2
  · by_cases h2 : litNeg q = lt
    · have hf1 := hall q hq1 h1; dsimp only [Lit.falsifiedBy] at hf1
      rw [← litNeg_var q, h2, hnone] at hf1; cases hf1
    · have hf1 := hall q hq1 h1; have hf2 := hall (litNeg q) hq2 h2
      dsimp only [Lit.falsifiedBy, litNeg] at hf1 hf2
      have hb1 := beq_iff_eq.mp hf1; have hb2 := beq_iff_eq.mp hf2
      rw [hb1] at hb2; cases qs : q.sign <;> simp [qs] at hb2

private theorem extractUPInputDeriv_base {n : Nat} {db : List (Clause n)}
    {curLits : List (Lit n)} (hnd : (curLits.map Lit.var).Nodup)
    (hconf : db.any (fun c => c.falsifiedBy (seedAssign curLits)) = true) :
    ∃ ι : InputDeriv n, ι.ValidFrom db ∧ ι.IsStronglyRegular ∧ ClauseSubset ι.final curLits ∧
      (∀ s ∈ ι.steps, s.pivot ∉ curLits.map Lit.var) ∧ ι.len ≤ n - curLits.length := by
  obtain ⟨c₀, hc₀, hcf⟩ := List.any_eq_true.mp hconf
  have hsub : ClauseSubset c₀ curLits := fun l hl =>
    seedAssign_falsifies_mem hnd
      (beq_iff_eq.mpr ((Clause.falsifiedBy_iff (seedAssign curLits) c₀).mp hcf l hl))
  exact ⟨⟨c₀, []⟩, ⟨hc₀, isNonTaut_of_falsifiedBy hcf, trivial⟩, trivial, hsub,
    (fun _ h => by cases h), Nat.zero_le _⟩

private theorem extractUPInputDeriv_aux {n : Nat} {db : List (Clause n)} :
    ∀ (fuel : Nat) (curLits : List (Lit n)),
      (curLits.map Lit.var).Nodup →
      upCloseAssign db fuel (seedAssign curLits) = none →
      ∃ ι : InputDeriv n,
        ι.ValidFrom db ∧ ι.IsStronglyRegular ∧ ClauseSubset ι.final curLits ∧
        (∀ s ∈ ι.steps, s.pivot ∉ curLits.map Lit.var) ∧ ι.len ≤ n - curLits.length
  | 0, curLits, hnd, hup => by
      dsimp only [upCloseAssign] at hup
      by_cases hconf : db.any (fun c => c.falsifiedBy (seedAssign curLits)) = true
      · exact extractUPInputDeriv_base hnd hconf
      · simp [Bool.eq_false_iff.mpr hconf] at hup
  | fuel + 1, curLits, hnd, hup => by
      dsimp only [upCloseAssign] at hup
      by_cases hconf : db.any (fun c => c.falsifiedBy (seedAssign curLits)) = true
      · exact extractUPInputDeriv_base hnd hconf
      · simp only [Bool.eq_false_iff.mpr hconf, Bool.false_eq_true, ↓reduceIte] at hup
        cases hfu : findUnitAssign? db (seedAssign curLits) with
        | none => rw [hfu] at hup; cases hup
        | some lt =>
            rw [hfu] at hup
            obtain ⟨cUnit, hcU, hltU, hnone, hall⟩ := findUnitAssign_some_local hfu
            have hnin : lt.var ∉ curLits.map Lit.var := nodup_vars_seedAssign_none hnone
            have hnd' : ((litNeg lt :: curLits).map Lit.var).Nodup := by
              rw [List.map_cons, litNeg_var]; exact List.nodup_cons.mpr ⟨hnin, hnd⟩
            have hlen' : (litNeg lt :: curLits).length ≤ n := length_le_n_of_nodup_vars hnd'
            have hup' : upCloseAssign db fuel (seedAssign (litNeg lt :: curLits)) = none := by
              rwa [seedAssign_cons_litNeg]
            obtain ⟨ι', hiv', hsr', hfin', hpivs', hlen_ι'⟩ :=
              extractUPInputDeriv_aux fuel (litNeg lt :: curLits) hnd' hup'
            have hnt_u := isNonTaut_unitClause hnone hall
            by_cases hmem_fin : litNeg lt ∈ ι'.final
            · have hcU_sub : ∀ p ∈ cUnit, p = lt ∨ p ∈ curLits := fun p hp =>
                if hpe : p = lt then Or.inl hpe
                else Or.inr (seedAssign_falsifies_mem hnd (hall p hp hpe))
              have hfin_sub : ∀ p ∈ ι'.final, p = litNeg lt ∨ p ∈ curLits := fun p hp =>
                (List.mem_cons.mp (hfin' p hp)).elim Or.inl Or.inr
              let nextC := if lt.sign then exactResolve cUnit ι'.final lt.var
                else exactResolve ι'.final cUnit lt.var
              have hres : IsExactResolveEither ι'.final cUnit lt.var nextC := by
                rcases lt with ⟨lv, ls⟩; cases ls
                · exact Or.inl (exactResolve_spec (by simpa [litNeg] using hmem_fin) hltU)
                · exact Or.inr (exactResolve_spec hltU (by simpa [litNeg] using hmem_fin))
              have hnext_sub : ClauseSubset nextC curLits := by
                rcases lt with ⟨lv, ls⟩; cases ls
                · exact exactResolve_subset_curLits hfin_sub hcU_sub
                · exact exactResolve_subset_curLits hcU_sub hfin_sub
              have hnt_next : IsNonTaut nextC := fun ⟨q, hq1, hq2⟩ =>
                isNonTaut_of_nodup_vars hnd ⟨q, hnext_sub q hq1, hnext_sub _ hq2⟩
              have hnin_next : VarNotInClause lt.var nextC := fun p hp heq =>
                hnin (List.mem_map.mpr ⟨p, hnext_sub p hp, heq⟩)
              let stepLast : InputStep n := ⟨cUnit, lt.var, nextC⟩
              have hfin_eq : ((ι'.steps.getLast?.map InputStep.conclusion).getD ι'.top) = ι'.final := by
                dsimp only [InputDeriv.final]; cases ι'.steps.getLast? <;> rfl
              have hsr_app : ∀ {ss : List (InputStep n)},
                  inputStepsStronglyRegular ss →
                  (∀ s ∈ ss, s.pivot ∉ (litNeg lt :: curLits).map Lit.var) →
                  inputStepsStronglyRegular (ss ++ [stepLast]) := by
                intro ss hsr_s hpivs_s
                induction ss with
                | nil => exact ⟨hnin_next, (fun _ h => by cases h), trivial⟩
                | cons q qs ihs =>
                    refine ⟨hsr_s.1, fun q' hq' => ?_,
                      ihs hsr_s.2.2 (fun z hz => hpivs_s z (List.mem_cons_of_mem _ hz))⟩
                    rcases List.mem_append.mp hq' with hqm | hqs
                    · exact hsr_s.2.1 q' hqm
                    · rw [List.mem_singleton.mp hqs]; intro p hp heq
                      exact hpivs_s q List.mem_cons_self
                        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hnext_sub p hp, heq⟩))
              have hpivs_app : ∀ s ∈ ι'.steps ++ [stepLast], s.pivot ∉ curLits.map Lit.var := by
                intro s hs; rcases List.mem_append.mp hs with hs' | hs'
                · exact fun hm => hpivs' s hs' (List.mem_cons_of_mem _ hm)
                · rw [List.mem_singleton.mp hs']; exact hnin
              have hfin_final : (⟨ι'.top, ι'.steps ++ [stepLast]⟩ : InputDeriv n).final = nextC := by
                dsimp only [InputDeriv.final]
                rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
              refine ⟨⟨ι'.top, ι'.steps ++ [stepLast]⟩,
                ⟨hiv'.1, hiv'.2.1, inputStepsValid_append hiv'.2.2
                  (hfin_eq ▸ ⟨hcU, hnt_u, hres, hnt_next, trivial⟩)⟩,
                hsr_app hsr' hpivs', hfin_final ▸ hnext_sub, hpivs_app, ?_⟩
              dsimp only [InputDeriv.len] at hlen_ι' ⊢
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen' hlen_ι' ⊢; omega
            · refine ⟨ι', hiv', hsr', fun l hl =>
                (List.mem_cons.mp (hfin' l hl)).elim (fun he => absurd (he ▸ hl) hmem_fin) id,
                fun s hs hm => hpivs' s hs (List.mem_cons_of_mem _ hm), ?_⟩
              dsimp only [InputDeriv.len] at hlen_ι' ⊢
              simp only [List.length_cons] at hlen' hlen_ι' ⊢; omega

/-- **`Observation 4.1` (`VLFK23`, Section 4):**
Any non-tautological clause `C` in the UP-absorption closure `IsAbsorbed db C` has a strongly
regular `InputDeriv` deriving some `C' ⊆ C` from `db` in at most `n` steps. -/
theorem observation_4_1_inputClosure_stronglyRegular {n : Nat} {db : List (Clause n)} {C : Clause n}
    (habs : IsAbsorbed db C) (hnt : IsNonTaut C) :
    ∃ ι : InputDeriv n,
      ι.ValidFrom db ∧ ι.IsStronglyRegular ∧ ClauseSubset ι.final C ∧ ι.len ≤ n := by
  have hnd := nodup_vars_dedupLits_of_isNonTaut hnt
  have hup := (isAbsorbed_iff_upClose_none hnd).mp habs
  obtain ⟨ι, hiv, hsr, hfin, _, hlen⟩ := extractUPInputDeriv_aux (n + 1) (dedupLits C) hnd hup
  exact ⟨ι, hiv, hsr, fun l hl => mem_dedupLits.mp (hfin l hl), Nat.le_trans hlen (Nat.sub_le _ _)⟩

/-- **`Lemma 4.3` (`[PD11]` inline, guarded against tautologies `[VLFK23-E2]`):**
If `db` `UPAbsorbed`-absorbs `A ∨ v` and `B ∨ ¬v` AND `IsNonTaut (A ++ B)`, then `db` yields a
strongly regular `InputDeriv` of some `C' ⊆ A ++ B` of length `≤ n`. -/
theorem lemma_4_3_absorbed_parents_inputDeriv {n : Nat} {db : List (Clause n)}
    {A B : Clause n} {v : Fin n}
    (hA : UPAbsorbed db (A ++ [⟨v, true⟩])) (hB : UPAbsorbed db (B ++ [⟨v, false⟩]))
    (hnt : IsNonTaut (A ++ B)) :
    ∃ ι : InputDeriv n,
      ι.ValidFrom db ∧ ι.IsStronglyRegular ∧ ClauseSubset ι.final (A ++ B) ∧ ι.len ≤ n :=
  observation_4_1_inputClosure_stronglyRegular
    (isAbsorbed_of_resolve hA hB (List.mem_append_right _ List.mem_cons_self)
      (List.mem_append_right _ List.mem_cons_self)
      (fun _ hl => (List.mem_append.mp hl).elim (fun h => Or.inr (List.mem_append_left _ h))
        (fun h => Or.inl (List.mem_singleton.mp h)))
      (fun _ hl => (List.mem_append.mp hl).elim (fun h => Or.inr (List.mem_append_right _ h))
        (fun h => Or.inl (List.mem_singleton.mp h))))
    hnt

private def inputStructBlocksAllValid {n : Nat} (P : List (Clause n) → InputDeriv n → Prop) :
    List (Clause n) → List (InputDeriv n) → Prop
  | _, [] => True
  | db, ι :: bs => ι.ValidFrom db ∧ P db ι ∧ inputStructBlocksAllValid P (db ++ [ι.final]) bs

private theorem inputStructBlocksAllValid_append {n : Nat}
    {P : List (Clause n) → InputDeriv n → Prop} :
    ∀ {db : List (Clause n)} {bs₁ bs₂ : List (InputDeriv n)},
      bs₂ ≠ [] → inputStructBlocksAllValid P db bs₁ →
      inputStructBlocksValid P (execBlocksDB db bs₁) bs₂ →
      inputStructBlocksValid P db (bs₁ ++ bs₂)
  | _, [], bs₂, _, _, h2 => h2
  | _, _ :: [], bs₂, hne, h1, h2 => by
      cases bs₂ with
      | nil => exact absurd rfl hne
      | cons _ _ => exact ⟨h1.1, h1.2.1, h2⟩
  | _, _ :: b1 :: bs₁, bs₂, hne, h1, h2 =>
      ⟨h1.1, h1.2.1, inputStructBlocksAllValid_append hne h1.2.2 h2⟩

private theorem splitFirstNonUPAbsorbed_aux {n : Nat} :
    ∀ (db : List (Clause n)) (cur : Clause n) (ss : List (InputStep n)),
      UPAbsorbed db cur → IsNonTaut cur →
      inputStepsValid db cur ss → inputStepsStronglyRegular ss →
      ¬ UPAbsorbed db ((ss.getLast?.map InputStep.conclusion).getD cur) →
      ∃ pre tail : List (InputStep n),
        pre ++ tail = ss ∧ pre ≠ [] ∧
        let mid := (pre.getLast?.map InputStep.conclusion).getD cur
        inputStepsValid db cur pre ∧ inputStepsLastIsMerge cur pre ∧
        inputStepsStronglyRegular pre ∧
        IsAbsorbed db mid ∧ ¬ UPAbsorbed db mid ∧ IsNonTaut mid ∧
        inputStepsValid db mid tail ∧ inputStepsStronglyRegular tail ∧
        ((tail.getLast?.map InputStep.conclusion).getD mid) =
          ((ss.getLast?.map InputStep.conclusion).getD cur)
  | _, _, [], hup, _, _, _, hnot => absurd hup hnot
  | db, cur, s :: ss, hup, hnt, hv, hsr, hnot => by
      by_cases hup_s : UPAbsorbed db s.conclusion
      · have hnot' : ¬ UPAbsorbed db ((ss.getLast?.map InputStep.conclusion).getD s.conclusion) := by
          cases ss with
          | nil => exact absurd hup_s hnot
          | cons a as => rwa [← getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]
        obtain ⟨pre', tail, happ, hne, hv', hlm', hsr', habs, hnot', hntm, hvt, hsrt, hfin⟩ :=
          splitFirstNonUPAbsorbed_aux db s.conclusion ss hup_s hv.2.2.2.1 hv.2.2.2.2 hsr.2.2 hnot'
        have hmid_eq : ((s :: pre').getLast?.map InputStep.conclusion).getD cur =
            (pre'.getLast?.map InputStep.conclusion).getD s.conclusion := by
          cases hpe : pre' with
          | nil => exact absurd hpe hne
          | cons a as => exact getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion
        have hmem_sub : ∀ q ∈ pre', q ∈ ss := fun q hq => happ ▸ List.mem_append_left _ hq
        refine ⟨s :: pre', tail, by rw [← happ]; rfl, List.cons_ne_nil _ _,
          ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv'⟩, ?_,
          ⟨hsr.1, fun q hq => hsr.2.1 q (hmem_sub q hq), hsr'⟩,
          hmid_eq ▸ habs, hmid_eq ▸ hnot', hmid_eq ▸ hntm, hmid_eq ▸ hvt, hsrt, ?_⟩
        · cases hpe : pre' with
          | nil => exact absurd hpe hne
          | cons a as => dsimp only [inputStepsLastIsMerge]; rw [← hpe]; exact hlm'
        · rw [hmid_eq, hfin]
          cases ss with
          | nil => exact absurd (List.append_eq_nil_iff.mp happ).1 hne
          | cons a as => exact (getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion).symm
      · have habs_s : IsAbsorbed db s.conclusion :=
          inputStepsValid_preserves_isAbsorbed (cur := cur) (ss := [s])
            ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, trivial⟩ hup.1
        obtain ⟨lt, hlt_m, hemp⟩ : ∃ lt ∈ s.conclusion, IsOneEmpowering db s.conclusion lt := by
          by_contra hno
          exact hup_s (upAbsorbed_iff_absorbed_and_not_empowering.mpr
            ⟨habs_s, fun l hl h1e => hno ⟨l, hl, h1e⟩⟩)
        have hmerge := lemma_2_2_empowering_resolvent_is_merge_either hnt hv.2.1 hup
          (upAbsorbed_of_mem hv.1) hv.2.2.1 hemp
        refine ⟨[s], ss, rfl, List.cons_ne_nil _ _,
          ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, trivial⟩, hmerge,
          ⟨hsr.1, (fun _ h => by cases h), trivial⟩, habs_s, hup_s, hv.2.2.2.1, hv.2.2.2.2,
          hsr.2.2, ?_⟩
        cases ss with
        | nil => rfl
        | cons a as => exact (getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion).symm

private theorem isAbsorbed_of_upAbsorbed_parents {n : Nat} {db : List (Clause n)} {v : Fin n}
    {cL cR c A B : Clause n} (hA : UPAbsorbed db A) (hB : UPAbsorbed db B)
    (hAf : ClauseSubset A cL) (hBf : ClauseSubset B cR)
    (hsL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c) (hsR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) :
    IsAbsorbed db c := by
  by_cases hpA : (⟨v, true⟩ : Lit n) ∈ A
  · by_cases hpB : (⟨v, false⟩ : Lit n) ∈ B
    · exact isAbsorbed_of_resolve hA hB hpA hpB
        (fun l hl => hsL l (hAf l hl)) (fun l hl => hsR l (hBf l hl))
    · intro ρ hq; cases hcf : c.falsifiedBy ρ with
      | false => rfl
      | true =>
          exfalso
          have hBf_f : B.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ B).mpr fun l hl =>
            (Clause.falsifiedBy_iff ρ c).mp hcf l
              ((hsR l (hBf l hl)).elim (fun he => absurd (he ▸ hl) hpB) id)
          rw [hB.1 ρ hq] at hBf_f; cases hBf_f
  · intro ρ hq; cases hcf : c.falsifiedBy ρ with
    | false => rfl
    | true =>
        exfalso
        have hAf_f : A.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ A).mpr fun l hl =>
          (Clause.falsifiedBy_iff ρ c).mp hcf l
            ((hsL l (hAf l hl)).elim (fun he => absurd (he ▸ hl) hpA) id)
        rw [hA.1 ρ hq] at hAf_f; cases hAf_f

private theorem stepFirstNonUPAbsorbed {n : Nat} {db : List (Clause n)} (ι : InputDeriv n)
    (hiv : ι.ValidFrom db) (hsr : ι.IsStronglyRegular) (hnot : ¬ UPAbsorbed db ι.final) :
    ∃ ι₁ ι₂ : InputDeriv n, 1 ≤ ι₁.len ∧ ι₁.len + ι₂.len = ι.len ∧
      ι₁.ValidFrom db ∧ ι₁.IsStronglyRegular ∧ LREMLAdmissible db ι₁ ∧
      ι₂.ValidFrom (db ++ [ι₁.final]) ∧ ι₂.IsStronglyRegular ∧ ι₂.final = ι.final := by
  have hnot' : ¬ UPAbsorbed db ((ι.steps.getLast?.map InputStep.conclusion).getD ι.top) := by
    dsimp only [InputDeriv.final] at hnot
    cases hgl : ι.steps.getLast? with
    | none => rw [hgl] at hnot; exact hnot
    | some _ => rw [hgl] at hnot; exact hnot
  obtain ⟨pre, tail, happ, hne, hv_p, hlm_p, hsr_p, habs_m, hnot_m, hnt_m, hv_t, hsr_t, hfin_t⟩ :=
    splitFirstNonUPAbsorbed_aux db ι.top ι.steps (upAbsorbed_of_mem hiv.1) hiv.2.1 hiv.2.2 hsr hnot'
  let ι₁ : InputDeriv n := ⟨ι.top, pre⟩
  let ι₂ : InputDeriv n := ⟨ι₁.final, tail⟩
  have hι1_fin : ι₁.final = (pre.getLast?.map InputStep.conclusion).getD ι.top := by
    dsimp only [ι₁, InputDeriv.final]; cases pre.getLast? <;> rfl
  obtain ⟨lt, hlt_m, hemp⟩ : ∃ lt ∈ ι₁.final, IsOneEmpowering db ι₁.final lt := by
    by_contra hno
    exact hnot_m (upAbsorbed_iff_absorbed_and_not_empowering.mpr
      ⟨habs_m, fun l hl h1e => hno ⟨l, hι1_fin ▸ hl, hι1_fin ▸ h1e⟩⟩)
  have hι2_fin : ι₂.final = ι.final := by
    have h1 : ι₂.final = (tail.getLast?.map InputStep.conclusion).getD ι₁.final := by
      dsimp only [ι₂, InputDeriv.final]; cases tail.getLast? <;> rfl
    rw [h1, hι1_fin, hfin_t]
    dsimp only [InputDeriv.final]; cases ι.steps.getLast? <;> rfl
  have hdb' : ∀ x ∈ db, x ∈ db ++ [ι₁.final] := fun _ hx => List.mem_append_left _ hx
  exact ⟨ι₁, ι₂, List.length_pos_of_ne_nil hne,
    by dsimp only [ι₁, ι₂, InputDeriv.len]; rw [← happ, List.length_append],
    ⟨hiv.1, hiv.2.1, hv_p⟩, hsr_p, ⟨⟨hsr_p, hlm_p⟩, lt, hlt_m, hemp⟩,
    ⟨List.mem_append_right _ List.mem_cons_self, (by dsimp only [ι₂]; rw [hι1_fin]; exact hnt_m),
      inputStepsValid_mono hdb' (by dsimp only [ι₂]; rw [hι1_fin]; exact hv_t)⟩,
    hsr_t, hι2_fin⟩

private theorem compilePairToLREML {n : Nat} :
    ∀ (k : Nat) (db : List (Clause n)) (v : Fin n) (cL cR c : Clause n)
      (ιL ιR : InputDeriv n),
      ιL.len + ιR.len ≤ k → ¬ IsAbsorbed db c →
      (⟨v, true⟩ : Lit n) ∈ cL → (⟨v, false⟩ : Lit n) ∈ cR →
      (∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c) → (∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) →
      ιL.ValidFrom db → ιL.IsStronglyRegular → ClauseSubset ιL.final cL →
      ιR.ValidFrom db → ιR.IsStronglyRegular → ClauseSubset ιR.final cR →
      ∃ bs : List (InputDeriv n),
        inputStructBlocksAllValid LREMLAdmissible db bs ∧
        (∀ ι ∈ bs, ι.IsStronglyRegular) ∧
        (bs.map InputDeriv.len).sum ≤ ιL.len + ιR.len ∧
        IsAbsorbed (execBlocksDB db bs) c
  | 0, db, v, cL, cR, c, ιL, ιR, hk, hnot, _, _, hsL, hsR, hLv, _, hLf, hRv, _, hRf => by
      dsimp only [InputDeriv.len] at hk
      have hL_fin : ιL.final ∈ db := by
        have h0 : ιL.steps = [] := List.length_eq_zero_iff.mp (by omega)
        simp [InputDeriv.final, h0, hLv.1]
      have hR_fin : ιR.final ∈ db := by
        have h0 : ιR.steps = [] := List.length_eq_zero_iff.mp (by omega)
        simp [InputDeriv.final, h0, hRv.1]
      exact absurd (isAbsorbed_of_upAbsorbed_parents
        (upAbsorbed_of_mem hL_fin) (upAbsorbed_of_mem hR_fin) hLf hRf hsL hsR) hnot
  | k + 1, db, v, cL, cR, c, ιL, ιR, hk, hnot, h1p, h2n, hsL, hsR, hLv, hLsr, hLf, hRv, hRsr, hRf => by
      by_cases hupL : UPAbsorbed db ιL.final
      · by_cases hupR : UPAbsorbed db ιR.final
        · exact absurd (isAbsorbed_of_upAbsorbed_parents hupL hupR hLf hRf hsL hsR) hnot
        · obtain ⟨ι₁, ι₂, hge1, hsum, h1v, h1sr, h1adm, h2v, h2sr, h2fin⟩ :=
            stepFirstNonUPAbsorbed ιR hRv hRsr hupR
          let db' := db ++ [ι₁.final]
          have hdb' : ∀ x ∈ db, x ∈ db' := fun _ hx => List.mem_append_left _ hx
          by_cases hnow : IsAbsorbed db' c
          · refine ⟨[ι₁], ⟨h1v, h1adm, trivial⟩,
              fun x hx => List.mem_singleton.mp hx ▸ h1sr, by simp; omega, hnow⟩
          · obtain ⟨bs', hbsv', hsr', hlen', habs'⟩ :=
              compilePairToLREML k db' v cL cR c ιL ι₂ (by omega) hnow h1p h2n hsL hsR
                (inputDeriv_validFrom_mono hdb' hLv) hLsr hLf h2v h2sr (h2fin ▸ hRf)
            refine ⟨ι₁ :: bs', ⟨h1v, h1adm, hbsv'⟩,
              fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ h1sr) (hsr' x), ?_, habs'⟩
            simp only [List.map_cons, List.sum_cons]; omega
      · obtain ⟨ι₁, ι₂, hge1, hsum, h1v, h1sr, h1adm, h2v, h2sr, h2fin⟩ :=
          stepFirstNonUPAbsorbed ιL hLv hLsr hupL
        let db' := db ++ [ι₁.final]
        have hdb' : ∀ x ∈ db, x ∈ db' := fun _ hx => List.mem_append_left _ hx
        by_cases hnow : IsAbsorbed db' c
        · refine ⟨[ι₁], ⟨h1v, h1adm, trivial⟩,
            fun x hx => List.mem_singleton.mp hx ▸ h1sr, by simp; omega, hnow⟩
        · obtain ⟨bs', hbsv', hsr', hlen', habs'⟩ :=
            compilePairToLREML k db' v cL cR c ι₂ ιR (by omega) hnow h1p h2n hsL hsR
              h2v h2sr (h2fin ▸ hLf) (inputDeriv_validFrom_mono hdb' hRv) hRsr hRf
          refine ⟨ι₁ :: bs', ⟨h1v, h1adm, hbsv'⟩,
            fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ h1sr) (hsr' x), ?_, habs'⟩
          simp only [List.map_cons, List.sum_cons]; omega

private theorem isNonTaut_resolve_parent {n : Nat} {db : List (Clause n)} {pivLt : Lit n}
    {P1 P2 c : Clause n} (hprevP2 : IsAbsorbed db P2) (hc_abs : ¬ IsAbsorbed db c)
    (hnt_c : IsNonTaut c) (hs1 : ∀ l ∈ P1, l = pivLt ∨ l ∈ c)
    (hs2 : ∀ l ∈ P2, l = litNeg pivLt ∨ l ∈ c) : IsNonTaut P1 := by
  intro ⟨l, hl1, hl2⟩
  have killViaP2 : litNeg pivLt ∈ c → False := fun hpc =>
    hc_abs fun ρ hq => by
      cases hf : Clause.falsifiedBy ρ c with
      | false => rfl
      | true =>
          exfalso
          have hf2 : Clause.falsifiedBy ρ P2 = true := (Clause.falsifiedBy_iff ρ P2).mpr
            fun p hp => (Clause.falsifiedBy_iff ρ c).mp hf p ((hs2 p hp).elim (fun h => h ▸ hpc) id)
          rw [hprevP2 ρ hq] at hf2; cases hf2
  rcases hs1 l hl1 with rfl | h1c
  · exact killViaP2 ((hs1 (litNeg l) hl2).elim
      (fun h => by rcases l with ⟨_, s⟩; cases s <;> cases h) id)
  · rcases hs1 (litNeg l) hl2 with he | h2c
    · exact killViaP2 (by rw [← he, litNeg_litNeg]; exact h1c)
    · exact hnt_c ⟨l, h1c, h2c⟩

private theorem compileDAGStepsToLREML {n : Nat} {cnf : CNF n} :
    ∀ (db prev : List (Clause n)) (steps : List (DAGResStep n)),
      (∀ c ∈ cnf, c ∈ db) → (∀ c ∈ prev, IsAbsorbed db c) →
      dagStepsValid cnf prev steps = true → (hne : steps ≠ []) →
      (steps.getLast hne).clause = [] →
      ∃ bs : List (InputDeriv n), ∃ hne_bs : bs ≠ [],
        inputStructBlocksValid LREMLAdmissible db bs ∧ (∀ ι ∈ bs, ι.IsStronglyRegular) ∧
        (bs.getLast hne_bs).final = [] ∧ (bs.map InputDeriv.len).sum ≤ 2 * n * steps.length + n
  | _, _, [], _, _, _, hne, _ => absurd rfl hne
  | db, prev, s :: ss, hcnf, hprev, hv, _, hlast => by
      dsimp only [dagStepsValid] at hv
      simp only [Bool.and_eq_true] at hv
      obtain ⟨hs_v, hss_v⟩ := hv
      let nextPrev := prev ++ [s.clause]
      have handleTail : ∀ (db' : List (Clause n)) (bs_step : List (InputDeriv n)),
          db' = execBlocksDB db bs_step →
          inputStructBlocksAllValid LREMLAdmissible db bs_step →
          (∀ ι ∈ bs_step, ι.IsStronglyRegular) →
          (bs_step.map InputDeriv.len).sum ≤ 2 * n → IsAbsorbed db' s.clause →
          ∃ bs : List (InputDeriv n), ∃ hne_bs : bs ≠ [],
            inputStructBlocksValid LREMLAdmissible db bs ∧ (∀ ι ∈ bs, ι.IsStronglyRegular) ∧
            (bs.getLast hne_bs).final = [] ∧
            (bs.map InputDeriv.len).sum ≤ 2 * n * (s :: ss).length + n := by
        intro db' bs_step hdb' hbs_v hbs_sr hbs_len hc_abs
        have hsub_db : ∀ x ∈ db, x ∈ db' := fun x hx =>
          hdb' ▸ mem_execBlocksDB_of_mem bs_step hx
        have hprev' : ∀ c ∈ nextPrev, IsAbsorbed db' c := fun c hc =>
          (List.mem_append.mp hc).elim (fun hm => isAbsorbed_mono hsub_db (hprev c hm))
            (fun hm => List.mem_singleton.mp hm ▸ hc_abs)
        cases ss with
        | nil =>
            have hnil_abs : IsAbsorbed db' [] := hlast ▸ hc_abs
            obtain ⟨ιNil, hnv, hnsr, hnfin, hnlen⟩ :=
              observation_4_1_inputClosure_stronglyRegular hnil_abs (fun ⟨_, h, _⟩ => by cases h)
            have hnil_fin : ιNil.final = [] := by
              cases hf : ιNil.final with
              | nil => rfl
              | cons l _ => have := hnfin l (hf ▸ List.mem_cons_self); cases this
            refine ⟨bs_step ++ [ιNil], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
              inputStructBlocksAllValid_append (List.cons_ne_nil _ _) hbs_v (hdb' ▸ hnv),
              fun ι hι => (List.mem_append.mp hι).elim (hbs_sr ι) (fun h => List.mem_singleton.mp h ▸ hnsr),
              by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hnil_fin, ?_⟩
            simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              List.length_cons, List.length_nil]
            omega
        | cons s2 ss2 =>
            rw [List.getLast_cons (List.cons_ne_nil s2 ss2)] at hlast
            obtain ⟨bs', hne', hbsv', hsr', hfin', hlen'⟩ :=
              compileDAGStepsToLREML db' nextPrev (s2 :: ss2)
                (fun c hc => hsub_db c (hcnf c hc)) hprev' hss_v (List.cons_ne_nil _ _) hlast
            refine ⟨bs_step ++ bs', List.append_ne_nil_of_right_ne_nil _ hne',
              inputStructBlocksAllValid_append hne' hbs_v (hdb' ▸ hbsv'),
              fun ι hι => (List.mem_append.mp hι).elim (hbs_sr ι) (hsr' ι),
              by rw [List.getLast_append_of_ne_nil _ hne']; exact hfin', ?_⟩
            simp only [List.map_append, List.sum_append, List.length_cons, Nat.mul_succ] at hlen' ⊢
            omega
      cases s with
      | axiomClause c =>
          exact handleTail db [] rfl trivial (fun _ h => by cases h) (Nat.zero_le _)
            (upAbsorbed_of_mem (hcnf c (of_decide_eq_true hs_v))).1
      | weaken idx c =>
          dsimp only [DAGResStep.isValid] at hs_v
          cases hg : prev[idx]? with
          | none => rw [hg] at hs_v; cases hs_v
          | some c₀ =>
              rw [hg] at hs_v
              have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
                of_decide_eq_true (List.all_eq_true.mp hs_v l hl)
              have hc_abs : IsAbsorbed db c := fun ρ hq => by
                cases hcf : Clause.falsifiedBy ρ c with
                | false => rfl
                | true =>
                    exfalso
                    have hcf0 : Clause.falsifiedBy ρ c₀ = true := (Clause.falsifiedBy_iff ρ c₀).mpr
                      fun l hl => (Clause.falsifiedBy_iff ρ c).mp hcf l (hsub l hl)
                    rw [hprev c₀ (List.mem_of_getElem? hg) ρ hq] at hcf0; cases hcf0
              exact handleTail db [] rfl trivial (fun _ h => by cases h) (Nat.zero_le _) hc_abs
      | resolve v iL iR c =>
          by_cases hc_abs : IsAbsorbed db c
          · exact handleTail db [] rfl trivial (fun _ h => by cases h) (Nat.zero_le _) hc_abs
          · dsimp only [DAGResStep.isValid] at hs_v
            cases hL : prev[iL]? with
            | none => rw [hL] at hs_v; cases hs_v
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hs_v; cases hs_v
                | some cR =>
                    rw [hL, hR] at hs_v
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hs_v
                    obtain ⟨⟨⟨h1p, h2n⟩, hsL⟩, hsR⟩ := hs_v
                    have hnt_c : IsNonTaut c := fun ⟨l, hl1, hl2⟩ =>
                      hc_abs (upAbsorbed_of_tautology hl1 hl2 (litNeg_var l)
                        (fun h => by rcases l with ⟨_, ls⟩; cases ls <;> cases h)).1
                    have hnt_L := isNonTaut_resolve_parent (pivLt := ⟨v, true⟩)
                      (hprev cR (List.mem_of_getElem? hR)) hc_abs hnt_c hsL hsR
                    have hnt_R := isNonTaut_resolve_parent (pivLt := ⟨v, false⟩)
                      (hprev cL (List.mem_of_getElem? hL)) hc_abs hnt_c hsR hsL
                    obtain ⟨ιL, hLv, hLsr, hLf, hLlen⟩ :=
                      observation_4_1_inputClosure_stronglyRegular
                        (hprev cL (List.mem_of_getElem? hL)) hnt_L
                    obtain ⟨ιR, hRv, hRsr, hRf, hRlen⟩ :=
                      observation_4_1_inputClosure_stronglyRegular
                        (hprev cR (List.mem_of_getElem? hR)) hnt_R
                    obtain ⟨bs_step, hbs_v, hbs_sr, hbs_len, hc_abs'⟩ :=
                      compilePairToLREML (2 * n) db v cL cR c ιL ιR (by omega) hc_abs h1p h2n
                        hsL hsR hLv hLsr hLf hRv hRsr hRf
                    exact handleTail (execBlocksDB db bs_step) bs_step rfl hbs_v hbs_sr
                      (Nat.le_trans hbs_len (by omega)) hc_abs'

/-- **`Corollary 4.4` (`DAGRes → LREML` with Linear Multiplicative Overhead):**
Every `DAGResProof cnf` of size `L` compiles constructively into an `LREMLRefutation cnf`
of size at most `(2 * n + 1) * L + n` (in fact `≤ 2 * n * L + n`). -/
theorem corollary_4_4_lreml_simulates_dagRes {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    ∃ π' : LREMLRefutation cnf, π'.deriv.size ≤ (2 * n + 1) * π.size + n := by
  obtain ⟨bs, hne, hbsv, hsr, hfin, hlen⟩ :=
    compileDAGStepsToLREML cnf [] π.steps (fun _ h => h) (fun _ h => by cases h)
      π.valid π.nonempty π.last_nil
  have hle : 2 * n * π.steps.length + n ≤ (2 * n + 1) * π.size + n :=
    Nat.add_le_add_right (Nat.mul_le_mul_right π.steps.length (Nat.le_succ _)) n
  exact ⟨⟨⟨bs⟩, hne, hbsv, hsr, hfin⟩, Nat.le_trans hlen hle⟩

/-- **`Theorem 4.2` (`DAGRes → RML`, `LRML`, `LRMA`, `RMA`, & `REL` in `≤ (2 * n + 1) * L + n`):**
All merge-based DAG systems simulate general DAG Resolution with at most linear overhead `O(n * L)`. -/
theorem theorem_4_2_rml_and_lrml_simulates_dagRes {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (∃ p1 : RMLRefutation cnf, p1.deriv.size ≤ (2 * n + 1) * π.size + n) ∧
    (∃ p2 : LRMLStrongRefutation cnf, p2.deriv.size ≤ (2 * n + 1) * π.size + n) ∧
    (∃ p3 : LRMAStrongRefutation cnf, p3.deriv.size ≤ (2 * n + 1) * π.size + n) ∧
    (∃ p4 : RMARefutation cnf, p4.deriv.size ≤ (2 * n + 1) * π.size + n) ∧
    (∃ p5 : RELRefutation cnf, p5.deriv.size ≤ (2 * n + 1) * π.size + n) := by
  obtain ⟨π', hsz⟩ := corollary_4_4_lreml_simulates_dagRes π
  exact ⟨⟨lrmlToRML (lremlToLRML π'), hsz⟩, ⟨lremlToLRML π', hsz⟩,
    ⟨lrmlToLRMA (lremlToLRML π'), hsz⟩,
    ⟨lrmaToRMA (lrmlToLRMA (lremlToLRML π')), hsz⟩,
    ⟨lremlToREL π', hsz⟩⟩

/-- Polynomial simulation of `dagResSystem` by `lremlSystem` (and hence `lrmlSystem`,
`rmlSystem`, `lrmaSystem`, `rmaSystem`, `relSystem`). -/
theorem lreml_p_simulates_dagRes : PSimulates lremlSystem dagResSystem := by
  refine ⟨3, 2, fun {n cnf} δ => ?_⟩
  obtain ⟨π, hsz⟩ := corollary_4_4_lreml_simulates_dagRes δ
  refine ⟨π, Nat.le_trans hsz ?_⟩
  dsimp only [dagResSystem, DAGResProof.size]
  let M := δ.steps.length + cnfSize cnf + n + 2
  have h1 : 1 ≤ δ.steps.length := List.length_pos_of_ne_nil δ.nonempty
  have hmul : (2 * n + 1) * δ.steps.length ≤ (2 * M) * M :=
    Nat.mul_le_mul (by omega) (by omega)
  have hn : n ≤ M * M := Nat.le_trans (by omega : n ≤ M) (Nat.le_mul_of_pos_right M (by omega))
  have hadd : (2 * n + 1) * δ.steps.length + n ≤ 3 * (M * M) := by
    have h2 : 2 * M * M = 2 * (M * M) := Nat.mul_assoc 2 M M
    omega
  rw [Nat.pow_two]; exact hadd

/-- `LRML` polynomially simulates `dagResSystem`. -/
theorem lrml_p_simulates_dagRes : PSimulates lrmlSystem dagResSystem := by
  obtain ⟨c, k, h⟩ := lreml_p_simulates_dagRes
  exact ⟨c, k, fun δ => let ⟨π, hsz⟩ := h δ; ⟨lremlToLRML π, hsz⟩⟩

/-- `RML` polynomially simulates `dagResSystem`. -/
theorem rml_p_simulates_dagRes : PSimulates rmlSystem dagResSystem := by
  obtain ⟨c, k, h⟩ := lreml_p_simulates_dagRes
  exact ⟨c, k, fun δ => let ⟨π, hsz⟩ := h δ; ⟨lrmlToRML (lremlToLRML π), hsz⟩⟩

/-- `LRMA` polynomially simulates `dagResSystem`. -/
theorem lrma_p_simulates_dagRes : PSimulates lrmaSystem dagResSystem := by
  obtain ⟨c, k, h⟩ := lreml_p_simulates_dagRes
  exact ⟨c, k, fun δ => let ⟨π, hsz⟩ := h δ; ⟨lrmlToLRMA (lremlToLRML π), hsz⟩⟩

/-- `RMA` polynomially simulates `dagResSystem`. -/
theorem rma_p_simulates_dagRes : PSimulates rmaSystem dagResSystem := by
  obtain ⟨c, k, h⟩ := lreml_p_simulates_dagRes
  exact ⟨c, k, fun δ => let ⟨π, hsz⟩ := h δ; ⟨lrmaToRMA (lrmlToLRMA (lremlToLRML π)), hsz⟩⟩

/-- `REL` polynomially simulates `dagResSystem`. -/
theorem rel_p_simulates_dagRes : PSimulates relSystem dagResSystem := by
  obtain ⟨c, k, h⟩ := lreml_p_simulates_dagRes
  exact ⟨c, k, fun δ => let ⟨π, hsz⟩ := h δ; ⟨lremlToREL π, hsz⟩⟩

/-- `DAGRes` polynomially simulates `lremlSystem`. -/
theorem dagRes_p_simulates_lreml : PSimulates dagResSystem lremlSystem := by
  obtain ⟨c, k, h⟩ := dagRes_p_simulates_rma
  exact ⟨c, k, fun π => h (relToRMA (lremlToREL π))⟩

/-- `DAGRes` polynomially simulates `rmlSystem`. -/
theorem dagRes_p_simulates_rml : PSimulates dagResSystem rmlSystem := by
  obtain ⟨c, k, h⟩ := dagRes_p_simulates_rma
  exact ⟨c, k, fun π => h (rmlToRMA π)⟩

/-- `DAGRes` polynomially simulates `lrmlSystem`. -/
theorem dagRes_p_simulates_lrml : PSimulates dagResSystem lrmlSystem := by
  obtain ⟨c, k, h⟩ := dagRes_p_simulates_rma
  exact ⟨c, k, fun π => h (rmlToRMA (lrmlToRML π))⟩

/-- `DAGRes` polynomially simulates `lrmaSystem`. -/
theorem dagRes_p_simulates_lrma : PSimulates dagResSystem lrmaSystem := by
  obtain ⟨c, k, h⟩ := dagRes_p_simulates_rma
  exact ⟨c, k, fun π => h (lrmaToRMA π)⟩

/-- `DAGRes` polynomially simulates `relSystem`. -/
theorem dagRes_p_simulates_rel : PSimulates dagResSystem relSystem := by
  obtain ⟨c, k, h⟩ := dagRes_p_simulates_rma
  exact ⟨c, k, fun π => h (relToRMA π)⟩



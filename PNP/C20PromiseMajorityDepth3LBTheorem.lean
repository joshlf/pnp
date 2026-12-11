/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.C20AdaptiveElimAndWitnessProjCore

/-!
# Super-Quadratic Depth-3 `AC⁰` Lower Bounds for Promise Majority (`Cook '20`)

This module formalizes Sections 3–4 and Appendix B of Joshua Cook, *Size Bounds on Low Depth
Circuits for Promise Majority*, **FSTTCS 2020**, LIPIcs Vol. 182, pp. 19:1–19:14
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2020.19`):

1. **Depth-3 Circuits (`Π₃`, `Σ₃`), De Morgan Duality, & Sub-Cube Projection:**
   - Defines normalized depth-3 `Π₃` (`AND-OR-AND`, conjunction of normalized DNFs `NormDNF n`)
     and `Σ₃` (`OR-AND-OR`, dual list of normalized CNFs) circuits, gate/clause counts, and
     measure-preserving sub-cube projection along `Fin n₂ ≃ ↥(freeVars ρ)`.
2. **Depth-3 Exponents & Strict Separation Chain (`exponent_strict_chain`):**
   - Formalizes `monoDepth3Exp`, `genDepth3Exp`, and `ajtaiDepth3Exp`, proving
     `2 < genDepth3Exp ε < monoDepth3Exp ε < 3` and `monoDepth3Exp ε < ajtaiDepth3Exp ε` for
     every `0 < ε < 1/2` (and `ajtaiDepth3Exp ε < 3` iff `ε < (1 - ε)^2`), plus elementary shift
     bounds `monoDepth3Exp ε - monoDepth3Exp (ε - 3 / ln n) ≤ 36 / ln n` and
     `genDepth3Exp ε - genDepth3Exp (ε - 3 / ln n) ≤ 9 / ln n`.
3. **`[Cook20-E5]` Concrete Refutation & Dynamic-`S(σ)` Greedy DNF Elimination:**
   - Exhibits `C₁ = x₀ ∧ ¬x₁` shrinking `D₂ = (x₁ ∧ x₂) ∨ (x₁ ∧ x₃) ∨ (x₂ ∧ x₃)` from `3` clauses
     to `1`, refuting static freezing across non-monotone clause-fixing steps.
   - Proves `greedy_dnf_elim_loop` over the dynamic active set `S(σ)` of non-tautological DNFs
     of size at least `θ`, where `θ` is calibrated to the exact `Lemma 18` / `Lemma 19` threshold.
4. **Super-Quadratic Depth-3 Lower Bounds (`Theorem 3` & `Theorem 4`):**
   - **`Theorem 3` (Monotone `Π₃` & `Σ₃`):** `Ω̃(ε³ n^{2 + ln(1 - ε) / ln ε})` gates for `0 < ε < 1/2`.
   - **`Theorem 4` (General Non-Monotone `Π₃` & `Σ₃`):** `Ω̃(ε³ n^{2 + ln(1 - ε²) / (2 ln ε)})`
     gates for `0 < ε < 1/2`, strictly exceeding every `C n²` (`depth3_strict_superquadratic_vs_quadratic`).
-/

set_option autoImplicit false

namespace PNP.C20PromiseMajorityDepth3LBTheorem

open scoped BigOperators
open Finset
open PNP.C20SmallClauseAndGreedyElimCore
open PNP.C20AdaptiveElimAndWitnessProjCore

/-! ## Section 1: Depth-3 Circuits (`Π₃`, `Σ₃`), De Morgan Duality, & Sub-Cube Projection -/

section Depth3Circuits

/-- Normalized depth-3 `Π₃` (`AND-OR-AND`) Boolean circuit over `Fin n`: conjunction of a list
of normalized DNFs (`NormDNF n`). -/
structure Pi3Circuit (n : ℕ) where
  -- Second-layer DNF children ANDed at the output gate.
  dnfs : List (NormDNF n)

/-- Evaluate a `Pi3Circuit n` on `x : BoolVec n`: `true` iff every DNF evaluates to `true`. -/
def Pi3Circuit.eval {n : ℕ} (P : Pi3Circuit n) (x : BoolVec n) : Bool :=
  P.dnfs.all (fun D => evalDNF D x)

/-- Total number of clause-level gates across all DNF children of `P`. -/
def Pi3Circuit.clauseCount {n : ℕ} (P : Pi3Circuit n) : ℕ :=
  (P.dnfs.map Finset.card).sum

/-- Union of all normalized clauses occurring in `P`. -/
def Pi3Circuit.clauseUnion {n : ℕ} (P : Pi3Circuit n) : NormDNF n :=
  P.dnfs.toFinset.biUnion id

/-- Number of distinct normalized clauses occurring in `P`. -/
def Pi3Circuit.distinctClauses {n : ℕ} (P : Pi3Circuit n) : ℕ :=
  P.clauseUnion.card

/-- Number of middle-layer DNF gates (`dnfs.length`). -/
def Pi3Circuit.topCount {n : ℕ} (P : Pi3Circuit n) : ℕ :=
  P.dnfs.length

/-- Total gate count of `P` (bottom clauses + middle DNFs + top `AND` gate). -/
def Pi3Circuit.gateCount {n : ℕ} (P : Pi3Circuit n) : ℕ :=
  P.clauseCount + P.topCount + 1

/-- Monotonicity predicate for `Pi3Circuit n`: every child DNF is monotone. -/
def Pi3Circuit.IsMonotone {n : ℕ} (P : Pi3Circuit n) : Prop :=
  ∀ D ∈ P.dnfs, IsMonotoneDNF D

/-- Every child DNF of `P` is a subset of `P.clauseUnion`. -/
theorem Pi3Circuit.mem_subset_clauseUnion {n : ℕ} (P : Pi3Circuit n) {D : NormDNF n}
    (hD : D ∈ P.dnfs) : D ⊆ P.clauseUnion := by
  intro C hCD
  exact Finset.mem_biUnion.mpr ⟨D, List.mem_toFinset.mpr hD, hCD⟩

/-- Number of distinct clauses in `P` never exceeds `P.clauseCount`. -/
theorem Pi3Circuit.distinctClauses_le_clauseCount {n : ℕ} (P : Pi3Circuit n) :
    P.distinctClauses ≤ P.clauseCount := by
  unfold Pi3Circuit.distinctClauses Pi3Circuit.clauseUnion Pi3Circuit.clauseCount
  induction P.dnfs with
  | nil => simp
  | cons D ds ih =>
      simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq, List.map_cons, List.sum_cons]
      exact (Finset.card_union_le D (ds.toFinset.biUnion id)).trans (Nat.add_le_add_left ih D.card)

/-- Normalized depth-3 `Σ₃` (`OR-AND-OR`) Boolean circuit over `Fin n`, represented via its dual
list of DNF descriptors (each CNF child evaluates `x ↦ !evalDNF D (fun i => !(x i))`). -/
structure Sigma3Circuit (n : ℕ) where
  -- Underlying DNF descriptors dualizing the `Σ₃` CNF children.
  dnfs : List (NormDNF n)

/-- Evaluate a `Sigma3Circuit n` on `x : BoolVec n`: `true` iff some CNF child evaluates to `true`. -/
def Sigma3Circuit.eval {n : ℕ} (S : Sigma3Circuit n) (x : BoolVec n) : Bool :=
  S.dnfs.any (fun D => !(evalDNF D (fun i => !(x i))))

/-- Clause-gate count of `S : Sigma3Circuit n`. -/
def Sigma3Circuit.clauseCount {n : ℕ} (S : Sigma3Circuit n) : ℕ :=
  (S.dnfs.map Finset.card).sum

/-- Middle-layer CNF gate count of `S : Sigma3Circuit n`. -/
def Sigma3Circuit.topCount {n : ℕ} (S : Sigma3Circuit n) : ℕ :=
  S.dnfs.length

/-- Total gate count of `S : Sigma3Circuit n`. -/
def Sigma3Circuit.gateCount {n : ℕ} (S : Sigma3Circuit n) : ℕ :=
  S.clauseCount + S.topCount + 1

/-- Monotonicity predicate for `Sigma3Circuit n`: every literal in every CNF clause is positive. -/
def Sigma3Circuit.IsMonotone {n : ℕ} (S : Sigma3Circuit n) : Prop :=
  ∀ D ∈ S.dnfs, IsMonotoneDNF D

/-- De Morgan dual `Π₃` circuit associated with a `Sigma3Circuit n`. -/
def Sigma3Circuit.toDualPi3 {n : ℕ} (S : Sigma3Circuit n) : Pi3Circuit n :=
  ⟨S.dnfs⟩

/-- Complementing inputs relates `Sigma3Circuit.eval` to `!Pi3Circuit.eval`. -/
theorem sigma3_eval_dual {n : ℕ} (S : Sigma3Circuit n) (x : BoolVec n) :
    S.eval (fun i => !(x i)) = !(S.toDualPi3.eval x) := by
  unfold Sigma3Circuit.eval Pi3Circuit.eval Sigma3Circuit.toDualPi3
  have hneg : (fun i : Fin n => !(!(x i))) = x := funext fun i => Bool.not_not (x i)
  simp only [hneg]
  induction S.dnfs with
  | nil => rfl
  | cons D ds ih => simp [List.any_cons, List.all_cons, ih]

/-- De Morgan duality preserves `ComputesPromiseMaj`, gate counts, and monotonicity between `Σ₃`
and `Π₃` circuits. -/
theorem sigma3_toDualPi3_spec {n : ℕ} (S : Sigma3Circuit n) {eps : ℝ}
    (hprom : ComputesPromiseMaj n eps S.eval) :
    ComputesPromiseMaj n eps S.toDualPi3.eval ∧
      S.toDualPi3.gateCount = S.gateCount ∧
      (S.IsMonotone → S.toDualPi3.IsMonotone) := by
  have hdual := computesPromiseMaj_dual hprom
  have hdual' : ComputesPromiseMaj n eps S.toDualPi3.eval := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h1 := hdual.1 x hx
      dsimp only at h1
      rw [sigma3_eval_dual S x] at h1
      cases hval : S.toDualPi3.eval x <;> simp_all
    · have h1 := hdual.2 x hx
      dsimp only at h1
      rw [sigma3_eval_dual S x] at h1
      cases hval : S.toDualPi3.eval x <;> simp_all
  exact ⟨hdual', rfl, fun hm => hm⟩

/-- Every `Pi3Circuit n` solving `MajOne n eps` with `0 ≤ eps < 1` has `topCount ≤ clauseCount`. -/
theorem Pi3Circuit.topCount_le_clauseCount {n : ℕ} (P : Pi3Circuit n) {eps : ℝ}
    (heps0 : 0 ≤ eps) (_heps1 : eps < 1)
    (hmaj : ∀ x : BoolVec n, MajOne n eps x → P.eval x = true) :
    P.topCount ≤ P.clauseCount := by
  have hones : MajOne n eps (fun _ => true) := by
    rw [majOne_iff_zeros_le]
    have hw : hamWeight (fun _ : Fin n => true) = n := by
      unfold hamWeight; simp
    rw [hw, Nat.sub_self, Nat.cast_zero]
    exact mul_nonneg heps0 (Nat.cast_nonneg n)
  have heval := hmaj (fun _ => true) hones
  have hnonempty : ∀ D ∈ P.dnfs, 1 ≤ D.card := by
    intro D hD
    have hDT : evalDNF D (fun _ => true) = true := (List.all_eq_true.mp heval) D hD
    rcases (evalDNF_eq_true_iff D (fun _ => true)).mp hDT with ⟨C, hCD, _⟩
    exact Finset.card_pos.mpr ⟨C, hCD⟩
  have hlist_le : ∀ L : List (NormDNF n),
      (∀ D ∈ L, 1 ≤ D.card) → L.length ≤ (L.map Finset.card).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons D ds ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 : 1 ≤ D.card := hL D (List.mem_cons.mpr (Or.inl rfl))
        have hds : ds.length ≤ (ds.map Finset.card).sum :=
          ih (fun E hE => hL E (List.mem_cons_of_mem D hE))
        omega
  exact hlist_le P.dnfs hnonempty

/-- Every `Pi3Circuit n` solving `ComputesPromiseMaj n eps` with `0 < eps < 1` has at least one
clause gate (`1 ≤ P.clauseCount`). -/
theorem Pi3Circuit.one_le_clauseCount {n : ℕ} (P : Pi3Circuit n) {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1) (hprom : ComputesPromiseMaj n eps P.eval) :
    1 ≤ P.clauseCount := by
  by_contra h0
  have hc0 : P.clauseCount = 0 := by omega
  have ht0 : P.topCount ≤ 0 := (P.topCount_le_clauseCount heps0.le heps1 hprom.2).trans hc0.le
  have hnil : P.dnfs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ht0)
  have hzero_maj : MajZero n eps (fun _ => false) := by
    have hhw : hamWeight (fun _ : Fin n => false) = 0 := by
      unfold hamWeight; simp
    unfold MajZero
    rw [hhw, Nat.cast_zero]
    exact mul_nonneg heps0.le (Nat.cast_nonneg n)
  have hfalse := hprom.1 (fun _ => false) hzero_maj
  unfold Pi3Circuit.eval at hfalse
  rw [hnil] at hfalse
  simp at hfalse

/-- Every `Sigma3Circuit n` solving `ComputesPromiseMaj n eps` with `0 ≤ eps < 1` has
`topCount ≤ clauseCount`. -/
theorem Sigma3Circuit.topCount_le_clauseCount {n : ℕ} (S : Sigma3Circuit n) {eps : ℝ}
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (hprom : ComputesPromiseMaj n eps S.eval) :
    S.topCount ≤ S.clauseCount := by
  obtain ⟨hdual, _, _⟩ := sigma3_toDualPi3_spec S hprom
  exact S.toDualPi3.topCount_le_clauseCount heps0 heps1 hdual.2

/-- Restricting a `Pi3Circuit n` by `ρ : Restriction n` commutes with `eval` on `fillRestr ρ x`. -/
def Pi3Circuit.restrict {n : ℕ} (ρ : Restriction n) (P : Pi3Circuit n) : Pi3Circuit n :=
  ⟨P.dnfs.map (restrictDNF ρ)⟩

/-- Evaluating `P.restrict ρ` on `x` agrees with evaluating `P` on `fillRestr ρ x`. -/
theorem Pi3Circuit.eval_restrict {n : ℕ} (ρ : Restriction n) (P : Pi3Circuit n) (x : BoolVec n) :
    (P.restrict ρ).eval x = P.eval (fillRestr ρ x) := by
  unfold Pi3Circuit.restrict Pi3Circuit.eval
  induction P.dnfs with
  | nil => rfl
  | cons D ds ih => simp only [List.map_cons, List.all_cons, evalDNF_restrictDNF, ih]

/-- Clause viewed as a restriction setting each literal of `C` to make `C` evaluate to `true`. -/
def clauseTrueRestr {n : ℕ} (C : Clause n) : Restriction n := C

/-- `restrSize (clauseTrueRestr C) = C.width`. -/
theorem restrSize_clauseTrueRestr {n : ℕ} (C : Clause n) :
    restrSize (clauseTrueRestr C) = C.width := rfl

/-- Filling `clauseTrueRestr C` forces `C.eval` to `true` on every completion `y`. -/
theorem eval_fillRestr_clauseTrueRestr {n : ℕ} (C : Clause n) (y : BoolVec n) :
    C.eval (fillRestr (clauseTrueRestr C) y) = true := by
  rw [Clause.eval_eq_true_iff]
  intro i b hCi
  unfold fillRestr clauseTrueRestr
  simp [hCi]

/-- Project a clause `C : Clause n` along an embedding `e : Fin n₂ ≃ ↥(freeVars ρ)`. -/
def projClause {n n₂ : ℕ} {ρ : Restriction n} (e : Fin n₂ ≃ ↥(freeVars ρ))
    (C : Clause n) : Clause n₂ :=
  fun j => C (e j).1

/-- Project a normalized DNF `F : NormDNF n` along `e : Fin n₂ ≃ ↥(freeVars ρ)`. -/
def projDNF {n n₂ : ℕ} {ρ : Restriction n} (e : Fin n₂ ≃ ↥(freeVars ρ))
    (F : NormDNF n) : NormDNF n₂ :=
  F.image (projClause e)

/-- Project a `Pi3Circuit n` along `e : Fin n₂ ≃ ↥(freeVars ρ)`. -/
def projPi3 {n n₂ : ℕ} {ρ : Restriction n} (e : Fin n₂ ≃ ↥(freeVars ρ))
    (P : Pi3Circuit n) : Pi3Circuit n₂ :=
  ⟨P.dnfs.map (projDNF e)⟩

/-- Lift `y : BoolVec n₂` back to `BoolVec n` by placing `y` on `freeVars ρ` and `ρ` on
`fixedVars ρ`. -/
noncomputable def liftVec {n n₂ : ℕ} (ρ : Restriction n) (e : Fin n₂ ≃ ↥(freeVars ρ))
    (y : BoolVec n₂) (i : Fin n) : Bool :=
  letI := Classical.propDecidable (i ∈ freeVars ρ)
  if h : i ∈ freeVars ρ then y (e.symm ⟨i, h⟩) else (ρ i).getD false

/-- `fillRestr ρ (liftVec ρ e y) = liftVec ρ e y`. -/
theorem fillRestr_liftVec {n n₂ : ℕ} (ρ : Restriction n) (e : Fin n₂ ≃ ↥(freeVars ρ))
    (y : BoolVec n₂) : fillRestr ρ (liftVec ρ e y) = liftVec ρ e y := by
  classical
  funext i
  unfold fillRestr liftVec
  by_cases h : i ∈ freeVars ρ
  · have hnone : ρ i = none := by
      simp only [freeVars, Finset.mem_filter, Finset.mem_univ, true_and] at h
      cases hρ : ρ i with
      | none => rfl
      | some b => simp [hρ] at h
    simp [h, hnone]
  · cases hρ : ρ i with
    | none => simp [freeVars, hρ] at h
    | some b => simp [h]

/-- On clauses whose variables lie inside `freeVars ρ`, `projClause e C` evaluates identically
to `C` under `liftVec ρ e`. -/
theorem projClause_eval {n n₂ : ℕ} {ρ : Restriction n} (e : Fin n₂ ≃ ↥(freeVars ρ))
    {C : Clause n} (hC : C.vars ⊆ freeVars ρ) (y : BoolVec n₂) :
    (projClause e C).eval y = C.eval (liftVec ρ e y) := by
  classical
  have hiff : (projClause e C).eval y = true ↔ C.eval (liftVec ρ e y) = true := by
    rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
    constructor
    · intro h i b hCi
      have hi_mem : i ∈ freeVars ρ := hC (by simp [Clause.vars, hCi])
      have hCi' : projClause e C (e.symm ⟨i, hi_mem⟩) = some b := by
        unfold projClause; simpa using hCi
      have hy := h (e.symm ⟨i, hi_mem⟩) b hCi'
      unfold liftVec; simp [hi_mem, hy]
    · intro h j b hCj
      unfold projClause at hCj
      have hmem : (e j).1 ∈ freeVars ρ := (e j).2
      have hx := h (e j).1 b hCj
      unfold liftVec at hx
      simpa [hmem] using hx
  cases h1 : (projClause e C).eval y <;> cases h2 : C.eval (liftVec ρ e y) <;> simp_all

/-- Evaluating `projDNF e F` at `y` agrees with evaluating `F` at `liftVec ρ e y` whenever all
clauses of `F` lie in `freeVars ρ`. -/
theorem evalDNF_projDNF {n n₂ : ℕ} {ρ : Restriction n} (e : Fin n₂ ≃ ↥(freeVars ρ))
    {F : NormDNF n} (hF : ∀ C ∈ F, C.vars ⊆ freeVars ρ) (y : BoolVec n₂) :
    evalDNF (projDNF e F) y = evalDNF F (liftVec ρ e y) := by
  have hiff : evalDNF (projDNF e F) y = true ↔ evalDNF F (liftVec ρ e y) = true := by
    rw [evalDNF_eq_true_iff, evalDNF_eq_true_iff]
    constructor
    · rintro ⟨C', hC', hC'y⟩
      rw [projDNF, Finset.mem_image] at hC'
      rcases hC' with ⟨C, hCF, rfl⟩
      rw [projClause_eval e (hF C hCF) y] at hC'y
      exact ⟨C, hCF, hC'y⟩
    · rintro ⟨C, hCF, hCx⟩
      refine ⟨projClause e C, Finset.mem_image.mpr ⟨C, hCF, rfl⟩, ?_⟩
      rw [projClause_eval e (hF C hCF) y]
      exact hCx
  cases h1 : evalDNF (projDNF e F) y <;> cases h2 : evalDNF F (liftVec ρ e y) <;> simp_all

/-- Projected clause width never exceeds the original clause width. -/
theorem projClause_width_le {n n₂ : ℕ} {ρ : Restriction n} (e : Fin n₂ ≃ ↥(freeVars ρ))
    (C : Clause n) : (projClause e C).width ≤ C.width := by
  unfold Clause.width Clause.vars projClause
  have hinj : Function.Injective (fun j : Fin n₂ => (e j).1) :=
    fun j₁ j₂ h => e.injective (Subtype.ext h)
  calc (Finset.univ.filter fun j : Fin n₂ => (C (e j).1).isSome).card
      = ((Finset.univ.filter fun j : Fin n₂ => (C (e j).1).isSome).image
          (fun j => (e j).1)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter fun i : Fin n => (C i).isSome).card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_image] at hi
        rcases hi with ⟨j, hj, rfl⟩
        simpa using hj

/-- Projection preserves monotonicity of DNFs. -/
theorem isMonotoneDNF_projDNF {n n₂ : ℕ} {ρ : Restriction n} (e : Fin n₂ ≃ ↥(freeVars ρ))
    {F : NormDNF n} (hF : IsMonotoneDNF F) : IsMonotoneDNF (projDNF e F) := by
  intro C' hC' j
  rw [projDNF, Finset.mem_image] at hC'
  rcases hC' with ⟨C, hCF, rfl⟩
  exact hF C hCF (e j).1

/-- Product measure `dEpsProb` is invariant under projecting a predicate on `BoolVec n` that only
depends on the free coordinates `(fun j => x (e j).1)`. -/
theorem dEpsProb_proj_eq {n n₂ : ℕ} (q : ℝ) {ρ : Restriction n}
    (e : Fin n₂ ≃ ↥(freeVars ρ)) (P : BoolVec n₂ → Bool) :
    dEpsProb n q (fun x => P (fun j => x (e j).1)) = dEpsProb n₂ q P := by
  classical
  let S : Finset (Fin n) := freeVars ρ
  let eIdx : Fin n ≃ Fin n₂ ⊕ ↥(Sᶜ) :=
    { toFun := fun i =>
        if h : i ∈ S then Sum.inl (e.symm ⟨i, h⟩) else Sum.inr ⟨i, Finset.mem_compl.mpr h⟩
      invFun := fun s => match s with | Sum.inl j => (e j).1 | Sum.inr k => k.1
      left_inv := fun i => by
        by_cases h : i ∈ S
        · simp [h]
        · simp [h]
      right_inv := fun s => by
        cases s with
        | inl j => simp [(e j).2, S]
        | inr k =>
            have hk : k.1 ∉ S := Finset.mem_compl.mp k.2
            simp [hk] }
  let eVec : BoolVec n ≃ BoolVec n₂ × (↥(Sᶜ) → Bool) :=
    (Equiv.piCongrLeft' (fun _ => Bool) eIdx).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  have hwt : ∀ x : BoolVec n,
      dEpsWeight n q x =
        dEpsWeight n₂ q (eVec x).1 * ∏ k : ↥(Sᶜ), bernWeight q ((eVec x).2 k) := by
    intro x
    unfold dEpsWeight
    have hprod := Fintype.prod_equiv eIdx (fun i => bernWeight q (x i))
      (fun s => match s with
        | Sum.inl j => bernWeight q ((eVec x).1 j)
        | Sum.inr k => bernWeight q ((eVec x).2 k)) (fun i => by
        by_cases h : i ∈ S
        · simp [eIdx, eVec, h]
        · simp [eIdx, eVec, h])
    rw [hprod, Fintype.prod_sum_type]
  have hsum2 : (∑ z : ↥(Sᶜ) → Bool, ∏ k : ↥(Sᶜ), bernWeight q (z k)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : ↥(Sᶜ)) b => bernWeight q b)]
    simp [bernWeight]
  have hproj_fst : ∀ x : BoolVec n, (fun j => x (e j).1) = (eVec x).1 := by
    intro x; funext j; simp [eVec, eIdx]
  unfold dEpsProb dEpsExpect
  have hrew : (∑ x : BoolVec n,
      dEpsWeight n q x * (if P (fun j => x (e j).1) = true then (1 : ℝ) else 0)) =
      ∑ p : BoolVec n₂ × (↥(Sᶜ) → Bool),
        (dEpsWeight n₂ q p.1 * (if P p.1 = true then (1 : ℝ) else 0)) *
          ∏ k : ↥(Sᶜ), bernWeight q (p.2 k) := by
    rw [← Fintype.sum_equiv eVec]
    intro x
    rw [hproj_fst x, hwt x]
    ring
  rw [hrew, Fintype.sum_prod_type]
  have hinner : ∀ y : BoolVec n₂,
      (∑ z : ↥(Sᶜ) → Bool,
        (dEpsWeight n₂ q y * (if P y = true then (1 : ℝ) else 0)) *
          ∏ k : ↥(Sᶜ), bernWeight q (z k)) =
        dEpsWeight n₂ q y * (if P y = true then (1 : ℝ) else 0) := by
    intro y
    rw [← Finset.mul_sum, hsum2, mul_one]
  simp_rw [hinner]

/-- Helper bounding true and false coordinate counts under `fillRestr σ y`. -/
private theorem fillRestr_weight_and_zeros_le {n : ℕ} (σ : Restriction n) (y : BoolVec n) :
    hamWeight (fillRestr σ y) ≤ hamWeight y + restrSize σ ∧
      (n - hamWeight (fillRestr σ y)) ≤ (n - hamWeight y) + restrSize σ := by
  have hsplit : ∀ b : Bool,
      (Finset.univ.filter fun i : Fin n => fillRestr σ y i = b).card ≤
        (Finset.univ.filter fun i : Fin n => y i = b).card + restrSize σ := by
    intro b
    have hsub : (Finset.univ.filter fun i : Fin n => fillRestr σ y i = b) ⊆
        (Finset.univ.filter fun i : Fin n => y i = b) ∪ fixedVars σ := by
      intro i hi
      rw [Finset.mem_union]
      by_cases hs : (σ i).isSome
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      · left
        have hnone : σ i = none := by cases h : σ i <;> simp_all
        have hfb : fillRestr σ y i = b := (Finset.mem_filter.mp hi).2
        unfold fillRestr at hfb
        rw [hnone, Option.getD_none] at hfb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcomp_card : ∀ (z : BoolVec n),
      n - hamWeight z = (Finset.univ.filter fun j : Fin n => z j = false).card := by
    intro z
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => z j = true)
        (Finset.univ.filter fun j : Fin n => z j = false) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp_all
    have hu : (Finset.univ.filter fun j : Fin n => z j = true) ∪
        (Finset.univ.filter fun j : Fin n => z j = false) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases z j <;> simp
    have h := Finset.card_union_of_disjoint hdisj
    rw [hu, Finset.card_univ, Fintype.card_fin] at h
    unfold hamWeight; omega
  constructor
  · exact hsplit true
  · rw [hcomp_card (fillRestr σ y), hcomp_card y]; exact hsplit false

/-- When `restrSize ρ ≤ n / ln n` and `1 ≤ eps * ln n`, projecting `P.restrict ρ` onto
`Fin n₂` (`n₂ = (freeVars ρ).card`) preserves `ComputesPromiseMaj` with shifted parameter
`eps - 1 / ln n`. -/
theorem projPi3_restrict_promiseMaj {n n₂ : ℕ} {eps : ℝ}
    (hn : 2 ≤ n) (heps1 : eps < 1) (hlarge : 1 ≤ eps * Real.log (n : ℝ))
    {ρ : Restriction n} (hcard : (freeVars ρ).card = n₂)
    (hrsz : (restrSize ρ : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ))
    (e : Fin n₂ ≃ ↥(freeVars ρ)) (P : Pi3Circuit n)
    (hprom : ComputesPromiseMaj n eps P.eval) :
    ComputesPromiseMaj n₂ (eps - 1 / Real.log (n : ℝ)) (projPi3 e (P.restrict ρ)).eval := by
  classical
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hpart : restrSize ρ + n₂ = n := by rw [← hcard]; exact restrSize_add_freeVars_card ρ
  have hpart_r : (restrSize ρ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hpart
  have hbudget : ∀ a : ℝ, a ≤ (eps - 1 / Real.log (n : ℝ)) * (n₂ : ℝ) →
      a + (restrSize ρ : ℝ) ≤ eps * (n : ℝ) := by
    intro a ha
    have hn2_lb : (n : ℝ) - (n : ℝ) / Real.log (n : ℝ) ≤ (n₂ : ℝ) := by linarith
    have hgap1 : (eps - 1 / Real.log (n : ℝ)) * (n₂ : ℝ) + (restrSize ρ : ℝ) - eps * (n : ℝ) =
        (1 - eps) * (restrSize ρ : ℝ) - (n₂ : ℝ) / Real.log (n : ℝ) := by
      rw [← hpart_r]; ring
    have h1 : (1 - eps) * (restrSize ρ : ℝ) ≤ (1 - eps) * ((n : ℝ) / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hrsz (by linarith)
    have h2 : (n : ℝ) / Real.log (n : ℝ) - ((n : ℝ) / Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
        (n₂ : ℝ) / Real.log (n : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hn2_lb hlog_pos.le
      have : ((n : ℝ) - (n : ℝ) / Real.log (n : ℝ)) / Real.log (n : ℝ) =
          (n : ℝ) / Real.log (n : ℝ) - ((n : ℝ) / Real.log (n : ℝ)) / Real.log (n : ℝ) := by ring
      linarith
    have h3 : ((n : ℝ) / Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
        eps * ((n : ℝ) / Real.log (n : ℝ)) := by
      have : ((n : ℝ) / Real.log (n : ℝ)) / Real.log (n : ℝ) =
          (1 / Real.log (n : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (div_le_iff₀ hlog_pos).mpr (by linarith)
    linarith
  have heval_eq : ∀ y : BoolVec n₂,
      (projPi3 e (P.restrict ρ)).eval y = P.eval (liftVec ρ e y) := by
    intro y
    trans (P.restrict ρ).eval (liftVec ρ e y)
    · have hall : ∀ L : List (NormDNF n),
          (L.map (fun D => projDNF e (restrictDNF ρ D))).all (fun F => evalDNF F y) =
            L.all (fun D => evalDNF (restrictDNF ρ D) (liftVec ρ e y)) := by
        intro L
        induction L with
        | nil => rfl
        | cons D ds ih =>
            simp only [List.map_cons, List.all_cons, ih]
            have hsub : ∀ C' ∈ restrictDNF ρ D, C'.vars ⊆ freeVars ρ := by
              intro C' hC'
              simp only [restrictDNF, Finset.mem_image, Finset.mem_filter] at hC'
              rcases hC' with ⟨C₀, _, rfl⟩
              exact Clause.restrict_vars_subset_freeVars ρ C₀
            rw [evalDNF_projDNF e hsub y]
      simpa [Pi3Circuit.eval, Pi3Circuit.restrict, projPi3, List.map_map, Function.comp_def]
        using hall P.dnfs
    · rw [P.eval_restrict ρ, fillRestr_liftVec]
  have hw_lift : ∀ y : BoolVec n₂,
      hamWeight (liftVec ρ e y) ≤ hamWeight y + restrSize ρ ∧
        (n - hamWeight (liftVec ρ e y)) ≤ (n₂ - hamWeight y) + restrSize ρ := by
    intro y
    have hfree_sum : ∀ b : Bool,
        (Finset.univ.filter fun i : Fin n =>
          i ∈ freeVars ρ ∧ liftVec ρ e y i = b).card =
        (Finset.univ.filter fun j : Fin n₂ => y j = b).card := by
      intro b
      let f : Fin n₂ → Fin n := fun j => (e j).1
      have hinj : Function.Injective f := fun j₁ j₂ h => e.injective (Subtype.ext h)
      have him : (Finset.univ.filter fun j : Fin n₂ => y j = b).image f =
          Finset.univ.filter fun i : Fin n => i ∈ freeVars ρ ∧ liftVec ρ e y i = b := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, f]
        constructor
        · rintro ⟨j, hj, rfl⟩
          refine ⟨(e j).2, ?_⟩
          unfold liftVec; simpa [(e j).2] using hj
        · rintro ⟨hi, hyi⟩
          refine ⟨e.symm ⟨i, hi⟩, ?_, by simp⟩
          unfold liftVec at hyi; simpa [hi] using hyi
      rw [← him, Finset.card_image_of_injective _ hinj]
    have hsplit_b : ∀ b : Bool,
        (Finset.univ.filter fun i : Fin n => liftVec ρ e y i = b).card ≤
          (Finset.univ.filter fun j : Fin n₂ => y j = b).card + restrSize ρ := by
      intro b
      have hsub : (Finset.univ.filter fun i : Fin n => liftVec ρ e y i = b) ⊆
          (Finset.univ.filter fun i : Fin n => i ∈ freeVars ρ ∧ liftVec ρ e y i = b) ∪
            fixedVars ρ := by
        intro i hi
        rw [Finset.mem_union]
        by_cases hfr : i ∈ freeVars ρ
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfr, (Finset.mem_filter.mp hi).2⟩)
        · right
          simp only [freeVars, fixedVars, Finset.mem_filter, Finset.mem_univ, true_and] at hfr ⊢
          cases hρ : ρ i <;> simp_all
      have hc := Finset.card_le_card hsub
      have hc' := hc.trans (Finset.card_union_le _ _)
      rw [hfree_sum b] at hc'
      exact hc'
    have hcomp_card : ∀ {m : ℕ} (z : BoolVec m),
        m - hamWeight z = (Finset.univ.filter fun j : Fin m => z j = false).card := by
      intro m z
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin m => z j = true)
          (Finset.univ.filter fun j : Fin m => z j = false) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp_all
      have hu : (Finset.univ.filter fun j : Fin m => z j = true) ∪
          (Finset.univ.filter fun j : Fin m => z j = false) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases z j <;> simp
      have h := Finset.card_union_of_disjoint hdisj
      rw [hu, Finset.card_univ, Fintype.card_fin] at h
      unfold hamWeight; omega
    constructor
    · exact hsplit_b true
    · rw [hcomp_card (liftVec ρ e y), hcomp_card y]; exact hsplit_b false
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [heval_eq y]
    apply hprom.1
    unfold MajZero at hy ⊢
    have hw_r : (hamWeight (liftVec ρ e y) : ℝ) ≤ (hamWeight y : ℝ) + (restrSize ρ : ℝ) := by
      exact_mod_cast (hw_lift y).1
    exact hw_r.trans (hbudget _ hy)
  · rw [heval_eq y]
    apply hprom.2
    rw [majOne_iff_zeros_le] at hy ⊢
    have hw_r : ((n - hamWeight (liftVec ρ e y) : ℕ) : ℝ) ≤
        ((n₂ - hamWeight y : ℕ) : ℝ) + (restrSize ρ : ℝ) := by
      exact_mod_cast (hw_lift y).2
    exact hw_r.trans (hbudget _ hy)

end Depth3Circuits

/-! ## Section 2: Depth-3 Exponents & Elementary Parameter-Shift Bounds -/

section Exponents

-- Shared positivity helper `1 ≤ ln n → 0 < (n : ℝ)`.
private theorem nat_pos_of_one_le_log {n : ℕ} (hlog : 1 ≤ Real.log (n : ℝ)) : (0 : ℝ) < n := by
  by_contra hle
  have hn0 : n = 0 := by exact_mod_cast le_antisymm (le_of_not_gt hle) (Nat.cast_nonneg n)
  subst hn0; simp at hlog; linarith only [hlog]

-- Shared positivity helper `2 ≤ ln n → 0 < (n : ℝ)`.
private theorem nat_pos_of_two_le_log {n : ℕ} (hlog : 2 ≤ Real.log (n : ℝ)) : (0 : ℝ) < n :=
  nat_pos_of_one_le_log (by linarith only [hlog])

-- Shared `-ln q ≥ 1/2` helper for `0 < q ≤ 1/2`.
private theorem half_le_neg_log_of_le_half {q : ℝ} (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ -Real.log q := by
  have hle := Real.log_le_log hq0 hq_half
  rw [one_div, Real.log_inv] at hle
  linarith [hle, Real.log_two_gt_d9]

/-- Monotone depth-3 exponent `2 + ln(1 - ε) / ln ε` from `Theorem 3`. -/
noncomputable def monoDepth3Exp (eps : ℝ) : ℝ :=
  2 + Real.log (1 - eps) / Real.log eps

/-- General non-monotone depth-3 exponent `2 + ln(1 - ε²) / (2 ln ε)` from `Theorem 4`. -/
noncomputable def genDepth3Exp (eps : ℝ) : ℝ :=
  2 + Real.log (1 - eps ^ 2) / (2 * Real.log eps)

/-- Classical Ajtai-style depth-3 exponent `2 + ln(1 - ε) / (ln ε - ln(1 - ε))`.
Satisfies `monoDepth3Exp ε < ajtaiDepth3Exp ε` for all `0 < ε < 1/2`, and lies strictly
below `3` iff `ε < (1 - ε)^2` (for example `ε ≤ 3/8`). -/
noncomputable def ajtaiDepth3Exp (eps : ℝ) : ℝ :=
  2 + Real.log (1 - eps) / (Real.log eps - Real.log (1 - eps))

/-- Strict ordering `2 < genDepth3Exp ε < monoDepth3Exp ε < 3` and
`monoDepth3Exp ε < ajtaiDepth3Exp ε` for all `0 < ε < 1/2` (plus `ajtaiDepth3Exp ε < 3` when
`ε < (1 - ε)^2`). -/
theorem exponent_strict_chain {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps < 1 / 2) :
    2 < genDepth3Exp eps ∧
      genDepth3Exp eps < monoDepth3Exp eps ∧
      monoDepth3Exp eps < 3 ∧
      monoDepth3Exp eps < ajtaiDepth3Exp eps ∧
      (eps < (1 - eps) ^ 2 → ajtaiDepth3Exp eps < 3) := by
  have heps1 : eps < 1 := by linarith
  have h1me_pos : 0 < 1 - eps := by linarith
  have h1me_lt1 : 1 - eps < 1 := by linarith
  have h1me2_pos : 0 < 1 - eps ^ 2 := by nlinarith
  have h1me2_lt1 : 1 - eps ^ 2 < 1 := by nlinarith
  have ha_pos : 0 < -Real.log eps := by have := Real.log_neg heps0 heps1; linarith
  have hb_pos : 0 < -Real.log (1 - eps) := by have := Real.log_neg h1me_pos h1me_lt1; linarith
  have hb2_pos : 0 < -Real.log (1 - eps ^ 2) := by
    have := Real.log_neg h1me2_pos h1me2_lt1; linarith
  have hgen_gt2 : 2 < genDepth3Exp eps := by
    unfold genDepth3Exp
    have hpos : 0 < Real.log (1 - eps ^ 2) / (2 * Real.log eps) := by
      rw [show Real.log (1 - eps ^ 2) / (2 * Real.log eps) =
          (-Real.log (1 - eps ^ 2)) / (2 * (-Real.log eps)) by ring]
      positivity
    linarith
  have hgen_lt_mono : genDepth3Exp eps < monoDepth3Exp eps := by
    unfold genDepth3Exp monoDepth3Exp
    have h1me_sq_lt : (1 - eps) ^ 2 < 1 - eps ^ 2 := by nlinarith
    have hlog_lt : 2 * Real.log (1 - eps) < Real.log (1 - eps ^ 2) := by
      have h := Real.log_lt_log (sq_pos_of_pos h1me_pos) h1me_sq_lt
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hneg_lt : -Real.log (1 - eps ^ 2) < 2 * (-Real.log (1 - eps)) := by linarith
    have hdiv : (-Real.log (1 - eps ^ 2)) / (2 * (-Real.log eps)) <
        (2 * (-Real.log (1 - eps))) / (2 * (-Real.log eps)) :=
      div_lt_div_of_pos_right hneg_lt (by positivity)
    have hrew1 : Real.log (1 - eps ^ 2) / (2 * Real.log eps) =
        (-Real.log (1 - eps ^ 2)) / (2 * (-Real.log eps)) := by ring
    have hrew2 : Real.log (1 - eps) / Real.log eps =
        (2 * (-Real.log (1 - eps))) / (2 * (-Real.log eps)) := by
      have hne : Real.log eps ≠ 0 := by linarith
      field_simp [hne]
    linarith
  have heps_lt_1me : eps < 1 - eps := by linarith
  have hlog_lt2 : Real.log eps < Real.log (1 - eps) := Real.log_lt_log heps0 heps_lt_1me
  have hb_lt_a : -Real.log (1 - eps) < -Real.log eps := by linarith
  have hmono_lt3 : monoDepth3Exp eps < 3 := by
    unfold monoDepth3Exp
    have hdiv : (-Real.log (1 - eps)) / (-Real.log eps) < 1 := (div_lt_one ha_pos).mpr hb_lt_a
    have hrew : Real.log (1 - eps) / Real.log eps = (-Real.log (1 - eps)) / (-Real.log eps) := by
      ring
    linarith
  have hmono_lt_ajtai : monoDepth3Exp eps < ajtaiDepth3Exp eps := by
    unfold monoDepth3Exp ajtaiDepth3Exp
    have hden_pos : 0 < -Real.log eps - (-Real.log (1 - eps)) := by linarith
    have hden_lt : -Real.log eps - (-Real.log (1 - eps)) < -Real.log eps := by linarith
    have hdiv : (-Real.log (1 - eps)) / (-Real.log eps) <
        (-Real.log (1 - eps)) / (-Real.log eps - (-Real.log (1 - eps))) :=
      div_lt_div_of_pos_left hb_pos hden_pos hden_lt
    have hden_ne : Real.log eps - Real.log (1 - eps) ≠ 0 := by linarith
    have hrew1 : Real.log (1 - eps) / Real.log eps = (-Real.log (1 - eps)) / (-Real.log eps) := by
      ring
    have hrew2 : Real.log (1 - eps) / (Real.log eps - Real.log (1 - eps)) =
        (-Real.log (1 - eps)) / (-Real.log eps - (-Real.log (1 - eps))) := by
      field_simp [hden_ne]; ring
    linarith
  refine ⟨hgen_gt2, hgen_lt_mono, hmono_lt3, hmono_lt_ajtai, fun hquad => ?_⟩
  unfold ajtaiDepth3Exp
  have hlog_q : Real.log eps < 2 * Real.log (1 - eps) := by
    have h := Real.log_lt_log heps0 hquad
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hden_pos : 0 < -Real.log eps - (-Real.log (1 - eps)) := by linarith
  have hnum_lt : -Real.log (1 - eps) < -Real.log eps - (-Real.log (1 - eps)) := by linarith
  have hdiv : (-Real.log (1 - eps)) / (-Real.log eps - (-Real.log (1 - eps))) < 1 :=
    (div_lt_one hden_pos).mpr hnum_lt
  have hden_ne : Real.log eps - Real.log (1 - eps) ≠ 0 := by linarith
  have hrew : Real.log (1 - eps) / (Real.log eps - Real.log (1 - eps)) =
      (-Real.log (1 - eps)) / (-Real.log eps - (-Real.log (1 - eps))) := by
    field_simp [hden_ne]; ring
  linarith

/-- Rational check at `ε = 1/4`: `(1/4 : ℝ) < (1 - 1/4)^2`, placing `ajtaiDepth3Exp (1/4) < 3`
alongside `2 < genDepth3Exp (1/4) < monoDepth3Exp (1/4) < ajtaiDepth3Exp (1/4) < 3`. -/
theorem exponent_chain_quarter :
    2 < genDepth3Exp (1 / 4) ∧
      genDepth3Exp (1 / 4) < monoDepth3Exp (1 / 4) ∧
      monoDepth3Exp (1 / 4) < ajtaiDepth3Exp (1 / 4) ∧
      ajtaiDepth3Exp (1 / 4) < 3 := by
  have h := exponent_strict_chain (eps := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2 (by norm_num)⟩

/-- Elementary parameter-shift bound for `monoDepth3Exp`: for `0 < q < ε < 1/2`,
`monoDepth3Exp ε - monoDepth3Exp q ≤ 12 * (ε - q)` (zero calculus/MVT needed). -/
theorem monoDepth3Exp_sub_le {q eps : ℝ} (hq0 : 0 < q) (hqe : q < eps) (heps_half : eps < 1 / 2) :
    monoDepth3Exp eps - monoDepth3Exp q ≤ 12 * (eps - q) := by
  have hq_half : q ≤ 1 / 2 := by linarith
  have heps_le : eps ≤ 1 / 2 := heps_half.le
  have ha_ge : 1 / 2 ≤ -Real.log eps := half_le_neg_log_of_le_half (by linarith) heps_le
  have ha'_ge : 1 / 2 ≤ -Real.log q := half_le_neg_log_of_le_half hq0 hq_half
  have ha_pos : 0 < -Real.log eps := by linarith
  have ha'_pos : 0 < -Real.log q := by linarith
  have h1me_pos : 0 < 1 - eps := by linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hb_diff : (-Real.log (1 - eps)) - (-Real.log (1 - q)) ≤ 2 * (eps - q) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1mq_pos h1me_pos)
    rw [Real.log_div h1mq_pos.ne' h1me_pos.ne'] at hlog
    have hdiv : (1 - q) / (1 - eps) - 1 = (eps - q) / (1 - eps) := by
      field_simp [h1me_pos.ne']; ring
    have hdiv_le : (eps - q) / (1 - eps) ≤ 2 * (eps - q) := by
      rw [div_le_iff₀ h1me_pos]; nlinarith
    linarith
  have ha_diff : (-Real.log q) - (-Real.log eps) ≤ (eps - q) / q := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < eps) hq0)
    rw [Real.log_div (by linarith) hq0.ne'] at hlog
    have hdiv : eps / q - 1 = (eps - q) / q := by field_simp [hq0.ne']
    linarith
  have hb'_le : -Real.log (1 - q) ≤ 2 * q := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mq_pos)
    rw [Real.log_inv] at hlog
    have hdiv : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp [h1mq_pos.ne']; ring
    have hdiv_le : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1mq_pos]; nlinarith
    linarith
  have hprod_le : (-Real.log (1 - q)) * ((-Real.log q) - (-Real.log eps)) ≤ 2 * (eps - q) := by
    have h1 := mul_le_mul hb'_le ha_diff (sub_nonneg.mpr (by
      have := Real.log_le_log hq0 hqe.le; linarith)) (by positivity)
    have h2 : 2 * q * ((eps - q) / q) = 2 * (eps - q) := by field_simp [hq0.ne']
    linarith
  have hterm1 : ((-Real.log (1 - eps)) - (-Real.log (1 - q))) / (-Real.log eps) ≤
      4 * (eps - q) := by
    rw [div_le_iff₀ ha_pos]
    calc (-Real.log (1 - eps)) - (-Real.log (1 - q)) ≤ 2 * (eps - q) := hb_diff
      _ = 4 * (eps - q) * (1 / 2) := by ring
      _ ≤ 4 * (eps - q) * (-Real.log eps) :=
          mul_le_mul_of_nonneg_left ha_ge (by linarith)
  have hterm2 : (-Real.log (1 - q)) * ((-Real.log q) - (-Real.log eps)) /
      ((-Real.log eps) * (-Real.log q)) ≤ 8 * (eps - q) := by
    rw [div_le_iff₀ (mul_pos ha_pos ha'_pos)]
    have hden_ge : 1 / 4 ≤ (-Real.log eps) * (-Real.log q) := by nlinarith
    calc (-Real.log (1 - q)) * ((-Real.log q) - (-Real.log eps)) ≤ 2 * (eps - q) := hprod_le
      _ = 8 * (eps - q) * (1 / 4) := by ring
      _ ≤ 8 * (eps - q) * ((-Real.log eps) * (-Real.log q)) :=
          mul_le_mul_of_nonneg_left hden_ge (by linarith)
  unfold monoDepth3Exp
  have heps_ne : Real.log eps ≠ 0 := by linarith
  have hq_ne : Real.log q ≠ 0 := by linarith
  have hid : (2 + Real.log (1 - eps) / Real.log eps) - (2 + Real.log (1 - q) / Real.log q) =
      ((-Real.log (1 - eps)) - (-Real.log (1 - q))) / (-Real.log eps) +
        (-Real.log (1 - q)) * ((-Real.log q) - (-Real.log eps)) /
          ((-Real.log eps) * (-Real.log q)) := by
    field_simp [heps_ne, hq_ne]; ring
  linarith

/-- Elementary parameter-shift bound for `genDepth3Exp`: for `0 < q < ε < 1/2`,
`genDepth3Exp ε - genDepth3Exp q ≤ 3 * (ε - q)` (zero calculus/MVT needed). -/
theorem genDepth3Exp_sub_le {q eps : ℝ} (hq0 : 0 < q) (hqe : q < eps) (heps_half : eps < 1 / 2) :
    genDepth3Exp eps - genDepth3Exp q ≤ 3 * (eps - q) := by
  have hq_half : q ≤ 1 / 2 := by linarith
  have heps_le : eps ≤ 1 / 2 := heps_half.le
  have ha_ge : 1 / 2 ≤ -Real.log eps := half_le_neg_log_of_le_half (by linarith) heps_le
  have ha'_ge : 1 / 2 ≤ -Real.log q := half_le_neg_log_of_le_half hq0 hq_half
  have ha_pos : 0 < -Real.log eps := by linarith
  have ha'_pos : 0 < -Real.log q := by linarith
  have h1me2_pos : 0 < 1 - eps ^ 2 := by nlinarith
  have h1mq2_pos : 0 < 1 - q ^ 2 := by nlinarith
  have hb2_diff : (-Real.log (1 - eps ^ 2)) - (-Real.log (1 - q ^ 2)) ≤ 4 / 3 * (eps - q) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1mq2_pos h1me2_pos)
    rw [Real.log_div h1mq2_pos.ne' h1me2_pos.ne'] at hlog
    have hdiv : (1 - q ^ 2) / (1 - eps ^ 2) - 1 = (eps ^ 2 - q ^ 2) / (1 - eps ^ 2) := by
      field_simp [h1me2_pos.ne']; ring
    have hnum : eps ^ 2 - q ^ 2 ≤ eps - q := by nlinarith
    have hdiv_le : (eps ^ 2 - q ^ 2) / (1 - eps ^ 2) ≤ 4 / 3 * (eps - q) := by
      rw [div_le_iff₀ h1me2_pos]
      have hden : 3 / 4 ≤ 1 - eps ^ 2 := by nlinarith
      nlinarith
    linarith
  have ha_diff : (-Real.log q) - (-Real.log eps) ≤ (eps - q) / q := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < eps) hq0)
    rw [Real.log_div (by linarith) hq0.ne'] at hlog
    have hdiv : eps / q - 1 = (eps - q) / q := by field_simp [hq0.ne']
    linarith
  have hb2'_le : -Real.log (1 - q ^ 2) ≤ 4 / 3 * q ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mq2_pos)
    rw [Real.log_inv] at hlog
    have hdiv : (1 - q ^ 2)⁻¹ - 1 = q ^ 2 / (1 - q ^ 2) := by field_simp [h1mq2_pos.ne']; ring
    have hdiv_le : q ^ 2 / (1 - q ^ 2) ≤ 4 / 3 * q ^ 2 := by
      rw [div_le_iff₀ h1mq2_pos]
      have hden : 3 / 4 ≤ 1 - q ^ 2 := by nlinarith
      nlinarith
    linarith
  have hprod_le : (-Real.log (1 - q ^ 2)) * ((-Real.log q) - (-Real.log eps)) ≤
      2 / 3 * (eps - q) := by
    have h1 := mul_le_mul hb2'_le ha_diff (sub_nonneg.mpr (by
      have := Real.log_le_log hq0 hqe.le; linarith)) (by positivity)
    have h2 : (4 / 3 * q ^ 2) * ((eps - q) / q) = 4 / 3 * q * (eps - q) := by
      field_simp [hq0.ne']
    nlinarith
  have hterm1 : ((-Real.log (1 - eps ^ 2)) - (-Real.log (1 - q ^ 2))) / (2 * (-Real.log eps)) ≤
      4 / 3 * (eps - q) := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (-Real.log eps))]
    have h2a_ge : 1 ≤ 2 * (-Real.log eps) := by linarith
    nlinarith
  have hterm2 : (-Real.log (1 - q ^ 2)) * ((-Real.log q) - (-Real.log eps)) /
      (2 * (-Real.log eps) * (-Real.log q)) ≤ 4 / 3 * (eps - q) := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (-Real.log eps) * (-Real.log q))]
    have hden_ge : 1 / 2 ≤ 2 * (-Real.log eps) * (-Real.log q) := by nlinarith
    nlinarith
  unfold genDepth3Exp
  have heps_ne : Real.log eps ≠ 0 := by linarith
  have hq_ne : Real.log q ≠ 0 := by linarith
  have hid : (2 + Real.log (1 - eps ^ 2) / (2 * Real.log eps)) -
        (2 + Real.log (1 - q ^ 2) / (2 * Real.log q)) =
      ((-Real.log (1 - eps ^ 2)) - (-Real.log (1 - q ^ 2))) / (2 * (-Real.log eps)) +
        (-Real.log (1 - q ^ 2)) * ((-Real.log q) - (-Real.log eps)) /
          (2 * (-Real.log eps) * (-Real.log q)) := by
    field_simp [heps_ne, hq_ne]; ring
  linarith

end Exponents

/-! ## Section 3: `[Cook20-E5]` Refutation & Dynamic-`S(σ)` Greedy DNF Elimination -/

section GreedyDNFElim

/-- **`[Cook20-E5]` Static-`F₂` Counterexample Witness:**
Setting `C₁ = x₀ ∧ ¬x₁` to `true` kills two clauses of
`D₂ = (x₁ ∧ x₂) ∨ (x₁ ∧ x₃) ∨ (x₂ ∧ x₃)`, dropping `|D₂|` from `3` to `1`. -/
theorem e5_static_f2_refutation_witness :
    let c1 : Clause 4 := fun i => match i with | 0 => some true | 1 => some false | _ => none
    let c12 : Clause 4 := fun i => match i with | 1 => some true | 2 => some true | _ => none
    let c13 : Clause 4 := fun i => match i with | 1 => some true | 3 => some true | _ => none
    let c23 : Clause 4 := fun i => match i with | 2 => some true | 3 => some true | _ => none
    let D2 : NormDNF 4 := {c12, c13, c23}
    D2.card = 3 ∧
      evalDNF D2 (fun _ => false) = false ∧
      (restrictDNF (clauseTrueRestr c1) D2).card = 1 := by
  decide

/-- Dynamic active DNF set `S(σ)` for `[Cook20-E5]`: indices of DNFs in `P₂` that remain
non-tautological under `σ` and still contain at least `θ` surviving clauses. -/
noncomputable def activeDNFs {n : ℕ} (P : Pi3Circuit n) (θ : ℝ) (σ : Restriction n) :
    Finset (Fin P.dnfs.length) :=
  letI := Classical.propDecidable
  Finset.univ.filter fun i =>
    (∃ y : BoolVec n, evalDNF (restrictDNF σ (P.dnfs.get i)) y = false) ∧
      θ ≤ ((restrictDNF σ (P.dnfs.get i)).card : ℝ)

/-- `activeDNFs` is antitone under restriction composition: once a DNF becomes tautological
or drops below `θ` surviving clauses, it stays excluded forever. -/
theorem activeDNFs_antitone {n : ℕ} (P : Pi3Circuit n) (θ : ℝ) (σ φ : Restriction n) :
    activeDNFs P θ (composeRestr σ φ) ⊆ activeDNFs P θ σ := by
  classical
  intro i hi
  simp only [activeDNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rcases hi with ⟨⟨y, hy⟩, hcard⟩
  refine ⟨⟨fillRestr φ y, ?_⟩, ?_⟩
  · rw [← evalDNF_restrictDNF (ρ := φ), restrictDNF_composeRestr]
    exact hy
  · refine hcard.trans ?_
    rw [← restrictDNF_composeRestr]
    exact_mod_cast restrictDNF_card_le φ (restrictDNF σ (P.dnfs.get i))

/-- Fixing a surviving clause `C' ∈ restrictDNF σ D` to `true` makes `D ↾ (σ ∘ C')`
identically `true`. -/
theorem evalDNF_composeRestr_clauseTrue {n : ℕ} (σ : Restriction n) {D : NormDNF n}
    {C' : Clause n} (hC' : C' ∈ restrictDNF σ D) (y : BoolVec n) :
    evalDNF (restrictDNF (composeRestr σ (clauseTrueRestr C')) D) y = true := by
  rw [← restrictDNF_composeRestr, evalDNF_restrictDNF]
  exact (evalDNF_eq_true_iff _ _).mpr ⟨C', hC', eval_fillRestr_clauseTrueRestr C' y⟩

/-- Single greedy step on `activeDNFs`: when `S(σ)` is nonempty, picking a clause appearing
in the most active DNFs reduces `|S(σ)|` by at least `|S(σ)| * θ / M_clauses` while fixing
at most `w` variables. -/
theorem greedy_dnf_elim_step {n : ℕ} (P : Pi3Circuit n) (w : ℕ) (θ : ℝ)
    (hθ1 : 1 ≤ θ) (M_clauses : ℕ) (hM1 : 1 ≤ M_clauses) (hPM : P.clauseCount ≤ M_clauses)
    (hw : ∀ D ∈ P.dnfs, ∀ C ∈ D, C.width ≤ w) (σ : Restriction n)
    (hne : (activeDNFs P θ σ).Nonempty) :
    ∃ C' : Clause n, C'.width ≤ w ∧
      let σ' := composeRestr σ (clauseTrueRestr C')
      restrSize σ' ≤ restrSize σ + w ∧
      ((activeDNFs P θ σ').card : ℝ) ≤
        ((activeDNFs P θ σ).card : ℝ) * Real.exp (-θ / (M_clauses : ℝ)) := by
  classical
  let S := activeDNFs P θ σ
  let f : Fin P.dnfs.length → NormDNF n := fun i => restrictDNF σ (P.dnfs.get i)
  let U : NormDNF n := S.biUnion f
  have hU_ne : U.Nonempty := by
    rcases hne with ⟨i₀, hi₀⟩
    have hi₀' := hi₀
    simp only [activeDNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀'
    have hcard_pos : 0 < (f i₀).card := by
      have : (1 : ℝ) ≤ ((f i₀).card : ℝ) := hθ1.trans hi₀'.2
      exact_mod_cast (by linarith : (0 : ℝ) < ((f i₀).card : ℝ))
    rcases Finset.card_pos.mp hcard_pos with ⟨C₀, hC₀⟩
    exact ⟨C₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hC₀⟩⟩
  have hU_le : U.card ≤ M_clauses := by
    have h1 : U.card ≤ ∑ i ∈ S, (f i).card := Finset.card_biUnion_le
    have h2 : ∑ i ∈ S, (f i).card ≤ ∑ i : Fin P.dnfs.length, (P.dnfs.get i).card := by
      refine (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans ?_
      exact Finset.sum_le_sum fun i _ => restrictDNF_card_le σ (P.dnfs.get i)
    have h3 : ∑ i : Fin P.dnfs.length, (P.dnfs.get i).card = P.clauseCount := by
      unfold Pi3Circuit.clauseCount
      rw [← List.sum_ofFn (f := fun i : Fin P.dnfs.length => (P.dnfs.get i).card)]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2; simp
    exact h1.trans (h2.trans (h3.trans_le hPM))
  let deg : Clause n → ℕ := fun C' => (S.filter fun i => C' ∈ f i).card
  obtain ⟨C', hC'U, hC'_max⟩ := Finset.exists_max_image U deg hU_ne
  have hsum_deg : ∑ C'' ∈ U, deg C'' = ∑ i ∈ S, (f i).card := by
    have hrew1 : ∑ C'' ∈ U, deg C'' =
        ∑ C'' ∈ U, ∑ i ∈ S, (if C'' ∈ f i then 1 else 0) := by
      refine Finset.sum_congr rfl fun C'' _ => ?_
      dsimp [deg]; rw [Finset.card_filter]
    rw [hrew1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hiS => ?_
    have hsub : f i ⊆ U := Finset.subset_biUnion_of_mem f hiS
    rw [← Finset.sum_filter]
    have hfilt : U.filter (fun C'' => C'' ∈ f i) = f i := by
      ext C''; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]
  have hS_theta : (S.card : ℝ) * θ ≤ (∑ i ∈ S, (f i).card : ℕ) := by
    have hterm : ∀ i ∈ S, θ ≤ ((f i).card : ℝ) := by
      intro i hi
      simp only [S, activeDNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi.2
    push_cast
    calc (S.card : ℝ) * θ = ∑ _i ∈ S, θ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ((f i).card : ℝ) := Finset.sum_le_sum hterm
  have hsum_ub : (∑ C'' ∈ U, deg C'' : ℝ) ≤ (M_clauses : ℝ) * (deg C' : ℝ) := by
    have hnat : ∑ C'' ∈ U, deg C'' ≤ U.card * deg C' := by
      calc ∑ C'' ∈ U, deg C'' ≤ ∑ _C'' ∈ U, deg C' := Finset.sum_le_sum hC'_max
        _ = U.card * deg C' := by rw [Finset.sum_const, smul_eq_mul]
    have hmul := hnat.trans (Nat.mul_le_mul_right (deg C') hU_le)
    exact_mod_cast hmul
  have hdeg_lb : (S.card : ℝ) * (θ / (M_clauses : ℝ)) ≤ (deg C' : ℝ) := by
    have hM_pos : (0 : ℝ) < M_clauses := by exact_mod_cast hM1
    rw [mul_div_assoc', div_le_iff₀ hM_pos]
    have heq_r : (∑ C'' ∈ U, (deg C'' : ℝ)) = ((∑ i ∈ S, (f i).card : ℕ) : ℝ) := by
      exact_mod_cast hsum_deg
    have hsum_ub' : (∑ C'' ∈ U, (deg C'' : ℝ)) ≤ (M_clauses : ℝ) * (deg C' : ℝ) := by
      exact_mod_cast hsum_ub
    linarith
  have hCw : C'.width ≤ w := by
    rw [Finset.mem_biUnion] at hC'U
    rcases hC'U with ⟨i₀, _, hC'fi⟩
    have hget : P.dnfs.get i₀ ∈ P.dnfs := List.get_mem _ _
    simp only [f, restrictDNF, Finset.mem_image, Finset.mem_filter, Bool.not_eq_true'] at hC'fi
    rcases hC'fi with ⟨Corig, ⟨hCorig, _⟩, rfl⟩
    exact (Clause.width_restrict_le σ Corig).trans (hw _ hget Corig hCorig)
  let σ' := composeRestr σ (clauseTrueRestr C')
  have hS'_sub : activeDNFs P θ σ' ⊆ S \ (S.filter fun i => C' ∈ f i) := by
    intro i hi
    rw [Finset.mem_sdiff]
    refine ⟨activeDNFs_antitone P θ σ (clauseTrueRestr C') hi, ?_⟩
    intro hmem
    have hCin : C' ∈ restrictDNF σ (P.dnfs.get i) := (Finset.mem_filter.mp hmem).2
    simp only [activeDNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi.1 with ⟨y, hy⟩
    have htaut := evalDNF_composeRestr_clauseTrue σ hCin y
    change evalDNF (restrictDNF (composeRestr σ (clauseTrueRestr C')) (P.dnfs.get i)) y = false
      at hy
    rw [htaut] at hy
    exact Bool.false_ne_true hy.symm
  have hcard_diff : (activeDNFs P θ σ').card ≤ S.card - deg C' := by
    have h1 := Finset.card_le_card hS'_sub
    have hfilt_sub : S.filter (fun i => C' ∈ f i) ⊆ S := Finset.filter_subset _ _
    rwa [Finset.card_sdiff_of_subset hfilt_sub] at h1
  have hdeg_le_S : deg C' ≤ S.card := Finset.card_filter_le S _
  have hcard_real : ((activeDNFs P θ σ').card : ℝ) ≤ (S.card : ℝ) - (deg C' : ℝ) := by
    have h1 : ((activeDNFs P θ σ').card : ℝ) ≤ ((S.card - deg C' : ℕ) : ℝ) :=
      by exact_mod_cast hcard_diff
    rwa [Nat.cast_sub hdeg_le_S] at h1
  have hsz_le : restrSize σ' ≤ restrSize σ + w :=
    (restrSize_composeRestr_le σ (clauseTrueRestr C')).trans
      (Nat.add_le_add_left ((restrSize_clauseTrueRestr C').symm ▸ hCw) _)
  refine ⟨C', hCw, hsz_le, ?_⟩
  have h1mx : (1 - θ / (M_clauses : ℝ)) ≤ Real.exp (-θ / (M_clauses : ℝ)) := by
    have h := Real.add_one_le_exp (-θ / (M_clauses : ℝ))
    have hrew : -θ / (M_clauses : ℝ) = -(θ / (M_clauses : ℝ)) := by ring
    linarith
  calc ((activeDNFs P θ σ').card : ℝ)
      ≤ (S.card : ℝ) - (deg C' : ℝ) := hcard_real
    _ ≤ (S.card : ℝ) - (S.card : ℝ) * (θ / (M_clauses : ℝ)) := by linarith
    _ = (S.card : ℝ) * (1 - θ / (M_clauses : ℝ)) := by ring
    _ ≤ (S.card : ℝ) * Real.exp (-θ / (M_clauses : ℝ)) :=
        mul_le_mul_of_nonneg_left h1mx (Nat.cast_nonneg _)

/-- Multi-step greedy elimination loop over `T` steps: produces a restriction `σ` with
`restrSize σ ≤ T * w` and `|activeDNFs P θ σ| ≤ P.topCount * exp(-θ T / M_clauses)`. -/
theorem greedy_dnf_elim_loop {n : ℕ} (P : Pi3Circuit n) (w : ℕ) (θ : ℝ)
    (hθ1 : 1 ≤ θ) (M_clauses : ℕ) (hM1 : 1 ≤ M_clauses) (hPM : P.clauseCount ≤ M_clauses)
    (hw : ∀ D ∈ P.dnfs, ∀ C ∈ D, C.width ≤ w) (T : ℕ) :
    ∃ σ : Restriction n,
      restrSize σ ≤ T * w ∧
      ((activeDNFs P θ σ).card : ℝ) ≤
        (P.topCount : ℝ) * Real.exp (-θ * (T : ℝ) / (M_clauses : ℝ)) := by
  classical
  induction T with
  | zero =>
      refine ⟨emptyRestr, by simp [restrSize_empty], ?_⟩
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, mul_one]
      have hcard : (activeDNFs P θ emptyRestr).card ≤ P.topCount := by
        simpa [Pi3Circuit.topCount] using Finset.card_le_univ (activeDNFs P θ emptyRestr)
      exact_mod_cast hcard
  | succ k ih =>
      rcases ih with ⟨σ, hsz, hcard⟩
      by_cases hne : (activeDNFs P θ σ).Nonempty
      · obtain ⟨C', _, hsz', hstep⟩ :=
          greedy_dnf_elim_step P w θ hθ1 M_clauses hM1 hPM hw σ hne
        refine ⟨composeRestr σ (clauseTrueRestr C'), ?_, ?_⟩
        · calc restrSize (composeRestr σ (clauseTrueRestr C'))
              ≤ restrSize σ + w := hsz'
            _ ≤ k * w + w := Nat.add_le_add_right hsz w
            _ = (k + 1) * w := by ring
        · calc ((activeDNFs P θ (composeRestr σ (clauseTrueRestr C'))).card : ℝ)
              ≤ ((activeDNFs P θ σ).card : ℝ) * Real.exp (-θ / (M_clauses : ℝ)) := hstep
            _ ≤ ((P.topCount : ℝ) * Real.exp (-θ * (k : ℝ) / (M_clauses : ℝ))) *
                  Real.exp (-θ / (M_clauses : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
            _ = (P.topCount : ℝ) * Real.exp (-θ * ((k + 1 : ℕ) : ℝ) / (M_clauses : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add]
                congr 2; push_cast; ring
      · have hemp : (activeDNFs P θ σ).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        refine ⟨σ, hsz.trans (Nat.mul_le_mul_right w (Nat.le_succ k)), ?_⟩
        rw [hemp, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

end GreedyDNFElim

/-! ## Section 4: `Theorem 3` & `Theorem 4` Depth-3 Lower Bounds and Quadratic Separation -/

section Depth3MainTheorems

-- Helper: `C * (Real.log n)^5 ≤ n` whenever `C * 6^6 ≤ Real.log n` and `1 ≤ Real.log n`.
private theorem poly5_log_le_n {n : ℕ} {C : ℝ} (_hC0 : 0 ≤ C) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hlogC : C * 6 ^ 6 ≤ Real.log (n : ℝ)) :
    C * (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) := by
  have hn_pos := nat_pos_of_one_le_log hlog1
  have h1 : Real.log (n : ℝ) / 6 ≤ Real.exp (Real.log (n : ℝ) / 6) := by
    linarith [Real.add_one_le_exp (Real.log (n : ℝ) / 6)]
  have hpow : (Real.log (n : ℝ) / 6) ^ 6 ≤ (Real.exp (Real.log (n : ℝ) / 6)) ^ 6 :=
    pow_le_pow_left₀ (by positivity) h1 6
  have hexp6 : (Real.exp (Real.log (n : ℝ) / 6)) ^ 6 = (n : ℝ) := by
    rw [← Real.exp_nat_mul]
    have harg : (6 : ℝ) * (Real.log (n : ℝ) / 6) = Real.log (n : ℝ) := by ring
    simpa [harg] using Real.exp_log hn_pos
  rw [hexp6] at hpow
  calc C * (Real.log (n : ℝ)) ^ 5
      = (C * 6 ^ 6) * ((Real.log (n : ℝ)) ^ 5 / 6 ^ 6) := by ring
    _ ≤ Real.log (n : ℝ) * ((Real.log (n : ℝ)) ^ 5 / 6 ^ 6) :=
        mul_le_mul_of_nonneg_right hlogC (by positivity)
    _ = (Real.log (n : ℝ) / 6) ^ 6 := by ring
    _ ≤ (n : ℝ) := hpow

-- `dEpsProb n q (fun _ => false) = 0`.
private theorem dEpsProb_const_false (n : ℕ) (q : ℝ) :
    dEpsProb n q (fun _ => false) = 0 := by
  unfold dEpsProb dEpsExpect
  simp

-- Exact index witness when `(P₂.restrict σ).eval y = false`.
private theorem pi3_restrict_eval_eq_false_iff {n₂ : ℕ} (P₂ : Pi3Circuit n₂)
    (σ : Restriction n₂) (y : BoolVec n₂) :
    (P₂.restrict σ).eval y = false →
      ∃ i : Fin P₂.dnfs.length, evalDNF (restrictDNF σ (P₂.dnfs.get i)) y = false := by
  intro hy
  unfold Pi3Circuit.eval Pi3Circuit.restrict at hy
  dsimp only at hy
  have hy_not : ¬ ((P₂.dnfs.map (restrictDNF σ)).all (fun D => evalDNF D y) = true) :=
    Bool.eq_false_iff.mp hy
  rw [List.all_eq_true] at hy_not
  push Not at hy_not
  rcases hy_not with ⟨D, hD, hDy⟩
  rw [List.mem_map] at hD
  rcases hD with ⟨D', hD', rfl⟩
  rcases List.mem_iff_get.mp hD' with ⟨i, rfl⟩
  exact ⟨i, Bool.eq_false_iff.mpr hDy⟩

-- Extract Chebyshev + union bound over `P₂.restrict σ` into an opaque helper so `dEpsProb_any_le`
-- never unfolds `projPi3` / `cor17_nonmonotone_width_reduction` in `whnf`.
private theorem pi3_restrict_chebyshev_dnf {n₂ : ℕ} {q q_maj : ℝ}
    (P₂ : Pi3Circuit n₂) (σ : Restriction n₂)
    (hn₂_pos : 0 < n₂) (hq0 : 0 ≤ q) (hq_lt : q < q_maj) (hq_le1 : q ≤ 1)
    (hcheb_cond : 2 * q ≤ (q_maj - q) ^ 2 * (n₂ : ℝ))
    (hprom_σ : ComputesPromiseMaj n₂ q_maj (P₂.restrict σ).eval)
    (htop_bound : (P₂.topCount : ℝ) * ((1 : ℝ) / (n₂ : ℝ) ^ 4) ≤ 1 / 2) :
    ∃ i₀ : Fin P₂.dnfs.length,
      (1 : ℝ) / (n₂ : ℝ) ^ 4 ≤
        dEpsProb n₂ q (fun y => !(evalDNF (restrictDNF σ (P₂.dnfs.get i₀)) y)) := by
  have hprob_maj0 := dEps_maj0_chebyshev_half hq0 hq_le1 hq_lt hn₂_pos hcheb_cond
  let g : Fin P₂.dnfs.length → BoolVec n₂ → Bool :=
    fun i y => !(evalDNF (restrictDNF σ (P₂.dnfs.get i)) y)
  have hprob_P₂ : (1 / 2 : ℝ) ≤ dEpsProb n₂ q (fun y => !((P₂.restrict σ).eval y)) := by
    refine hprob_maj0.trans (dEpsProb_mono hq0 hq_le1 ?_)
    intro y hy
    simp only [decide_eq_true_eq] at hy
    have hf := hprom_σ.1 y hy
    simp [hf]
  have hunion : dEpsProb n₂ q (fun y => !((P₂.restrict σ).eval y)) ≤
      ∑ i : Fin P₂.dnfs.length, dEpsProb n₂ q (g i) := by
    refine (dEpsProb_mono hq0 hq_le1 ?_).trans
      (dEpsProb_any_le hq0 hq_le1 (Finset.univ : Finset (Fin P₂.dnfs.length)) g)
    intro y hy
    rw [Bool.not_eq_true'] at hy
    rcases pi3_restrict_eval_eq_false_iff P₂ σ y hy with ⟨i, hi⟩
    have hdec : ∀ (p : Prop) (inst : Decidable p), p → @decide p inst = true :=
      fun _ inst hp => @decide_eq_true _ inst hp
    refine hdec _ _ ⟨i, Finset.mem_univ i, ?_⟩
    dsimp [g]
    rw [List.get_eq_getElem] at hi
    rw [hi]
    rfl
  by_contra hnone
  push Not at hnone
  have hsum_lt : (∑ i : Fin P₂.dnfs.length, dEpsProb n₂ q (g i)) <
      (P₂.topCount : ℝ) * ((1 : ℝ) / (n₂ : ℝ) ^ 4) := by
    by_cases h0 : P₂.dnfs.length = 0
    · exfalso
      have hnil : P₂.dnfs = [] := List.length_eq_zero_iff.mp h0
      have hev : (fun y : BoolVec n₂ => !((P₂.restrict σ).eval y)) = fun _ => false := by
        funext y; simp [Pi3Circuit.eval, Pi3Circuit.restrict, hnil]
      have hp0 : dEpsProb n₂ q (fun y => !((P₂.restrict σ).eval y)) = 0 := by
        rw [hev]; exact dEpsProb_const_false n₂ q
      linarith only [hprob_P₂, hp0]
    · have hne : (Finset.univ : Finset (Fin P₂.dnfs.length)).Nonempty := by
        have : 0 < P₂.dnfs.length := Nat.pos_of_ne_zero h0
        exact ⟨⟨0, this⟩, Finset.mem_univ _⟩
      have hlt_sum := Finset.sum_lt_sum (fun i _ => (hnone i).le)
        (let ⟨i₀, hi₀⟩ := hne; ⟨i₀, hi₀, hnone i₀⟩)
      have hcard : ((Finset.univ : Finset (Fin P₂.dnfs.length)).card : ℝ) = (P₂.topCount : ℝ) := by
        simp [Pi3Circuit.topCount]
      have hsum_eq : (∑ _i : Fin P₂.dnfs.length, (1 : ℝ) / (n₂ : ℝ) ^ 4) =
          (P₂.topCount : ℝ) * ((1 : ℝ) / (n₂ : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      linarith only [hlt_sum, hsum_eq]
  linarith only [hprob_P₂, hunion, hsum_lt, htop_bound]

-- Pack Step 1 width reduction + sub-cube projection so `ρ₁`, `e`, and `cor17` stay opaque
-- inside `depth3_pi3_lb_of_dnf_lb`.
private theorem step1_width_reduce_subcube {n : ℕ} {eps : ℝ} (P : Pi3Circuit n)
    (_heps0 : 0 < eps) (heps1 : eps < 1) (hlog48 : 48 ≤ Real.log (n : ℝ))
    (h1_eps_log : 1 ≤ eps * Real.log (n : ℝ))
    (hprom : ComputesPromiseMaj n eps P.eval)
    (hcl_ge1 : 1 ≤ P.clauseCount) (hcl_lt_n3 : (P.clauseCount : ℝ) < (n : ℝ) ^ 3) :
    ∃ (n₂ w₁ : ℕ) (P₂ : Pi3Circuit n₂),
      1 ≤ w₁ ∧
      (w₁ : ℝ) ≤ 13 * (Real.log (n : ℝ)) ^ 2 ∧
      (n : ℝ) / 2 ≤ (n₂ : ℝ) ∧
      (n₂ : ℝ) ≤ (n : ℝ) ∧
      16 ≤ Real.log (n₂ : ℝ) ∧
      P₂.topCount = P.topCount ∧
      P₂.clauseCount ≤ P.clauseCount ∧
      (∀ D ∈ P₂.dnfs, ∀ C ∈ D, C.width ≤ w₁) ∧
      ComputesPromiseMaj n₂ (eps - 1 / Real.log (n : ℝ)) P₂.eval ∧
      (∀ D ∈ P₂.dnfs, ∃ D₀ ∈ P.dnfs, IsMonotoneDNF D₀ → IsMonotoneDNF D) := by
  have hn_pos_r : (0 : ℝ) < n := nat_pos_of_two_le_log (by linarith only [hlog48])
  have hn_pos : 0 < n := by exact_mod_cast hn_pos_r
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog48]
  have hn_ge2 : 2 ≤ n := by
    have h2 : (2 : ℝ) < Real.exp 48 := by linarith only [Real.add_one_le_exp (48 : ℝ)]
    have hexp_le : Real.exp 48 ≤ (n : ℝ) := by
      calc Real.exp 48 ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog48
        _ = (n : ℝ) := Real.exp_log hn_pos_r
    exact_mod_cast (h2.le.trans hexp_le)
  have hF_all_le : P.clauseUnion.card ≤ P.clauseCount := P.distinctClauses_le_clauseCount
  have hF_all_ge1 : 1 ≤ P.clauseUnion.card := by
    by_contra h0
    have hemp : P.clauseUnion = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcl0 : P.clauseCount = 0 := by
      unfold Pi3Circuit.clauseCount
      have hall0 : ∀ D ∈ P.dnfs, D.card = 0 := fun D hD =>
        Finset.card_eq_zero.mpr (Finset.subset_empty.mp ((P.mem_subset_clauseUnion hD).trans hemp.le))
      have hlist_zero : ∀ L : List (NormDNF n),
          (∀ D ∈ L, D.card = 0) → (L.map Finset.card).sum = 0 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons D ds ih =>
            simp only [List.map_cons, List.sum_cons,
              hL D (List.mem_cons.mpr (Or.inl rfl)), zero_add]
            exact ih (fun E hE => hL E (List.mem_cons_of_mem D hE))
      exact hlist_zero P.dnfs hall0
    omega
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    linarith only [Real.add_one_le_exp (Real.log (n : ℝ)), Real.exp_log hn_pos_r]
  obtain ⟨ρ₁, hρ₁_sz, hρ₁_b_le, hρ₁_wide⟩ :=
    cor17_nonmonotone_width_reduction hn_pos (by linarith only [hlog48]) hlog_le_n P.clauseUnion
  let w₁ : ℕ := Nat.ceil (4 * Real.log (n : ℝ) * Real.log (P.clauseUnion.card : ℝ)) + 1
  have hw₁_ge1 : 1 ≤ w₁ := Nat.le_add_left 1 _
  have hlogF_le : Real.log (P.clauseUnion.card : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have hF_pos : (0 : ℝ) < P.clauseUnion.card := by exact_mod_cast hF_all_ge1
    have hF_le : (P.clauseUnion.card : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : (P.clauseUnion.card : ℝ) ≤ (P.clauseCount : ℝ) := by exact_mod_cast hF_all_le
      linarith only [this, hcl_lt_n3]
    calc Real.log (P.clauseUnion.card : ℝ) ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log hF_pos hF_le
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]
  have hw₁_ub : (w₁ : ℝ) ≤ 13 * (Real.log (n : ℝ)) ^ 2 := by
    have hceil := Nat.ceil_lt_add_one (by
      have hF1 : (1 : ℝ) ≤ P.clauseUnion.card := by exact_mod_cast hF_all_ge1
      have := Real.log_nonneg hF1
      positivity : 0 ≤ 4 * Real.log (n : ℝ) * Real.log (P.clauseUnion.card : ℝ))
    have h2 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog48]
    have hmul : 4 * Real.log (n : ℝ) * Real.log (P.clauseUnion.card : ℝ) ≤
        4 * Real.log (n : ℝ) * (3 * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogF_le (by positivity)
    dsimp [w₁]
    push_cast
    linarith only [hceil, h2, hmul]
  have hρ₁_sz_r : (restrSize ρ₁ : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have h1 : (restrSize ρ₁ : ℝ) ≤ (Nat.floor ((n : ℝ) / Real.log (n : ℝ)) : ℝ) :=
      by exact_mod_cast hρ₁_sz
    exact h1.trans hρ₁_b_le
  let n₂ : ℕ := (freeVars ρ₁).card
  let e : Fin n₂ ≃ ↥(freeVars ρ₁) := (Fintype.equivFinOfCardEq (by simp [n₂])).symm
  have hpart : restrSize ρ₁ + n₂ = n := restrSize_add_freeVars_card ρ₁
  have hpart_r : (restrSize ρ₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hpart
  have hn₂_half : (n : ℝ) / 2 ≤ (n₂ : ℝ) := by
    have hdiv6 : (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) / 6 :=
      div_le_div_of_nonneg_left hn_pos_r.le (by norm_num) (by linarith only [hlog48])
    linarith only [hpart_r, hρ₁_sz_r, hdiv6]
  have hn₂_le_n : (n₂ : ℝ) ≤ (n : ℝ) := by
    have : n₂ ≤ n := by omega
    exact_mod_cast this
  have hlogn₂_ge16 : 16 ≤ Real.log (n₂ : ℝ) := by
    have hln2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have heq : Real.log ((n : ℝ) / 2) = Real.log (n : ℝ) - Real.log 2 :=
      Real.log_div hn_pos_r.ne' (by norm_num)
    have hle := Real.log_le_log (by positivity : 0 < (n : ℝ) / 2) hn₂_half
    linarith only [hlog48, hln2, heq, hle]
  let P₂ : Pi3Circuit n₂ := projPi3 e (P.restrict ρ₁)
  refine ⟨n₂, w₁, P₂, hw₁_ge1, hw₁_ub, hn₂_half, hn₂_le_n, hlogn₂_ge16, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P₂, projPi3, Pi3Circuit.restrict, Pi3Circuit.topCount]
  · have hlist : ∀ L : List (NormDNF n),
        (((L.map (restrictDNF ρ₁)).map (projDNF e)).map Finset.card).sum ≤
          (L.map Finset.card).sum := by
      intro L
      induction L with
      | nil => simp
      | cons D ds ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : (projDNF e (restrictDNF ρ₁ D)).card ≤ (restrictDNF ρ₁ D).card :=
            Finset.card_image_le
          have h2 : (restrictDNF ρ₁ D).card ≤ D.card := restrictDNF_card_le ρ₁ D
          omega
    exact hlist P.dnfs
  · intro D hD C hCD
    simp only [P₂, projPi3, Pi3Circuit.restrict, List.mem_map] at hD
    rcases hD with ⟨D₁, ⟨D₀, hD₀, rfl⟩, rfl⟩
    simp only [projDNF, Finset.mem_image] at hCD
    rcases hCD with ⟨C₁, hC₁, rfl⟩
    have hsub : restrictDNF ρ₁ D₀ ⊆ restrictDNF ρ₁ P.clauseUnion :=
      restrictDNF_subset ρ₁ (P.mem_subset_clauseUnion hD₀)
    exact (projClause_width_le e C₁).trans (hρ₁_wide C₁ (hsub hC₁))
  · exact projPi3_restrict_promiseMaj hn_ge2 heps1 h1_eps_log rfl hρ₁_sz_r e P hprom
  · intro D hD
    simp only [P₂, projPi3, Pi3Circuit.restrict, List.mem_map] at hD
    rcases hD with ⟨D₁, ⟨D₀, hD₀, rfl⟩, rfl⟩
    exact ⟨D₀, hD₀, fun hm => isMonotoneDNF_projDNF e (isMonotoneDNF_restrictDNF ρ₁ hm)⟩

-- Shared Step-1/Step-2 lower-bound engine driving both Theorem 3 (monotone) and Theorem 4 (general).
private theorem depth3_pi3_lb_of_dnf_lb {n : ℕ} {eps : ℝ} (P : Pi3Circuit n)
    (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (hlog_large : (2000000 : ℝ) / eps ^ 2 ≤ Real.log (n : ℝ))
    (hprom : ComputesPromiseMaj n eps P.eval)
    (γ : ℝ → ℝ) (C_L C_shift C_total : ℝ)
    (hγ_lt3 : γ eps < 3)
    (hγq_gt2 : ∀ q : ℝ, 0 < q → q < eps → 2 < γ q)
    (hγq_lt3 : ∀ q : ℝ, 0 < q → q < eps → γ q < 3)
    (hshift : ∀ q : ℝ, 0 < q → q < eps → γ eps - γ q ≤ C_shift * (eps - q))
    (hC_L : 0 ≤ C_L) (hC_L_ub : C_L ≤ 16) (hC_shift : 0 ≤ C_shift)
    (hC_tot : (1248 : ℝ) * Real.exp (C_L + 3 * C_shift) ≤ Real.exp C_total)
    (hdnf_lb : ∀ {n₂ : ℕ} {q q_maj : ℝ} (D : NormDNF n₂),
      (∃ D₀ ∈ P.dnfs, IsMonotoneDNF D₀ → IsMonotoneDNF D) →
      0 < q → q ≤ q_maj → q_maj < 1 / 2 →
      (∀ y : BoolVec n₂, MajOne n₂ q_maj y → evalDNF D y = true) →
      (1 : ℝ) / (n₂ : ℝ) ^ 4 ≤ dEpsProb n₂ q (fun y => !(evalDNF D y)) →
      16 ≤ Real.log (n₂ : ℝ) →
      1 ≤ cor14Width n₂ q →
      16 * (4 + 1) * (Real.log (n₂ : ℝ)) ^ 3 ≤ q ^ 2 * (n₂ : ℝ) →
      q * (n₂ : ℝ) ^ (γ q - 1) / (Real.exp C_L * (Real.log (n₂ : ℝ)) ^ 6) ≤ (D.card : ℝ)) :
    eps ^ 3 * (n : ℝ) ^ (γ eps) / (Real.exp C_total * (Real.log (n : ℝ)) ^ 10) ≤
      (P.gateCount : ℝ) := by
  by_contra hlt
  push Not at hlt
  have heps2_pos : 0 < eps ^ 2 := sq_pos_of_pos heps0
  have heps2_lt : eps ^ 2 < 1 / 4 := by nlinarith only [heps0, heps_half]
  have hlog_ge_big : (8000000 : ℝ) ≤ Real.log (n : ℝ) := by
    have hdiv_ge : (8000000 : ℝ) ≤ (2000000 : ℝ) / eps ^ 2 := by
      rw [le_div_iff₀ heps2_pos]; linarith only [heps2_lt]
    exact hdiv_ge.trans hlog_large
  have hlog_ge48 : (48 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlog_ge_big]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_ge48]
  have h24_eps : 24 / eps ≤ Real.log (n : ℝ) := by
    have h1 : 24 / eps ≤ (2000000 : ℝ) / eps ^ 2 := by
      rw [div_le_div_iff₀ heps0 heps2_pos]; nlinarith only [heps0, heps_half]
    exact h1.trans hlog_large
  have hn_pos_r : (0 : ℝ) < n := nat_pos_of_two_le_log (by linarith only [hlog_ge48])
  have hn_pos : 0 < n := by exact_mod_cast hn_pos_r
  have hn_ge32 : 32 ≤ n := by
    have h32 : (32 : ℝ) < Real.exp 48 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hle : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
      rw [← Real.exp_nat_mul] at hle
      have hlt5 : Real.exp ((5 : ℕ) * 1) < Real.exp 48 := Real.exp_lt_exp.mpr (by norm_num)
      linarith only [hle, hlt5]
    have hexp_le : Real.exp 48 ≤ (n : ℝ) := by
      calc Real.exp 48 ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog_ge48
        _ = (n : ℝ) := Real.exp_log hn_pos_r
    exact_mod_cast (h32.le.trans hexp_le)
  have hn_ge2 : 2 ≤ n := by omega
  have hn_ge1_r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hC_tot0 : 0 ≤ C_total := by
    have h1 : (1 : ℝ) < 1248 * Real.exp (C_L + 3 * C_shift) := by
      have : 1 ≤ Real.exp (C_L + 3 * C_shift) := Real.one_le_exp (by linarith only [hC_L, hC_shift])
      linarith only [this]
    have hexp_gt1 : 1 < Real.exp C_total := h1.trans_le hC_tot
    by_contra hneg
    have hle1 := Real.exp_le_one_iff.mpr (le_of_not_ge hneg)
    linarith only [hexp_gt1, hle1]
  have hbound_le_n3 :
      eps ^ 3 * (n : ℝ) ^ (γ eps) / (Real.exp C_total * (Real.log (n : ℝ)) ^ 10) ≤
        (n : ℝ) ^ 3 := by
    have hpow_le : (n : ℝ) ^ (γ eps) ≤ (n : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1_r hγ_lt3.le
    have hpow_eq : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by norm_cast
    have heps3_le : eps ^ 3 ≤ 1 := by nlinarith only [heps0, heps_half, heps2_lt]
    have hden_ge1 : 1 ≤ Real.exp C_total * (Real.log (n : ℝ)) ^ 10 := by
      have hexp1 : 1 ≤ Real.exp C_total := Real.one_le_exp hC_tot0
      have hlog1 : 1 ≤ (Real.log (n : ℝ)) ^ 10 := one_le_pow₀ (by linarith only [hlog_ge48])
      nlinarith only [hexp1, hlog1]
    calc eps ^ 3 * (n : ℝ) ^ (γ eps) / (Real.exp C_total * (Real.log (n : ℝ)) ^ 10)
        ≤ 1 * (n : ℝ) ^ 3 / 1 :=
          div_le_div₀ (by positivity)
            (mul_le_mul heps3_le (hpow_le.trans_eq hpow_eq) (by positivity) zero_le_one)
            zero_lt_one hden_ge1
      _ = (n : ℝ) ^ 3 := by ring
  have hgate_lt_n3 : (P.gateCount : ℝ) < (n : ℝ) ^ 3 := hlt.trans_le hbound_le_n3
  have heps1 : eps < 1 := by linarith only [heps_half]
  have hcl_ge1 : 1 ≤ P.clauseCount := P.one_le_clauseCount heps0 heps1 hprom
  have hcl_le_gate : P.clauseCount ≤ P.gateCount := by unfold Pi3Circuit.gateCount; omega
  have htop_le_gate : P.topCount ≤ P.gateCount := by unfold Pi3Circuit.gateCount; omega
  have hcl_lt_n3 : (P.clauseCount : ℝ) < (n : ℝ) ^ 3 := by
    have : (P.clauseCount : ℝ) ≤ (P.gateCount : ℝ) := by exact_mod_cast hcl_le_gate
    linarith only [this, hgate_lt_n3]
  have htop_lt_n3 : (P.topCount : ℝ) < (n : ℝ) ^ 3 := by
    have : (P.topCount : ℝ) ≤ (P.gateCount : ℝ) := by exact_mod_cast htop_le_gate
    linarith only [this, hgate_lt_n3]
  have h1_eps_log : 1 ≤ eps * Real.log (n : ℝ) := by
    have h24 : 24 ≤ Real.log (n : ℝ) * eps := (div_le_iff₀ heps0).mp h24_eps
    linarith only [h24]
  let eps₂ : ℝ := eps - 1 / Real.log (n : ℝ)
  obtain ⟨n₂, w₁, P₂, hw₁_ge1, hw₁_ub, hn₂_half, hn₂_le_n, hlogn₂_ge16, hP₂_top, hP₂_cl,
      hP₂_wide, hprom₂, hP₂_orig⟩ :=
    step1_width_reduce_subcube P heps0 heps1 hlog_ge48 h1_eps_log hprom hcl_ge1 hcl_lt_n3
  have hn₂_pos_r : (0 : ℝ) < n₂ := by linarith only [hn₂_half, hn_pos_r]
  have hn₂_pos : 0 < n₂ := by exact_mod_cast hn₂_pos_r
  have hn₂_ge1_r : (1 : ℝ) ≤ n₂ := by exact_mod_cast hn₂_pos
  have hlogn₂_le : Real.log (n₂ : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hn₂_pos_r hn₂_le_n
  -- Parameters on sub-cube `n₂`
  let q : ℝ := eps - 3 / Real.log (n : ℝ)
  let q_maj : ℝ := eps - 2 / Real.log (n : ℝ)
  have hq_ge : 7 / 8 * eps ≤ q := by
    have h1 : 3 / Real.log (n : ℝ) ≤ eps / 8 := by
      rw [div_le_div_iff₀ hlog_pos (by norm_num)]
      have h2 := (div_le_iff₀ heps0).mp h24_eps
      nlinarith only [h2]
    dsimp [q]; linarith only [h1]
  have hq_half_eps : eps / 2 ≤ q := by linarith only [heps0, hq_ge]
  have hq0 : 0 < q := by linarith only [heps0, hq_half_eps]
  have hq_maj_le : q ≤ q_maj := by
    have h1 : (2 : ℝ) / Real.log (n : ℝ) ≤ 3 / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
    dsimp [q, q_maj]; linarith only [h1]
  have hqmaj_eps₂ : q_maj < eps₂ := by
    have h1 : (1 : ℝ) / Real.log (n : ℝ) < 2 / Real.log (n : ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hlog_pos
    dsimp [q_maj, eps₂]; linarith only [h1]
  have hqmaj_half : q_maj < 1 / 2 := by
    have h1 : 0 < 2 / Real.log (n : ℝ) := by positivity
    dsimp [q_maj]; linarith only [heps_half, h1]
  have hq_eps : q < eps := by
    have h1 : 0 < 3 / Real.log (n : ℝ) := by positivity
    dsimp [q]; linarith only [h1]
  -- Side conditions for `Lemma 18` / `Lemma 19` on `(n₂, q)`
  have hpoly5 : (32 : ℝ) / eps ^ 2 * (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) := by
    apply poly5_log_le_n (by positivity) (by linarith only [hlog_ge48])
    calc (32 : ℝ) / eps ^ 2 * 6 ^ 6 = 1492992 / eps ^ 2 := by ring
      _ ≤ (2000000 : ℝ) / eps ^ 2 := div_le_div_of_nonneg_right (by norm_num) heps2_pos.le
      _ ≤ Real.log (n : ℝ) := hlog_large
  have hlogn_pow5_ub : (Real.log (n : ℝ)) ^ 5 ≤ eps ^ 2 * (n : ℝ) / 32 := by
    have hmul : (32 : ℝ) * (Real.log (n : ℝ)) ^ 5 ≤ eps ^ 2 * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hpoly5 heps2_pos.le
      have hid : eps ^ 2 * ((32 : ℝ) / eps ^ 2 * (Real.log (n : ℝ)) ^ 5) =
          32 * (Real.log (n : ℝ)) ^ 5 := by field_simp [heps2_pos.ne']
      linarith only [h1, hid]
    linarith only [hmul]
  have hqln_ge_half : 1 / 2 ≤ -Real.log q :=
    half_le_neg_log_of_le_half hq0 (by linarith only [hq_maj_le, hqmaj_half])
  have hqln2_ge : 1 / 4 ≤ (Real.log q) ^ 2 := by nlinarith only [hqln_ge_half]
  have hq2_ge : eps ^ 2 / 4 ≤ q ^ 2 := by nlinarith only [heps0, hq_half_eps]
  have hlogn₂_pow5_ub : (Real.log (n₂ : ℝ)) ^ 5 ≤ q ^ 2 * (Real.log q) ^ 2 * (n₂ : ℝ) := by
    have hpow : (Real.log (n₂ : ℝ)) ^ 5 ≤ (Real.log (n : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by linarith only [hlogn₂_ge16]) hlogn₂_le 5
    have hprod_ge : eps ^ 2 / 32 * (n : ℝ) ≤ q ^ 2 * (Real.log q) ^ 2 * (n₂ : ℝ) := by
      have h1 : (eps ^ 2 / 4) * (1 / 4) * ((n : ℝ) / 2) ≤
          q ^ 2 * (Real.log q) ^ 2 * (n₂ : ℝ) := by
        refine mul_le_mul (mul_le_mul hq2_ge hqln2_ge (by positivity) (by positivity))
          hn₂_half (by positivity) (by positivity)
      linarith only [h1]
    linarith only [hpow, hlogn_pow5_ub, hprod_ge]
  have hw1 : 1 ≤ cor14Width n₂ q := by
    unfold cor14Width
    apply Nat.floor_pos.mpr
    rw [Real.logb, one_div, Real.log_inv]
    have hqln_pos : 0 < -Real.log q := by linarith only [hqln_ge_half]
    rw [le_div_iff₀ hqln_pos, one_mul, ← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr hq0)
    have hpow5_pos : 0 < (Real.log (n₂ : ℝ)) ^ 5 := pow_pos (by linarith only [hlogn₂_ge16]) 5
    rw [le_div_iff₀ hpow5_pos, inv_mul_eq_div, div_le_iff₀ hq0]
    linarith only [hlogn₂_pow5_ub]
  have hchern : 16 * (4 + 1) * (Real.log (n₂ : ℝ)) ^ 3 ≤ q ^ 2 * (n₂ : ℝ) := by
    have h1 : (80 : ℝ) * (Real.log (n₂ : ℝ)) ^ 3 ≤ (Real.log (n₂ : ℝ)) ^ 5 := by
      have hsq : (80 : ℝ) ≤ (Real.log (n₂ : ℝ)) ^ 2 := by nlinarith only [hlogn₂_ge16]
      calc (80 : ℝ) * (Real.log (n₂ : ℝ)) ^ 3 ≤
            (Real.log (n₂ : ℝ)) ^ 2 * (Real.log (n₂ : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg (by linarith only [hlogn₂_ge16]) 3)
        _ = (Real.log (n₂ : ℝ)) ^ 5 := by ring
    have hpow5 : (Real.log (n₂ : ℝ)) ^ 5 ≤ (Real.log (n : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by linarith only [hlogn₂_ge16]) hlogn₂_le 5
    have h2 : eps ^ 2 * (n : ℝ) / 32 ≤ q ^ 2 * (n₂ : ℝ) := by
      have hprod : (eps ^ 2 / 4) * ((n : ℝ) / 2) ≤ q ^ 2 * (n₂ : ℝ) :=
        mul_le_mul hq2_ge hn₂_half (by positivity) (by positivity)
      have hid : (eps ^ 2 / 4) * ((n : ℝ) / 2) = eps ^ 2 * (n : ℝ) / 8 := by ring
      have hpos : 0 ≤ eps ^ 2 * (n : ℝ) := by positivity
      linarith only [hprod, hid, hpos]
    linarith only [h1, hpow5, hlogn_pow5_ub, h2]
  -- Step 2: calibrate dynamic threshold `θ` to the `Lemma 18` / `Lemma 19` threshold
  let θ : ℝ := q * (n₂ : ℝ) ^ (γ q - 1) / (Real.exp C_L * (Real.log (n₂ : ℝ)) ^ 6)
  have hγq_gt2' := hγq_gt2 q hq0 hq_eps
  have hγq_lt3' := hγq_lt3 q hq0 hq_eps
  have hθ_ge1 : 1 ≤ θ := by
    have hn₂_rpow : (n₂ : ℝ) ≤ (n₂ : ℝ) ^ (γ q - 1) := by
      calc (n₂ : ℝ) = (n₂ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n₂ : ℝ) ^ (γ q - 1) := Real.rpow_le_rpow_of_exponent_le hn₂_ge1_r (by linarith)
    have h1 : 4 * Real.exp C_L * (Real.log (n : ℝ)) ^ 6 ≤ eps * (n : ℝ) := by
      let x := Real.log (n : ℝ)
      have hx6 : x ^ 6 ≤ 12 ^ 6 * Real.exp (x / 2) := by
        have hlin : x / 12 ≤ Real.exp (x / 12) := by
          linarith only [Real.add_one_le_exp (x / 12)]
        have hpow : (x / 12) ^ 6 ≤ (Real.exp (x / 12)) ^ 6 := pow_le_pow_left₀ (by positivity) hlin 6
        rw [← Real.exp_nat_mul] at hpow
        have harg : (↑(6 : ℕ) : ℝ) * (x / 12) = x / 2 := by norm_num; ring
        rw [harg] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 12 ^ 6)
        have hid : (12 : ℝ) ^ 6 * (x / 12) ^ 6 = x ^ 6 := by ring
        linarith only [hmul, hid]
      have h1eps : 1 / eps ≤ 4 * Real.exp (x / 4) := by
        have hlin : x / 4 ≤ Real.exp (x / 4) := by
          linarith only [Real.add_one_le_exp (x / 4)]
        have h24 : 24 ≤ Real.log (n : ℝ) * eps := (div_le_iff₀ heps0).mp h24_eps
        have h1 : 1 / eps ≤ x / 24 := by
          rw [div_le_div_iff₀ heps0 (by norm_num)]
          dsimp [x]
          linarith only [h24]
        have hx_pos : 0 < x := hlog_pos
        linarith only [h1, hlin, hx_pos]
      have hconst_exp : 16 * Real.exp C_L * (12 : ℝ) ^ 6 ≤ Real.exp (x / 4) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h16 : (16 : ℝ) ≤ Real.exp 4 := by
          have hp := pow_le_pow_left₀ (by norm_num) h2e 4
          rw [← Real.exp_nat_mul] at hp; simpa using (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans hp
        have h12_6 : (12 : ℝ) ^ 6 ≤ Real.exp 22 := by
          have h12_le : (12 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 22 := by norm_num
          have hp := pow_le_pow_left₀ (by norm_num) h2e 22
          rw [← Real.exp_nat_mul] at hp
          exact h12_le.trans (by simpa using hp)
        calc 16 * Real.exp C_L * (12 : ℝ) ^ 6
            ≤ Real.exp 4 * Real.exp C_L * Real.exp 22 :=
              mul_le_mul (mul_le_mul h16 le_rfl (Real.exp_pos _).le (Real.exp_pos _).le)
                h12_6 (by positivity) (by positivity)
          _ = Real.exp (4 + C_L + 22) := by rw [Real.exp_add, Real.exp_add]
          _ ≤ Real.exp (x / 4) := Real.exp_le_exp.mpr (by
              dsimp [x]; linarith only [hlog_ge_big, hC_L_ub])
      have hmul1 : 4 * Real.exp C_L * x ^ 6 * (1 / eps) ≤
          (16 * Real.exp C_L * 12 ^ 6) * Real.exp (x / 2) * Real.exp (x / 4) := by
        calc 4 * Real.exp C_L * x ^ 6 * (1 / eps)
            ≤ 4 * Real.exp C_L * (12 ^ 6 * Real.exp (x / 2)) * (4 * Real.exp (x / 4)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hx6 (by positivity))
                h1eps (by positivity) (by positivity)
          _ = (16 * Real.exp C_L * 12 ^ 6) * Real.exp (x / 2) * Real.exp (x / 4) := by ring
      have hmul2 : (16 * Real.exp C_L * 12 ^ 6) * Real.exp (x / 2) * Real.exp (x / 4) ≤
          (n : ℝ) := by
        calc (16 * Real.exp C_L * 12 ^ 6) * Real.exp (x / 2) * Real.exp (x / 4)
            ≤ Real.exp (x / 4) * Real.exp (x / 2) * Real.exp (x / 4) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hconst_exp (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = Real.exp x := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ = (n : ℝ) := Real.exp_log hn_pos_r
      have hle := hmul1.trans hmul2
      have hmul_eps := mul_le_mul_of_nonneg_left hle heps0.le
      have hid : eps * (4 * Real.exp C_L * x ^ 6 * (1 / eps)) = 4 * Real.exp C_L * x ^ 6 := by
        field_simp [heps0.ne']
      linarith only [hmul_eps, hid]
    have hnum_ge : Real.exp C_L * (Real.log (n₂ : ℝ)) ^ 6 ≤ q * (n₂ : ℝ) ^ (γ q - 1) := by
      have hden_le : (Real.log (n₂ : ℝ)) ^ 6 ≤ (Real.log (n : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (by linarith only [hlogn₂_ge16]) hlogn₂_le 6
      have hnum_lb : eps / 4 * (n : ℝ) ≤ q * (n₂ : ℝ) ^ (γ q - 1) := by
        have h1 : (eps / 2) * ((n : ℝ) / 2) ≤ q * (n₂ : ℝ) :=
          mul_le_mul hq_half_eps hn₂_half (by positivity) (by positivity)
        have h2 : q * (n₂ : ℝ) ≤ q * (n₂ : ℝ) ^ (γ q - 1) :=
          mul_le_mul_of_nonneg_left hn₂_rpow hq0.le
        linarith only [h1, h2]
      calc Real.exp C_L * (Real.log (n₂ : ℝ)) ^ 6
          ≤ Real.exp C_L * (Real.log (n : ℝ)) ^ 6 :=
            mul_le_mul_of_nonneg_left hden_le (Real.exp_pos _).le
        _ ≤ eps / 4 * (n : ℝ) := by linarith only [h1]
        _ ≤ q * (n₂ : ℝ) ^ (γ q - 1) := hnum_lb
    dsimp [θ]
    exact (one_le_div (by positivity)).mpr hnum_ge
  let T : ℕ := Nat.floor ((n₂ : ℝ) / (Real.log (n : ℝ) * (w₁ : ℝ)))
  have hw₁_pos_r : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast hw₁_ge1
  have hT_arg_ge2 : 2 ≤ (n₂ : ℝ) / (Real.log (n : ℝ) * (w₁ : ℝ)) := by
    have hden_le : Real.log (n : ℝ) * (w₁ : ℝ) ≤ 13 * (Real.log (n : ℝ)) ^ 3 := by
      calc Real.log (n : ℝ) * (w₁ : ℝ)
          ≤ Real.log (n : ℝ) * (13 * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hw₁_ub hlog_pos.le
        _ = 13 * (Real.log (n : ℝ)) ^ 3 := by ring
    have h26_le : 26 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) / 2 := by
      have h1 : 52 * (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ 5 := by
        have hsq : (52 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog_ge48]
        calc 52 * (Real.log (n : ℝ)) ^ 3
            ≤ (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_right hsq (pow_nonneg hlog_pos.le 3)
          _ = (Real.log (n : ℝ)) ^ 5 := by ring
      have h2 : (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) / 128 := by
        have hmul : eps ^ 2 * (n : ℝ) ≤ (1 / 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right heps2_lt.le hn_pos_r.le
        linarith only [hlogn_pow5_ub, hmul]
      have h3pos : 0 ≤ (Real.log (n : ℝ)) ^ 3 := pow_nonneg hlog_pos.le 3
      linarith only [h1, h2, h3pos]
    rw [le_div_iff₀ (mul_pos hlog_pos hw₁_pos_r)]
    linarith only [hden_le, h26_le, hn₂_half]
  have hT_lb : (n : ℝ) / (52 * (Real.log (n : ℝ)) ^ 3) ≤ (T : ℝ) := by
    have h1 : (n₂ : ℝ) / (Real.log (n : ℝ) * (w₁ : ℝ)) / 2 ≤ (T : ℝ) := by
      have hlt_fl := Nat.lt_floor_add_one ((n₂ : ℝ) / (Real.log (n : ℝ) * (w₁ : ℝ)))
      dsimp [T]; linarith only [hT_arg_ge2, hlt_fl]
    have h2 : (n : ℝ) / (52 * (Real.log (n : ℝ)) ^ 3) ≤
        (n₂ : ℝ) / (Real.log (n : ℝ) * (w₁ : ℝ)) / 2 := by
      have hnum : (n : ℝ) / 2 ≤ (n₂ : ℝ) := hn₂_half
      have hden : Real.log (n : ℝ) * (w₁ : ℝ) ≤ 13 * (Real.log (n : ℝ)) ^ 3 := by
        calc Real.log (n : ℝ) * (w₁ : ℝ)
            ≤ Real.log (n : ℝ) * (13 * (Real.log (n : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hw₁_ub hlog_pos.le
          _ = 13 * (Real.log (n : ℝ)) ^ 3 := by ring
      have hdiv : ((n : ℝ) / 2) / (13 * (Real.log (n : ℝ)) ^ 3) ≤
          (n₂ : ℝ) / (Real.log (n : ℝ) * (w₁ : ℝ)) :=
        div_le_div₀ (by positivity) hnum (mul_pos hlog_pos hw₁_pos_r) hden
      have hdiv2 := div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 2)
      have hid : ((n : ℝ) / 2) / (13 * (Real.log (n : ℝ)) ^ 3) / 2 =
          (n : ℝ) / (52 * (Real.log (n : ℝ)) ^ 3) := by ring
      linarith only [hdiv2, hid]
    exact h2.trans h1
  have hT_sz_ub : (T : ℝ) * (w₁ : ℝ) ≤ (n₂ : ℝ) / Real.log (n : ℝ) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ (n₂ : ℝ) / (Real.log (n : ℝ) * (w₁ : ℝ)))
    have hmul := mul_le_mul_of_nonneg_right hfl hw₁_pos_r.le
    have hid : (n₂ : ℝ) / (Real.log (n : ℝ) * (w₁ : ℝ)) * (w₁ : ℝ) =
        (n₂ : ℝ) / Real.log (n : ℝ) := by field_simp [hlog_pos.ne', hw₁_pos_r.ne']
    simpa [T, hid] using hmul
  obtain ⟨σ, hσ_sz, hσ_active⟩ :=
    greedy_dnf_elim_loop P₂ w₁ θ hθ_ge1 P.clauseCount hcl_ge1 hP₂_cl hP₂_wide T
  have hσ_sz_r : (restrSize σ : ℝ) ≤ (n₂ : ℝ) / Real.log (n : ℝ) := by
    have h1 : (restrSize σ : ℝ) ≤ ((T * w₁ : ℕ) : ℝ) := by exact_mod_cast hσ_sz
    push_cast at h1
    exact h1.trans hT_sz_ub
  -- Show `P₂.restrict σ` solves `ComputesPromiseMaj n₂ q_maj`
  have hprom_σ : ComputesPromiseMaj n₂ q_maj (P₂.restrict σ).eval := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [P₂.eval_restrict σ]
      apply hprom₂.1
      unfold MajZero at hy ⊢
      have hw : (hamWeight (fillRestr σ y) : ℝ) ≤ (hamWeight y : ℝ) + (restrSize σ : ℝ) := by
        exact_mod_cast (fillRestr_weight_and_zeros_le σ y).1
      have hid : q_maj * (n₂ : ℝ) + (n₂ : ℝ) / Real.log (n : ℝ) = eps₂ * (n₂ : ℝ) := by
        dsimp [q_maj, eps₂]; ring
      linarith only [hy, hw, hσ_sz_r, hid]
    · rw [P₂.eval_restrict σ]
      apply hprom₂.2
      rw [majOne_iff_zeros_le] at hy ⊢
      have hz : ((n₂ - hamWeight (fillRestr σ y) : ℕ) : ℝ) ≤
          ((n₂ - hamWeight y : ℕ) : ℝ) + (restrSize σ : ℝ) := by
        exact_mod_cast (fillRestr_weight_and_zeros_le σ y).2
      have hid : q_maj * (n₂ : ℝ) + (n₂ : ℝ) / Real.log (n : ℝ) = eps₂ * (n₂ : ℝ) := by
        dsimp [q_maj, eps₂]; ring
      linarith only [hy, hz, hσ_sz_r, hid]
  -- Chebyshev lower bound on `Pr[(P₂ ↾ σ)(D_q) = 0] ≥ 1/2`
  have hcheb_cond : 2 * q ≤ (q_maj - q) ^ 2 * (n₂ : ℝ) := by
    have hgap : (q_maj - q) ^ 2 = 1 / (Real.log (n : ℝ)) ^ 2 := by
      dsimp [q_maj, q]; ring
    rw [hgap]
    have h1 : 2 * q ≤ 1 := by linarith only [hq_eps, heps_half]
    have h2 : (Real.log (n : ℝ)) ^ 2 ≤ (n₂ : ℝ) := by
      have hpow5 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 5 := by
        have h1p : 1 ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ (by linarith only [hlog_ge48])
        nlinarith only [hlog_ge48, h1p]
      have heps_n : eps ^ 2 * (n : ℝ) ≤ (1 / 4) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right heps2_lt.le hn_pos_r.le
      linarith only [hpow5, hlogn_pow5_ub, heps_n, hn₂_half]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    nlinarith only [h1, h2]
  have hq_lt_qmaj : q < q_maj := by
    have h1 : (2 : ℝ) / Real.log (n : ℝ) < 3 / Real.log (n : ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hlog_pos
    dsimp [q, q_maj]; linarith only [h1]
  have htop_bound : (P₂.topCount : ℝ) * ((1 : ℝ) / (n₂ : ℝ) ^ 4) ≤ 1 / 2 := by
    have hn3_le : 2 * (n : ℝ) ^ 3 ≤ (n₂ : ℝ) ^ 4 := by
      have hn2_4 : ((n : ℝ) / 2) ^ 4 ≤ (n₂ : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hn₂_half 4
      have hn_ge32_r : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge32
      have hpow : (32 : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
        calc (32 : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hn_ge32_r (pow_nonneg hn_pos_r.le 3)
          _ = (n : ℝ) ^ 4 := by ring
      have h32 : 2 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 / 16 := by linarith only [hpow]
      linarith only [hn2_4, h32]
    have htop_le : (P₂.topCount : ℝ) ≤ (n : ℝ) ^ 3 := by rw [hP₂_top]; exact htop_lt_n3.le
    rw [mul_one_div, div_le_div_iff₀ (pow_pos hn₂_pos_r 4) (by norm_num)]
    linarith only [hn3_le, htop_le]
  have hex_dnf := pi3_restrict_chebyshev_dnf P₂ σ hn₂_pos hq0.le hq_lt_qmaj
    (by linarith only [hq_eps, heps_half]) hcheb_cond hprom_σ htop_bound
  rcases hex_dnf with ⟨i₀, hi₀_prob⟩
  let D_surv := restrictDNF σ (P₂.dnfs.get i₀)
  have hD_orig : ∃ D₀ ∈ P.dnfs, IsMonotoneDNF D₀ → IsMonotoneDNF D_surv := by
    rcases hP₂_orig (P₂.dnfs.get i₀) (List.get_mem _ _) with ⟨D₀, hD₀, hm⟩
    exact ⟨D₀, hD₀, fun h0 => isMonotoneDNF_restrictDNF σ (hm h0)⟩
  have hD_maj : ∀ y : BoolVec n₂, MajOne n₂ q_maj y → evalDNF D_surv y = true := by
    intro y hy
    have hP_eval := hprom_σ.2 y hy
    unfold Pi3Circuit.eval Pi3Circuit.restrict at hP_eval
    rw [List.all_eq_true] at hP_eval
    exact hP_eval D_surv (List.mem_map.mpr ⟨P₂.dnfs.get i₀, List.get_mem _ _, rfl⟩)
  have hD_lb := hdnf_lb D_surv hD_orig hq0 hq_maj_le hqmaj_half hD_maj hi₀_prob hlogn₂_ge16 hw1 hchern
  have hi₀_active : i₀ ∈ activeDNFs P₂ θ σ := by
    classical
    simp only [activeDNFs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hD_lb⟩
    by_contra hnone_false
    push Not at hnone_false
    have hall_true : (fun y : BoolVec n₂ => !(evalDNF D_surv y)) = fun _ => false := by
      funext y
      have ht : evalDNF D_surv y = true := Bool.eq_true_of_not_eq_false (hnone_false y)
      simp [ht]
    have hp0 : dEpsProb n₂ q (fun y => !(evalDNF D_surv y)) = 0 := by
      rw [hall_true]; exact dEpsProb_const_false n₂ q
    have hp_pos : 0 < (1 : ℝ) / (n₂ : ℝ) ^ 4 := by positivity
    linarith only [hi₀_prob, hp0, hp_pos]
  have hactive_ge1 : (1 : ℝ) ≤ ((activeDNFs P₂ θ σ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i₀, hi₀_active⟩
  -- Derive final contradiction from `greedy_dnf_elim_loop`
  have hn₂_rpow : (n : ℝ) ^ (γ q - 1) / 4 ≤ (n₂ : ℝ) ^ (γ q - 1) := by
    have hpow_ge : ((n : ℝ) / 2) ^ (γ q - 1) ≤ (n₂ : ℝ) ^ (γ q - 1) :=
      Real.rpow_le_rpow (by positivity) hn₂_half (by linarith only [hγq_gt2'])
    have hdiv : ((n : ℝ) / 2) ^ (γ q - 1) = (n : ℝ) ^ (γ q - 1) / (2 : ℝ) ^ (γ q - 1) :=
      Real.div_rpow hn_pos_r.le (by norm_num) _
    have h2_ub : (2 : ℝ) ^ (γ q - 1) ≤ 4 := by
      have h1 : (2 : ℝ) ^ (γ q - 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγq_lt3'])
      have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith only [h1, h2]
    have hdiv_ge : (n : ℝ) ^ (γ q - 1) / 4 ≤ (n : ℝ) ^ (γ q - 1) / (2 : ℝ) ^ (γ q - 1) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos_r.le _) (Real.rpow_pos_of_pos (by norm_num) _) h2_ub
    linarith only [hpow_ge, hdiv, hdiv_ge]
  have hn_shift : (n : ℝ) ^ (γ eps - 1) / Real.exp (3 * C_shift) ≤ (n : ℝ) ^ (γ q - 1) := by
    have hdiff_le : (γ eps - γ q) * Real.log (n : ℝ) ≤ 3 * C_shift := by
      have hs := hshift q hq0 hq_eps
      have heq : eps - q = 3 / Real.log (n : ℝ) := by dsimp [q]; ring
      rw [heq] at hs
      have hmul := mul_le_mul_of_nonneg_right hs hlog_pos.le
      have hid : C_shift * (3 / Real.log (n : ℝ)) * Real.log (n : ℝ) = 3 * C_shift := by
        field_simp [hlog_pos.ne']
      linarith only [hmul, hid]
    have h1 : Real.exp ((γ eps - 1) * Real.log (n : ℝ)) / Real.exp (3 * C_shift) =
        Real.exp ((γ eps - 1) * Real.log (n : ℝ) - 3 * C_shift) := (Real.exp_sub _ _).symm
    have h2 : (γ eps - 1) * Real.log (n : ℝ) - 3 * C_shift ≤ (γ q - 1) * Real.log (n : ℝ) := by
      linarith only [hdiff_le]
    have h3 : Real.exp ((γ eps - 1) * Real.log (n : ℝ) - 3 * C_shift) ≤
        Real.exp ((γ q - 1) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr h2
    have hmc1 : Real.log (n : ℝ) * (γ eps - 1) = (γ eps - 1) * Real.log (n : ℝ) := by ring
    have hmc2 : Real.log (n : ℝ) * (γ q - 1) = (γ q - 1) * Real.log (n : ℝ) := by ring
    rw [Real.rpow_def_of_pos hn_pos_r, Real.rpow_def_of_pos hn_pos_r, hmc1, hmc2]
    linarith only [h1, h3]
  have hθT_lb :
      (eps ^ 3 * (n : ℝ) ^ (γ eps) / (Real.exp C_total * (Real.log (n : ℝ)) ^ 10)) *
        (3 * Real.log (n : ℝ)) ≤ θ * (T : ℝ) := by
    have hn_rpow_comb : (n : ℝ) ^ (γ eps - 1) * (n : ℝ) = (n : ℝ) ^ (γ eps) := by
      rw [← Real.rpow_add_one hn_pos_r.ne']
      congr 1; ring
    have hθ_lb : eps * (n : ℝ) ^ (γ eps - 1) /
        (8 * Real.exp (C_L + 3 * C_shift) * (Real.log (n : ℝ)) ^ 6) ≤ θ := by
      have hnum : eps / 2 * ((n : ℝ) ^ (γ eps - 1) / (4 * Real.exp (3 * C_shift))) ≤
          q * (n₂ : ℝ) ^ (γ q - 1) := by
        have hcomb : (n : ℝ) ^ (γ eps - 1) / (4 * Real.exp (3 * C_shift)) ≤
            (n₂ : ℝ) ^ (γ q - 1) := by
          have h1 : ((n : ℝ) ^ (γ eps - 1) / Real.exp (3 * C_shift)) / 4 ≤
              (n : ℝ) ^ (γ q - 1) / 4 := div_le_div_of_nonneg_right hn_shift (by norm_num)
          calc (n : ℝ) ^ (γ eps - 1) / (4 * Real.exp (3 * C_shift))
              = ((n : ℝ) ^ (γ eps - 1) / Real.exp (3 * C_shift)) / 4 := by ring
            _ ≤ (n : ℝ) ^ (γ q - 1) / 4 := h1
            _ ≤ (n₂ : ℝ) ^ (γ q - 1) := hn₂_rpow
        exact mul_le_mul hq_half_eps hcomb (by positivity) (by positivity)
      have hden : Real.exp C_L * (Real.log (n₂ : ℝ)) ^ 6 ≤ Real.exp C_L * (Real.log (n : ℝ)) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlogn₂_le 6) (Real.exp_pos _).le
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
      dsimp [θ]
      calc eps * (n : ℝ) ^ (γ eps - 1) /
            (8 * Real.exp (C_L + 3 * C_shift) * (Real.log (n : ℝ)) ^ 6)
          = (eps / 2 * ((n : ℝ) ^ (γ eps - 1) / (4 * Real.exp (3 * C_shift)))) /
              (Real.exp C_L * (Real.log (n : ℝ)) ^ 6) := by
              rw [Real.exp_add]; ring
        _ ≤ q * (n₂ : ℝ) ^ (γ q - 1) / (Real.exp C_L * (Real.log (n₂ : ℝ)) ^ 6) := hdiv
    have hprod := mul_le_mul hθ_lb hT_lb (by positivity) (by positivity)
    have h1248 : eps * (n : ℝ) ^ (γ eps) /
        (1248 * Real.exp (C_L + 3 * C_shift) * (Real.log (n : ℝ)) ^ 10) *
        (3 * Real.log (n : ℝ)) ≤ θ * (T : ℝ) := by
      calc eps * (n : ℝ) ^ (γ eps) /
            (1248 * Real.exp (C_L + 3 * C_shift) * (Real.log (n : ℝ)) ^ 10) *
            (3 * Real.log (n : ℝ))
          = (eps * (n : ℝ) ^ (γ eps - 1) /
              (8 * Real.exp (C_L + 3 * C_shift) * (Real.log (n : ℝ)) ^ 6)) *
              ((n : ℝ) / (52 * (Real.log (n : ℝ)) ^ 3)) := by
              rw [← hn_rpow_comb]
              have hne1 : Real.exp (C_L + 3 * C_shift) ≠ 0 := (Real.exp_pos _).ne'
              have hne2 : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
              field_simp [hne1, hne2]
              ring
        _ ≤ θ * (T : ℝ) := hprod
    have heps3_le : eps ^ 3 ≤ eps := by nlinarith only [heps0, heps_half, heps2_lt]
    have hC_step : eps ^ 3 * (n : ℝ) ^ (γ eps) / (Real.exp C_total * (Real.log (n : ℝ)) ^ 10) *
        (3 * Real.log (n : ℝ)) ≤
        eps * (n : ℝ) ^ (γ eps) / (1248 * Real.exp (C_L + 3 * C_shift) * (Real.log (n : ℝ)) ^ 10) *
        (3 * Real.log (n : ℝ)) := by
      have hnum_le : eps ^ 3 * (n : ℝ) ^ (γ eps) ≤ eps * (n : ℝ) ^ (γ eps) :=
        mul_le_mul_of_nonneg_right heps3_le (Real.rpow_nonneg hn_pos_r.le _)
      have hden_le : 1248 * Real.exp (C_L + 3 * C_shift) * (Real.log (n : ℝ)) ^ 10 ≤
          Real.exp C_total * (Real.log (n : ℝ)) ^ 10 :=
        mul_le_mul_of_nonneg_right hC_tot (pow_nonneg hlog_pos.le 10)
      have hdiv := div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    exact hC_step.trans h1248
  have hcl_pos : (0 : ℝ) < (P.clauseCount : ℝ) := by exact_mod_cast hcl_ge1
  have hcl_lt_bound : (P.clauseCount : ℝ) <
      eps ^ 3 * (n : ℝ) ^ (γ eps) / (Real.exp C_total * (Real.log (n : ℝ)) ^ 10) := by
    have hcl_r : (P.clauseCount : ℝ) ≤ (P.gateCount : ℝ) := by exact_mod_cast hcl_le_gate
    linarith only [hlt, hcl_r]
  have hlt_exp : 3 * Real.log (n : ℝ) < θ * (T : ℝ) / (P.clauseCount : ℝ) := by
    rw [lt_div_iff₀ hcl_pos]
    have h1 := mul_lt_mul_of_pos_right hcl_lt_bound (by positivity : 0 < 3 * Real.log (n : ℝ))
    linarith only [h1, hθT_lb]
  have hexp_lt : Real.exp (-θ * (T : ℝ) / (P.clauseCount : ℝ)) < Real.exp (-(3 * Real.log (n : ℝ))) := by
    have hneg : -θ * (T : ℝ) / (P.clauseCount : ℝ) = -(θ * (T : ℝ) / (P.clauseCount : ℝ)) := by ring
    exact Real.exp_lt_exp.mpr (by linarith only [hlt_exp, hneg])
  have hexp_n3 : Real.exp (-(3 * Real.log (n : ℝ))) = ((n : ℝ) ^ 3)⁻¹ := by
    have hlog3 : 3 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 3) := by
      rw [Real.log_pow]; norm_num
    rw [Real.exp_neg, hlog3, Real.exp_log (pow_pos hn_pos_r 3)]
  have htop_prod : (P₂.topCount : ℝ) * Real.exp (-θ * (T : ℝ) / (P.clauseCount : ℝ)) < 1 := by
    rw [hP₂_top]
    by_cases htop0 : P.topCount = 0
    · simp [htop0]
    · have htop_pos : (0 : ℝ) < P.topCount := by exact_mod_cast Nat.pos_of_ne_zero htop0
      calc (P.topCount : ℝ) * Real.exp (-θ * (T : ℝ) / (P.clauseCount : ℝ))
          < (P.topCount : ℝ) * Real.exp (-(3 * Real.log (n : ℝ))) :=
            mul_lt_mul_of_pos_left hexp_lt htop_pos
        _ = (P.topCount : ℝ) * ((n : ℝ) ^ 3)⁻¹ := by rw [hexp_n3]
        _ ≤ (n : ℝ) ^ 3 * ((n : ℝ) ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_right htop_lt_n3.le (by positivity)
        _ = 1 := mul_inv_cancel₀ (pow_pos hn_pos_r 3).ne'
  linarith only [hactive_ge1, hσ_active, htop_prod]

private theorem const_1248_le_exp_8 : (1248 : ℝ) ≤ Real.exp 8 := by
  have h1 : (1248 : ℝ) ≤ (2.7182818283 : ℝ) ^ 8 := by norm_num
  have h2 : (2.7182818283 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 8
  rw [← Real.exp_nat_mul] at h2
  have h2' : (2.7182818283 : ℝ) ^ 8 ≤ Real.exp 8 := by simpa using h2
  exact h1.trans h2'

/-- **`Theorem 3` (Monotone `Π₃` Depth-3 Lower Bound, `Cook '20`):**
Any monotone `Π₃` circuit solving `ε`-promise majority (`0 < ε < 1/2`) on `n` bits with
`2000000 / ε² ≤ ln n` requires at least `ε³ n^{2 + ln(1 - ε) / ln ε} / (e^{60} (ln n)^{10})` gates. -/
theorem theorem_3_monotone_pi3_lb {n : ℕ} {eps : ℝ} (P : Pi3Circuit n) (hmono : P.IsMonotone)
    (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (hlog_large : (2000000 : ℝ) / eps ^ 2 ≤ Real.log (n : ℝ))
    (hprom : ComputesPromiseMaj n eps P.eval) :
    eps ^ 3 * (n : ℝ) ^ (monoDepth3Exp eps) / (Real.exp 60 * (Real.log (n : ℝ)) ^ 10) ≤
      (P.gateCount : ℝ) := by
  apply depth3_pi3_lb_of_dnf_lb P heps0 heps_half hlog_large hprom monoDepth3Exp 16 12 60
  · exact (exponent_strict_chain heps0 heps_half).2.2.1
  · intro q hq0 hqe
    have hch := exponent_strict_chain hq0 (hqe.trans heps_half)
    exact hch.1.trans hch.2.1
  · intro q hq0 hqe
    exact (exponent_strict_chain hq0 (hqe.trans heps_half)).2.2.1
  · intro q hq0 hqe
    exact monoDepth3Exp_sub_le hq0 hqe heps_half
  · norm_num
  · norm_num
  · norm_num
  · calc (1248 : ℝ) * Real.exp (16 + 3 * 12) = 1248 * Real.exp 52 := by norm_num
      _ ≤ Real.exp 8 * Real.exp 52 := mul_le_mul_of_nonneg_right const_1248_le_exp_8 (Real.exp_pos _).le
      _ = Real.exp 60 := by rw [← Real.exp_add]; norm_num
  · intro n₂ q q_maj D horig hq0 hq_maj hqmaj_half hmaj hprob hlogn₂ hw1 hchern
    rcases horig with ⟨D₀, hD₀, hD_mono_impl⟩
    have hD_mono : IsMonotoneDNF D := hD_mono_impl (hmono D₀ hD₀)
    have hlog6 : 6 ≤ Real.log (n₂ : ℝ) := by linarith
    have hα : 4 * Real.log (n₂ : ℝ) ≤ (Real.log (n₂ : ℝ)) ^ 2 / 2 := by nlinarith
    have hqn : 2 ≤ q * (n₂ : ℝ) / Real.log (n₂ : ℝ) := by
      have hlog_pos : 0 < Real.log (n₂ : ℝ) := by linarith
      rw [le_div_iff₀ hlog_pos]
      have h1 : 2 * Real.log (n₂ : ℝ) * q ≤ 16 * (4 + 1) * (Real.log (n₂ : ℝ)) ^ 3 := by
        have hq_le : q ≤ 1 := by linarith
        have hln1 : 1 ≤ Real.log (n₂ : ℝ) := by linarith
        nlinarith
      have h2 := h1.trans hchern
      have hdiv := div_le_div_of_nonneg_right h2 hq0.le
      have hid1 : q ^ 2 * (n₂ : ℝ) / q = q * (n₂ : ℝ) := by field_simp [hq0.ne']
      have hid2 : 2 * Real.log (n₂ : ℝ) * q / q = 2 * Real.log (n₂ : ℝ) := by field_simp [hq0.ne']
      linarith
    have hprob' : (1 : ℝ) / (n₂ : ℝ) ^ (4 : ℝ) ≤ dEpsProb n₂ q (fun y => !(evalDNF D y)) := by
      simpa using hprob
    have hres := lemma18_monotone_dnf_lb hq0 hq_maj hqmaj_half hD_mono hmaj hprob' hlog6 hα hw1 hqn
    rw [show monoDepth3Exp q - 1 = 1 + Real.log (1 - q) / Real.log q by
      dsimp [monoDepth3Exp]; ring]
    exact hres

/-- **`Theorem 3` (`Σ₃` Dual, `Cook '20`):**
Any monotone `Σ₃` circuit solving `ε`-promise majority (`0 < ε < 1/2`) satisfies the same
`Ω̃(ε³ n^{2 + ln(1 - ε) / ln ε})` lower bound via De Morgan duality. -/
theorem theorem_3_monotone_sigma3_lb {n : ℕ} {eps : ℝ} (S : Sigma3Circuit n) (hmono : S.IsMonotone)
    (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (hlog_large : (2000000 : ℝ) / eps ^ 2 ≤ Real.log (n : ℝ))
    (hprom : ComputesPromiseMaj n eps S.eval) :
    eps ^ 3 * (n : ℝ) ^ (monoDepth3Exp eps) / (Real.exp 60 * (Real.log (n : ℝ)) ^ 10) ≤
      (S.gateCount : ℝ) := by
  obtain ⟨hdual, hgate, hm⟩ := sigma3_toDualPi3_spec S hprom
  rw [← hgate]
  exact theorem_3_monotone_pi3_lb S.toDualPi3 (hm hmono) heps0 heps_half hlog_large hdual

/-- **`Theorem 4` (General Non-Monotone `Π₃` Depth-3 Lower Bound, `Cook '20`):**
Any general `Π₃` circuit solving `ε`-promise majority (`0 < ε < 1/2`) on `n` bits with
`2000000 / ε² ≤ ln n` requires at least `ε³ n^{2 + ln(1 - ε²) / (2 ln ε)} / (e^{26} (ln n)^{10})` gates. -/
theorem theorem_4_general_pi3_lb {n : ℕ} {eps : ℝ} (P : Pi3Circuit n)
    (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (hlog_large : (2000000 : ℝ) / eps ^ 2 ≤ Real.log (n : ℝ))
    (hprom : ComputesPromiseMaj n eps P.eval) :
    eps ^ 3 * (n : ℝ) ^ (genDepth3Exp eps) / (Real.exp 26 * (Real.log (n : ℝ)) ^ 10) ≤
      (P.gateCount : ℝ) := by
  apply depth3_pi3_lb_of_dnf_lb P heps0 heps_half hlog_large hprom genDepth3Exp 9 3 26
  · have hch := exponent_strict_chain heps0 heps_half
    exact hch.2.1.trans hch.2.2.1
  · intro q hq0 hqe
    exact (exponent_strict_chain hq0 (hqe.trans heps_half)).1
  · intro q hq0 hqe
    have hch := exponent_strict_chain hq0 (hqe.trans heps_half)
    exact hch.2.1.trans hch.2.2.1
  · intro q hq0 hqe
    exact genDepth3Exp_sub_le hq0 hqe heps_half
  · norm_num
  · norm_num
  · norm_num
  · calc (1248 : ℝ) * Real.exp (9 + 3 * 3) = 1248 * Real.exp 18 := by norm_num
      _ ≤ Real.exp 8 * Real.exp 18 := mul_le_mul_of_nonneg_right const_1248_le_exp_8 (Real.exp_pos _).le
      _ = Real.exp 26 := by rw [← Real.exp_add]; norm_num
  · intro n₂ q q_maj D _ hq0 hq_maj hqmaj_half hmaj hprob hlogn₂ hw1 hchern
    have hlog6 : 6 ≤ Real.log (n₂ : ℝ) := by linarith
    have hα : 4 * (4 : ℝ) ≤ Real.log (n₂ : ℝ) := by linarith
    have hprob' : (1 : ℝ) / (n₂ : ℝ) ^ (4 : ℝ) ≤ dEpsProb n₂ q (fun y => !(evalDNF D y)) := by
      simpa using hprob
    have hres := lemma19_general_dnf_lb hq0 hq_maj hqmaj_half (by norm_num : (1 : ℝ) ≤ 4)
      hmaj hprob' hlog6 hα hw1 hchern
    rw [show genDepth3Exp q - 1 = 1 + Real.log (1 - q ^ 2) / (2 * Real.log q) by
      dsimp [genDepth3Exp]; ring]
    exact hres

/-- **`Theorem 4` (`Σ₃` Dual, `Cook '20`):**
Any general non-monotone `Σ₃` circuit solving `ε`-promise majority (`0 < ε < 1/2`) satisfies the same
`Ω̃(ε³ n^{2 + ln(1 - ε²) / (2 ln ε)})` lower bound via De Morgan duality. -/
theorem theorem_4_general_sigma3_lb {n : ℕ} {eps : ℝ} (S : Sigma3Circuit n)
    (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (hlog_large : (2000000 : ℝ) / eps ^ 2 ≤ Real.log (n : ℝ))
    (hprom : ComputesPromiseMaj n eps S.eval) :
    eps ^ 3 * (n : ℝ) ^ (genDepth3Exp eps) / (Real.exp 26 * (Real.log (n : ℝ)) ^ 10) ≤
      (S.gateCount : ℝ) := by
  obtain ⟨hdual, hgate, _⟩ := sigma3_toDualPi3_spec S hprom
  rw [← hgate]
  exact theorem_4_general_pi3_lb S.toDualPi3 heps0 heps_half hlog_large hdual

/-- **Strict Depth-3 vs Depth-4 Quadratic Separation (`Theorem 4` vs `Theorem 5`):**
For every fixed `0 < ε < 1/2` and every quadratic multiplier `C > 0`, there exists `N₀` such that
for all `n ≥ N₀`, EVERY general depth-3 `Π₃` or `Σ₃` circuit solving `ε`-promise majority requires
strictly more than `C n²` gates (whereas `Theorem 5` builds monotone depth-4 circuits of size
`O(n²)`). -/
theorem depth3_strict_superquadratic_vs_quadratic {eps C : ℝ} (heps0 : 0 < eps)
    (heps_half : eps < 1 / 2) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (∀ P : Pi3Circuit n, ComputesPromiseMaj n eps P.eval → C * (n : ℝ) ^ 2 < (P.gateCount : ℝ)) ∧
        (∀ S : Sigma3Circuit n, ComputesPromiseMaj n eps S.eval →
          C * (n : ℝ) ^ 2 < (S.gateCount : ℝ)) := by
  let α : ℝ := genDepth3Exp eps - 2
  have hα_pos : 0 < α := by
    have := (exponent_strict_chain heps0 heps_half).1
    dsimp [α]; linarith
  let K : ℝ := C * Real.exp 26 / eps ^ 3
  have hK_pos : 0 < K := by positivity
  let R : ℝ := max ((2000000 : ℝ) / eps ^ 2) (max 1 ((K + 1) * (11 / α) ^ 11))
  let N₀ : ℕ := Nat.ceil (Real.exp R) + 1
  refine ⟨N₀, fun n hn => ?_⟩
  have hlog_ge_R : R ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp R < (n : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp R)
      have hn_ge : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp [N₀] at hn_ge
      push_cast at hn_ge
      linarith
    exact (Real.le_log_iff_exp_le (by linarith [Real.exp_pos R])).mpr h1.le
  have hlog_large : (2000000 : ℝ) / eps ^ 2 ≤ Real.log (n : ℝ) :=
    (le_max_left _ _).trans hlog_ge_R
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlog_ge_R
  have hlog_geK : (K + 1) * (11 / α) ^ 11 ≤ Real.log (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlog_ge_R
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := nat_pos_of_one_le_log hlog_ge1
  have hn_pow_α : K * (Real.log (n : ℝ)) ^ 10 < (n : ℝ) ^ α := by
    have hx : α * Real.log (n : ℝ) / 11 ≤ Real.exp (α * Real.log (n : ℝ) / 11) := by
      linarith [Real.add_one_le_exp (α * Real.log (n : ℝ) / 11)]
    have hpow := pow_le_pow_left₀ (by positivity) hx 11
    rw [← Real.exp_nat_mul] at hpow
    have harg : (↑(11 : ℕ) : ℝ) * (α * Real.log (n : ℝ) / 11) = Real.log (n : ℝ) * α := by
      norm_num; ring
    rw [harg, ← Real.rpow_def_of_pos hn_pos] at hpow
    have hK_lt : K * (Real.log (n : ℝ)) ^ 10 < (α / 11 * Real.log (n : ℝ)) ^ 11 := by
      have hmul : K * (11 / α) ^ 11 < Real.log (n : ℝ) := by
        have hpos : 0 < (11 / α) ^ 11 := by positivity
        linarith
      have hmul2 := mul_lt_mul_of_pos_right hmul (pow_pos hlog_pos 10)
      have hid1 : K * (11 / α) ^ 11 * (Real.log (n : ℝ)) ^ 10 =
          (K * (Real.log (n : ℝ)) ^ 10) * (11 / α) ^ 11 := by ring
      have hid2 : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 10 = (Real.log (n : ℝ)) ^ 11 := by ring
      rw [hid1, hid2] at hmul2
      have hdiv := (div_lt_div_iff_of_pos_right (by positivity : 0 < (11 / α) ^ 11)).mpr hmul2
      have hcancel : (K * (Real.log (n : ℝ)) ^ 10) * (11 / α) ^ 11 / (11 / α) ^ 11 =
          K * (Real.log (n : ℝ)) ^ 10 := by
        have hne : (11 / α : ℝ) ^ 11 ≠ 0 := by positivity
        field_simp [hne]
      have hrew : (Real.log (n : ℝ)) ^ 11 / (11 / α) ^ 11 = (α / 11 * Real.log (n : ℝ)) ^ 11 := by
        field_simp [hα_pos.ne']
      linarith
    have heq_pow : (α / 11 * Real.log (n : ℝ)) ^ 11 = (α * Real.log (n : ℝ) / 11) ^ 11 := by ring
    linarith
  have hstrict_bound : C * (n : ℝ) ^ 2 <
      eps ^ 3 * (n : ℝ) ^ (genDepth3Exp eps) / (Real.exp 26 * (Real.log (n : ℝ)) ^ 10) := by
    have hmul : C * Real.exp 26 * (Real.log (n : ℝ)) ^ 10 < eps ^ 3 * (n : ℝ) ^ α := by
      have h1 := mul_lt_mul_of_pos_left hn_pow_α (pow_pos heps0 3)
      have hid : eps ^ 3 * (K * (Real.log (n : ℝ)) ^ 10) =
          C * Real.exp 26 * (Real.log (n : ℝ)) ^ 10 := by
        dsimp [K]; field_simp [heps0.ne']
      linarith
    have hmul_n2 := mul_lt_mul_of_pos_right hmul (pow_pos hn_pos 2)
    have hrpow : (n : ℝ) ^ α * (n : ℝ) ^ 2 = (n : ℝ) ^ (genDepth3Exp eps) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
      congr 1; dsimp [α]; ring
    rw [mul_assoc (eps ^ 3), hrpow] at hmul_n2
    rw [lt_div_iff₀ (by positivity)]
    linarith
  refine ⟨fun P hprom => hstrict_bound.trans_le
      (theorem_4_general_pi3_lb P heps0 heps_half hlog_large hprom),
    fun S hprom => hstrict_bound.trans_le
      (theorem_4_general_sigma3_lb S heps0 heps_half hlog_large hprom)⟩

end Depth3MainTheorems

end PNP.C20PromiseMajorityDepth3LBTheorem
/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedArithmeticCollapseKPT
import PNP.SATCertificate

/-!
# Bounded Arithmetic Hierarchy & Krajíček–Pudlák–Takeuti Collapse Theorems

Completes the four-module bounded-arithmetic hierarchy chain (`PV₁ ⊆ S¹₂ ⊆ T¹₂ ⊆ S²₂`) by building
on `BoundedArithmeticCollapseCore` (`T¹₂ ⊆ S²₂` via Buss binary search),
`BoundedArithmeticCollapseWitnessing` (`S²₂` `Σ₂ᵇ`-witnessing into `FP^{NP}`), and
`BoundedArithmeticCollapseKPT` (`S12KPTProof`, interactive `KPTTree` witnessing, Herbrand
disjunctions, and `BinaryMachine` Student compilation) to establish the two classical
Krajíček–Pudlák–Takeuti (1991) collapse theorems and connect them to polynomial-time clocked
`BinaryMachine` search (`InBMFP` / `InFP`) and `MaxSAT`:

1. **Section 1 — Syntactic Substitution & `T¹₂` Sequent Helpers:**
   - Commutation laws between `PV1Term`/`BussForm` renaming and substitution (`substOne`,
     `substZeroInPlace`), plus derived `T¹₂` sequent rules (`t12_eqSymm`, `t12_eqTrans`,
     `t12_eqCongr`, `t12_leTrans`, `t12_leCongrL`, `t12_leCongrR`, `t12_arithImpl`,
     `t12_contradict`, `t12_cutNeg`).
2. **Section 2 — `PV₁` Local Search (`PV1PLSInstance`), `T¹₂` Totality, & KPT Criterion 1 (`PLS ⊆ FP`):**
   - Defines `PV1PLSInstance` (polynomial-time local search over `PV₁` terms and `Σ₀ᵇ` feasibility)
     and proves **`pls_totality_in_t12`**: every `PV1PLSInstance` admits a `T¹₂` totality proof
     `T12Proof [] [.exB inst.solBound inst.localOpt]` via `T12Proof.ind` on the objective cost gap
     `c(s, x) + k ≤ C(x)`.
   - Provides a concrete exponential-path instance `decCounterPLS` (decrementing counter `s ↦ s - 1`
     requiring `x` steps to reach its unique local optimum `0`).
   - Proves **`s12_proves_t12_implies_pls_in_bm_fp`** and **`kpt_s12_eq_t12_implies_pls_in_fp`**:
     if `T¹₂` is `∀Σ₁ᵇ`-conservative over `S¹₂` (in particular, if `T¹₂ ⊆ S¹₂`), then every
     `PV1PLSInstance` is constructively solvable by a physical clocked `BinaryMachine` polynomial-time
     transducer (`InBMFP` and `HeytingRefutationLattice.InFP`).
3. **Section 3 — `MaxWitnessProblem`, `MaxSATWitness`, `S²₂` Totality, & KPT Criterion 2:**
   - Defines `MaxWitnessProblem` (lexicographically/numerically largest bounded `Σ₀ᵇ` witness) and
     proves **`maxWitness_in_fpNP`** (solved in `FP^{NP}` with `bitLen(bound) + 2` oracle queries)
     and **`s22_proves_max_witness`** (genuinely derived inside `S22Proof` via `S22Proof.pind`
     interval-halving binary search).
   - Instantiates this to concrete CNF maximization **`cnfMaxSAT`** (`MaxSATWitness`) backed by
     `cnfSatForm`, `decodeCNFFormula`, and the semantic bridge **`satWord_decodeCNFFormula_iff`**
     connecting to `SATCertificate.satWord`, yielding **`s22_proves_maxSATWitness`** and
     **`maxSATWitness_fpNP`**.
   - Composes `BoundedArithmeticCollapseKPT.s12_kpt_student_witnessing` to prove Criterion 2
     (**`kpt_collapse_implies_np_oracle_collapse`**,
     **`s12_proves_s22_witnessing_collapses_sigma2p`**): if `S¹₂` proves an `S²₂`-style `∀Σ₂ᵇ`
     optimality principle (in `S12KPTProof`), its `O(|t|)` `NP`-oracle witnessing collapses to
     `O(1)` rounds of clocked `BinaryMachine` `FP` (`BMPolyTimeFn`) interaction with a `coNP`
     counterexample Teacher.
4. **Section 4 — Unified Bounded-Arithmetic Hierarchy Synthesis:**
   - Packages `PV₁ ⊆ S¹₂ ⊆ T¹₂ ⊆ S²₂`, `S²₂` → `FP^{NP}`, `T¹₂` → `PLS`, and both KPT collapse
     criteria in **`bounded_arithmetic_hierarchy_synthesis`**.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedArithmeticCollapseTheorem

open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithmeticCollapseKPT
open PNP.BussS12Witnessing
open PNP.PV1BoundedArithmetic
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.WindowCollapseAndMetaComplexity hiding Word
open PNP.CoNPQuestionsAndKPT

/-! ## Section 1: Syntactic Substitution & `T¹₂` Sequent Helpers -/

private theorem pv1Term_subst_rename {b : Bool} {c₁ c₂ c₃ : Nat}
    (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term b c₃) (t : PV1Term b c₁) :
    (t.rename r).subst σ = t.subst (fun i => σ (r i)) := by
  induction t with
  | var _ => rfl
  | app _ _ ih =>
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1; funext j; exact ih j

private theorem pv1Term_rename_rename {b : Bool} {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) (t : PV1Term b c₁) :
    (t.rename r₁).rename r₂ = t.rename (fun i => r₂ (r₁ i)) := by
  induction t with
  | var _ => rfl
  | app _ _ ih =>
      simp only [PV1Term.rename]; congr 1; funext j; exact ih j

private theorem pv1Term_rename_subst {b : Bool} {c₁ c₂ c₃ : Nat}
    (σ : Fin c₁ → PV1Term b c₂) (r : Fin c₂ → Fin c₃) (t : PV1Term b c₁) :
    (t.subst σ).rename r = t.subst (fun i => (σ i).rename r) := by
  induction t with
  | var _ => rfl
  | app _ _ ih =>
      simp only [PV1Term.subst, PV1Term.rename]
      congr 1; funext j; exact ih j

private theorem pv1Term_subst_var {b : Bool} {ctx : Nat} (t : PV1Term b ctx) :
    t.subst (fun i => .var i) = t := by
  induction t with
  | var _ => rfl
  | app _ _ ih =>
      simp only [PV1Term.subst]
      congr 1; funext j; exact ih j

private theorem pv1Term_substOne_rename {b : Bool} {ctx : Nat} (u a : PV1Term b ctx) :
    (a.rename Fin.succ).subst (substOne u) = a := by
  rw [pv1Term_subst_rename]; exact pv1Term_subst_var a

private theorem bussForm_subst_rename {c₁ c₂ c₃ : Nat}
    (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term false c₃) (φ : BussForm c₁) :
    (φ.rename r).subst σ = φ.subst (fun i => σ (r i)) := by
  induction φ generalizing c₂ c₃ with
  | bot | top => rfl
  | eq a b | le a b =>
      simp only [BussForm.rename, BussForm.subst, pv1Term_subst_rename]
  | neg _ ih => simp only [BussForm.rename, BussForm.subst, ih]
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | impl _ _ ih1 ih2 =>
      simp only [BussForm.rename, BussForm.subst, ih1, ih2]
  | exB t _ ih | allB t _ ih | exSharp t _ ih | allSharp t _ ih =>
      simp only [BussForm.rename, BussForm.subst, pv1Term_subst_rename]
      congr 1; rw [ih]; congr 1; funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

private theorem bussForm_rename_subst {c₁ c₂ c₃ : Nat}
    (σ : Fin c₁ → PV1Term false c₂) (r : Fin c₂ → Fin c₃) (φ : BussForm c₁) :
    (φ.subst σ).rename r = φ.subst (fun i => (σ i).rename r) := by
  induction φ generalizing c₂ c₃ with
  | bot | top => rfl
  | eq a b | le a b =>
      simp only [BussForm.subst, BussForm.rename, pv1Term_rename_subst]
  | neg _ ih => simp only [BussForm.subst, BussForm.rename, ih]
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | impl _ _ ih1 ih2 =>
      simp only [BussForm.subst, BussForm.rename, ih1, ih2]
  | exB t _ ih | allB t _ ih | exSharp t _ ih | allSharp t _ ih =>
      simp only [BussForm.subst, BussForm.rename, pv1Term_rename_subst]
      congr 1; rw [ih]; congr 1; funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          simp only [liftSubst, Fin.cases_succ, pv1Term_rename_rename]
          rfl

private theorem bussForm_subst_var {ctx : Nat} (φ : BussForm ctx) :
    φ.subst (fun i => .var i) = φ := by
  induction φ with
  | bot | top => rfl
  | eq a b | le a b =>
      simp only [BussForm.subst, pv1Term_subst_var]
  | neg _ ih => simp only [BussForm.subst, ih]
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | impl _ _ ih1 ih2 =>
      simp only [BussForm.subst, ih1, ih2]
  | exB t _ ih | allB t _ ih | exSharp t _ ih | allSharp t _ ih =>
      simp only [BussForm.subst, pv1Term_subst_var]
      congr 1
      have hl : ∀ {n : Nat},
          liftSubst (fun i : Fin n => (.var i : PV1Term false n)) = fun i => .var i :=
        fun {n} => funext fun i => by cases i using Fin.cases <;> rfl
      rw [hl, ih]

private theorem pv1Term_subst_rename_var {b : Bool} {c₁ c₂ : Nat}
    (r : Fin c₁ → Fin c₂) (t : PV1Term b c₁) :
    t.subst (fun i => .var (r i)) = t.rename r := by
  induction t with
  | var _ => rfl
  | app _ _ ih => simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ih j

private theorem bussForm_subst_rename_var {c₁ c₂ : Nat}
    (r : Fin c₁ → Fin c₂) (φ : BussForm c₁) :
    φ.subst (fun i => .var (r i)) = φ.rename r := by
  induction φ generalizing c₂ with
  | bot | top => rfl
  | eq a b | le a b => simp only [BussForm.subst, BussForm.rename, pv1Term_subst_rename_var]
  | neg _ ih => simp only [BussForm.subst, BussForm.rename, ih]
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | impl _ _ ih1 ih2 =>
      simp only [BussForm.subst, BussForm.rename, ih1, ih2]
  | exB t _ ih | allB t _ ih | exSharp t _ ih | allSharp t _ ih =>
      simp only [BussForm.subst, BussForm.rename, pv1Term_subst_rename_var]
      congr 1; rw [← ih (liftRen r)]; congr 1; funext i
      cases i using Fin.cases <;> rfl

private theorem bussForm_substOne_rename {ctx : Nat} (u : PV1Term false ctx) (φ : BussForm ctx) :
    (φ.rename Fin.succ).subst (substOne u) = φ := by
  rw [bussForm_subst_rename]; exact bussForm_subst_var φ

/-- Variable map embedding 2-variable `(s, x)` expressions into 3-variable `(s, k, x)`
induction contexts (`0 ↦ 0`, `1 ↦ 2`). -/
def renSX : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 2)

private theorem liftSubst_substOne_renSX (u : PV1Term false 1) :
    (fun i : Fin 2 => liftSubst (substOne u) (renSX i)) = fun i => .var i := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst hj; rfl

private theorem pv1Term_substOne_renSX (u : PV1Term false 1) (t : PV1Term false 2) :
    (t.rename renSX).subst (liftSubst (substOne u)) = t := by
  rw [pv1Term_subst_rename, liftSubst_substOne_renSX, pv1Term_subst_var]

private theorem bussForm_substOne_renSX (u : PV1Term false 1) (φ : BussForm 2) :
    (φ.rename renSX).subst (liftSubst (substOne u)) = φ := by
  rw [bussForm_subst_rename, liftSubst_substOne_renSX, bussForm_subst_var]

private theorem pv1Term_substOne_const2 (u t : PV1Term false 1) :
    (t.rename (fun _ : Fin 1 => (2 : Fin 3))).subst (liftSubst (substOne u)) =
      t.rename Fin.succ := by
  rw [pv1Term_subst_rename, ← pv1Term_subst_rename_var Fin.succ t]
  congr 1; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl

private theorem pv1Term_substZero_renSX_var (u : PV1Term false 2) (t : PV1Term false 2) :
    (t.rename renSX).subst (liftSubst (substZeroInPlace u)) = t.rename renSX := by
  rw [pv1Term_subst_rename, ← pv1Term_subst_rename_var renSX t]
  congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => have hj : j = 0 := Fin.ext (by omega); subst hj; rfl

private theorem bussForm_substZero_renSX_var (u : PV1Term false 2) (φ : BussForm 2) :
    (φ.rename renSX).subst (liftSubst (substZeroInPlace u)) = φ.rename renSX := by
  rw [bussForm_subst_rename, ← bussForm_subst_rename_var renSX φ]
  congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => have hj : j = 0 := Fin.ext (by omega); subst hj; rfl

private theorem pv1Term_substZero_const2 (u : PV1Term false 2) (t : PV1Term false 1) :
    (t.rename (fun _ : Fin 1 => (2 : Fin 3))).subst (liftSubst (substZeroInPlace u)) =
      t.rename (fun _ => 2) := by
  rw [pv1Term_subst_rename, ← pv1Term_subst_rename_var (fun _ => 2) t]
  congr 1

private theorem allSigma1b_nil {ctx : Nat} : AllSigma1b ([] : List (BussForm ctx)) :=
  fun _ h => nomatch h

private theorem allSigma1b_cons {ctx : Nat} {a : BussForm ctx} {Δ : List (BussForm ctx)}
    (ha : IsSigma1b a = true) (hΔ : AllSigma1b Δ) : AllSigma1b (a :: Δ) := by
  intro δ hδ
  rcases List.mem_cons.mp hδ with rfl | h
  · exact ha
  · exact hΔ δ h

private theorem t12_eqSymm {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (t₁ t₂ : PV1Term false ctx) (ht : T12Proof Γ (.eq t₁ t₂ :: Δ)) :
    T12Proof Γ (.eq t₂ t₁ :: Δ) := by
  refine T12Proof.cut (.eq t₁ t₂) rfl
    (T12Proof.weaken (fun _ h => h) (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
      (allSigma1b_cons rfl hΔ) ht) ?_
  have hS := T12Proof.eqSubst t₁ t₂ (.eq (.var 0) (t₁.rename Fin.succ)) rfl (Γ := Γ) (Δ := Δ)
  simp only [BussForm.subst, substOne, pv1Term_substOne_rename] at hS
  refine T12Proof.cut (.eq t₁ t₁) rfl
    (T12Proof.eqRefl t₁ List.mem_cons_self)
    (T12Proof.weaken (fun γ h => by simp only [List.mem_cons] at h ⊢; tauto) (fun _ h => h)
      (allSigma1b_cons rfl hΔ) hS)

private theorem t12_eqTrans {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (t₁ t₂ t₃ : PV1Term false ctx)
    (h12 : T12Proof Γ (.eq t₁ t₂ :: Δ)) (h23 : T12Proof Γ (.eq t₂ t₃ :: Δ)) :
    T12Proof Γ (.eq t₁ t₃ :: Δ) := by
  refine T12Proof.cut (.eq t₂ t₃) rfl
    (T12Proof.weaken (fun _ h => h) (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
      (allSigma1b_cons rfl hΔ) h23) ?_
  refine T12Proof.cut (.eq t₁ t₂) rfl
    (T12Proof.weaken (fun _ h => List.mem_cons_of_mem _ h)
      (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
      (allSigma1b_cons rfl hΔ) h12) ?_
  have hS := T12Proof.eqSubst t₂ t₃ (.eq (t₁.rename Fin.succ) (.var 0)) rfl
    (Γ := .eq t₁ t₂ :: Γ) (Δ := Δ)
  simp only [BussForm.subst, substOne, pv1Term_substOne_rename] at hS
  exact T12Proof.weaken (fun γ h => by simp only [List.mem_cons] at h ⊢; tauto)
    (fun _ h => h) (allSigma1b_cons rfl hΔ) hS

private theorem t12_eqCongr {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (t₁ t₂ : PV1Term false ctx) (g : PV1Term false (ctx + 1))
    (ht : T12Proof Γ (.eq t₁ t₂ :: Δ)) :
    T12Proof Γ (.eq (g.subst (substOne t₁)) (g.subst (substOne t₂)) :: Δ) := by
  refine T12Proof.cut (.eq t₁ t₂) rfl
    (T12Proof.weaken (fun _ h => h) (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
      (allSigma1b_cons rfl hΔ) ht) ?_
  have hS := T12Proof.eqSubst t₁ t₂ (.eq ((g.subst (substOne t₁)).rename Fin.succ) g) rfl
    (Γ := Γ) (Δ := Δ)
  simp only [BussForm.subst, pv1Term_substOne_rename] at hS
  refine T12Proof.cut (.eq (g.subst (substOne t₁)) (g.subst (substOne t₁))) rfl
    (T12Proof.eqRefl _ List.mem_cons_self)
    (T12Proof.weaken (fun γ h => by simp only [List.mem_cons] at h ⊢; tauto) (fun _ h => h)
      (allSigma1b_cons rfl hΔ) hS)

private theorem t12_addCongrL {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (a b c : PV1Term false ctx) (hab : T12Proof Γ (.eq a b :: Δ)) :
    T12Proof Γ (.eq (addTerm a c) (addTerm b c) :: Δ) := by
  have hC := t12_eqCongr hΔ a b (addTerm (.var 0) (c.rename Fin.succ)) hab
  have h1 : (addTerm (.var 0) (c.rename Fin.succ)).subst (substOne a) = addTerm a c := by
    simp only [addTerm, PV1Term.subst]; congr 1; funext j
    fin_cases j <;> simp [PV1Term.subst, vec2, substOne, Fin.cases_zero, pv1Term_substOne_rename]
  have h2 : (addTerm (.var 0) (c.rename Fin.succ)).subst (substOne b) = addTerm b c := by
    simp only [addTerm, PV1Term.subst]; congr 1; funext j
    fin_cases j <;> simp [PV1Term.subst, vec2, substOne, Fin.cases_zero, pv1Term_substOne_rename]
  rwa [h1, h2] at hC

private theorem t12_addCongrR {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (a b c : PV1Term false ctx) (hbc : T12Proof Γ (.eq b c :: Δ)) :
    T12Proof Γ (.eq (addTerm a b) (addTerm a c) :: Δ) := by
  have hC := t12_eqCongr hΔ b c (addTerm (a.rename Fin.succ) (.var 0)) hbc
  have h1 : (addTerm (a.rename Fin.succ) (.var 0)).subst (substOne b) = addTerm a b := by
    simp only [addTerm, PV1Term.subst]; congr 1; funext j
    fin_cases j <;> simp [PV1Term.subst, vec2, substOne, Fin.cases_zero, pv1Term_substOne_rename]
  have h2 : (addTerm (a.rename Fin.succ) (.var 0)).subst (substOne c) = addTerm a c := by
    simp only [addTerm, PV1Term.subst]; congr 1; funext j
    fin_cases j <;> simp [PV1Term.subst, vec2, substOne, Fin.cases_zero, pv1Term_substOne_rename]
  rwa [h1, h2] at hC

private theorem t12_leCongrL {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (a b c : PV1Term false ctx)
    (heq : T12Proof Γ (.eq a b :: Δ)) (hle : T12Proof Γ (.le a c :: Δ)) :
    T12Proof Γ (.le b c :: Δ) := by
  refine T12Proof.cut (.eq a b) rfl
    (T12Proof.weaken (fun _ h => h) (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
      (allSigma1b_cons rfl hΔ) heq) ?_
  refine T12Proof.cut (.le a c) rfl
    (T12Proof.weaken (fun _ h => List.mem_cons_of_mem _ h)
      (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
      (allSigma1b_cons rfl hΔ) hle) ?_
  have hS := T12Proof.eqSubst a b (.le (.var 0) (c.rename Fin.succ)) rfl
    (Γ := .le a c :: Γ) (Δ := Δ)
  simp only [BussForm.subst, substOne, pv1Term_substOne_rename] at hS
  exact T12Proof.weaken (fun γ h => by simp only [List.mem_cons] at h ⊢; tauto)
    (fun _ h => h) (allSigma1b_cons rfl hΔ) hS

private theorem t12_leCongrR {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (a b c : PV1Term false ctx)
    (heq : T12Proof Γ (.eq b c :: Δ)) (hle : T12Proof Γ (.le a b :: Δ)) :
    T12Proof Γ (.le a c :: Δ) := by
  refine T12Proof.cut (.eq b c) rfl
    (T12Proof.weaken (fun _ h => h) (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
      (allSigma1b_cons rfl hΔ) heq) ?_
  refine T12Proof.cut (.le a b) rfl
    (T12Proof.weaken (fun _ h => List.mem_cons_of_mem _ h)
      (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
      (allSigma1b_cons rfl hΔ) hle) ?_
  have hS := T12Proof.eqSubst b c (.le (a.rename Fin.succ) (.var 0)) rfl
    (Γ := .le a b :: Γ) (Δ := Δ)
  simp only [BussForm.subst, substOne, pv1Term_substOne_rename] at hS
  exact T12Proof.weaken (fun γ h => by simp only [List.mem_cons] at h ⊢; tauto)
    (fun _ h => h) (allSigma1b_cons rfl hΔ) hS

private theorem t12_leTrans {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (t₁ t₂ t₃ : PV1Term false ctx)
    (h12 : T12Proof Γ (.le t₁ t₂ :: Δ)) (h23 : T12Proof Γ (.le t₂ t₃ :: Δ)) :
    T12Proof Γ (.le t₁ t₃ :: Δ) := by
  refine T12Proof.cut (.conj (.le t₁ t₂) (.le t₂ t₃)) rfl
    (T12Proof.conjR (allSigma1b_cons rfl hΔ)
      (T12Proof.weaken (fun _ h => h) (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
        (allSigma1b_cons rfl hΔ) h12)
      (T12Proof.weaken (fun _ h => h) (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
        (allSigma1b_cons rfl hΔ) h23)) ?_
  refine T12Proof.cut (.impl (.conj (.le t₁ t₂) (.le t₂ t₃)) (.le t₁ t₃)) rfl
    (T12Proof.basicAx (.leTrans t₁ t₂ t₃) List.mem_cons_self) ?_
  exact T12Proof.implL rfl
    (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)
    (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)

private theorem t12_arithImpl {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    {p q : BussForm ctx} (hp0 : IsSigma0b p = true)
    (hax : ArithBasicAx ctx (.impl p q)) (hp : T12Proof Γ (p :: Δ)) :
    T12Proof Γ (q :: Δ) := by
  have h0 := arithBasicAx_isSigma0b hax
  simp only [IsSigma0b, Bool.and_eq_true] at h0
  have hq1 : IsSigma1b q = true := isSigma1b_of_isSigma0b h0.2
  refine T12Proof.cut (.impl p q) (by simp only [IsSigma1b, hp0, hq1, Bool.and_self])
    (T12Proof.arithAx hax List.mem_cons_self) ?_
  refine T12Proof.implL hp0
    (T12Proof.weaken (fun _ h => h)
      (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
      (allSigma1b_cons (isSigma1b_of_isSigma0b hp0) hΔ) hp)
    (T12Proof.ax List.mem_cons_self List.mem_cons_self hq1)

private theorem t12_contradict {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (p : BussForm ctx) (hp0 : IsSigma0b p = true) (hp1 : p ∈ Γ) (hneg : .neg p ∈ Γ) :
    T12Proof Γ Δ := by
  refine T12Proof.weaken (fun γ hγ => ?_) (fun _ hδ => hδ) hΔ
    (T12Proof.negL (Γ := Γ) (Δ := Δ) hp0
      (T12Proof.ax hp1 List.mem_cons_self (isSigma1b_of_isSigma0b hp0)))
  simp only [List.mem_cons] at hγ
  rcases hγ with rfl | hγ
  · exact hneg
  · exact hγ

private theorem t12_cutNeg {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (p : BussForm ctx) (hp0 : IsSigma0b p = true)
    (hp : T12Proof Γ (p :: Δ)) (hneg : T12Proof Γ (.neg p :: Δ)) :
    T12Proof Γ Δ := by
  refine T12Proof.cut p (isSigma1b_of_isSigma0b hp0) hp ?_
  refine T12Proof.cut (.neg p) hp0
    (T12Proof.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
      (allSigma1b_cons hp0 hΔ) hneg) ?_
  exact t12_contradict hΔ p hp0 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

private theorem t12_emSigma0b {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma1b Δ)
    (p : BussForm ctx) (hp0 : IsSigma0b p = true) :
    T12Proof Γ (.disj p (.neg p) :: Δ) := by
  refine T12Proof.disjR ?_
  have hN : T12Proof Γ (.neg p :: p :: Δ) :=
    T12Proof.negR hp0 (T12Proof.ax List.mem_cons_self List.mem_cons_self (isSigma1b_of_isSigma0b hp0))
  exact T12Proof.weaken (fun _ h => h) (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
    (allSigma1b_cons (by simp only [IsSigma1b, hp0])
      (allSigma1b_cons (isSigma1b_of_isSigma0b hp0) hΔ)) hN

private theorem fin_succ_succ_eq_const2 (i : Fin 1) : Fin.succ (Fin.succ i) = 2 := by
  have hi : i = 0 := Fin.ext (by omega)
  subst hi; rfl

/-! ## Section 2: `PV₁` Local Search (`PV1PLSInstance`), `T¹₂` Totality, & KPT Criterion 1 -/

/-- A Polynomial Local Search (`PLS`) problem over Cobham `PV₁` terms and `Σ₀ᵇ` feasibility:
given input `x` (`Fin 1`, `.var 0`), candidate solutions `s ≤ solBound(x)` have objective cost
`cost(s, x) ≤ costBound(x)`, an initial feasible solution `initSol(x)`, and a polynomial-time
improvement oracle `neighbor(s, x)`, all witnessed syntactically in `S¹₂`. -/
structure PV1PLSInstance where
  -- Upper bound `B(x)` on candidate solution values `s ≤ B(x)`.
  solBound : PV1Term false 1
  -- Upper bound `C(x)` on initial objective cost (`cost(initSol(x), x) ≤ C(x)`).
  costBound : PV1Term false 1
  -- Initial feasible solution `s₀(x)`.
  initSol : PV1Term false 1
  -- Polynomial-time neighborhood move `N(s, x)` in context `(s = .var 0, x = .var 1)`.
  neighbor : PV1Term false 2
  -- Polynomial-time objective cost `c(s, x)` in context `(s = .var 0, x = .var 1)`.
  cost : PV1Term false 2
  -- Sharply bounded feasibility predicate `F(s, x)` over `(s, x)`.
  feasible : BussForm 2
  -- Syntactic proof that `feasible` is sharply bounded (`IsSigma0b`).
  feasible_sigma0b : IsSigma0b feasible = true
  -- `S¹₂` proof that `initSol(x) ≤ solBound(x)`.
  init_le_bound : S12Proof [] [.le initSol solBound]
  -- `S¹₂` proof that `initSol(x)` satisfies `feasible`.
  init_feasible : S12Proof [] [feasible.subst (substOne initSol)]
  -- `S¹₂` proof that `cost(initSol(x), x) ≤ costBound(x)`.
  init_cost_le_bound : S12Proof [] [.le (cost.subst (substOne initSol)) costBound]

/-- Sharply bounded formula asserting that `neighbor(s, x)` is a feasible in-bounds candidate
with strictly lower objective cost `c(N(s, x), x) + 1 ≤ c(s, x)`. -/
def PV1PLSInstance.hasBetterNeighbor (inst : PV1PLSInstance) : BussForm 2 :=
  let σN := substZeroInPlace inst.neighbor
  .conj (.le inst.neighbor (inst.solBound.rename Fin.succ))
    (.conj (inst.feasible.subst σN)
      (.le (succTerm (inst.cost.subst σN)) inst.cost))

/-- `hasBetterNeighbor` is sharply bounded (`IsSigma0b = true`). -/
theorem PV1PLSInstance.hasBetterNeighbor_sigma0b (inst : PV1PLSInstance) :
    IsSigma0b inst.hasBetterNeighbor = true := by
  simp only [hasBetterNeighbor, IsSigma0b, Bool.and_true, isSigma0b_subst,
    inst.feasible_sigma0b, Bool.and_self]

/-- Sharply bounded formula asserting that `s` (`var 0`) is a valid local optimum on input
`x` (`var 1`): `s ≤ B(x)`, `F(s, x)`, and no feasible in-bounds neighbor decreases `c(s, x)`. -/
def PV1PLSInstance.localOpt (inst : PV1PLSInstance) : BussForm 2 :=
  .conj (.le (.var 0) (inst.solBound.rename Fin.succ))
    (.conj inst.feasible (.neg inst.hasBetterNeighbor))

/-- `localOpt` is sharply bounded (`IsSigma0b = true`), hence `IsSigma1b = true`. -/
theorem PV1PLSInstance.localOpt_sigma0b (inst : PV1PLSInstance) :
    IsSigma0b inst.localOpt = true := by
  simp only [localOpt, IsSigma0b, inst.feasible_sigma0b, inst.hasBetterNeighbor_sigma0b,
    Bool.and_self]

/-- Semantic local-optimality condition for `(x, s)` matching `inst.localOpt`. -/
def PV1PLSInstance.IsLocalOptimum (inst : PV1PLSInstance) (x s : Nat) : Prop :=
  s ≤ evalTermPure (fun _ => x) inst.solBound ∧
    Sat (consEnv s (fun _ => x)) inst.feasible ∧
    let n := evalTermPure (consEnv s (fun _ => x)) inst.neighbor
    n ≤ evalTermPure (fun _ => x) inst.solBound →
      Sat (consEnv n (fun _ => x)) inst.feasible →
      evalTermPure (consEnv s (fun _ => x)) inst.cost ≤
        evalTermPure (consEnv n (fun _ => x)) inst.cost

/-- Standard-model satisfaction of `inst.localOpt` is equivalent to `inst.IsLocalOptimum x s`. -/
theorem PV1PLSInstance.sat_localOpt_iff (inst : PV1PLSInstance) (x s : Nat) :
    Sat (consEnv s (fun _ => x)) inst.localOpt ↔ inst.IsLocalOptimum x s := by
  simp only [localOpt, hasBetterNeighbor, IsLocalOptimum, Sat]
  rw [evalTermPure_succTerm]
  simp only [evalTermPure, evalTerm_rename, evalTerm_subst, sat_subst]
  have hsub : (fun i : Fin 2 =>
      evalTerm defaultOracleFamily (consEnv s (fun _ => x)) (substZeroInPlace inst.neighbor i)) =
      consEnv (evalTerm defaultOracleFamily (consEnv s (fun _ => x)) inst.neighbor) (fun _ => x) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j =>
        have hj : j = 0 := Fin.ext (by omega)
        subst hj; rfl
  have hsucc : (fun i : Fin 1 => consEnv s (fun _ => x) (Fin.succ i)) = fun _ => x :=
    funext fun _ => rfl
  rw [hsub, hsucc]
  simp only [evalTerm, consEnv, Fin.cases_zero]
  constructor
  · rintro ⟨hs, hf, hnot⟩
    refine ⟨hs, hf, fun hn hnf => ?_⟩
    by_contra hlt
    exact hnot ⟨hn, hnf, by omega⟩
  · rintro ⟨hs, hf, hopt⟩
    refine ⟨hs, hf, fun ⟨hn, hnf, hlt⟩ => ?_⟩
    have hle := hopt hn hnf
    omega

/-- `SearchProblem` induced by a `PV1PLSInstance` on binary words (`x := bitsToNat w`,
returning a binary encoding `y` of a valid local optimum `s := bitsToNat y`). -/
def PV1PLSInstance.toSearchProblem (inst : PV1PLSInstance) : SearchProblem where
  rel w y := inst.IsLocalOptimum (bitsToNat w) (bitsToNat y)

/-- Body of the `T¹₂` linear cost-gap induction invariant `inv` over `(s = 0, k = 1, x = 2)`. -/
def PV1PLSInstance.invBody (inst : PV1PLSInstance) : BussForm 3 :=
  .disj (inst.localOpt.rename renSX)
    (.conj (inst.feasible.rename renSX)
      (.le (addTerm (inst.cost.rename renSX) (.var 1)) (inst.costBound.rename (fun _ => 2))))

/-- Inductive `Σ₁ᵇ` invariant in `T¹₂` for `PLS` totality:
either some `s ≤ B(x)` is locally optimal, or some feasible `s ≤ B(x)` satisfies
`cost(s, x) + k ≤ C(x)`. -/
def PV1PLSInstance.inv (inst : PV1PLSInstance) : BussForm 2 :=
  .exB (inst.solBound.rename Fin.succ) inst.invBody

private theorem PV1PLSInstance.invBody_sigma0b (inst : PV1PLSInstance) :
    IsSigma0b inst.invBody = true := by
  simp only [invBody, IsSigma0b, isSigma0b_rename, inst.localOpt_sigma0b, inst.feasible_sigma0b,
    Bool.and_self]

private theorem PV1PLSInstance.inv_sigma1b (inst : PV1PLSInstance) :
    IsSigma1b inst.inv = true := by
  simp only [inv, IsSigma1b, isSigma1b_of_isSigma0b inst.invBody_sigma0b]

private theorem PV1PLSInstance.inv_substOne (inst : PV1PLSInstance) (u : PV1Term false 1) :
    inst.inv.subst (substOne u) =
      .exB inst.solBound (.disj inst.localOpt
        (.conj inst.feasible
          (.le (addTerm inst.cost (u.rename Fin.succ)) (inst.costBound.rename Fin.succ)))) := by
  simp only [inv, invBody, BussForm.subst, pv1Term_substOne_rename, bussForm_substOne_renSX,
    addTerm, PV1Term.subst]
  congr 1; congr 1; congr 1; congr 1
  · congr 1; funext j; fin_cases j
    · exact pv1Term_substOne_renSX u inst.cost
    · rfl
  · exact pv1Term_substOne_const2 u inst.costBound

private theorem PV1PLSInstance.inv_substStep (inst : PV1PLSInstance) :
    inst.inv.subst (substZeroInPlace (succTerm (.var 0))) =
      .exB (inst.solBound.rename Fin.succ)
        (.disj (inst.localOpt.rename renSX)
          (.conj (inst.feasible.rename renSX)
            (.le (addTerm (inst.cost.rename renSX) (succTerm (.var 1)))
              (inst.costBound.rename (fun _ => 2))))) := by
  let su := succTerm (ctx := 2) (.var 0)
  simp only [inv, invBody, BussForm.subst]
  have hbd : (inst.solBound.rename Fin.succ).subst (substZeroInPlace su) =
      inst.solBound.rename Fin.succ := by
    rw [pv1Term_subst_rename, ← pv1Term_subst_rename_var Fin.succ inst.solBound]
    congr 1
  have hloc : (inst.localOpt.rename renSX).subst (liftSubst (substZeroInPlace su)) =
      inst.localOpt.rename renSX := bussForm_substZero_renSX_var su inst.localOpt
  have hfeas : (inst.feasible.rename renSX).subst (liftSubst (substZeroInPlace su)) =
      inst.feasible.rename renSX := bussForm_substZero_renSX_var su inst.feasible
  have hcost : (inst.cost.rename renSX).subst (liftSubst (substZeroInPlace su)) =
      inst.cost.rename renSX := pv1Term_substZero_renSX_var su inst.cost
  have hcb : (inst.costBound.rename (fun _ : Fin 1 => (2 : Fin 3))).subst
      (liftSubst (substZeroInPlace su)) = inst.costBound.rename (fun _ => 2) :=
    pv1Term_substZero_const2 su inst.costBound
  have hvar : (liftSubst (substZeroInPlace su) 1) = succTerm (.var 1) := by
    change su.rename Fin.succ = succTerm (.var 1); rfl
  rw [hbd, hloc, hfeas, hcb]
  congr 1; congr 1; congr 1; congr 1
  simp only [addTerm, PV1Term.subst]; congr 1; funext j; fin_cases j
  · exact hcost
  · exact hvar

private theorem pls_base_in_t12 (inst : PV1PLSInstance) :
    T12Proof [] [inst.inv.subst (substOne zeroTerm)] := by
  rw [inst.inv_substOne zeroTerm]
  refine T12Proof.exBR inst.initSol allSigma1b_nil (s12_to_t12 inst.init_le_bound) ?_
  have hstep : (BussForm.disj inst.localOpt
      (.conj inst.feasible
        (.le (addTerm inst.cost (zeroTerm.rename Fin.succ)) (inst.costBound.rename Fin.succ)))).subst
        (substOne inst.initSol) =
      .disj (inst.localOpt.subst (substOne inst.initSol))
        (.conj (inst.feasible.subst (substOne inst.initSol))
          (.le (addTerm (inst.cost.subst (substOne inst.initSol)) zeroTerm) inst.costBound)) := by
    simp only [BussForm.subst, addTerm, PV1Term.subst]
    congr 1; congr 1; congr 1
    · congr 1; funext j; fin_cases j
      · rfl
      · exact pv1Term_substOne_rename inst.initSol zeroTerm
    · exact pv1Term_substOne_rename inst.initSol inst.costBound
  rw [hstep]
  refine T12Proof.disjR ?_
  have hConjGoal : T12Proof [] [.conj (inst.feasible.subst (substOne inst.initSol))
      (.le (addTerm (inst.cost.subst (substOne inst.initSol)) zeroTerm) inst.costBound)] := by
    refine T12Proof.conjR allSigma1b_nil (s12_to_t12 inst.init_feasible) ?_
    refine t12_leCongrL allSigma1b_nil
      (inst.cost.subst (substOne inst.initSol))
      (addTerm (inst.cost.subst (substOne inst.initSol)) zeroTerm)
      inst.costBound ?_ (s12_to_t12 inst.init_cost_le_bound)
    exact t12_eqSymm allSigma1b_nil _ _
      (T12Proof.arithAx (.addZeroRight (inst.cost.subst (substOne inst.initSol))) List.mem_cons_self)
  exact T12Proof.weaken (fun _ h => h)
    (fun δ h => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; subst h
                   exact List.mem_cons_of_mem _ List.mem_cons_self)
    (allSigma1b_cons (isSigma1b_of_isSigma0b (by simp only [IsSigma0b, isSigma0b_subst,
      inst.feasible_sigma0b, Bool.and_self])) allSigma1b_nil) hConjGoal

private theorem pls_cost_step_arith {Γ Δ : List (BussForm 3)} (hΔ : AllSigma1b Δ)
    (c' c k C : PV1Term false 3)
    (hNC : T12Proof Γ (.le (succTerm c') c :: Δ))
    (hC : T12Proof Γ (.le (addTerm c k) C :: Δ)) :
    T12Proof Γ (.le (addTerm c' (succTerm k)) C :: Δ) := by
  have hc1 : T12Proof Γ (.le (addTerm c' oneTerm) c :: Δ) :=
    t12_leCongrL hΔ (succTerm c') (addTerm c' oneTerm) c
      (t12_eqSymm hΔ _ _ (T12Proof.arithAx (.addOneSucc c') List.mem_cons_self)) hNC
  have hmono : T12Proof Γ (.le (addTerm (addTerm c' oneTerm) k) (addTerm c k) :: Δ) :=
    t12_arithImpl hΔ rfl (.addMonoLeft (addTerm c' oneTerm) c k) hc1
  have hassoc : T12Proof Γ (.le (addTerm c' (addTerm oneTerm k)) (addTerm c k) :: Δ) :=
    t12_leCongrL hΔ _ _ _
      (T12Proof.arithAx (.addAssoc c' oneTerm k) List.mem_cons_self) hmono
  have hk1 : T12Proof Γ (.eq (addTerm oneTerm k) (succTerm k) :: Δ) :=
    t12_eqTrans hΔ _ (addTerm k oneTerm) _
      (T12Proof.arithAx (.addComm oneTerm k) List.mem_cons_self)
      (T12Proof.arithAx (.addOneSucc k) List.mem_cons_self)
  have heqAdd : T12Proof Γ (.eq (addTerm c' (addTerm oneTerm k)) (addTerm c' (succTerm k)) :: Δ) :=
    t12_addCongrR hΔ c' (addTerm oneTerm k) (succTerm k) hk1
  have hleck : T12Proof Γ (.le (addTerm c' (succTerm k)) (addTerm c k) :: Δ) :=
    t12_leCongrL hΔ _ _ _ heqAdd hassoc
  exact t12_leTrans hΔ _ (addTerm c k) C hleck hC

private theorem pv1Term_substZeroInPlace_renSX (u : PV1Term false 2) (t : PV1Term false 2) :
    (t.rename renSX).subst (substZeroInPlace (u.rename renSX)) =
      (t.subst (substZeroInPlace u)).rename renSX := by
  rw [pv1Term_subst_rename, pv1Term_rename_subst]; congr 1; funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst hj; rfl

private theorem bussForm_substZeroInPlace_renSX (u : PV1Term false 2) (φ : BussForm 2) :
    (φ.rename renSX).subst (substZeroInPlace (u.rename renSX)) =
      (φ.subst (substZeroInPlace u)).rename renSX := by
  rw [bussForm_subst_rename, bussForm_rename_subst]; congr 1; funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst hj; rfl

private theorem bussForm_substOne_liftRen_succ {ctx : Nat}
    (u : PV1Term false (ctx + 1)) (φ : BussForm (ctx + 1)) :
    (φ.rename (liftRen (Fin.succ : Fin ctx → Fin (ctx + 1)))).subst (substOne u) =
      φ.subst (substZeroInPlace u) := by
  rw [bussForm_subst_rename]; congr 1; funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ _ => rfl

private theorem substZeroInPlace_var0 (ctx : Nat) :
    substZeroInPlace (ctx := ctx) (.var 0 : PV1Term false (ctx + 1)) = fun i => .var i := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ _ => rfl

private theorem pls_step_in_t12 (inst : PV1PLSInstance) :
    T12Proof (inst.inv :: [.le (succTerm (.var 0)) (inst.costBound.rename Fin.succ)])
      [inst.inv.subst (substZeroInPlace (succTerm (.var 0)))] := by
  rw [inst.inv_substStep]
  refine T12Proof.exBL ?_
  have hbd3 : (inst.solBound.rename Fin.succ).rename (Fin.succ : Fin 2 → Fin 3) =
      inst.solBound.rename (fun _ => 2) := by
    rw [pv1Term_rename_rename]; congr 1; funext i; exact fin_succ_succ_eq_const2 i
  have hcb3 : (inst.costBound.rename Fin.succ).rename (Fin.succ : Fin 2 → Fin 3) =
      inst.costBound.rename (fun _ => 2) := by
    rw [pv1Term_rename_rename]; congr 1; funext i; exact fin_succ_succ_eq_const2 i
  rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil]
  have hle3 : ((BussForm.le (succTerm (.var 0)) (inst.costBound.rename Fin.succ)).rename
      (Fin.succ : Fin 2 → Fin 3)) =
      .le (succTerm (.var 1)) (inst.costBound.rename (fun _ => 2)) := by
    simp only [BussForm.rename, succTerm, PV1Term.rename, hcb3]
    rfl
  let succBody : BussForm 3 :=
    .disj (inst.localOpt.rename renSX)
      (.conj (inst.feasible.rename renSX)
        (.le (addTerm (inst.cost.rename renSX) (succTerm (.var 1)))
          (inst.costBound.rename (fun _ => 2))))
  change T12Proof _
    [BussForm.exB ((inst.solBound.rename Fin.succ).rename (Fin.succ : Fin 2 → Fin 3))
      (succBody.rename (liftRen (Fin.succ : Fin 2 → Fin 3)))]
  rw [hle3, hbd3]
  let succGoal : BussForm 3 :=
    .exB (inst.solBound.rename (fun _ => 2)) (succBody.rename (liftRen (Fin.succ : Fin 2 → Fin 3)))
  let Γ0 : List (BussForm 3) :=
    [.le (.var 0) (inst.solBound.rename (fun _ => 2)),
     .le (succTerm (.var 1)) (inst.costBound.rename (fun _ => 2))]
  have hOptS0b : IsSigma0b (inst.localOpt.rename renSX) = true := by
    simp only [isSigma0b_rename, inst.localOpt_sigma0b]
  have hStepS0b : IsSigma0b (.conj (inst.feasible.rename renSX)
      (.le (addTerm (inst.cost.rename renSX) (.var 1)) (inst.costBound.rename (fun _ => 2)))) =
      true := by
    simp only [IsSigma0b, isSigma0b_rename, inst.feasible_sigma0b, Bool.and_self]
  have hSuccS1 : IsSigma1b succGoal = true := by
    simp only [succGoal, IsSigma1b, isSigma1b_rename]
    exact isSigma1b_of_isSigma0b (by simp only [succBody, IsSigma0b, isSigma0b_rename,
      inst.localOpt_sigma0b, inst.feasible_sigma0b, Bool.and_self])
  have hMain : T12Proof (PV1PLSInstance.invBody inst :: Γ0) [succGoal] := by
    refine T12Proof.disjL (isSigma1b_of_isSigma0b hOptS0b) (isSigma1b_of_isSigma0b hStepS0b)
      ?_ ?_
    · refine T12Proof.exBR (.var 0) allSigma1b_nil ?_ ?_
      · exact T12Proof.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl
      · rw [bussForm_substOne_liftRen_succ, substZeroInPlace_var0, bussForm_subst_var]
        have hLeft : T12Proof (inst.localOpt.rename renSX :: Γ0)
            [inst.localOpt.rename renSX] :=
          T12Proof.ax List.mem_cons_self List.mem_cons_self (isSigma1b_of_isSigma0b hOptS0b)
        exact T12Proof.disjR (T12Proof.weaken (fun _ h => h)
          (fun δ h => by simp only [List.mem_cons] at h ⊢; tauto)
          (allSigma1b_cons (isSigma1b_of_isSigma0b hOptS0b) allSigma1b_nil) hLeft)
    · refine T12Proof.conjL ?_
      let better : BussForm 3 := inst.hasBetterNeighbor.rename renSX
      have hBet0 : IsSigma0b better = true := by
        simp only [better, isSigma0b_rename, inst.hasBetterNeighbor_sigma0b]
      have hEm : T12Proof (inst.feasible.rename renSX ::
            .le (addTerm (inst.cost.rename renSX) (.var 1))
              (inst.costBound.rename (fun _ => 2)) :: Γ0)
          [.disj better (.neg better), succGoal] :=
        T12Proof.weaken (fun _ h => h)
          (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
          (allSigma1b_cons (by simp only [IsSigma1b, isSigma1b_of_isSigma0b hBet0, hBet0,
            Bool.and_self]) allSigma1b_nil)
          (t12_emSigma0b allSigma1b_nil better hBet0)
      refine T12Proof.cut (.disj better (.neg better))
        (by simp only [IsSigma1b, isSigma1b_of_isSigma0b hBet0, hBet0, Bool.and_self]) hEm ?_
      have hRenSucc : (fun i : Fin 1 => renSX (Fin.succ i)) = fun _ => 2 := funext fun _ => rfl
      refine T12Proof.disjL (isSigma1b_of_isSigma0b hBet0)
        (by simp only [IsSigma1b, hBet0]) ?_ ?_
      · have hBetterSplit : better =
            .conj (.le (inst.neighbor.rename renSX) (inst.solBound.rename (fun _ => 2)))
              (.conj ((inst.feasible.subst (substZeroInPlace inst.neighbor)).rename renSX)
                (.le (succTerm ((inst.cost.subst (substZeroInPlace inst.neighbor)).rename renSX))
                  (inst.cost.rename renSX))) := by
          simp only [better, PV1PLSInstance.hasBetterNeighbor, BussForm.rename,
            pv1Term_rename_rename, hRenSucc, succTerm, PV1Term.rename]
        rw [hBetterSplit]
        let ΓBet : List (BussForm 3) :=
          ((inst.feasible.subst (substZeroInPlace inst.neighbor)).rename renSX) ::
            .le (succTerm ((inst.cost.subst (substZeroInPlace inst.neighbor)).rename renSX))
              (inst.cost.rename renSX) ::
            .le (inst.neighbor.rename renSX) (inst.solBound.rename (fun _ => 2)) ::
            inst.feasible.rename renSX ::
            .le (addTerm (inst.cost.rename renSX) (.var 1))
              (inst.costBound.rename (fun _ => 2)) :: Γ0
        have hBetSub : T12Proof ΓBet [succGoal] := by
          refine T12Proof.exBR (inst.neighbor.rename renSX) allSigma1b_nil ?_ ?_
          · exact T12Proof.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              List.mem_cons_self rfl
          · rw [bussForm_substOne_liftRen_succ]
            have hstepSub :
                succBody.subst (substZeroInPlace (inst.neighbor.rename renSX)) =
                .disj ((inst.localOpt.rename renSX).subst
                    (substZeroInPlace (inst.neighbor.rename renSX)))
                  (.conj ((inst.feasible.subst (substZeroInPlace inst.neighbor)).rename renSX)
                    (.le (addTerm ((inst.cost.subst (substZeroInPlace inst.neighbor)).rename renSX)
                      (succTerm (.var 1))) (inst.costBound.rename (fun _ => 2)))) := by
              simp only [succBody, BussForm.subst, bussForm_substZeroInPlace_renSX, addTerm,
                PV1Term.subst, pv1Term_substZeroInPlace_renSX]
              congr 1; congr 1; congr 1
              · (congr 1; funext j; fin_cases j <;> simp [succTerm, substZeroInPlace,
                  PV1Term.subst, pv1Term_substZeroInPlace_renSX]); funext _; rfl
              · rw [pv1Term_subst_rename]
                exact pv1Term_subst_rename_var (fun _ => 2) inst.costBound
            rw [hstepSub]
            have hConjR : T12Proof ΓBet [.conj ((inst.feasible.subst
                (substZeroInPlace inst.neighbor)).rename renSX)
                (.le (addTerm ((inst.cost.subst (substZeroInPlace inst.neighbor)).rename renSX)
                  (succTerm (.var 1))) (inst.costBound.rename (fun _ => 2)))] := by
              refine T12Proof.conjR allSigma1b_nil
                (T12Proof.ax List.mem_cons_self List.mem_cons_self
                  (isSigma1b_of_isSigma0b (by simp [isSigma0b_rename, isSigma0b_subst,
                    inst.feasible_sigma0b]))) ?_
              exact pls_cost_step_arith allSigma1b_nil
                ((inst.cost.subst (substZeroInPlace inst.neighbor)).rename renSX)
                (inst.cost.rename renSX) (.var 1) (inst.costBound.rename (fun _ => 2))
                (T12Proof.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl)
                (T12Proof.ax (by simp [ΓBet]) List.mem_cons_self rfl)
            refine T12Proof.disjR (T12Proof.weaken (fun _ h => h)
              (fun δ h => by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; subst h
                exact List.mem_cons_of_mem _ List.mem_cons_self)
              (allSigma1b_cons (isSigma1b_of_isSigma0b (by simp [IsSigma0b, isSigma0b_rename,
                isSigma0b_subst, inst.feasible_sigma0b])) allSigma1b_nil) hConjR)
        have hSwap := T12Proof.conjL hBetSub
        exact T12Proof.conjL (T12Proof.weaken (fun γ h => by simp only [List.mem_cons] at h ⊢; tauto)
          (fun _ h => h) (allSigma1b_cons hSuccS1 allSigma1b_nil) hSwap)
      · refine T12Proof.exBR (.var 0) allSigma1b_nil ?_ ?_
        · exact T12Proof.ax (by simp [Γ0]) List.mem_cons_self rfl
        · rw [bussForm_substOne_liftRen_succ, substZeroInPlace_var0, bussForm_subst_var]
          have hLocSplit : inst.localOpt.rename renSX =
              .conj (.le (.var 0) (inst.solBound.rename (fun _ => 2)))
                (.conj (inst.feasible.rename renSX) (.neg better)) := by
            simp only [better, PV1PLSInstance.localOpt, BussForm.rename, pv1Term_rename_rename,
              hRenSucc]
            rfl
          have hLeftOpt : T12Proof (.neg better :: inst.feasible.rename renSX ::
              .le (addTerm (inst.cost.rename renSX) (.var 1))
                (inst.costBound.rename (fun _ => 2)) :: Γ0)
              [inst.localOpt.rename renSX] := by
            rw [hLocSplit]
            exact T12Proof.conjR allSigma1b_nil (T12Proof.ax (by simp [Γ0]) List.mem_cons_self rfl)
              (T12Proof.conjR allSigma1b_nil (T12Proof.ax (by simp) List.mem_cons_self
                (isSigma1b_of_isSigma0b (by simp [isSigma0b_rename, inst.feasible_sigma0b])))
                (T12Proof.ax List.mem_cons_self List.mem_cons_self
                  (by simp [better, IsSigma1b, hBet0])))
          exact T12Proof.disjR (T12Proof.weaken (fun _ h => h)
            (fun δ h => by simp only [List.mem_cons] at h ⊢; tauto)
            (allSigma1b_cons (isSigma1b_of_isSigma0b hOptS0b) allSigma1b_nil) hLeftOpt)
  refine T12Proof.weaken (fun γ hγ => ?_) (fun δ hδ => hδ)
    (allSigma1b_cons hSuccS1 allSigma1b_nil) hMain
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Γ0] at hγ ⊢
  rcases hγ with rfl | rfl | rfl | rfl <;> tauto

private theorem pls_final_in_t12 (inst : PV1PLSInstance) :
    T12Proof [inst.inv.subst (substOne inst.costBound)] [.exB inst.solBound inst.localOpt] := by
  rw [inst.inv_substOne inst.costBound]
  refine T12Proof.exBL ?_
  rw [List.map_nil, List.map_cons, List.map_nil]
  let goal2 : BussForm 2 := (BussForm.exB inst.solBound inst.localOpt).rename (Fin.succ : Fin 1 → Fin 2)
  have hGoalS1 : IsSigma1b goal2 = true := by
    simp only [goal2, isSigma1b_rename, IsSigma1b]
    exact isSigma1b_of_isSigma0b inst.localOpt_sigma0b
  have hRightS1 : IsSigma1b (.conj inst.feasible
      (.le (addTerm inst.cost (inst.costBound.rename Fin.succ))
        (inst.costBound.rename Fin.succ))) = true :=
    isSigma1b_of_isSigma0b (by simp only [IsSigma0b, inst.feasible_sigma0b, Bool.and_self])
  have hMain : T12Proof [.disj inst.localOpt
      (.conj inst.feasible
        (.le (addTerm inst.cost (inst.costBound.rename Fin.succ))
          (inst.costBound.rename Fin.succ))),
      .le (.var 0) (inst.solBound.rename Fin.succ)] [goal2] := by
    refine T12Proof.disjL (isSigma1b_of_isSigma0b inst.localOpt_sigma0b) hRightS1 ?_ ?_
    · refine T12Proof.exBR (.var 0) allSigma1b_nil
        (T12Proof.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl) ?_
      rw [bussForm_substOne_liftRen_succ, substZeroInPlace_var0, bussForm_subst_var]
      exact T12Proof.ax List.mem_cons_self List.mem_cons_self
        (isSigma1b_of_isSigma0b inst.localOpt_sigma0b)
    · refine T12Proof.conjL ?_
      refine T12Proof.exBR (.var 0) allSigma1b_nil
        (T12Proof.ax (by simp) List.mem_cons_self rfl) ?_
      rw [bussForm_substOne_liftRen_succ, substZeroInPlace_var0, bussForm_subst_var]
      refine T12Proof.conjR allSigma1b_nil (T12Proof.ax (by simp) List.mem_cons_self rfl)
        (T12Proof.conjR allSigma1b_nil (T12Proof.ax List.mem_cons_self List.mem_cons_self
          (isSigma1b_of_isSigma0b inst.feasible_sigma0b)) ?_)
      refine T12Proof.negR inst.hasBetterNeighbor_sigma0b ?_
      simp only [PV1PLSInstance.hasBetterNeighbor]
      let c' : PV1Term false 2 := inst.cost.subst (substZeroInPlace inst.neighbor)
      let C2 : PV1Term false 2 := inst.costBound.rename Fin.succ
      let ΓTail : List (BussForm 2) :=
        [inst.feasible.subst (substZeroInPlace inst.neighbor),
         .le (succTerm c') inst.cost,
         .le inst.neighbor (inst.solBound.rename Fin.succ),
         inst.feasible,
         .le (addTerm inst.cost C2) C2,
         .le (.var 0) (inst.solBound.rename Fin.succ)]
      have hNegSub : T12Proof
          (inst.feasible.subst (substZeroInPlace inst.neighbor) ::
            .le (succTerm c') inst.cost ::
            .le inst.neighbor (inst.solBound.rename Fin.succ) ::
            inst.feasible ::
            .le (addTerm inst.cost C2) C2 ::
            [.le (.var 0) (inst.solBound.rename Fin.succ)]) [] := by
        refine T12Proof.cut (.disj (.le inst.cost zeroTerm) (.le (succTerm zeroTerm) inst.cost))
          rfl (T12Proof.arithAx (.ltSucc inst.cost zeroTerm) List.mem_cons_self) ?_
        refine T12Proof.disjL rfl rfl ?_ ?_
        · have hzero : T12Proof (.le inst.cost zeroTerm :: ΓTail) [.le (succTerm c') zeroTerm] :=
            t12_leTrans allSigma1b_nil (succTerm c') inst.cost zeroTerm
              (T12Proof.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                List.mem_cons_self rfl)
              (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)
          exact t12_cutNeg allSigma1b_nil (.le (succTerm c') zeroTerm) rfl hzero
            (T12Proof.arithAx (.succNotLeZero c') List.mem_cons_self)
        · have heq1 : T12Proof (.le (succTerm zeroTerm) inst.cost :: ΓTail)
              [.eq (succTerm zeroTerm) oneTerm] :=
            t12_eqTrans allSigma1b_nil (succTerm zeroTerm) (addTerm zeroTerm oneTerm) oneTerm
              (t12_eqSymm allSigma1b_nil _ _
                (T12Proof.arithAx (.addOneSucc zeroTerm) List.mem_cons_self))
              (T12Proof.arithAx (.addZeroLeft oneTerm) List.mem_cons_self)
          have hle1 : T12Proof (.le (succTerm zeroTerm) inst.cost :: ΓTail)
              [.le oneTerm inst.cost] :=
            t12_leCongrL allSigma1b_nil (succTerm zeroTerm) oneTerm inst.cost heq1
              (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)
          have hsC : T12Proof (.le (succTerm zeroTerm) inst.cost :: ΓTail)
              [.le (succTerm C2) (addTerm inst.cost C2)] :=
            t12_arithImpl allSigma1b_nil rfl (.addPosGt inst.cost C2) hle1
          have hsCSelf : T12Proof (.le (succTerm zeroTerm) inst.cost :: ΓTail)
              [.le (succTerm C2) C2] :=
            t12_leTrans allSigma1b_nil (succTerm C2) (addTerm inst.cost C2) C2 hsC
              (T12Proof.ax (by simp [ΓTail]) List.mem_cons_self rfl)
          exact t12_cutNeg allSigma1b_nil (.le (succTerm C2) C2) rfl hsCSelf
            (T12Proof.arithAx (.succGtSelf C2) List.mem_cons_self)
      have hSwapNeg := T12Proof.conjL hNegSub
      exact T12Proof.conjL (T12Proof.weaken (fun γ h => by simp only [List.mem_cons] at h ⊢; tauto)
        (fun _ h => h) allSigma1b_nil hSwapNeg)
  exact T12Proof.weaken (fun γ hγ => by simp only [List.mem_cons] at hγ ⊢; tauto)
    (fun δ hδ => hδ) (allSigma1b_cons hGoalS1 allSigma1b_nil) hMain

/-- **`T¹₂` Totality of Polynomial Local Search (`PLS ⊆ TFNP(T¹₂)`):**
Every `PV1PLSInstance` admits a constant-size `T¹₂` sequent derivation (`T12Proof`) of
`∃s ≤ B(x), localOpt(s, x)` using a single linear `Σ₁ᵇ-IND` step over the cost gap
`cost(s, x) + k ≤ C(x)`. -/
theorem pls_totality_in_t12 (inst : PV1PLSInstance) :
    T12Proof [] [.exB inst.solBound inst.localOpt] := by
  have hInvS1 : IsSigma1b (inst.inv.subst (substOne inst.costBound)) = true := by
    rw [inst.inv_substOne]; simp [IsSigma1b, isSigma1b_of_isSigma0b inst.localOpt_sigma0b,
      isSigma1b_of_isSigma0b inst.feasible_sigma0b]
  refine T12Proof.cut (inst.inv.subst (substOne inst.costBound)) hInvS1 ?_ (pls_final_in_t12 inst)
  refine T12Proof.weaken (fun _ h => h) (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
    (allSigma1b_cons hInvS1 allSigma1b_nil) ?_
  refine T12Proof.ind (Δ := []) inst.inv inst.costBound inst.inv_sigma1b allSigma1b_nil
    (pls_base_in_t12 inst) ?_
  simpa only [List.map_nil] using pls_step_in_t12 inst

/-- Concrete `PV1PLSInstance` modeling a decrementing counter (`s₀(x) = x`, `N(s, x) = s - 1`,
`c(s, x) = s`, `B(x) = C(x) = x`, `F = ⊤`), whose unique local optimum is `0` at distance `x`
local-search steps from `s₀(x)`. -/
def decCounterPLS : PV1PLSInstance where
  solBound := .var 0
  costBound := .var 0
  initSol := .var 0
  neighbor := predTerm (.var 0)
  cost := .var 0
  feasible := .top
  feasible_sigma0b := rfl
  init_le_bound := S12Proof.basicAx (.leRefl (.var 0)) List.mem_cons_self
  init_feasible := S12Proof.topR List.mem_cons_self
  init_cost_le_bound := S12Proof.basicAx (.leRefl (.var 0)) List.mem_cons_self

/-- On `decCounterPLS`, the unique valid local optimum for every `x : Nat` is `s = 0`. -/
theorem decCounterPLS_localOpt_iff (x s : Nat) :
    decCounterPLS.IsLocalOptimum x s ↔ s = 0 := by
  simp only [PV1PLSInstance.IsLocalOptimum, decCounterPLS, Sat, evalTermPure_predTerm]
  simp only [evalTermPure, evalTerm, consEnv, Fin.cases_zero]
  constructor
  · rintro ⟨_, _, hopt⟩; have hle := hopt (by omega) trivial; omega
  · rintro rfl; exact ⟨Nat.zero_le x, trivial, fun _ _ => Nat.le_refl 0⟩

/-- Soundness check: `decCounterPLS` admits an explicit `T¹₂` totality proof and satisfies
standard-model local optimality at `s = 0`. -/
theorem decCounterPLS_t12_total :
    T12Proof [] [.exB decCounterPLS.solBound decCounterPLS.localOpt] :=
  pls_totality_in_t12 decCounterPLS

/-- **KPT Collapse Criterion 1 (`S¹₂ ⊢ ∀Σ₁ᵇ(T¹₂) ⟹ PLS ⊆ BM-FP`):**
If every `T¹₂`-provable `∀Σ₁ᵇ` existence sentence `[] ⊢ [∃y ≤ t, φ]` (`φ ∈ Σ₀ᵇ`) is
already provable in `S¹₂`, then every `PV1PLSInstance` is constructively solvable by a physical
clocked polynomial-time `BinaryMachine` transducer (`InBMFP`). -/
theorem s12_proves_t12_implies_pls_in_bm_fp
    (hConserv : ∀ {t : PV1Term false 1} {φ : BussForm 2},
      IsSigma0b φ = true → T12Proof [] [.exB t φ] → S12Proof [] [.exB t φ])
    (inst : PV1PLSInstance) :
    InBMFP inst.toSearchProblem := by
  have hs12 : S12Proof [] [.exB inst.solBound inst.localOpt] :=
    hConserv inst.localOpt_sigma0b (pls_totality_in_t12 inst)
  obtain ⟨fTerm, hfTerm⟩ :=
    s12_witnessing_extracts_pv1 (isSigma1b_of_isSigma0b inst.localOpt_sigma0b) hs12
  refine ⟨fun w => natToBits (evalPV1Pure fTerm.toFunc (fun _ => bitsToNat w)),
    pv1_unary_to_bmPolyTimeFn fTerm.toFunc, fun w => ?_⟩
  have hsat := (hfTerm (fun _ => bitsToNat w)).2
  change inst.IsLocalOptimum (bitsToNat w)
    (bitsToNat (natToBits (evalPV1Pure fTerm.toFunc (fun _ => bitsToNat w))))
  rw [bitsToNat_natToBits, evalPV1Pure_termToFunc]
  exact (inst.sat_localOpt_iff (bitsToNat w) _).mp hsat

/-- **KPT Collapse Criterion 1 (`S¹₂ = T¹₂ ⟹ PLS ⊆ FP`):**
Under `∀Σ₁ᵇ`-conservativity of `T¹₂` over `S¹₂`, every `PV1PLSInstance` lies in both physical
clocked `BinaryMachine` `InBMFP` and `HeytingRefutationLattice.InFP`. -/
theorem kpt_s12_eq_t12_implies_pls_in_fp
    (hConserv : ∀ {φ : BussForm 1}, IsSigma1b φ = true → T12Proof [] [φ] → S12Proof [] [φ])
    (inst : PV1PLSInstance) :
    InBMFP inst.toSearchProblem ∧ InFP inst.toSearchProblem := by
  have hbm : InBMFP inst.toSearchProblem :=
    s12_proves_t12_implies_pls_in_bm_fp
      (fun h0 hprf => hConserv (by simp [IsSigma1b, isSigma1b_of_isSigma0b h0]) hprf) inst
  obtain ⟨g, hgbm, hsol⟩ := hbm
  exact ⟨⟨g, hgbm, hsol⟩, ⟨g, bm_to_wordExpr_polyTimeFn hgbm, hsol⟩⟩

/-- **Structural Bridge (`S¹₂` + `ArithBasicAx` + `Σ₁ᵇ-IND` → `T¹₂`):**
If `S¹₂` proves all `ArithBasicAx` axioms and satisfies linear `Σ₁ᵇ-IND`, then `T12Proof` embeds
into `S12Proof` on every sequent, triggering `kpt_s12_eq_t12_implies_pls_in_fp`. -/
theorem s12_ind_with_arith_implies_t12
    (hArith : ∀ {ctx : Nat} {φ : BussForm ctx}, ArithBasicAx ctx φ → S12Proof [] [φ])
    (hInd : ∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1))
      (t : PV1Term false ctx), IsSigma1b φ = true → AllSigma1b Δ →
      S12Proof Γ (φ.subst (substOne zeroTerm) :: Δ) →
      S12Proof (φ :: .le (succTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) →
      S12Proof Γ (φ.subst (substOne t) :: Δ))
    {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : T12Proof Γ Δ) :
    S12Proof Γ Δ := by
  induction π with
  | ax h1 h2 hs => exact S12Proof.ax h1 h2 hs
  | basicAx h mem => exact S12Proof.basicAx h mem
  | arithAx h mem =>
      exact S12Proof.weaken (fun _ h => False.elim (by cases h))
        (fun δ hδ => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hδ
          exact hδ ▸ mem)
        (by simp [AllSigma1b, isSigma1b_of_isSigma0b (arithBasicAx_isSigma0b h)])
        (hArith h)
  | botL h => exact S12Proof.botL h
  | topR h => exact S12Proof.topR h
  | weaken hG hD hS _ ih => exact S12Proof.weaken hG hD hS ih
  | eqRefl t mem => exact S12Proof.eqRefl t mem
  | eqSubst t1 t2 φ hs => exact S12Proof.eqSubst t1 t2 φ hs
  | negL h0 _ ih => exact S12Proof.negL h0 ih
  | negR h0 _ ih => exact S12Proof.negR h0 ih
  | conjL _ ih => exact S12Proof.conjL ih
  | conjR hD _ _ ih1 ih2 => exact S12Proof.conjR hD ih1 ih2
  | disjL h1 h2 _ _ ih1 ih2 => exact S12Proof.disjL h1 h2 ih1 ih2
  | disjR _ ih => exact S12Proof.disjR ih
  | implL h0 _ _ ih1 ih2 => exact S12Proof.implL h0 ih1 ih2
  | implR h0 _ ih => exact S12Proof.implR h0 ih
  | cut A hs _ _ ih1 ih2 => exact S12Proof.cut A hs ih1 ih2
  | exBL _ ih => exact S12Proof.exBL ih
  | exBR u hD _ _ ih1 ih2 => exact S12Proof.exBR u hD ih1 ih2
  | exSharpL _ ih => exact S12Proof.exSharpL ih
  | exSharpR u hD _ _ ih1 ih2 => exact S12Proof.exSharpR u hD ih1 ih2
  | allSharpL u hD _ _ ih1 ih2 => exact S12Proof.allSharpL u hD ih1 ih2
  | allSharpR hs hD _ ih => exact S12Proof.allSharpR hs hD ih
  | pind φ t hs hD _ _ ih1 ih2 => exact S12Proof.pind φ t hs hD ih1 ih2
  | ind φ t hs hD _ _ ih1 ih2 => exact hInd φ t hs hD ih1 ih2

/-! ## Section 3: `MaxWitnessProblem`, `S²₂` Binary-Search Totality, `MaxSATWitness`, & Criterion 2 -/

/-- A `PV₁`-bounded lexicographic maximization problem (`OptP` / `MaxWitness`): given input `x`,
find the largest `y ≤ bound(x)` satisfying the sharply bounded (`Σ₀ᵇ`) predicate `pred(y, x)`
(or `0` when no witness `≤ bound(x)` exists). -/
structure MaxWitnessProblem where
  -- Pure `PV₁` term bounding candidate witnesses `y ≤ bound(x)`.
  bound : PV1Term false 1
  -- Sharply bounded (`Σ₀ᵇ`) witness verification predicate `pred(y, x)`.
  pred : BussForm 2
  -- Proof that `pred` is syntactically `Σ₀ᵇ`.
  pred_sigma0b : IsSigma0b pred = true

/-- Existence of at least one bounded witness `y ≤ P.bound(x)` satisfying `P.pred(y, x)`. -/
def MaxWitnessProblem.HasWitness (P : MaxWitnessProblem) (x : Nat) : Prop :=
  ∃ y : Nat, y ≤ evalTermPure (fun _ => x) P.bound ∧ Sat (consEnv y (fun _ => x)) P.pred

/-- Exact specification of a maximum witness `y` for `P` on input `x`: `y ≤ P.bound(x)`, `y`
satisfies `P.pred` whenever any bounded witness exists, and every bounded witness `z` obeys
`z ≤ y`. -/
def MaxWitnessProblem.IsMaxWitness (P : MaxWitnessProblem) (x y : Nat) : Prop :=
  y ≤ evalTermPure (fun _ => x) P.bound ∧
  (Sat (consEnv y (fun _ => x)) P.pred ∨ ¬ P.HasWitness x) ∧
  ∀ z : Nat, z ≤ evalTermPure (fun _ => x) P.bound →
    Sat (consEnv z (fun _ => x)) P.pred → z ≤ y

/-- Quantifier-free (`Σ₀ᵇ`) matrix `P(z, x) → (P(y, x) ∧ z ≤ y)` in context `(z, y, x)`. -/
def MaxWitnessProblem.maxWitnessMatrix (P : MaxWitnessProblem) : BussForm 3 :=
  .impl (P.pred.rename (Fin.cases (0 : Fin 3) (fun _ => 2)))
    (.conj (P.pred.rename (Fin.cases (1 : Fin 3) (fun _ => 2))) (.le (.var 0) (.var 1)))

/-- `P.maxWitnessMatrix` is syntactically `Σ₀ᵇ`. -/
theorem MaxWitnessProblem.maxWitnessMatrix_isSigma0b (P : MaxWitnessProblem) :
    IsSigma0b P.maxWitnessMatrix = true := by
  simp only [maxWitnessMatrix, IsSigma0b, isSigma0b_rename, P.pred_sigma0b, Bool.and_self]

/-- Prenex `Σ₂ᵇ` totality formula `∃y ≤ B(x), ∀z ≤ B(x), P(z, x) → (P(y, x) ∧ z ≤ y)` for `P`. -/
def MaxWitnessProblem.maxWitnessForm (P : MaxWitnessProblem) : BussForm 1 :=
  .exB P.bound (.allB (P.bound.rename Fin.succ) P.maxWitnessMatrix)

/-- Semantic characterization of `P.maxWitnessMatrix` at `(z, y, x)`. -/
theorem MaxWitnessProblem.sat_maxWitnessMatrix_iff (P : MaxWitnessProblem) (x y z : Nat) :
    Sat (consEnv z (consEnv y (fun _ => x))) P.maxWitnessMatrix ↔
      (Sat (consEnv z (fun _ => x)) P.pred → Sat (consEnv y (fun _ => x)) P.pred ∧ z ≤ y) := by
  have hZ : (fun i : Fin 2 =>
      consEnv z (consEnv y (fun _ : Fin 1 => x)) (Fin.cases (0 : Fin 3) (fun _ => 2) i)) =
      consEnv z (fun _ : Fin 1 => x) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rw [Subsingleton.elim j 0]; rfl
  have hY : (fun i : Fin 2 =>
      consEnv z (consEnv y (fun _ : Fin 1 => x)) (Fin.cases (1 : Fin 3) (fun _ => 2) i)) =
      consEnv y (fun _ : Fin 1 => x) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rw [Subsingleton.elim j 0]; rfl
  simp only [maxWitnessMatrix, Sat, sat_rename, hZ, hY, evalTermPure, evalTerm]
  rfl

/-- Exact equivalence between `P.IsMaxWitness x y` and satisfying the `Π₁ᵇ` body of
`P.maxWitnessForm`. -/
theorem MaxWitnessProblem.isMaxWitness_iff_sat_allB (P : MaxWitnessProblem) (x y : Nat) :
    P.IsMaxWitness x y ↔
      y ≤ evalTermPure (fun _ => x) P.bound ∧
      ∀ z : Nat, z ≤ evalTermPure (consEnv y (fun _ => x)) (P.bound.rename Fin.succ) →
        Sat (consEnv z (consEnv y (fun _ => x))) P.maxWitnessMatrix := by
  have hB : evalTermPure (consEnv y (fun _ => x)) (P.bound.rename Fin.succ) =
      evalTermPure (fun _ => x) P.bound := by
    simp only [evalTermPure, evalTerm_rename]; rfl
  rw [hB]
  constructor
  · rintro ⟨hy, hor, hmax⟩
    refine ⟨hy, fun z hz => (P.sat_maxWitnessMatrix_iff x y z).mpr fun hsz => ?_⟩
    exact ⟨hor.resolve_right (fun hno => hno ⟨z, hz, hsz⟩), hmax z hz hsz⟩
  · rintro ⟨hy, hall⟩
    refine ⟨hy, ?_, fun z hz hsz => ((P.sat_maxWitnessMatrix_iff x y z).mp (hall z hz) hsz).2⟩
    by_cases hY : evalSigma0b (consEnv y (fun _ => x)) P.pred = true
    · exact Or.inl ((evalSigma0b_iff_sat _ P.pred_sigma0b).mp hY)
    · right; rintro ⟨z, hz, hsz⟩
      have hsy := ((P.sat_maxWitnessMatrix_iff x y z).mp (hall z hz) hsz).1
      exact hY ((evalSigma0b_iff_sat _ P.pred_sigma0b).mpr hsy)

/-- Explicit `FP^{NP}` binary-search solver for any `MaxWitnessProblem`: checks witness existence
with one `npOracle` query and runs `binSearchNPMax` using `O(|bound(x)|)` adaptive `NP` calls. -/
def MaxWitnessProblem.solveFPNP (P : MaxWitnessProblem) : FPNPFunc :=
  iteOPV1 (.npOracle (.ofPV1 P.bound.toFunc) (sigma0bFunc P.pred))
    (binSearchNPMax (.ofPV1 P.bound.toFunc) (sigma0bFunc P.pred)) (.zero 1)

private theorem oracleQueriesOPV1_ite_local {k : Nat} (c t e : OraclePV1Func k) (xs : Fin k → Nat) :
    oracleQueriesOPV1 (iteOPV1 c t e) xs =
      oracleQueriesOPV1 c xs + (oracleQueriesOPV1 t xs + oracleQueriesOPV1 e xs) := by
  have h : oracleQueriesOPV1 (iteOPV1 c t e) xs =
      0 + (oracleQueriesOPV1 c xs + (oracleQueriesOPV1 t xs + (oracleQueriesOPV1 e xs + 0))) := rfl
  omega

/-- **Every `MaxWitnessProblem` Is Solvable in `FP^{NP}` (`maxWitness_in_fpNP`):**
`P.solveFPNP` computes the exact maximum witness `P.IsMaxWitness x (evalFPNP P.solveFPNP x)`
for every `x : Nat` using at most `bitLen (evalTermPure (fun _ => x) P.bound) + 2` (`O(|B|)`)
adaptive `NP`-oracle queries. -/
theorem maxWitness_in_fpNP (P : MaxWitnessProblem) :
    (∀ x : Nat, P.IsMaxWitness x (evalFPNP P.solveFPNP x)) ∧
    (∀ x : Nat, oracleQueriesOPV1 P.solveFPNP (fun _ => x) ≤
      bitLen (evalTermPure (fun _ => x) P.bound) + 2) := by
  have hpred : ∀ (x w : Nat),
      evalPV1Pure (sigma0bFunc P.pred) (consEnv w (fun _ => x)) ≠ 0 ↔
        Sat (consEnv w (fun _ => x)) P.pred := by
    intro x w
    rw [evalPV1Pure_sigma0bFunc P.pred P.pred_sigma0b]
    cases hb : evalSigma0b (consEnv w (fun _ => x)) P.pred with
    | true => simp [(evalSigma0b_iff_sat _ P.pred_sigma0b).mp hb]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
        intro hs; rw [(evalSigma0b_iff_sat _ P.pred_sigma0b).mpr hs] at hb; cases hb
  refine ⟨fun x => ?_, fun x => ?_⟩
  · dsimp only [evalFPNP, MaxWitnessProblem.solveFPNP]
    rw [evalOPV1_iteOPV1]
    have hq : evalOPV1 (.npOracle (.ofPV1 P.bound.toFunc) (sigma0bFunc P.pred)) (fun _ => x) =
        if npExists (evalTermPure (fun _ => x) P.bound) (sigma0bFunc P.pred) (fun _ => x)
        then 1 else 0 := by
      simp only [evalOPV1, evalOPV1_ofPV1, evalPV1Pure_termToFunc]
    rw [hq]
    cases hnp : npExists (evalTermPure (fun _ => x) P.bound) (sigma0bFunc P.pred) (fun _ => x) with
    | true =>
        simp only [↓reduceIte, Nat.one_ne_zero]
        have hex0 := (npExists_iff _ _ _).mp hnp
        have hbin := evalOPV1_binSearchNPMax (.ofPV1 P.bound.toFunc) (sigma0bFunc P.pred)
          (fun _ => x) (by simpa only [evalOPV1_ofPV1, evalPV1Pure_termToFunc] using hex0)
        simp only [evalOPV1_ofPV1, evalPV1Pure_termToFunc] at hbin
        exact ⟨hbin.1, Or.inl ((hpred x _).mp hbin.2.1),
          fun z hz hsz => hbin.2.2 z hz ((hpred x z).mpr hsz)⟩
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hno : ¬ P.HasWitness x := by
          rintro ⟨z, hz, hsz⟩
          have ht := (npExists_iff (evalTermPure (fun _ => x) P.bound) (sigma0bFunc P.pred)
            (fun _ => x)).mpr ⟨z, hz, (hpred x z).mpr hsz⟩
          rw [ht] at hnp; cases hnp
        exact ⟨Nat.zero_le _, Or.inr hno, fun z hz hsz => False.elim (hno ⟨z, hz, hsz⟩)⟩
  · dsimp only [MaxWitnessProblem.solveFPNP]
    rw [oracleQueriesOPV1_ite_local]
    have hqB : oracleQueriesOPV1 (.ofPV1 P.bound.toFunc) (fun _ => x) = 0 :=
      oracleQueriesOPV1_ofPV1 P.bound.toFunc (fun _ => x)
    have hq1 : oracleQueriesOPV1 (.npOracle (.ofPV1 P.bound.toFunc) (sigma0bFunc P.pred))
        (fun _ => x) = 1 := by
      change oracleQueriesOPV1 (.ofPV1 P.bound.toFunc) (fun _ => x) + 1 = 1
      rw [hqB]
    have hq0 : oracleQueriesOPV1 (.zero 1) (fun _ => x) = 0 := rfl
    have hbinQ := (oracleQueries_binSearchNP (.ofPV1 P.bound.toFunc) (sigma0bFunc P.pred)
      (fun _ => x)).1
    rw [hqB, evalOPV1_ofPV1, evalPV1Pure_termToFunc, Nat.zero_add] at hbinQ
    rw [hq1, hq0]; omega

/-! ### Genuine `S²₂` Binary-Search `PIND` Proof of `MaxWitness` (`s22_proves_max_witness`) -/

private theorem bussForm_substOne_liftRen_var0 {c₁ c₂ : Nat} (r : Fin c₁ → Fin (c₂ + 1))
    (φ : BussForm (c₁ + 1)) :
    (φ.rename (liftRen r)).subst (substOne (.var 0)) = φ.rename (Fin.cases 0 r) := by
  rw [bussForm_subst_rename]
  have hEq : (fun i : Fin (c₁ + 1) => substOne (PV1Term.var (b := false) 0) (liftRen r i)) =
      (fun i => PV1Term.var (b := false) (Fin.cases 0 r i)) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [hEq, bussForm_subst_rename_var]

private theorem pv1Term_subst_zeroTerm {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (zeroTerm : PV1Term false c₁).subst σ = zeroTerm := by
  simp only [zeroTerm, PV1Term.subst, PV1Term.app.injEq, heq_eq_eq, true_and]
  funext i; exact Fin.elim0 i

private theorem pv1Term_rename_zeroTerm {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (zeroTerm : PV1Term false c₁).rename r = zeroTerm := by
  simp only [zeroTerm, PV1Term.rename, PV1Term.app.injEq, heq_eq_eq, true_and]
  funext i; exact Fin.elim0 i

private theorem pv1Term_subst_succTerm {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t : PV1Term false c₁) : (succTerm t).subst σ = succTerm (t.subst σ) := by
  simp only [succTerm, PV1Term.subst]

private theorem pv1Term_rename_succTerm {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t : PV1Term false c₁) : (succTerm t).rename r = succTerm (t.rename r) := by
  simp only [succTerm, PV1Term.rename]

private theorem pv1Term_subst_addTerm {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (a b : PV1Term false c₁) :
    (addTerm a b).subst σ = addTerm (a.subst σ) (b.subst σ) := by
  simp only [addTerm, PV1Term.subst, PV1Term.app.injEq, heq_eq_eq, true_and]
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => rw [Subsingleton.elim j 0]; rfl

private theorem pv1Term_rename_addTerm {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b : PV1Term false c₁) :
    (addTerm a b).rename r = addTerm (a.rename r) (b.rename r) := by
  simp only [addTerm, PV1Term.rename, PV1Term.app.injEq, heq_eq_eq, true_and]
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => rw [Subsingleton.elim j 0]; rfl

private theorem pv1Term_subst_halvePowTerm {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (a b : PV1Term false c₁) :
    (halvePowTerm a b).subst σ = halvePowTerm (a.subst σ) (b.subst σ) := by
  simp only [halvePowTerm, PV1Term.subst, PV1Term.app.injEq, heq_eq_eq, true_and]
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => rw [Subsingleton.elim j 0]; rfl

private theorem pv1Term_rename_halvePowTerm {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b : PV1Term false c₁) :
    (halvePowTerm a b).rename r = halvePowTerm (a.rename r) (b.rename r) := by
  simp only [halvePowTerm, PV1Term.rename, PV1Term.app.injEq, heq_eq_eq, true_and]
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => rw [Subsingleton.elim j 0]; rfl

private theorem t12_succMono {ctx : Nat} (a b : PV1Term false ctx) :
    T12Proof [.le a b] [.le (succTerm a) (succTerm b)] := by
  have h1 : T12Proof [.le a b] [.le (addTerm a oneTerm) (addTerm b oneTerm)] :=
    t12_arithImpl allSigma1b_nil rfl (ArithBasicAx.addMonoLeft a b oneTerm)
      (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)
  have h2 : T12Proof [.le a b] [.le (succTerm a) (addTerm b oneTerm)] :=
    t12_leCongrL allSigma1b_nil (addTerm a oneTerm) (succTerm a) (addTerm b oneTerm)
      (T12Proof.arithAx (ArithBasicAx.addOneSucc a) List.mem_cons_self) h1
  exact t12_leCongrR allSigma1b_nil (succTerm a) (addTerm b oneTerm) (succTerm b)
    (T12Proof.arithAx (ArithBasicAx.addOneSucc b) List.mem_cons_self) h2

private theorem t12_succLeCancel {ctx : Nat} (a b : PV1Term false ctx) :
    T12Proof [.le (succTerm a) (succTerm b)] [.le a b] := by
  have hRight : T12Proof [.le (succTerm b) a, .le (succTerm a) (succTerm b)] [.le a b] := by
    have hTrans : T12Proof [.le (succTerm b) a, .le (succTerm a) (succTerm b)]
        [.le (succTerm a) a, .le a b] :=
      t12_leTrans (allSigma1b_cons (a := .le a b) rfl allSigma1b_nil) (succTerm a) (succTerm b) a
        (T12Proof.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl)
        (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)
    exact t12_cutNeg (allSigma1b_cons (a := .le a b) rfl allSigma1b_nil) (.le (succTerm a) a) rfl
      hTrans (T12Proof.arithAx (ArithBasicAx.succGtSelf a) List.mem_cons_self)
  exact T12Proof.cut (.disj (.le a b) (.le (succTerm b) a)) rfl
    (T12Proof.arithAx (ArithBasicAx.ltSucc a b) List.mem_cons_self)
    (T12Proof.disjL rfl rfl (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl) hRight)

private theorem t12_baseBound {ctx : Nat} (z B : PV1Term false ctx) :
    T12Proof [.le z B] [.le (succTerm z) (addTerm zeroTerm (halvePowTerm B zeroTerm))] := by
  have h1 : T12Proof [.le z B] [.le (succTerm z) (halvePowTerm B zeroTerm)] :=
    t12_leTrans allSigma1b_nil (succTerm z) (succTerm B) (halvePowTerm B zeroTerm)
      (t12_succMono z B) (T12Proof.arithAx (ArithBasicAx.halvePowZero B) List.mem_cons_self)
  have hEq : T12Proof [.le z B]
      [.eq (halvePowTerm B zeroTerm) (addTerm zeroTerm (halvePowTerm B zeroTerm))] :=
    t12_eqSymm allSigma1b_nil (addTerm zeroTerm (halvePowTerm B zeroTerm))
      (halvePowTerm B zeroTerm)
      (T12Proof.arithAx (ArithBasicAx.addZeroLeft (halvePowTerm B zeroTerm)) List.mem_cons_self)
  exact t12_leCongrR allSigma1b_nil (succTerm z) (halvePowTerm B zeroTerm)
    (addTerm zeroTerm (halvePowTerm B zeroTerm)) hEq h1

private theorem t12_congrStepLe {ctx : Nat} (z lo s1 s2 : PV1Term false ctx) :
    T12Proof [.eq s1 s2, .le (succTerm z) (addTerm lo s1)]
      [.le (succTerm z) (addTerm lo s2)] := by
  have hEq : T12Proof [.eq s1 s2, .le (succTerm z) (addTerm lo s1)]
      [.eq (addTerm lo s1) (addTerm lo s2)] :=
    t12_addCongrR allSigma1b_nil lo s1 s2 (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)
  exact t12_leCongrR allSigma1b_nil (succTerm z) (addTerm lo s1) (addTerm lo s2) hEq
    (T12Proof.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl)

private theorem t12_stepBound {ctx : Nat} (z lo s1 s2 : PV1Term false ctx) :
    T12Proof [.eq s1 (s0Term s2), .le (succTerm z) (addTerm lo s1)]
      [.le (succTerm z) (addTerm (addTerm lo s2) s2)] := by
  let Γ0 : List (BussForm ctx) := [.eq s1 (s0Term s2), .le (succTerm z) (addTerm lo s1)]
  have h1 : T12Proof Γ0 [.eq s1 (addTerm s2 s2)] :=
    t12_eqTrans allSigma1b_nil s1 (s0Term s2) (addTerm s2 s2)
      (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)
      (t12_eqSymm allSigma1b_nil (addTerm s2 s2) (s0Term s2)
        (T12Proof.arithAx (ArithBasicAx.addS0Self s2) List.mem_cons_self))
  have h2 : T12Proof Γ0 [.eq (addTerm lo s1) (addTerm lo (addTerm s2 s2))] :=
    t12_addCongrR allSigma1b_nil lo s1 (addTerm s2 s2) h1
  have h3 : T12Proof Γ0 [.eq (addTerm lo s1) (addTerm (addTerm lo s2) s2)] :=
    t12_eqTrans allSigma1b_nil (addTerm lo s1) (addTerm lo (addTerm s2 s2))
      (addTerm (addTerm lo s2) s2) h2
      (t12_eqSymm allSigma1b_nil (addTerm (addTerm lo s2) s2) (addTerm lo (addTerm s2 s2))
        (T12Proof.arithAx (ArithBasicAx.addAssoc lo s2 s2) List.mem_cons_self))
  exact t12_leCongrR allSigma1b_nil (succTerm z) (addTerm lo s1) (addTerm (addTerm lo s2) s2) h3
    (T12Proof.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl)

private theorem t12_finalBound {ctx : Nat} (z lo B : PV1Term false ctx) :
    T12Proof [.le (succTerm z) (addTerm lo (halvePowTerm B B))] [.le z lo] := by
  let Γ0 : List (BussForm ctx) := [.le (succTerm z) (addTerm lo (halvePowTerm B B))]
  have h1 : T12Proof Γ0 [.eq (addTerm lo (halvePowTerm B B)) (succTerm lo)] :=
    t12_eqTrans allSigma1b_nil (addTerm lo (halvePowTerm B B)) (addTerm lo oneTerm)
      (succTerm lo)
      (t12_addCongrR allSigma1b_nil lo (halvePowTerm B B) oneTerm
        (T12Proof.arithAx (ArithBasicAx.halvePowSelf B) List.mem_cons_self))
      (T12Proof.arithAx (ArithBasicAx.addOneSucc lo) List.mem_cons_self)
  have h2 : T12Proof Γ0 [.le (succTerm z) (succTerm lo)] :=
    t12_leCongrR allSigma1b_nil (succTerm z) (addTerm lo (halvePowTerm B B)) (succTerm lo)
      h1 (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)
  exact T12Proof.cut (.le (succTerm z) (succTerm lo)) rfl
    (T12Proof.weaken (fun _ h => h) (fun δ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
      (allSigma1b_cons rfl allSigma1b_nil) h2)
    (T12Proof.weaken (fun γ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
      (fun _ h => h) (allSigma1b_cons rfl allSigma1b_nil) (t12_succLeCancel z lo))

private theorem t12_halvePow_zero_eq {ctx : Nat} (B c : PV1Term false ctx) :
    T12Proof [.eq c zeroTerm] [.eq (halvePowTerm B (halfTerm c)) (halvePowTerm B c)] := by
  have hHalfEq : T12Proof [.eq c zeroTerm]
      [.eq ((halfTerm (.var 0)).subst (substOne c)) ((halfTerm (.var 0)).subst (substOne zeroTerm))] :=
    t12_eqCongr allSigma1b_nil c zeroTerm (halfTerm (.var 0))
      (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)
  have hS1 : (halfTerm (.var 0)).subst (substOne c) = halfTerm c := by
    simp only [halfTerm, PV1Term.subst]; rfl
  have hS2 : (halfTerm (PV1Term.var (b := false) (0 : Fin (ctx + 1)))).subst
      (substOne (zeroTerm : PV1Term false ctx)) = halfTerm zeroTerm := by
    simp only [halfTerm, PV1Term.subst]; rfl
  rw [hS1, hS2] at hHalfEq
  have hHalf0 : T12Proof [.eq c zeroTerm] [.eq (halfTerm c) zeroTerm] :=
    t12_eqTrans allSigma1b_nil (halfTerm c) (halfTerm zeroTerm) zeroTerm hHalfEq
      (T12Proof.arithAx ArithBasicAx.halfZero List.mem_cons_self)
  have hHalfC : T12Proof [.eq c zeroTerm] [.eq (halfTerm c) c] :=
    t12_eqTrans allSigma1b_nil (halfTerm c) zeroTerm c hHalf0
      (t12_eqSymm allSigma1b_nil c zeroTerm (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl))
  have hHP := t12_eqCongr allSigma1b_nil (halfTerm c) c
    (halvePowTerm (B.rename Fin.succ) (.var 0)) hHalfC
  have hHP1 : (halvePowTerm (B.rename Fin.succ) (.var 0)).subst (substOne (halfTerm c)) =
      halvePowTerm B (halfTerm c) := by
    simp only [pv1Term_subst_halvePowTerm, pv1Term_substOne_rename]; rfl
  have hHP2 : (halvePowTerm (B.rename Fin.succ) (.var 0)).subst (substOne c) =
      halvePowTerm B c := by
    simp only [pv1Term_subst_halvePowTerm, pv1Term_substOne_rename]; rfl
  rwa [hHP1, hHP2] at hHP

private theorem allSigma2b_nil {ctx : Nat} : AllSigma2b ([] : List (BussForm ctx)) :=
  fun _ h => nomatch h

private theorem allSigma2b_cons {ctx : Nat} {a : BussForm ctx} {Δ : List (BussForm ctx)}
    (ha : IsSigma2b a = true) (hΔ : AllSigma2b Δ) : AllSigma2b (a :: Δ) := by
  intro δ hδ
  rcases List.mem_cons.mp hδ with rfl | h
  · exact ha
  · exact hΔ δ h

private theorem isSigma1bOrPi1b_of_isSigma0b {ctx : Nat} {φ : BussForm ctx}
    (h : IsSigma0b φ = true) : IsSigma1bOrPi1b φ = true :=
  isSigma1bOrPi1b_of_isSigma1b (isSigma1b_of_isSigma0b h)

private theorem s22_conjL_right {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    {A B C : BussForm ctx} (hΔ : AllSigma2b Δ)
    (h : S22Proof (A :: B :: C :: Γ) Δ) : S22Proof (.conj A (.conj B C) :: Γ) Δ := by
  refine S22Proof.conjL ?_
  have hSwap : S22Proof (.conj B C :: A :: Γ) Δ :=
    S22Proof.conjL (S22Proof.weaken (fun γ hγ => by simp only [List.mem_cons] at hγ ⊢; tauto)
      (fun _ hδ => hδ) hΔ h)
  exact S22Proof.weaken (fun γ hγ => by simp only [List.mem_cons] at hγ ⊢; tauto)
    (fun _ hδ => hδ) hΔ hSwap

private theorem allSigma2b_map_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    {Δ : List (BussForm c₁)} (hΔ : AllSigma2b Δ) : AllSigma2b (Δ.map (·.rename r)) := by
  intro δ hδ
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hδ
  rw [isSigma2b_rename]; exact hΔ φ hφ

private theorem s22_exBL_conj {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    {t : PV1Term false ctx} {A B : BussForm (ctx + 1)} (hΔ : AllSigma2b Δ)
    (h : S22Proof (A :: B :: .le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (Δ.map (·.rename Fin.succ))) :
    S22Proof (.exB t (.conj A B) :: Γ) Δ := by
  refine S22Proof.exBL ?_
  have hSwap : S22Proof (.conj A B :: .le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (Δ.map (·.rename Fin.succ)) := S22Proof.conjL h
  exact S22Proof.weaken (fun γ hγ => by simp only [List.mem_cons] at hγ ⊢; tauto)
    (fun _ hδ => hδ) (allSigma2b_map_rename Fin.succ hΔ) hSwap

private theorem s22_exBL2 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    {t₁ : PV1Term false ctx} {t₂ : PV1Term false (ctx + 1)} {φ : BussForm (ctx + 2)}
    (hΔ : AllSigma2b Δ)
    (h : S22Proof (.le (.var 0) (t₂.rename Fin.succ) :: φ ::
      .le (.var 1) ((t₁.rename Fin.succ).rename Fin.succ) ::
      (Γ.map (·.rename Fin.succ)).map (·.rename Fin.succ))
      ((Δ.map (·.rename Fin.succ)).map (·.rename Fin.succ))) :
    S22Proof (.exB t₁ (.exB t₂ φ) :: Γ) Δ := by
  refine S22Proof.exBL ?_
  have hInner : S22Proof (.exB t₂ φ :: .le (.var 0) (t₁.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (Δ.map (·.rename Fin.succ)) := S22Proof.exBL h
  exact S22Proof.weaken (fun γ hγ => by simp only [List.mem_cons] at hγ ⊢; tauto)
    (fun _ hδ => hδ) (allSigma2b_map_rename Fin.succ hΔ) hInner

private def maxInvBody {ctx : Nat} (P : MaxWitnessProblem) (xIdx : Fin ctx)
    (sTerm : PV1Term false ctx) : BussForm (ctx + 3) :=
  let s3 : PV1Term false (ctx + 3) := sTerm.rename (fun i => i.succ.succ.succ)
  let predZ : BussForm (ctx + 3) :=
    P.pred.rename (Fin.cases (0 : Fin (ctx + 3)) (fun _ => xIdx.succ.succ.succ))
  let predW : BussForm (ctx + 3) :=
    P.pred.rename (Fin.cases (1 : Fin (ctx + 3)) (fun _ => xIdx.succ.succ.succ))
  .impl predZ (.conj predW (.conj (.le (.var 2) (.var 1))
    (.le (succTerm (.var 0)) (addTerm (.var 2) s3))))

private theorem maxInvBody_isSigma0b {ctx : Nat} (P : MaxWitnessProblem) (xIdx : Fin ctx)
    (sTerm : PV1Term false ctx) : IsSigma0b (maxInvBody P xIdx sTerm) = true := by
  simp only [maxInvBody, IsSigma0b, isSigma0b_rename, P.pred_sigma0b, Bool.and_self]

private def maxInvWith {ctx : Nat} (P : MaxWitnessProblem) (xIdx : Fin ctx)
    (sTerm : PV1Term false ctx) : BussForm ctx :=
  .exB (P.bound.rename (fun _ => xIdx))
    (.exB (P.bound.rename (fun _ => xIdx.succ))
      (.allB (P.bound.rename (fun _ => xIdx.succ.succ)) (maxInvBody P xIdx sTerm)))

private theorem maxInvWith_isSigma2b {ctx : Nat} (P : MaxWitnessProblem) (xIdx : Fin ctx)
    (sTerm : PV1Term false ctx) : IsSigma2b (maxInvWith P xIdx sTerm) = true := by
  simp only [maxInvWith, IsSigma2b, isPi1b_of_isSigma0b (maxInvBody_isSigma0b P xIdx sTerm)]

private theorem maxInvWith_rename {c₁ c₂ : Nat} (P : MaxWitnessProblem)
    (x₁ : Fin c₁) (r : Fin c₁ → Fin c₂) (sTerm : PV1Term false c₁) :
    (maxInvWith P x₁ sTerm).rename r = maxInvWith P (r x₁) (sTerm.rename r) := by
  simp only [maxInvWith, maxInvBody, BussForm.rename, pv1Term_rename_comp, bussForm_rename_comp,
    pv1Term_rename_succTerm, pv1Term_rename_addTerm]
  have hS : (fun i : Fin c₁ => liftRen (liftRen (liftRen r)) i.succ.succ.succ) =
      (fun i => (r i).succ.succ.succ) := funext fun _ => rfl
  have hPZ : (fun i : Fin 2 => liftRen (liftRen (liftRen r))
      (Fin.cases (0 : Fin (c₁ + 3)) (fun _ => x₁.succ.succ.succ) i)) =
      Fin.cases (0 : Fin (c₂ + 3)) (fun _ => (r x₁).succ.succ.succ) := by
    funext i; cases i using Fin.cases <;> rfl
  have hPW : (fun i : Fin 2 => liftRen (liftRen (liftRen r))
      (Fin.cases (1 : Fin (c₁ + 3)) (fun _ => x₁.succ.succ.succ) i)) =
      Fin.cases (1 : Fin (c₂ + 3)) (fun _ => (r x₁).succ.succ.succ) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [hS, hPZ, hPW]; rfl

private theorem maxInvWith_subst {c₁ c₂ : Nat} (P : MaxWitnessProblem)
    (x₁ : Fin c₁) (x₂ : Fin c₂) (σ : Fin c₁ → PV1Term false c₂) (hx : σ x₁ = .var x₂)
    (sTerm : PV1Term false c₁) :
    (maxInvWith P x₁ sTerm).subst σ = maxInvWith P x₂ (sTerm.subst σ) := by
  have hLift1 : liftSubst σ x₁.succ = .var x₂.succ := by simp [liftSubst, hx, PV1Term.rename]
  have hLift2 : liftSubst (liftSubst σ) x₁.succ.succ = .var x₂.succ.succ := by
    simp [liftSubst, hx, PV1Term.rename]
  have hLift3 : liftSubst (liftSubst (liftSubst σ)) x₁.succ.succ.succ =
      .var x₂.succ.succ.succ := by simp [liftSubst, hx, PV1Term.rename]
  have hB0 : (P.bound.rename (fun _ => x₁)).subst σ = P.bound.rename (fun _ => x₂) := by
    rw [pv1Term_subst_rename, show (fun _ : Fin 1 => σ x₁) = (fun _ => PV1Term.var (b := false) x₂) from
      funext fun _ => hx, pv1Term_subst_rename_var]
  have hB1 : (P.bound.rename (fun _ => x₁.succ)).subst (liftSubst σ) =
      P.bound.rename (fun _ => x₂.succ) := by
    rw [pv1Term_subst_rename, show (fun _ : Fin 1 => liftSubst σ x₁.succ) =
      (fun _ => PV1Term.var (b := false) x₂.succ) from funext fun _ => hLift1, pv1Term_subst_rename_var]
  have hB2 : (P.bound.rename (fun _ => x₁.succ.succ)).subst (liftSubst (liftSubst σ)) =
      P.bound.rename (fun _ => x₂.succ.succ) := by
    rw [pv1Term_subst_rename, show (fun _ : Fin 1 => liftSubst (liftSubst σ) x₁.succ.succ) =
      (fun _ => PV1Term.var (b := false) x₂.succ.succ) from funext fun _ => hLift2, pv1Term_subst_rename_var]
  have hS3 : (sTerm.rename (fun i => i.succ.succ.succ)).subst
      (liftSubst (liftSubst (liftSubst σ))) = (sTerm.subst σ).rename (fun i => i.succ.succ.succ) := by
    rw [pv1Term_subst_rename, pv1Term_rename_subst]
    congr 1; funext i
    simp only [liftSubst, Fin.cases_succ, pv1Term_rename_comp]
  have hPZ : (P.pred.rename (Fin.cases (0 : Fin (c₁ + 3)) (fun _ => x₁.succ.succ.succ))).subst
      (liftSubst (liftSubst (liftSubst σ))) =
      P.pred.rename (Fin.cases (0 : Fin (c₂ + 3)) (fun _ => x₂.succ.succ.succ)) := by
    rw [bussForm_subst_rename]
    have hf : (fun i : Fin 2 => liftSubst (liftSubst (liftSubst σ))
        (Fin.cases (0 : Fin (c₁ + 3)) (fun _ => x₁.succ.succ.succ) i)) =
        (fun i => PV1Term.var (b := false)
          (Fin.cases (0 : Fin (c₂ + 3)) (fun _ => x₂.succ.succ.succ) i)) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ _ => exact hLift3
    rw [hf, bussForm_subst_rename_var]
  have hPW : (P.pred.rename (Fin.cases (1 : Fin (c₁ + 3)) (fun _ => x₁.succ.succ.succ))).subst
      (liftSubst (liftSubst (liftSubst σ))) =
      P.pred.rename (Fin.cases (1 : Fin (c₂ + 3)) (fun _ => x₂.succ.succ.succ)) := by
    rw [bussForm_subst_rename]
    have hf : (fun i : Fin 2 => liftSubst (liftSubst (liftSubst σ))
        (Fin.cases (1 : Fin (c₁ + 3)) (fun _ => x₁.succ.succ.succ) i)) =
        (fun i => PV1Term.var (b := false)
          (Fin.cases (1 : Fin (c₂ + 3)) (fun _ => x₂.succ.succ.succ) i)) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ _ => exact hLift3
    rw [hf, bussForm_subst_rename_var]
  simp only [maxInvWith, maxInvBody, BussForm.subst, hB0, hB1, hB2, hPZ, hPW,
    pv1Term_subst_succTerm, pv1Term_subst_addTerm, hS3]; rfl

private theorem maxInvBody_subst_lo_w {ctx : Nat} (P : MaxWitnessProblem) (xIdx : Fin ctx)
    (sTerm loTerm wTerm : PV1Term false ctx) :
    ((BussForm.allB (P.bound.rename (fun _ => xIdx.succ.succ)) (maxInvBody P xIdx sTerm)).subst
        (liftSubst (substOne loTerm))).subst (substOne wTerm) =
      .allB (P.bound.rename (fun _ => xIdx))
        (.impl (P.pred.rename (Fin.cases (0 : Fin (ctx + 1)) (fun _ => xIdx.succ)))
          (.conj (P.pred.subst (Fin.cases (wTerm.rename Fin.succ) (fun _ => .var xIdx.succ)))
            (.conj (.le (loTerm.rename Fin.succ) (wTerm.rename Fin.succ))
              (.le (succTerm (.var 0))
                (addTerm (loTerm.rename Fin.succ) (sTerm.rename Fin.succ)))))) := by
  have hB : ((P.bound.rename (fun _ => xIdx.succ.succ)).subst (liftSubst (substOne loTerm))).subst
      (substOne wTerm) = P.bound.rename (fun _ => xIdx) := by
    rw [pv1Term_subst_rename, show (fun _ : Fin 1 => liftSubst (substOne loTerm) xIdx.succ.succ) =
      (fun _ => PV1Term.var (b := false) xIdx.succ) from funext fun _ => rfl, pv1Term_subst_rename_var,
      pv1Term_subst_rename, show (fun _ : Fin 1 => substOne wTerm xIdx.succ) =
      (fun _ => PV1Term.var (b := false) xIdx) from funext fun _ => rfl, pv1Term_subst_rename_var]
  have hPZ : ((P.pred.rename (Fin.cases (0 : Fin (ctx + 3)) (fun _ => xIdx.succ.succ.succ))).subst
      (liftSubst (liftSubst (substOne loTerm)))).subst (liftSubst (substOne wTerm)) =
      P.pred.rename (Fin.cases (0 : Fin (ctx + 1)) (fun _ => xIdx.succ)) := by
    rw [bussForm_subst_rename]
    have h1 : (fun i : Fin 2 => liftSubst (liftSubst (substOne loTerm))
        (Fin.cases (0 : Fin (ctx + 3)) (fun _ => xIdx.succ.succ.succ) i)) =
        (fun i => PV1Term.var (b := false)
          (Fin.cases (0 : Fin (ctx + 2)) (fun _ => xIdx.succ.succ) i)) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [h1, bussForm_subst_rename_var, bussForm_subst_rename]
    have h2 : (fun i : Fin 2 => liftSubst (substOne wTerm)
        (Fin.cases (0 : Fin (ctx + 2)) (fun _ => xIdx.succ.succ) i)) =
        (fun i => PV1Term.var (b := false)
          (Fin.cases (0 : Fin (ctx + 1)) (fun _ => xIdx.succ) i)) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [h2, bussForm_subst_rename_var]
  have hPW : ((P.pred.rename (Fin.cases (1 : Fin (ctx + 3)) (fun _ => xIdx.succ.succ.succ))).subst
      (liftSubst (liftSubst (substOne loTerm)))).subst (liftSubst (substOne wTerm)) =
      P.pred.subst (Fin.cases (wTerm.rename Fin.succ) (fun _ => .var xIdx.succ)) := by
    rw [bussForm_subst_rename]
    have h1 : (fun i : Fin 2 => liftSubst (liftSubst (substOne loTerm))
        (Fin.cases (1 : Fin (ctx + 3)) (fun _ => xIdx.succ.succ.succ) i)) =
        (fun i => PV1Term.var (b := false)
          (Fin.cases (1 : Fin (ctx + 2)) (fun _ => xIdx.succ.succ) i)) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [h1, bussForm_subst_rename_var, bussForm_subst_rename]
    congr 1; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ _ => rfl
  have hLo : ((PV1Term.var (b := false) (2 : Fin (ctx + 3))).subst
      (liftSubst (liftSubst (substOne loTerm)))).subst (liftSubst (substOne wTerm)) =
      loTerm.rename Fin.succ := by
    change ((loTerm.rename Fin.succ).rename Fin.succ).subst (liftSubst (substOne wTerm)) =
      loTerm.rename Fin.succ
    rw [pv1Term_rename_comp, pv1Term_subst_rename]
    have hEq : (fun i : Fin ctx => liftSubst (substOne wTerm) i.succ.succ) =
        (fun i => PV1Term.var (b := false) i.succ) := funext fun _ => rfl
    rw [hEq, pv1Term_subst_rename_var]
  have hS : ((sTerm.rename (fun i => i.succ.succ.succ)).subst
      (liftSubst (liftSubst (substOne loTerm)))).subst (liftSubst (substOne wTerm)) =
      sTerm.rename Fin.succ := by
    rw [pv1Term_subst_rename]
    have h1 : (fun i : Fin ctx => liftSubst (liftSubst (substOne loTerm)) i.succ.succ.succ) =
        (fun i => PV1Term.var (b := false) i.succ.succ) := funext fun _ => rfl
    rw [h1, pv1Term_subst_rename_var, pv1Term_subst_rename]
    have h2 : (fun i : Fin ctx => liftSubst (substOne wTerm) i.succ.succ) =
        (fun i => PV1Term.var (b := false) i.succ) := funext fun _ => rfl
    rw [h2, pv1Term_subst_rename_var]
  simp only [maxInvBody, BussForm.subst, hB, hPZ, hPW, pv1Term_subst_succTerm,
    pv1Term_subst_addTerm, hLo, hS]; rfl

private theorem s22_intro_maxInvWith {ctx : Nat} {Γ : List (BussForm ctx)} (P : MaxWitnessProblem)
    (xIdx : Fin ctx) (sTerm loTerm wTerm : PV1Term false ctx)
    (hLo : S22Proof Γ [.le loTerm (P.bound.rename (fun _ => xIdx))])
    (hW : S22Proof Γ [.le wTerm (P.bound.rename (fun _ => xIdx))])
    (hBody : S22Proof
      (P.pred.rename (Fin.cases (0 : Fin (ctx + 1)) (fun _ => xIdx.succ)) ::
        .le (.var 0) (P.bound.rename (fun _ => xIdx.succ)) :: Γ.map (·.rename Fin.succ))
      [.conj (P.pred.subst (Fin.cases (wTerm.rename Fin.succ) (fun _ => .var xIdx.succ)))
        (.conj (.le (loTerm.rename Fin.succ) (wTerm.rename Fin.succ))
          (.le (succTerm (.var 0)) (addTerm (loTerm.rename Fin.succ) (sTerm.rename Fin.succ))))]) :
    S22Proof Γ [maxInvWith P xIdx sTerm] := by
  dsimp only [maxInvWith]
  refine S22Proof.exBR loTerm allSigma2b_nil hLo ?_
  have hB1 : (P.bound.rename (fun _ => xIdx.succ)).subst (substOne loTerm) =
      P.bound.rename (fun _ => xIdx) := by
    rw [pv1Term_subst_rename]
    have hf : (fun _ : Fin 1 => substOne loTerm xIdx.succ) =
        (fun _ => PV1Term.var (b := false) xIdx) := rfl
    rw [hf, pv1Term_subst_rename_var]
  have hAllEq := maxInvBody_subst_lo_w P xIdx sTerm loTerm wTerm
  simp only [BussForm.subst] at hAllEq
  simp only [BussForm.subst, hB1]
  refine S22Proof.exBR wTerm allSigma2b_nil hW ?_
  rw [show ((BussForm.allB ((P.bound.rename (fun _ => xIdx.succ.succ)).subst
      (liftSubst (substOne loTerm)))
      ((maxInvBody P xIdx sTerm).subst (liftSubst (liftSubst (substOne loTerm))))).subst
      (substOne wTerm)) = _ from hAllEq]
  have h0 : IsSigma0b (.impl (P.pred.rename (Fin.cases (0 : Fin (ctx + 1)) (fun _ => xIdx.succ)))
      (.conj (P.pred.subst (Fin.cases (wTerm.rename Fin.succ) (fun _ => .var xIdx.succ)))
        (.conj (.le (loTerm.rename Fin.succ) (wTerm.rename Fin.succ))
          (.le (succTerm (.var 0))
            (addTerm (loTerm.rename Fin.succ) (sTerm.rename Fin.succ)))))) = true := by
    simp [IsSigma0b, isSigma0b_rename, isSigma0b_subst, P.pred_sigma0b]
  refine S22Proof.allBR (isPi1b_of_isSigma0b h0) allSigma2b_nil ?_
  refine S22Proof.implR (isSigma1bOrPi1b_of_isSigma0b (by simp [P.pred_sigma0b])) ?_
  simpa only [pv1Term_rename_comp, List.map_nil] using hBody

private theorem s22_exists_or_forall_neg {ctx : Nat} (B : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) (h0 : IsSigma0b φ = true) :
    S22Proof [] [.exB B φ, .allB B (.neg φ)] := by
  have hEx2 : IsSigma2b (.exB B φ) = true := by
    simp only [IsSigma2b, isSigma2b_of_isSigma0b h0]
  have hNegPi : IsPi1b (.neg φ) = true := isPi1b_of_isSigma0b (by simpa [IsSigma0b] using h0)
  have hSub : S22Proof [.le (.var 0) (B.rename Fin.succ)]
      [.neg φ, (BussForm.exB B φ).rename Fin.succ] := by
    refine S22Proof.negR (isSigma1bOrPi1b_of_isSigma0b h0) ?_
    have hEx : S22Proof [φ, .le (.var 0) (B.rename Fin.succ)]
        [.exB (B.rename Fin.succ) (φ.rename (liftRen Fin.succ))] := by
      refine S22Proof.exBR (.var 0) allSigma2b_nil
        (S22Proof.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl) ?_
      rw [bussForm_substOne_liftRen_var0]
      have hId : (Fin.cases 0 Fin.succ : Fin (ctx + 1) → Fin (ctx + 1)) = id := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hId, bussForm_rename_id]
      exact S22Proof.ax List.mem_cons_self List.mem_cons_self (isSigma2b_of_isSigma0b h0)
    exact S22Proof.weaken (fun _ h => h)
      (fun δ h => by simp only [List.mem_cons, List.not_mem_nil, or_false, BussForm.rename] at h ⊢; tauto)
      (allSigma2b_cons (by rw [← BussForm.rename, isSigma2b_rename]; exact hEx2) allSigma2b_nil) hEx
  have hAll : S22Proof [] [.allB B (.neg φ), .exB B φ] :=
    S22Proof.allBR hNegPi (allSigma2b_cons hEx2 allSigma2b_nil) hSub
  exact S22Proof.weaken (fun _ h => h)
    (fun δ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
    (allSigma2b_cons (isSigma2b_of_isPi1b hNegPi) (allSigma2b_cons hEx2 allSigma2b_nil)) hAll

private theorem s22_exists_ge_or_all_lt {ctx : Nat} (B mid : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) (h0 : IsSigma0b φ = true) :
    S22Proof []
      [.exB B (.conj φ (.le (mid.rename Fin.succ) (.var 0))),
       .allB B (.impl φ (.le (succTerm (.var 0)) (mid.rename Fin.succ)))] := by
  let exF : BussForm ctx := .exB B (.conj φ (.le (mid.rename Fin.succ) (.var 0)))
  let allF : BussForm ctx := .allB B (.impl φ (.le (succTerm (.var 0)) (mid.rename Fin.succ)))
  have hEx2 : IsSigma2b exF = true :=
    isSigma2b_of_isSigma1b (by simp [exF, IsSigma1b, isSigma1b_of_isSigma0b h0])
  have hBody0 : IsSigma0b (.impl φ (.le (succTerm (.var 0)) (mid.rename Fin.succ))) = true := by
    simp [IsSigma0b, h0]
  have hBodyPi : IsPi1b (.impl φ (.le (succTerm (.var 0)) (mid.rename Fin.succ))) = true :=
    isPi1b_of_isSigma0b hBody0
  have hSub : S22Proof [.le (.var 0) (B.rename Fin.succ)]
      [.impl φ (.le (succTerm (.var 0)) (mid.rename Fin.succ)), exF.rename Fin.succ] := by
    refine S22Proof.implR (isSigma1bOrPi1b_of_isSigma0b h0) ?_
    have hLt : S22Proof [φ, .le (.var 0) (B.rename Fin.succ)]
        [.disj (.le (mid.rename Fin.succ) (.var 0)) (.le (succTerm (.var 0)) (mid.rename Fin.succ)),
         .le (succTerm (.var 0)) (mid.rename Fin.succ), exF.rename Fin.succ] :=
      S22Proof.arithAx (ArithBasicAx.ltSucc (mid.rename Fin.succ) (.var 0)) List.mem_cons_self
    have hLeft : S22Proof [.le (mid.rename Fin.succ) (.var 0), φ, .le (.var 0) (B.rename Fin.succ)]
        [.le (succTerm (.var 0)) (mid.rename Fin.succ), exF.rename Fin.succ] := by
      have hEx : S22Proof [.le (mid.rename Fin.succ) (.var 0), φ, .le (.var 0) (B.rename Fin.succ)]
          [exF.rename Fin.succ] := by
        change S22Proof _ [.exB (B.rename Fin.succ)
          ((BussForm.conj φ (.le (mid.rename Fin.succ) (.var 0))).rename (liftRen Fin.succ))]
        refine S22Proof.exBR (.var 0) allSigma2b_nil
          (S22Proof.ax (by simp) List.mem_cons_self rfl) ?_
        rw [bussForm_substOne_liftRen_var0]
        have hId : (Fin.cases 0 Fin.succ : Fin (ctx + 1) → Fin (ctx + 1)) = id := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hId, bussForm_rename_id]
        exact S22Proof.conjR allSigma2b_nil
          (S22Proof.ax (by simp) List.mem_cons_self (isSigma2b_of_isSigma0b h0))
          (S22Proof.ax List.mem_cons_self List.mem_cons_self rfl)
      exact S22Proof.weaken (fun _ h => h)
        (fun δ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
        (allSigma2b_cons (by rw [isSigma2b_rename]; exact hEx2) allSigma2b_nil) hEx
    exact S22Proof.cut (.disj (.le (mid.rename Fin.succ) (.var 0))
        (.le (succTerm (.var 0)) (mid.rename Fin.succ))) rfl hLt
      (S22Proof.disjL rfl rfl hLeft
        (S22Proof.ax List.mem_cons_self List.mem_cons_self rfl))
  have hAll : S22Proof [] [allF, exF] :=
    S22Proof.allBR hBodyPi (allSigma2b_cons hEx2 allSigma2b_nil) hSub
  exact S22Proof.weaken (fun _ h => h)
    (fun δ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
    (allSigma2b_cons (isSigma2b_of_isPi1b hBodyPi) (allSigma2b_cons hEx2 allSigma2b_nil)) hAll

private theorem s22_maxInvWith_base (P : MaxWitnessProblem) :
    S22Proof [] [maxInvWith P 0 (halvePowTerm P.bound zeroTerm)] := by
  let goal := maxInvWith P 0 (halvePowTerm P.bound zeroTerm)
  have hGoal2 : IsSigma2b goal = true := maxInvWith_isSigma2b P 0 _
  have hB1 : P.bound.rename (fun _ : Fin 1 => (1 : Fin 2)) = P.bound.rename Fin.succ := by
    congr 1; funext i; rw [Subsingleton.elim i 0]; rfl
  have hCase1 : S22Proof [.exB P.bound P.pred] [goal] := by
    refine S22Proof.exBL ?_
    simp only [List.map_singleton, goal, maxInvWith_rename, pv1Term_rename_halvePowTerm,
      pv1Term_rename_zeroTerm]
    refine s22_intro_maxInvWith P (1 : Fin 2) _ zeroTerm (.var 0)
      (S22Proof.basicAx (BussBasicAx.leZero _) List.mem_cons_self)
      (by rw [hB1]; exact S22Proof.ax List.mem_cons_self List.mem_cons_self rfl) ?_
    have hPW : P.pred.subst (Fin.cases ((PV1Term.var (b := false) (0 : Fin 2)).rename Fin.succ)
        (fun _ => .var (1 : Fin 2).succ)) = P.pred.rename Fin.succ := by
      have hf : (Fin.cases ((PV1Term.var (b := false) (0 : Fin 2)).rename Fin.succ)
          (fun _ : Fin 1 => PV1Term.var (b := false) (1 : Fin 2).succ)) =
          (fun i => PV1Term.var (b := false) i.succ) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => rw [Subsingleton.elim j 0]; rfl
      rw [hf, bussForm_subst_rename_var]
    rw [hPW, pv1Term_rename_zeroTerm, pv1Term_rename_halvePowTerm, pv1Term_rename_zeroTerm,
      pv1Term_rename_comp]
    refine S22Proof.conjR allSigma2b_nil
      (S22Proof.ax (by simp) List.mem_cons_self (isSigma2b_of_isSigma0b (by simp [P.pred_sigma0b]))) ?_
    refine S22Proof.conjR allSigma2b_nil
      (S22Proof.basicAx (BussBasicAx.leZero _) List.mem_cons_self) ?_
    have hB2eq : P.bound.rename (fun i : Fin 1 => i.succ.succ) =
        P.bound.rename (fun _ => (1 : Fin 2).succ) := by
      congr 1; funext i; rw [Subsingleton.elim i 0]; rfl
    rw [hB2eq]
    have hBase := t12_embeds_into_s22
      (t12_baseBound (.var 0) (P.bound.rename (fun _ => (1 : Fin 2).succ)))
    exact S22Proof.weaken (Γ₁ := [.le (.var 0) (P.bound.rename (fun _ => (1 : Fin 2).succ))])
      (fun γ h => by
        simp only [List.mem_singleton] at h; subst h
        exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => h) (allSigma2b_cons rfl allSigma2b_nil) hBase
  have hCase2 : S22Proof [.allB P.bound (.neg P.pred)] [goal] := by
    refine s22_intro_maxInvWith P (0 : Fin 1) _ zeroTerm zeroTerm
      (S22Proof.basicAx (BussBasicAx.leZero _) List.mem_cons_self)
      (S22Proof.basicAx (BussBasicAx.leZero _) List.mem_cons_self) ?_
    have hPZ : P.pred.rename (Fin.cases (0 : Fin 2) (fun _ => (0 : Fin 1).succ)) = P.pred := by
      have hId : (Fin.cases (0 : Fin 2) (fun _ => (0 : Fin 1).succ)) = id := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => rw [Subsingleton.elim j 0]; rfl
      rw [hId, bussForm_rename_id]
    simp only [List.map_singleton, hPZ, hB1, BussForm.rename]
    let g2 : BussForm 2 :=
      .conj (P.pred.subst (Fin.cases (zeroTerm.rename Fin.succ) (fun _ => .var (0 : Fin 1).succ)))
        (.conj (.le (zeroTerm.rename Fin.succ) (zeroTerm.rename Fin.succ))
          (.le (succTerm (.var 0))
            (addTerm (zeroTerm.rename Fin.succ) ((halvePowTerm P.bound zeroTerm).rename Fin.succ))))
    have hg2 : IsSigma2b g2 = true :=
      isSigma2b_of_isSigma0b (by simp [g2, IsSigma0b, isSigma0b_subst, P.pred_sigma0b])
    have hAllL : S22Proof
        [.allB (P.bound.rename Fin.succ) ((BussForm.neg P.pred).rename (liftRen Fin.succ)),
         P.pred, .le (.var 0) (P.bound.rename Fin.succ)] [g2] := by
      refine S22Proof.allBL (.var 0) (isPi1b_of_isSigma0b (by simp [IsSigma0b, P.pred_sigma0b]))
        (allSigma2b_cons hg2 allSigma2b_nil)
        (S22Proof.ax (by simp) List.mem_cons_self rfl) ?_
      rw [bussForm_substOne_liftRen_var0]
      have hId : (Fin.cases 0 Fin.succ : Fin 2 → Fin 2) = id := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hId, bussForm_rename_id]
      exact S22Proof.negL (isSigma1bOrPi1b_of_isSigma0b P.pred_sigma0b)
        (S22Proof.ax List.mem_cons_self List.mem_cons_self (isSigma2b_of_isSigma0b P.pred_sigma0b))
    exact S22Proof.weaken (fun γ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [BussForm.rename, hB1]) (fun _ h => h)
      (allSigma2b_cons hg2 allSigma2b_nil) hAllL
  have hSplit := s22_exists_or_forall_neg P.bound P.pred P.pred_sigma0b
  have hExP2 : IsSigma2b (.exB P.bound P.pred) = true :=
    isSigma2b_of_isSigma1b (by simp [IsSigma1b, isSigma1b_of_isSigma0b P.pred_sigma0b])
  have hAllN2 : IsSigma2b (.allB P.bound (.neg P.pred)) = true :=
    isSigma2b_of_isPi1b (φ := .allB P.bound (.neg P.pred))
      (isPi1b_of_isSigma0b (φ := .neg P.pred) (by simp [IsSigma0b, P.pred_sigma0b]))
  exact S22Proof.cut (.exB P.bound P.pred) hExP2
    (S22Proof.cut (.allB P.bound (.neg P.pred)) hAllN2
      (S22Proof.weaken (fun _ h => h)
        (fun δ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
        (allSigma2b_cons hExP2 (allSigma2b_cons hAllN2 allSigma2b_nil)) hSplit)
      (S22Proof.weaken (fun _ h => h)
        (fun δ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
        (allSigma2b_cons hGoal2 allSigma2b_nil) hCase2))
    hCase1

private theorem s22_maxInvWith_congr {ctx : Nat} (P : MaxWitnessProblem) (xIdx : Fin ctx)
    (s1 s2 : PV1Term false ctx) :
    S22Proof [.eq s1 s2, maxInvWith P xIdx s1] [maxInvWith P xIdx s2] := by
  have hSwap : S22Proof [maxInvWith P xIdx s1, .eq s1 s2] [maxInvWith P xIdx s2] := by
    change S22Proof [.exB (P.bound.rename (fun _ => xIdx))
      (.exB (P.bound.rename (fun _ => xIdx.succ))
        (.allB (P.bound.rename (fun _ => xIdx.succ.succ)) (maxInvBody P xIdx s1))), .eq s1 s2]
      [maxInvWith P xIdx s2]
    refine s22_exBL2 (allSigma2b_cons (maxInvWith_isSigma2b P xIdx s2) allSigma2b_nil) ?_
    simp only [List.map_cons, List.map_nil, maxInvWith_rename, pv1Term_rename_comp,
      BussForm.rename]
    let x2 : Fin (ctx + 2) := xIdx.succ.succ
    let s2_2 : PV1Term false (ctx + 2) := s2.rename (fun i => i.succ.succ)
    refine s22_intro_maxInvWith P x2 s2_2 (.var 1) (.var 0)
      (S22Proof.ax (by simp [x2, pv1Term_rename_comp]) List.mem_cons_self rfl)
      (S22Proof.ax (by simp [x2, pv1Term_rename_comp]) List.mem_cons_self rfl) ?_
    have hPW : P.pred.subst (Fin.cases ((PV1Term.var (b := false) (0 : Fin (ctx + 2))).rename Fin.succ)
        (fun _ => .var x2.succ)) =
        P.pred.rename (Fin.cases (1 : Fin (ctx + 3)) (fun _ => x2.succ)) := by
      have hf : (Fin.cases ((PV1Term.var (b := false) (0 : Fin (ctx + 2))).rename Fin.succ)
          (fun _ : Fin 1 => PV1Term.var (b := false) x2.succ)) =
          (fun i => PV1Term.var (b := false) (Fin.cases (1 : Fin (ctx + 3)) (fun _ => x2.succ) i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hf, bussForm_subst_rename_var]
    rw [hPW]
    let B3 : PV1Term false (ctx + 3) := P.bound.rename (fun _ => x2.succ)
    let pZ : BussForm (ctx + 3) := P.pred.rename (Fin.cases (0 : Fin (ctx + 3)) (fun _ => x2.succ))
    let pW : BussForm (ctx + 3) := P.pred.rename (Fin.cases (1 : Fin (ctx + 3)) (fun _ => x2.succ))
    let s1_3 : PV1Term false (ctx + 3) := s1.rename (fun i => i.succ.succ.succ)
    let s2_3 : PV1Term false (ctx + 3) := s2.rename (fun i => i.succ.succ.succ)
    let goalC : BussForm (ctx + 3) :=
      .conj pW (.conj (.le (.var 2) (.var 1)) (.le (succTerm (.var 0)) (addTerm (.var 2) s2_3)))
    have hGoal0 : IsSigma0b goalC = true := by simp [goalC, pW, IsSigma0b, P.pred_sigma0b]
    have hAllElim : S22Proof
        [.allB B3 ((maxInvBody P xIdx s1).rename (liftRen Fin.succ)),
         pZ, .le (.var 0) B3, .eq s1_3 s2_3] [goalC] := by
      refine S22Proof.allBL (.var 0)
        (isPi1b_of_isSigma0b (by rw [isSigma0b_rename]; exact maxInvBody_isSigma0b P xIdx s1))
        (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil)
        (S22Proof.ax (by simp) List.mem_cons_self rfl) ?_
      rw [bussForm_substOne_liftRen_var0]
      have hId : (Fin.cases 0 Fin.succ : Fin (ctx + 3) → Fin (ctx + 3)) = id := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hId, bussForm_rename_id]
      dsimp only [maxInvBody]
      refine S22Proof.implL (isSigma1bOrPi1b_of_isSigma0b (by simp [P.pred_sigma0b]))
        (S22Proof.ax (by simp [pZ, x2]) List.mem_cons_self
          (isSigma2b_of_isSigma0b (by simp [P.pred_sigma0b]))) ?_
      refine s22_conjL_right (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil) ?_
      refine S22Proof.conjR allSigma2b_nil
        (S22Proof.ax List.mem_cons_self List.mem_cons_self
          (isSigma2b_of_isSigma0b (by simp [pW, P.pred_sigma0b]))) ?_
      refine S22Proof.conjR allSigma2b_nil
        (S22Proof.ax (by simp) List.mem_cons_self rfl) ?_
      have hC := t12_embeds_into_s22 (t12_congrStepLe (.var 0) (.var 2) s1_3 s2_3)
      exact S22Proof.weaken (fun γ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp [s1_3, s2_3]) (fun _ h => h)
        (allSigma2b_cons rfl allSigma2b_nil) hC
    exact S22Proof.weaken (fun γ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · simp [B3, x2, BussForm.rename, pv1Term_rename_comp]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · simp [s1_3, s2_3, BussForm.rename, pv1Term_rename_comp]) (fun δ h => by
      simp only [List.mem_singleton] at h; subst h
      simp [goalC, pW, s2_2, s2_3, pv1Term_rename_comp, PV1Term.rename])
      (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil) hAllElim
  exact S22Proof.weaken (fun γ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
    (fun _ h => h) (allSigma2b_cons (maxInvWith_isSigma2b P xIdx s2) allSigma2b_nil) hSwap

private theorem s22_maxInvWith_halve {ctx : Nat} (P : MaxWitnessProblem) (xIdx : Fin ctx)
    (s1 s2 : PV1Term false ctx) :
    S22Proof [.eq s1 (s0Term s2), maxInvWith P xIdx s1] [maxInvWith P xIdx s2] := by
  have hSwap : S22Proof [maxInvWith P xIdx s1, .eq s1 (s0Term s2)] [maxInvWith P xIdx s2] := by
    change S22Proof [.exB (P.bound.rename (fun _ => xIdx))
      (.exB (P.bound.rename (fun _ => xIdx.succ))
        (.allB (P.bound.rename (fun _ => xIdx.succ.succ)) (maxInvBody P xIdx s1))),
      .eq s1 (s0Term s2)] [maxInvWith P xIdx s2]
    refine s22_exBL2 (allSigma2b_cons (maxInvWith_isSigma2b P xIdx s2) allSigma2b_nil) ?_
    simp only [List.map_cons, List.map_nil, maxInvWith_rename, pv1Term_rename_comp,
      BussForm.rename]
    let x2 : Fin (ctx + 2) := xIdx.succ.succ
    let B2 : PV1Term false (ctx + 2) := P.bound.rename (fun _ => x2)
    let s1_2 : PV1Term false (ctx + 2) := s1.rename (fun i => i.succ.succ)
    let s2_2 : PV1Term false (ctx + 2) := s2.rename (fun i => i.succ.succ)
    let mid : PV1Term false (ctx + 2) := addTerm (.var 1) s2_2
    let pred2 : BussForm (ctx + 3) := P.pred.rename (Fin.cases (0 : Fin (ctx + 3)) (fun _ => x2.succ))
    have hP2 : IsSigma0b pred2 = true := by simp [pred2, P.pred_sigma0b]
    let exF : BussForm (ctx + 2) := .exB B2 (.conj pred2 (.le (mid.rename Fin.succ) (.var 0)))
    let allF : BussForm (ctx + 2) :=
      .allB B2 (.impl pred2 (.le (succTerm (.var 0)) (mid.rename Fin.succ)))
    let Γ2 : List (BussForm (ctx + 2)) :=
      [.le (.var 0) B2, .allB B2 (maxInvBody P xIdx s1),
       .le (.var 1) B2, .eq s1_2 ((s0Term s2).rename (fun i => i.succ.succ))]
    have hGoal2 : IsSigma2b (maxInvWith P x2 s2_2) = true := maxInvWith_isSigma2b P x2 s2_2
    have hCaseA : S22Proof (exF :: Γ2) [maxInvWith P x2 s2_2] := by
      dsimp only [exF]
      refine s22_exBL_conj (allSigma2b_cons hGoal2 allSigma2b_nil) ?_
      simp only [List.map_cons, List.map_nil, maxInvWith_rename, pv1Term_rename_comp,
        BussForm.rename]
      let x3 : Fin (ctx + 3) := x2.succ
      let B3 : PV1Term false (ctx + 3) := P.bound.rename (fun _ => x3)
      let mid3 : PV1Term false (ctx + 3) := mid.rename Fin.succ
      have hB3eq : B2.rename Fin.succ = B3 := by
        simp only [B3, B2, x3, pv1Term_rename_comp]
      rw [hB3eq]
      have hMidLeB : S22Proof
          (pred2 :: .le mid3 (.var 0) :: .le (.var 0) B3 :: Γ2.map (·.rename Fin.succ))
          [.le mid3 B3] :=
        t12_embeds_into_s22 (t12_leTrans allSigma1b_nil mid3 (.var 0) B3
          (T12Proof.ax (by simp [mid3]) List.mem_cons_self rfl)
          (T12Proof.ax (by simp [B3]) List.mem_cons_self rfl))
      refine s22_intro_maxInvWith P x3 (s2_2.rename Fin.succ) mid3 (.var 0) hMidLeB
        (S22Proof.ax (by simp [B3]) List.mem_cons_self rfl) ?_
      have hPW : P.pred.subst (Fin.cases ((PV1Term.var (b := false) (0 : Fin (ctx + 3))).rename Fin.succ)
          (fun _ => .var x3.succ)) = pred2.rename Fin.succ := by
        have hf : (Fin.cases ((PV1Term.var (b := false) (0 : Fin (ctx + 3))).rename Fin.succ)
            (fun _ : Fin 1 => PV1Term.var (b := false) x3.succ)) =
            (fun i => PV1Term.var (b := false)
              (Fin.cases (1 : Fin (ctx + 4)) (fun _ => x3.succ) i)) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hf, bussForm_subst_rename_var]; simp [pred2, bussForm_rename_comp, x3]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      rw [hPW]
      refine S22Proof.conjR allSigma2b_nil
        (S22Proof.ax (by simp) List.mem_cons_self (isSigma2b_of_isSigma0b (by simp [hP2]))) ?_
      refine S22Proof.conjR allSigma2b_nil
        (S22Proof.ax (by simp [mid3, BussForm.rename]) List.mem_cons_self rfl) ?_
      let s1_4 : PV1Term false (ctx + 4) := s1.rename (fun i => i.succ.succ.succ.succ)
      let s2_4 : PV1Term false (ctx + 4) := s2.rename (fun i => i.succ.succ.succ.succ)
      let B4 : PV1Term false (ctx + 4) := P.bound.rename (fun _ => x3.succ)
      let pZ4 : BussForm (ctx + 4) :=
        P.pred.rename (Fin.cases (0 : Fin (ctx + 4)) (fun _ => x3.succ))
      let r2 : Fin (ctx + 2) → Fin (ctx + 4) := fun i => i.succ.succ
      have hAll4 : S22Proof
          [.allB B4 ((maxInvBody P xIdx s1).rename (liftRen r2)),
           pZ4, .le (.var 0) B4, .eq s1_4 (s0Term s2_4)]
          [.le (succTerm (.var 0)) (addTerm (addTerm (.var 3) s2_4) s2_4)] := by
        refine S22Proof.allBL (.var 0)
          (isPi1b_of_isSigma0b (by rw [isSigma0b_rename]; exact maxInvBody_isSigma0b P xIdx s1))
          (allSigma2b_cons rfl allSigma2b_nil)
          (S22Proof.ax (by simp) List.mem_cons_self rfl) ?_
        rw [bussForm_substOne_liftRen_var0]
        have hBody4 : (maxInvBody P xIdx s1).rename (Fin.cases (0 : Fin (ctx + 4)) r2) =
            .impl pZ4 (.conj (P.pred.rename (Fin.cases (2 : Fin (ctx + 4)) (fun _ => x3.succ)))
              (.conj (.le (.var 3) (.var 2)) (.le (succTerm (.var 0)) (addTerm (.var 3) s1_4)))) := by
          simp only [maxInvBody, BussForm.rename, bussForm_rename_comp, pv1Term_rename_comp,
            pv1Term_rename_succTerm, pv1Term_rename_addTerm]
          have h1 : (fun i : Fin 2 => Fin.cases (0 : Fin (ctx + 4)) r2
              (Fin.cases (0 : Fin (ctx + 3)) (fun _ => xIdx.succ.succ.succ) i)) =
              Fin.cases (0 : Fin (ctx + 4)) (fun _ => x3.succ) := by
            funext i; cases i using Fin.cases <;> rfl
          have h2 : (fun i : Fin 2 => Fin.cases (0 : Fin (ctx + 4)) r2
              (Fin.cases (1 : Fin (ctx + 3)) (fun _ => xIdx.succ.succ.succ) i)) =
              Fin.cases (2 : Fin (ctx + 4)) (fun _ => x3.succ) := by
            funext i; cases i using Fin.cases <;> rfl
          rw [h1, h2]; rfl
        rw [hBody4]
        refine S22Proof.implL (isSigma1bOrPi1b_of_isSigma0b (by simp [pZ4, P.pred_sigma0b]))
          (S22Proof.ax (by simp) List.mem_cons_self
            (isSigma2b_of_isSigma0b (by simp [pZ4, P.pred_sigma0b]))) ?_
        refine s22_conjL_right (allSigma2b_cons rfl allSigma2b_nil) ?_
        have hSB := t12_embeds_into_s22 (t12_stepBound (.var 0) (.var 3) s1_4 s2_4)
        exact S22Proof.weaken (fun γ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> simp) (fun _ h => h)
          (allSigma2b_cons rfl allSigma2b_nil) hSB
      have hMid4 : mid3.rename Fin.succ = addTerm (.var 3) s2_4 := by
        simp [mid3, mid, s2_2, s2_4, pv1Term_rename_addTerm, pv1Term_rename_comp]; rfl
      have hS24 : (s2_2.rename Fin.succ).rename Fin.succ = s2_4 := by
        simp [s2_2, s2_4, pv1Term_rename_comp]
      rw [hMid4, hS24]
      exact S22Proof.weaken (fun γ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · have hLiftEq : BussForm.rename (liftRen (fun i : Fin (ctx + 2) => i.succ.succ))
              (maxInvBody P xIdx s1) =
              BussForm.rename (fun i : Fin (ctx + 3) => liftRen Fin.succ (liftRen Fin.succ i))
                (maxInvBody P xIdx s1) := by
            congr 1; funext i; cases i using Fin.cases <;> rfl
          simp [Γ2, B4, B2, r2, x3, x2, BussForm.rename, pv1Term_rename_comp,
            bussForm_rename_comp, hLiftEq]
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · simp [Γ2, s1_4, s2_4, s1_2, BussForm.rename, pv1Term_rename_comp, s0Term,
            PV1Term.rename]) (fun _ h => h)
        (allSigma2b_cons rfl allSigma2b_nil) hAll4
    have hCaseB : S22Proof (allF :: Γ2) [maxInvWith P x2 s2_2] := by
      refine s22_intro_maxInvWith P x2 s2_2 (.var 1) (.var 0)
        (S22Proof.ax (by simp [Γ2, B2]) List.mem_cons_self rfl)
        (S22Proof.ax (by simp [Γ2, B2]) List.mem_cons_self rfl) ?_
      have hPW : P.pred.subst (Fin.cases ((PV1Term.var (b := false) (0 : Fin (ctx + 2))).rename Fin.succ)
          (fun _ => .var x2.succ)) =
          P.pred.rename (Fin.cases (1 : Fin (ctx + 3)) (fun _ => x2.succ)) := by
        have hf : (Fin.cases ((PV1Term.var (b := false) (0 : Fin (ctx + 2))).rename Fin.succ)
            (fun _ : Fin 1 => PV1Term.var (b := false) x2.succ)) =
            (fun i => PV1Term.var (b := false)
              (Fin.cases (1 : Fin (ctx + 3)) (fun _ => x2.succ) i)) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hf, bussForm_subst_rename_var]
      rw [hPW]
      let B3 : PV1Term false (ctx + 3) := P.bound.rename (fun _ => x2.succ)
      let pZ : BussForm (ctx + 3) := pred2
      let pW : BussForm (ctx + 3) := P.pred.rename (Fin.cases (1 : Fin (ctx + 3)) (fun _ => x2.succ))
      let goalC : BussForm (ctx + 3) :=
        .conj pW (.conj (.le (.var 2) (.var 1))
          (.le (succTerm (.var 0)) (addTerm (.var 2) (s2_2.rename Fin.succ))))
      have hGoal0 : IsSigma0b goalC = true := by simp [goalC, pW, IsSigma0b, P.pred_sigma0b]
      have hFromAll : S22Proof
          [allF.rename Fin.succ, .allB B3 ((maxInvBody P xIdx s1).rename (liftRen Fin.succ)),
           pZ, .le (.var 0) B3] [goalC] := by
        refine S22Proof.allBL (.var 0)
          (isPi1b_of_isSigma0b (by simp [IsSigma0b, hP2]))
          (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil)
          (S22Proof.ax (by simp [allF, B3, B2, BussForm.rename, pv1Term_rename_comp])
            List.mem_cons_self rfl) ?_
        rw [bussForm_substOne_liftRen_var0]
        have hId : (Fin.cases 0 Fin.succ : Fin (ctx + 3) → Fin (ctx + 3)) = id := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hId, bussForm_rename_id]
        refine S22Proof.implL (isSigma1bOrPi1b_of_isSigma0b hP2)
          (S22Proof.ax (by simp [pZ]) List.mem_cons_self (isSigma2b_of_isSigma0b hP2)) ?_
        have hSub : S22Proof
            [.allB B3 ((maxInvBody P xIdx s1).rename (liftRen Fin.succ)),
             .le (succTerm (.var 0)) (mid.rename Fin.succ), pZ, .le (.var 0) B3] [goalC] := by
          refine S22Proof.allBL (.var 0)
            (isPi1b_of_isSigma0b (by rw [isSigma0b_rename]; exact maxInvBody_isSigma0b P xIdx s1))
            (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil)
            (S22Proof.ax (by simp) List.mem_cons_self rfl) ?_
          rw [bussForm_substOne_liftRen_var0, hId, bussForm_rename_id]
          dsimp only [maxInvBody]
          refine S22Proof.implL (isSigma1bOrPi1b_of_isSigma0b (by simp [P.pred_sigma0b]))
            (S22Proof.ax (by simp [pZ, pred2, x2]) List.mem_cons_self
              (isSigma2b_of_isSigma0b (by simp [P.pred_sigma0b]))) ?_
          refine s22_conjL_right (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil) ?_
          refine S22Proof.conjR allSigma2b_nil
            (S22Proof.ax List.mem_cons_self List.mem_cons_self
              (isSigma2b_of_isSigma0b (by simp [pW, P.pred_sigma0b]))) ?_
          refine S22Proof.conjR allSigma2b_nil (S22Proof.ax (by simp) List.mem_cons_self rfl) ?_
          have hMidEq : mid.rename Fin.succ = addTerm (.var 2) (s2_2.rename Fin.succ) := by
            simp [mid, pv1Term_rename_addTerm]; rfl
          rw [← hMidEq]; exact S22Proof.ax (by simp) List.mem_cons_self rfl
        exact S22Proof.weaken (fun γ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;> simp) (fun _ h => h)
          (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil) hSub
      exact S22Proof.weaken (fun γ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · simp
        · simp [Γ2, B3, B2, BussForm.rename, pv1Term_rename_comp]
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self) (fun _ h => h)
        (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil) hFromAll
    have hSplit := s22_exists_ge_or_all_lt B2 mid pred2 hP2
    have hEx2 : IsSigma2b exF = true :=
      isSigma2b_of_isSigma1b (by simp [exF, IsSigma1b, isSigma1b_of_isSigma0b hP2])
    have hAll2 : IsSigma2b allF = true :=
      isSigma2b_of_isPi1b (φ := allF)
        (isPi1b_of_isSigma0b (φ := .impl pred2 (.le (succTerm (.var 0)) (mid.rename Fin.succ)))
          (by simp [IsSigma0b, hP2]))
    have hJoin : S22Proof Γ2 [maxInvWith P x2 s2_2] :=
      S22Proof.cut exF hEx2
        (S22Proof.cut allF hAll2
          (S22Proof.weaken (fun _ h => by simp at h)
            (fun δ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
            (allSigma2b_cons hEx2 (allSigma2b_cons hAll2 allSigma2b_nil)) hSplit)
          (S22Proof.weaken (fun _ h => h)
            (fun δ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
            (allSigma2b_cons hGoal2 allSigma2b_nil) hCaseB))
        hCaseA
    exact S22Proof.weaken (fun γ h => by
      simp only [Γ2, B2, x2, s1_2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [pv1Term_rename_comp]) (fun _ h => h)
      (allSigma2b_cons hGoal2 allSigma2b_nil) hJoin
  exact S22Proof.weaken (fun γ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
    (fun _ h => h) (allSigma2b_cons (maxInvWith_isSigma2b P xIdx s2) allSigma2b_nil) hSwap

private theorem s22_maxInvWith_step (P : MaxWitnessProblem) :
    let B2 : PV1Term false 2 := P.bound.rename Fin.succ
    S22Proof [maxInvWith P 1 (halvePowTerm B2 (halfTerm (.var 0)))]
      [maxInvWith P 1 (halvePowTerm B2 (.var 0))] := by
  intro B2
  let s1 : PV1Term false 2 := halvePowTerm B2 (halfTerm (.var 0))
  let s2 : PV1Term false 2 := halvePowTerm B2 (.var 0)
  have hG2 : IsSigma2b (maxInvWith P 1 s2) = true := maxInvWith_isSigma2b P 1 s2
  have hZero : S22Proof [.eq (.var 0) zeroTerm, maxInvWith P 1 s1] [maxInvWith P 1 s2] :=
    S22Proof.cut (.eq s1 s2) rfl
      (S22Proof.weaken (fun γ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
        (fun δ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
        (allSigma2b_cons rfl allSigma2b_nil)
        (t12_embeds_into_s22 (t12_halvePow_zero_eq B2 (.var 0))))
      (S22Proof.weaken (fun γ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
        (fun _ h => h) (allSigma2b_cons hG2 allSigma2b_nil) (s22_maxInvWith_congr P 1 s1 s2))
  have hPos : S22Proof [.neg (.eq (.var 0) zeroTerm), maxInvWith P 1 s1] [maxInvWith P 1 s2] := by
    let disjF : BussForm 2 :=
      .disj (.conj (.eq s1 oneTerm) (.eq s2 oneTerm)) (.eq s1 (s0Term s2))
    have hAx : S22Proof [.neg (.eq (.var 0) zeroTerm), maxInvWith P 1 s1] [disjF] := by
      have hImpl : S22Proof [.neg (.eq (.var 0) zeroTerm)] [disjF] :=
        t12_embeds_into_s22 (t12_arithImpl allSigma1b_nil rfl
          (ArithBasicAx.halvePowStep B2 (.var 0))
          (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl))
      exact S22Proof.weaken (fun γ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
        (fun _ h => h) (allSigma2b_cons rfl allSigma2b_nil) hImpl
    have hBothOne : S22Proof [.conj (.eq s1 oneTerm) (.eq s2 oneTerm),
        .neg (.eq (.var 0) zeroTerm), maxInvWith P 1 s1] [maxInvWith P 1 s2] := by
      refine S22Proof.conjL ?_
      have hEq12 : S22Proof [.eq s1 oneTerm, .eq s2 oneTerm] [.eq s1 s2] :=
        t12_embeds_into_s22 (t12_eqTrans allSigma1b_nil s1 oneTerm s2
          (T12Proof.ax List.mem_cons_self List.mem_cons_self rfl)
          (t12_eqSymm allSigma1b_nil s2 oneTerm
            (T12Proof.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl)))
      exact S22Proof.cut (.eq s1 s2) rfl
        (S22Proof.weaken (fun γ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
          (fun δ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
          (allSigma2b_cons rfl allSigma2b_nil) hEq12)
        (S22Proof.weaken (fun γ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
          (fun _ h => h) (allSigma2b_cons hG2 allSigma2b_nil) (s22_maxInvWith_congr P 1 s1 s2))
    have hDouble : S22Proof [.eq s1 (s0Term s2), .neg (.eq (.var 0) zeroTerm), maxInvWith P 1 s1]
        [maxInvWith P 1 s2] :=
      S22Proof.weaken (fun γ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
        (fun _ h => h) (allSigma2b_cons hG2 allSigma2b_nil) (s22_maxInvWith_halve P 1 s1 s2)
    exact S22Proof.cut disjF rfl
      (S22Proof.weaken (fun _ h => h)
        (fun δ h => by simp only [List.mem_cons, List.mem_singleton] at h ⊢; tauto)
        (allSigma2b_cons rfl allSigma2b_nil) hAx)
      (S22Proof.disjL rfl rfl hBothOne hDouble)
  exact S22Proof.cut (.disj (.eq (.var 0) zeroTerm) (.neg (.eq (.var 0) zeroTerm))) rfl
    (S22Proof.basicAx (BussBasicAx.eqDec (.var 0) zeroTerm) List.mem_cons_self)
    (S22Proof.disjL rfl rfl hZero hPos)

private theorem s22_maxInvWith_final (P : MaxWitnessProblem) :
    S22Proof [maxInvWith P 0 (halvePowTerm P.bound P.bound)] [P.maxWitnessForm] := by
  have hMW2 : IsSigma2b P.maxWitnessForm = true := by
    simp only [MaxWitnessProblem.maxWitnessForm, IsSigma2b,
      isPi1b_of_isSigma0b P.maxWitnessMatrix_isSigma0b]
  dsimp only [maxInvWith]
  refine s22_exBL2 (allSigma2b_cons hMW2 allSigma2b_nil) ?_
  simp only [List.map_cons, List.map_nil, MaxWitnessProblem.maxWitnessForm, BussForm.rename,
    pv1Term_rename_comp]
  have hB3 : P.bound.rename (fun _ : Fin 1 => (2 : Fin 3)) =
      (P.bound.rename (fun _ : Fin 1 => (1 : Fin 2))).rename Fin.succ := by
    rw [pv1Term_rename_comp]; rfl
  refine S22Proof.exBR (.var 0) allSigma2b_nil
    (S22Proof.ax (by simp [hB3]) List.mem_cons_self rfl) ?_
  have hAllEq : (BussForm.allB (P.bound.rename (fun i : Fin 1 => liftRen Fin.succ (liftRen Fin.succ i.succ)))
      ((P.maxWitnessMatrix.rename (liftRen (liftRen Fin.succ))).rename
        (liftRen (liftRen Fin.succ)))).subst (substOne (.var 0)) =
      .allB (P.bound.rename (fun _ => (2 : Fin 3)))
        (.impl (P.pred.rename (Fin.cases (0 : Fin 4) (fun _ => (3 : Fin 4))))
          (.conj (P.pred.rename (Fin.cases (1 : Fin 4) (fun _ => (3 : Fin 4))))
            (.le (.var 0) (.var 1)))) := by
    simp only [MaxWitnessProblem.maxWitnessMatrix, BussForm.subst, BussForm.rename,
      pv1Term_rename_comp, pv1Term_subst_rename, bussForm_rename_comp, bussForm_subst_rename]
    have h1 : (fun i : Fin 1 => substOne (PV1Term.var (b := false) 0)
        (liftRen Fin.succ (liftRen Fin.succ i.succ))) =
        (fun _ => PV1Term.var (b := false) (2 : Fin 3)) := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    have h2 : (fun i : Fin 2 => liftSubst (substOne (PV1Term.var (b := false) 0))
        (liftRen (liftRen Fin.succ) (liftRen (liftRen Fin.succ)
          (Fin.cases (0 : Fin 3) (fun _ => (2 : Fin 3)) i)))) =
        (fun i => PV1Term.var (b := false) (Fin.cases (0 : Fin 4) (fun _ => (3 : Fin 4)) i)) := by
      funext i; cases i using Fin.cases <;> rfl
    have h3 : (fun i : Fin 2 => liftSubst (substOne (PV1Term.var (b := false) 0))
        (liftRen (liftRen Fin.succ) (liftRen (liftRen Fin.succ)
          (Fin.cases (1 : Fin 3) (fun _ => (2 : Fin 3)) i)))) =
        (fun i => PV1Term.var (b := false) (Fin.cases (1 : Fin 4) (fun _ => (3 : Fin 4)) i)) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [h1, h2, h3, pv1Term_subst_rename_var, bussForm_subst_rename_var, bussForm_subst_rename_var]
    rfl
  rw [hAllEq]
  have hPi : IsPi1b (.impl (P.pred.rename (Fin.cases (0 : Fin 4) (fun _ => (3 : Fin 4))))
      (.conj (P.pred.rename (Fin.cases (1 : Fin 4) (fun _ => (3 : Fin 4))))
        (.le (.var 0) (.var 1)))) = true :=
    isPi1b_of_isSigma0b (by simp [IsSigma0b, P.pred_sigma0b])
  refine S22Proof.allBR hPi allSigma2b_nil ?_
  refine S22Proof.implR (isSigma1bOrPi1b_of_isSigma0b (by simp [P.pred_sigma0b])) ?_
  let B4 : PV1Term false 4 := P.bound.rename (fun _ => (3 : Fin 4))
  let pZ : BussForm 4 := P.pred.rename (Fin.cases (0 : Fin 4) (fun _ => (3 : Fin 4)))
  let pW : BussForm 4 := P.pred.rename (Fin.cases (1 : Fin 4) (fun _ => (3 : Fin 4)))
  let goal4 : BussForm 4 := .conj pW (.le (.var 0) (.var 1))
  have hGoal0 : IsSigma0b goal4 = true := by simp [goal4, pW, IsSigma0b, P.pred_sigma0b]
  have hAllL : S22Proof
      [.allB B4 ((maxInvBody P 0 (halvePowTerm P.bound P.bound)).rename (liftRen Fin.succ)),
       pZ, .le (.var 0) B4] [goal4] := by
    refine S22Proof.allBL (.var 0)
      (isPi1b_of_isSigma0b (by rw [isSigma0b_rename]; exact maxInvBody_isSigma0b P 0 _))
      (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil)
      (S22Proof.ax (by simp) List.mem_cons_self rfl) ?_
    rw [bussForm_substOne_liftRen_var0]
    have hId : (Fin.cases 0 Fin.succ : Fin 4 → Fin 4) = id := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hId, bussForm_rename_id]
    dsimp only [maxInvBody]
    refine S22Proof.implL (isSigma1bOrPi1b_of_isSigma0b (by simp [P.pred_sigma0b]))
      (S22Proof.ax (by simp [pZ]) List.mem_cons_self
        (isSigma2b_of_isSigma0b (by simp [P.pred_sigma0b]))) ?_
    refine s22_conjL_right (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil) ?_
    refine S22Proof.conjR allSigma2b_nil
      (S22Proof.ax List.mem_cons_self List.mem_cons_self
        (isSigma2b_of_isSigma0b (by simp [pW, P.pred_sigma0b]))) ?_
    have hFin : T12Proof [.le (succTerm (.var 0)) (addTerm (.var 2) (halvePowTerm B4 B4)),
        .le (.var 2) (.var 1)] [.le (.var 0) (.var 1)] :=
      t12_leTrans allSigma1b_nil (.var 0) (.var 2) (.var 1)
        (T12Proof.weaken (fun γ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
          (fun _ h => h) (allSigma1b_cons rfl allSigma1b_nil) (t12_finalBound (.var 0) (.var 2) B4))
        (T12Proof.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl)
    have hS4 : (halvePowTerm P.bound P.bound).rename (fun i => i.succ.succ.succ) =
        halvePowTerm B4 B4 := by
      simp only [pv1Term_rename_halvePowTerm, B4]
      congr 1 <;> (congr 1; funext i; rw [Subsingleton.elim i 0]; rfl)
    exact S22Proof.weaken (fun γ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rw [← hS4]; simp
      · simp) (fun _ h => h) (allSigma2b_cons rfl allSigma2b_nil) (t12_embeds_into_s22 hFin)
  exact S22Proof.weaken (fun γ h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · simp [B4, BussForm.rename, pv1Term_rename_comp]
    · exact List.mem_cons_self
    · simp [B4, pv1Term_rename_comp]) (fun _ h => h)
    (allSigma2b_cons (isSigma2b_of_isSigma0b hGoal0) allSigma2b_nil) hAllL

/-- **`S²₂` Proves Lexicographic Maximization Totality (`s22_proves_max_witness`):**
Every `MaxWitnessProblem` `P` is proved total in `S²₂` (`S22Proof [] [P.maxWitnessForm]`)
via `Σ₂ᵇ`-`PIND` on the binary-search interval-halving invariant `maxInvWith`. -/
theorem s22_proves_max_witness (P : MaxWitnessProblem) :
    S22Proof [] [P.maxWitnessForm] := by
  let inv : BussForm 2 := maxInvWith P 1 (halvePowTerm (P.bound.rename Fin.succ) (.var 0))
  have hInv2 : IsSigma2b inv = true := maxInvWith_isSigma2b P 1 _
  have hBaseEq : inv.subst (substOne zeroTerm) =
      maxInvWith P 0 (halvePowTerm P.bound zeroTerm) := by
    rw [maxInvWith_subst P 1 0 (substOne zeroTerm) rfl]
    simp only [pv1Term_subst_halvePowTerm, pv1Term_substOne_rename]; rfl
  have hStepEq : inv.subst (substZeroInPlace (halfTerm (.var 0))) =
      maxInvWith P 1 (halvePowTerm (P.bound.rename Fin.succ) (halfTerm (.var 0))) := by
    rw [maxInvWith_subst P 1 1 (substZeroInPlace (halfTerm (.var 0))) rfl]
    simp only [pv1Term_subst_halvePowTerm]
    have hB : (P.bound.rename Fin.succ).subst (substZeroInPlace (halfTerm (.var 0))) =
        P.bound.rename Fin.succ := by
      rw [pv1Term_subst_rename]
      have hf : (fun i : Fin 1 => substZeroInPlace (halfTerm (.var 0)) i.succ) =
          (fun i => PV1Term.var (b := false) i.succ) := funext fun _ => rfl
      rw [hf, pv1Term_subst_rename_var]
    rw [hB]; rfl
  have hFinEq : inv.subst (substOne P.bound) =
      maxInvWith P 0 (halvePowTerm P.bound P.bound) := by
    rw [maxInvWith_subst P 1 0 (substOne P.bound) rfl]
    simp only [pv1Term_subst_halvePowTerm, pv1Term_substOne_rename]; rfl
  have hPind : S22Proof [] [inv.subst (substOne P.bound)] :=
    S22Proof.pind inv P.bound hInv2 allSigma2b_nil
      (hBaseEq ▸ s22_maxInvWith_base P)
      (hStepEq ▸ s22_maxInvWith_step P)
  rw [hFinEq] at hPind
  exact S22Proof.cut (maxInvWith P 0 (halvePowTerm P.bound P.bound))
    (maxInvWith_isSigma2b P 0 _)
    (S22Proof.weaken (fun _ h => h) (fun δ h => by simp_all)
      (allSigma2b_cons (maxInvWith_isSigma2b P 0 _) allSigma2b_nil) hPind)
    (s22_maxInvWith_final P)

/-! ### Concrete `MaxSATWitness` Instance Wired to `SATCertificate.satWord` -/

/-- Sharply bounded (`Σ₀ᵇ`) CNF satisfiability predicate `cnfSatForm` in context `(y, x)`:
interprets `x = pairNat nMask (pairNat mMask mat)` as a CNF formula over `bitLen nMask + 1`
variables and `bitLen mMask + 1` clauses whose literal incidence bits live in `mat`, and asserts
that bit-vector assignment `y` satisfies at least one literal in every clause. -/
def cnfSatForm : BussForm 2 :=
  let nMask2 : PV1Term false 3 := .app (fstFn (k := 1) (.proj 0)) (fun _ => .var 2)
  let mMask1 : PV1Term false 2 := .app (fstFn (k := 1) (sndFn (k := 1) (.proj 0))) (fun _ => .var 1)
  let mat3 : PV1Term false 4 := .app (sndFn (k := 1) (sndFn (k := 1) (.proj 0))) (fun _ => .var 3)
  let pairIJ : PV1Term false 4 :=
    .app (pairFn (k := 2) (.proj 0) (.proj 1)) (vec2 (.var 1) (.var 0))
  let posLit : BussForm 4 := .eq (.app bitAtFunc (vec2 mat3 (s0Term pairIJ))) oneTerm
  let negLit : BussForm 4 := .eq (.app bitAtFunc (vec2 mat3 (s1Term pairIJ))) oneTerm
  let yBit1 : BussForm 4 := .eq (.app bitAtFunc (vec2 (.var 2) (.var 0))) oneTerm
  let yBit0 : BussForm 4 := .eq (.app bitAtFunc (vec2 (.var 2) (.var 0))) zeroTerm
  .allSharp mMask1 (.exSharp nMask2 (.disj (.conj posLit yBit1) (.conj negLit yBit0)))

/-- Concrete `MaxSATWitness` instance (`OptP`-complete lexicographically largest satisfying
assignment problem) formulated as a `MaxWitnessProblem`. -/
def cnfMaxSAT : MaxWitnessProblem where
  bound := halvePowTerm (s1Term (.app (fstFn (k := 1) (.proj 0)) (fun _ => .var 0))) zeroTerm
  pred := cnfSatForm
  pred_sigma0b := rfl

private def fDisj {n : Nat} (a b : FiniteSearch.Formula n) : FiniteSearch.Formula n :=
  .neg (.conj (.neg a) (.neg b))

private theorem eval_fDisj {n : Nat} (a b : FiniteSearch.Formula n)
    (α : FiniteSearch.Assignment n) :
    (fDisj a b).eval α = (a.eval α || b.eval α) := by
  simp [fDisj, FiniteSearch.Formula.eval]

private def decodeClauseRec (n mat i : Nat) : ∀ k : Nat, k ≤ n → FiniteSearch.Formula n
  | 0, _ => .falsum
  | k + 1, hk =>
      let j : Fin n := ⟨k, hk⟩
      let posLit : FiniteSearch.Formula n :=
        if (mat / 2 ^ (2 * pairNat i k)) % 2 = 1 then .var j else .falsum
      let negLit : FiniteSearch.Formula n :=
        if (mat / 2 ^ (2 * pairNat i k + 1)) % 2 = 1 then .neg (.var j) else .falsum
      fDisj (fDisj posLit negLit) (decodeClauseRec n mat i k (Nat.le_of_succ_le hk))

private def decodeCNFRec (n mat : Nat) : Nat → FiniteSearch.Formula n
  | 0 => .neg .falsum
  | m + 1 => .conj (decodeClauseRec n mat m n (Nat.le_refl n)) (decodeCNFRec n mat m)

/-- Decodes a natural-number CNF incidence matrix `x = pairNat nMask (pairNat mMask mat)` into a
propositional `FiniteSearch.Formula (bitLen (fstNat x) + 1)` with `bitLen (fstNat (sndNat x)) + 1`
clauses. -/
def decodeCNFFormula (x : Nat) : FiniteSearch.Formula (bitLen (fstNat x) + 1) :=
  decodeCNFRec (bitLen (fstNat x) + 1) (sndNat (sndNat x)) (bitLen (fstNat (sndNat x)) + 1)

private def encodeAssignment : ∀ (n : Nat), FiniteSearch.Assignment n → Nat
  | 0, _ => 0
  | n + 1, α =>
      encodeAssignment n (fun j => α ⟨j.val, by omega⟩) +
        if α ⟨n, Nat.lt_succ_self n⟩ then 2 ^ n else 0

private theorem encodeAssignment_lt : ∀ (n : Nat) (α : FiniteSearch.Assignment n),
    encodeAssignment n α < 2 ^ n
  | 0, _ => by simp [encodeAssignment]
  | n + 1, α => by
      have ih := encodeAssignment_lt n (fun j => α ⟨j.val, by omega⟩)
      simp only [encodeAssignment, Nat.pow_succ]
      split_ifs <;> omega

private theorem bitAt_encodeAssignment : ∀ (n : Nat) (α : FiniteSearch.Assignment n) (j : Fin n),
    (encodeAssignment n α / 2 ^ j.val) % 2 = if α j then 1 else 0
  | 0, _, j => Fin.elim0 j
  | n + 1, α, j => by
      by_cases hjn : j.val = n
      · have hj : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn
        subst hj
        have hlt := encodeAssignment_lt n (fun k => α ⟨k.val, by omega⟩)
        dsimp only [encodeAssignment]
        cases hb : α ⟨n, Nat.lt_succ_self n⟩ with
        | true =>
            simp only [↓reduceIte]
            rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt, Nat.zero_add]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.div_eq_of_lt hlt]
      · have hjlt : j.val < n := by omega
        have ih := bitAt_encodeAssignment n (fun k => α ⟨k.val, by omega⟩) ⟨j.val, hjlt⟩
        have hEq : α ⟨j.val, by omega⟩ = α j := by congr 1
        rw [hEq] at ih
        dsimp only [encodeAssignment]
        cases hb : α ⟨n, Nat.lt_succ_self n⟩ with
        | false => simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using ih
        | true =>
            simp only [↓reduceIte]
            have hpow : 2 ^ n = 2 ^ j.val * (2 * 2 ^ (n - j.val - 1)) := by
              rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j.val),
              Nat.add_mul_mod_self_left]
            exact ih

private theorem eval_decodeClauseRec (n mat i : Nat) (α : FiniteSearch.Assignment n) :
    ∀ (k : Nat) (hk : k ≤ n),
      (decodeClauseRec n mat i k hk).eval α = true ↔
        ∃ (j : Nat) (hj : j < k),
          ((mat / 2 ^ (2 * pairNat i j)) % 2 = 1 ∧ α ⟨j, Nat.lt_of_lt_of_le hj hk⟩ = true) ∨
          ((mat / 2 ^ (2 * pairNat i j + 1)) % 2 = 1 ∧ α ⟨j, Nat.lt_of_lt_of_le hj hk⟩ = false)
  | 0, _ => by simp [decodeClauseRec, FiniteSearch.Formula.eval]
  | k + 1, hk => by
      simp only [decodeClauseRec, eval_fDisj, Bool.or_eq_true]
      rw [eval_decodeClauseRec n mat i α k (Nat.le_of_succ_le hk)]
      have hLit : ((if (mat / 2 ^ (2 * pairNat i k)) % 2 = 1
              then FiniteSearch.Formula.var ⟨k, hk⟩ else .falsum).eval α = true ∨
            (if (mat / 2 ^ (2 * pairNat i k + 1)) % 2 = 1
              then FiniteSearch.Formula.neg (.var ⟨k, hk⟩) else .falsum).eval α = true) ↔
          ((mat / 2 ^ (2 * pairNat i k)) % 2 = 1 ∧ α ⟨k, hk⟩ = true) ∨
          ((mat / 2 ^ (2 * pairNat i k + 1)) % 2 = 1 ∧ α ⟨k, hk⟩ = false) := by
        constructor <;> intro h <;> rcases h with h1 | h2
        · split_ifs at h1 with hm
          · exact Or.inl ⟨hm, h1⟩
          · cases h1
        · split_ifs at h2 with hm
          · exact Or.inr ⟨hm, by simpa [FiniteSearch.Formula.eval] using h2⟩
          · cases h2
        · left; simp [h1.1, FiniteSearch.Formula.eval, h1.2]
        · right; simp [h2.1, FiniteSearch.Formula.eval, h2.2]
      rw [hLit]
      constructor
      · rintro (hcur | ⟨j, hj, hok⟩)
        · exact ⟨k, Nat.lt_succ_self k, hcur⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, hok⟩
      · rintro ⟨j, hj, hok⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact Or.inr ⟨j, hlt, hok⟩
        · exact Or.inl hok

private theorem eval_decodeCNFRec (n mat : Nat) (α : FiniteSearch.Assignment n) :
    ∀ m : Nat,
      (decodeCNFRec n mat m).eval α = true ↔
        ∀ i : Nat, i < m → (decodeClauseRec n mat i n (Nat.le_refl n)).eval α = true
  | 0 => by simp [decodeCNFRec, FiniteSearch.Formula.eval]
  | m + 1 => by
      simp only [decodeCNFRec, FiniteSearch.Formula.eval, Bool.and_eq_true,
        eval_decodeCNFRec n mat α m]
      constructor
      · rintro ⟨hm, hrest⟩ i hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact hrest i hlt
        · exact hm
      · intro hall
        exact ⟨hall m (Nat.lt_succ_self m), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

private theorem sat_cnfSatForm_iff (x y : Nat) :
    Sat (consEnv y (fun _ => x)) cnfSatForm ↔
      ∀ i : Nat, i ≤ bitLen (fstNat (sndNat x)) →
        ∃ j : Nat, j ≤ bitLen (fstNat x) ∧
          (((sndNat (sndNat x) / 2 ^ (2 * pairNat i j)) % 2 = 1 ∧ (y / 2 ^ j) % 2 = 1) ∨
           ((sndNat (sndNat x) / 2 ^ (2 * pairNat i j + 1)) % 2 = 1 ∧ (y / 2 ^ j) % 2 = 0)) := by
  have hPure : ∀ {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat),
      evalPV1 defaultOracleFamily f xs = evalPV1Pure f xs := fun _ _ => rfl
  simp only [cnfSatForm, Sat, s0Term, s1Term, oneTerm, zeroTerm, evalTermPure, evalTerm, hPure,
    evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_pairFn, evalPV1Pure_bitAtFunc,
    evalPV1Pure_s0, evalPV1Pure_s1, evalPV1Pure_zero, evalPV1Pure_proj, consEnv, Fin.cases_zero,
    Fin.cases_succ, vec2_zero, vec2_one]
  rfl

/-- **Exact Equivalence Between `SATCertificate.satWord` and `cnfMaxSAT.HasWitness`
(`satWord_decodeCNFFormula_iff`):**
For every natural-number CNF encoding `x`, the decoded propositional formula `decodeCNFFormula x`
is accepted by `SATCertificate.satWord` iff `cnfMaxSAT` has a bounded satisfying assignment `y`. -/
theorem satWord_decodeCNFFormula_iff (x : Nat) :
    SATCertificate.satWord (SATCertificate.encodeFormula (decodeCNFFormula x)) = true ↔
      cnfMaxSAT.HasWitness x := by
  rw [SATCertificate.satWord_encodeFormula_iff]
  have hBd : evalTermPure (fun _ => x) cnfMaxSAT.bound = 2 ^ (bitLen (fstNat x) + 1) := by
    dsimp only [cnfMaxSAT]
    rw [evalTermPure_halvePowTerm]
    have hPure : ∀ {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat),
        evalPV1 defaultOracleFamily f xs = evalPV1Pure f xs := fun _ _ => rfl
    simp only [s1Term, zeroTerm, evalTermPure, evalTerm, hPure, evalPV1Pure_s1, evalPV1Pure_zero,
      evalPV1Pure_fstFn, evalPV1Pure_proj, bitLen_zero, Nat.sub_zero, bitLen_s1]
  constructor
  · rintro ⟨α, hsat⟩
    refine ⟨encodeAssignment (bitLen (fstNat x) + 1) α,
      hBd.symm ▸ Nat.le_of_lt (encodeAssignment_lt _ α), (sat_cnfSatForm_iff x _).mpr ?_⟩
    have hcnf := (eval_decodeCNFRec (bitLen (fstNat x) + 1) (sndNat (sndNat x)) α
      (bitLen (fstNat (sndNat x)) + 1)).mp hsat
    intro i hi
    obtain ⟨j, hj, hlit⟩ := (eval_decodeClauseRec (bitLen (fstNat x) + 1) (sndNat (sndNat x))
      i α (bitLen (fstNat x) + 1) (Nat.le_refl _)).mp (hcnf i (Nat.lt_succ_of_le hi))
    refine ⟨j, Nat.lt_succ_iff.mp hj, ?_⟩
    have hbit := bitAt_encodeAssignment (bitLen (fstNat x) + 1) α ⟨j, hj⟩
    rcases hlit with ⟨hm, ha⟩ | ⟨hm, ha⟩
    · left; exact ⟨hm, by simpa [ha] using hbit⟩
    · right; exact ⟨hm, by simpa [ha] using hbit⟩
  · rintro ⟨y, _, hsat⟩
    have hsat' := (sat_cnfSatForm_iff x y).mp hsat
    let α : FiniteSearch.Assignment (bitLen (fstNat x) + 1) :=
      fun j => decide ((y / 2 ^ j.val) % 2 = 1)
    refine ⟨α, (eval_decodeCNFRec (bitLen (fstNat x) + 1) (sndNat (sndNat x)) α
      (bitLen (fstNat (sndNat x)) + 1)).mpr fun i hi => ?_⟩
    refine (eval_decodeClauseRec (bitLen (fstNat x) + 1) (sndNat (sndNat x))
      i α (bitLen (fstNat x) + 1) (Nat.le_refl _)).mpr ?_
    obtain ⟨j, hj, hlit⟩ := hsat' i (Nat.lt_succ_iff.mp hi)
    refine ⟨j, Nat.lt_succ_of_le hj, ?_⟩
    rcases hlit with ⟨hm, hy1⟩ | ⟨hm, hy0⟩
    · left; exact ⟨hm, by simp [α, hy1]⟩
    · right; exact ⟨hm, by simp [α, hy0]⟩

/-- `S²₂` constructively proves the totality of `cnfMaxSAT` (`MaxSATWitness`). -/
theorem s22_proves_maxSATWitness : S22Proof [] [cnfMaxSAT.maxWitnessForm] :=
  s22_proves_max_witness cnfMaxSAT

/-- **`MaxSATWitness` Is Solvable in `FP^{NP}` (`maxSATWitness_fpNP`):**
`cnfMaxSAT.solveFPNP` computes the lexicographically largest satisfying assignment of
`decodeCNFFormula x` in at most `bitLen (evalTermPure (fun _ => x) cnfMaxSAT.bound) + 2`
adaptive `NP`-oracle queries, and returns a genuine satisfying assignment iff
`SATCertificate.satWord (SATCertificate.encodeFormula (decodeCNFFormula x)) = true`. -/
theorem maxSATWitness_fpNP :
    (∀ x : Nat, cnfMaxSAT.IsMaxWitness x (evalFPNP cnfMaxSAT.solveFPNP x)) ∧
    (∀ x : Nat,
      SATCertificate.satWord (SATCertificate.encodeFormula (decodeCNFFormula x)) = true ↔
        Sat (consEnv (evalFPNP cnfMaxSAT.solveFPNP x) (fun _ => x)) cnfSatForm) ∧
    (∀ x : Nat, oracleQueriesOPV1 cnfMaxSAT.solveFPNP (fun _ => x) ≤
      bitLen (evalTermPure (fun _ => x) cnfMaxSAT.bound) + 2) := by
  have hfp := maxWitness_in_fpNP cnfMaxSAT
  refine ⟨hfp.1, fun x => ?_, hfp.2⟩
  rw [satWord_decodeCNFFormula_iff]
  have hm := hfp.1 x
  constructor
  · intro hex; exact hm.2.1.resolve_right (fun hno => hno hex)
  · intro hsat; exact ⟨evalFPNP cnfMaxSAT.solveFPNP x, hm.1, hsat⟩

/-! ### KPT (`1991`) Criterion 2: Collapse of `S²₂` / `FP^{NP}` / `MaxSAT` Witnessing to `O(1)`-Round `FP` -/

/-- **Krajíček–Pudlák–Takeuti (`1991`) Criterion 2A (`kpt_collapse_implies_np_oracle_collapse`):**
Whenever a `∀Σ₂ᵇ` sentence `∀x, ∃y ≤ bd1(x), ∀z ≤ bd2(y, x), φ(z, y, x)` (`φ ∈ Σ₀ᵇ`) admits an
`S12KPTProof`, witnessing collapses from unbounded/polynomial `NP`-oracle search (`FP^{NP}`) to
a fixed constant `K = O(1)` rounds of a physical clocked `BinaryMachine` polynomial-time Student
(`BMPolyTimeFn`) interacting with any `coNP` counterexample Teacher, together with the `K`-round
Herbrand disjunction. -/
theorem kpt_collapse_implies_np_oracle_collapse {bd1 : PV1Term false 1} {bd2 : PV1Term false 2}
    {φ : BussForm 3} (h0 : IsSigma0b φ = true)
    (hprf : S12KPTProof [] [.exB bd1 (.allB bd2 φ)]) :
    ∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
      1 ≤ K ∧
      BMPolyTimeFn g ∧
      (∀ hist x : Nat, bitsToNat (g (natToBits (pairNat hist x))) =
        evalPV1Pure stepFn (vec2 hist x)) ∧
      (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
        let res := runKPTStudentRec stepFn bd2 φ T x K []
        res.2.length < K ∧
        res.1 ≤ evalTermPure (fun _ => x) bd1 ∧
        (T res.2 res.1 ≤ evalTermPure (consEnv res.1 (fun _ => x)) bd2 →
          Sat (consEnv (T res.2 res.1) (consEnv res.1 (fun _ => x))) φ)) ∧
      (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
        IsHonestCoNPTeacher bd1 bd2 φ x T →
        let y := (runKPTStudentRec stepFn bd2 φ T x K []).1
        y ≤ evalTermPure (fun _ => x) bd1 ∧
        ∀ z : Nat, z ≤ evalTermPure (consEnv y (fun _ => x)) bd2 →
          Sat (consEnv z (consEnv y (fun _ => x))) φ) := by
  obtain ⟨K, stepFn, g, hK, hbm, hgEq, hrun, hhon⟩ := s12_kpt_student_witnessing h0 hprf
  exact ⟨K, stepFn, g, hK, hbm, hgEq, fun x T =>
    let r := hrun x T; ⟨r.1, r.2.2.1, r.2.2.2⟩, hhon⟩

/-- **Krajíček–Pudlák–Takeuti (`1991`) Criterion 2B (`s12_proves_s22_witnessing_collapses_sigma2p`):**
If `S¹₂(Π₁ᵇ)` (`S12KPTProof`) proves every `S²₂`-provable `∀Σ₂ᵇ` sentence, then:
1. Every `S²₂`-provable `∀Σ₂ᵇ` sentence collapses from `FP^{NP}` (`s22_sigma2b_witnessing_fpNP`)
   to an explicit `K = O(1)`-round clocked `BinaryMachine` (`BMPolyTimeFn`) Student–Teacher
   protocol against any `coNP` counterexample oracle.
2. Every `MaxWitnessProblem` `P` (including `OptP`-complete `cnfMaxSAT`, wired to
   `SATCertificate.satWord`) collapses from `O(|bound|)` adaptive `NP`-oracle binary search to
   `K = O(1)` rounds of clocked `BinaryMachine` `FP` interaction with a `coNP` Teacher returning
   the exact maximum witness `P.IsMaxWitness x y`. -/
theorem s12_proves_s22_witnessing_collapses_sigma2p
    (hCol : ∀ (bd1 : PV1Term false 1) (bd2 : PV1Term false 2) (φ : BussForm 3),
      IsSigma0b φ = true →
      S22Proof [] [.exB bd1 (.allB bd2 φ)] →
      S12KPTProof [] [.exB bd1 (.allB bd2 φ)]) :
    (∀ (bd1 : PV1Term false 1) (bd2 : PV1Term false 2) (φ : BussForm 3),
      IsSigma0b φ = true →
      S22Proof [] [.exB bd1 (.allB bd2 φ)] →
      ∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
        1 ≤ K ∧ BMPolyTimeFn g ∧
        (∀ hist x : Nat, bitsToNat (g (natToBits (pairNat hist x))) =
          evalPV1Pure stepFn (vec2 hist x)) ∧
        (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
          IsHonestCoNPTeacher bd1 bd2 φ x T →
          let y := (runKPTStudentRec stepFn bd2 φ T x K []).1
          y ≤ evalTermPure (fun _ => x) bd1 ∧
          ∀ z : Nat, z ≤ evalTermPure (consEnv y (fun _ => x)) bd2 →
            Sat (consEnv z (consEnv y (fun _ => x))) φ)) ∧
    (∀ (P : MaxWitnessProblem),
      ∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
        1 ≤ K ∧ BMPolyTimeFn g ∧
        (∀ hist x : Nat, bitsToNat (g (natToBits (pairNat hist x))) =
          evalPV1Pure stepFn (vec2 hist x)) ∧
        (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
          IsHonestCoNPTeacher P.bound (P.bound.rename Fin.succ) P.maxWitnessMatrix x T →
          P.IsMaxWitness x (runKPTStudentRec stepFn (P.bound.rename Fin.succ)
            P.maxWitnessMatrix T x K []).1)) ∧
    (∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
      1 ≤ K ∧ BMPolyTimeFn g ∧
      (∀ hist x : Nat, bitsToNat (g (natToBits (pairNat hist x))) =
        evalPV1Pure stepFn (vec2 hist x)) ∧
      (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
        IsHonestCoNPTeacher cnfMaxSAT.bound (cnfMaxSAT.bound.rename Fin.succ)
          cnfMaxSAT.maxWitnessMatrix x T →
        let y := (runKPTStudentRec stepFn (cnfMaxSAT.bound.rename Fin.succ)
          cnfMaxSAT.maxWitnessMatrix T x K []).1
        cnfMaxSAT.IsMaxWitness x y ∧
        (SATCertificate.satWord (SATCertificate.encodeFormula (decodeCNFFormula x)) = true ↔
          Sat (consEnv y (fun _ => x)) cnfSatForm))) := by
  have hGen : ∀ (bd1 : PV1Term false 1) (bd2 : PV1Term false 2) (φ : BussForm 3),
      IsSigma0b φ = true → S22Proof [] [.exB bd1 (.allB bd2 φ)] →
      ∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
        1 ≤ K ∧ BMPolyTimeFn g ∧
        (∀ hist x : Nat, bitsToNat (g (natToBits (pairNat hist x))) =
          evalPV1Pure stepFn (vec2 hist x)) ∧
        (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
          IsHonestCoNPTeacher bd1 bd2 φ x T →
          let y := (runKPTStudentRec stepFn bd2 φ T x K []).1
          y ≤ evalTermPure (fun _ => x) bd1 ∧
          ∀ z : Nat, z ≤ evalTermPure (consEnv y (fun _ => x)) bd2 →
            Sat (consEnv z (consEnv y (fun _ => x))) φ) := fun bd1 bd2 φ h0 h22 => by
    obtain ⟨K, stepFn, g, hK, hbm, hgEq, _, hhon⟩ :=
      kpt_collapse_implies_np_oracle_collapse h0 (hCol bd1 bd2 φ h0 h22)
    exact ⟨K, stepFn, g, hK, hbm, hgEq, hhon⟩
  have hMax : ∀ (P : MaxWitnessProblem),
      ∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
        1 ≤ K ∧ BMPolyTimeFn g ∧
        (∀ hist x : Nat, bitsToNat (g (natToBits (pairNat hist x))) =
          evalPV1Pure stepFn (vec2 hist x)) ∧
        (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
          IsHonestCoNPTeacher P.bound (P.bound.rename Fin.succ) P.maxWitnessMatrix x T →
          P.IsMaxWitness x (runKPTStudentRec stepFn (P.bound.rename Fin.succ)
            P.maxWitnessMatrix T x K []).1) := fun P => by
    obtain ⟨K, stepFn, g, hK, hbm, hgEq, hhon⟩ :=
      hGen P.bound (P.bound.rename Fin.succ) P.maxWitnessMatrix
        P.maxWitnessMatrix_isSigma0b (s22_proves_max_witness P)
    refine ⟨K, stepFn, g, hK, hbm, hgEq, fun x T hT => ?_⟩
    exact (P.isMaxWitness_iff_sat_allB x _).mpr (hhon x T hT)
  refine ⟨hGen, hMax, ?_⟩
  obtain ⟨K, stepFn, g, hK, hbm, hgEq, hhon⟩ := hMax cnfMaxSAT
  refine ⟨K, stepFn, g, hK, hbm, hgEq, fun x T hT => ?_⟩
  have hm := hhon x T hT
  refine ⟨hm, ?_⟩
  rw [satWord_decodeCNFFormula_iff]
  exact ⟨fun hex => hm.2.1.resolve_right (fun hno => hno hex), fun hsat => ⟨_, hm.1, hsat⟩⟩

/-! ## Section 4: Unified Bounded-Arithmetic Hierarchy Synthesis -/

/-- **Unified Bounded-Arithmetic Hierarchy & Collapse Synthesis
(`bounded_arithmetic_hierarchy_synthesis`):**
Assembles the complete upper tier of our formalized bounded-arithmetic hierarchy:
1. **Syntactic Inclusions (`S¹₂ ⊆ T¹₂ ⊆ S²₂` and `S¹₂(Π₁ᵇ) ⊆ S²₂`):** `s12_to_t12`, `s12_to_s22`,
   `s12kpt_to_s22`, and Buss's (1986) binary-search embedding `t12_embeds_into_s22`.
2. **Standard-Model Soundness:** `t12_sound` and `s22_sound`.
3. **Buss Witnessing Theorems:** `S¹₂` `Σ₁ᵇ`-witnessing into clocked `BinaryMachine` `FP`
   (`s12_witnessing_extracts_bm_fp`) and `S²₂` `Σ₂ᵇ`-witnessing into `FP^{NP}`
   (`s22_sigma2b_witnessing_fpNP`).
4. **Canonical Search & Optimization Problems:** `T¹₂` proves `PV₁`-`PLS` totality
   (`pls_totality_in_t12`), and `S²₂` proves `MaxWitness` / `MaxSATWitness` totality
   (`s22_proves_max_witness`, `s22_proves_maxSATWitness`, `maxSATWitness_fpNP`).
5. **KPT (`1991`) Criterion 1 (`PLS ⊆ FP`):** `∀Σ₁ᵇ`-conservativity of `T¹₂` over `S¹₂` collapses
   every `PV1PLSInstance` into clocked `BinaryMachine` `FP` (`kpt_s12_eq_t12_implies_pls_in_fp`).
6. **KPT (`1991`) Criterion 2 (`Σᵖ₂` / `FP^{NP}` Collapse):** If `S¹₂(Π₁ᵇ)` captures `S²₂` on
   `∀Σ₂ᵇ` sentences, then every `S²₂`-provable `∀Σ₂ᵇ` principle—including `MaxWitness` and
   `cnfMaxSAT` (`SATCertificate.satWord`)—collapses from `O(|t|)` adaptive `NP`-oracle search to
   `O(1)`-round clocked `BinaryMachine` `FP` Student–Teacher interaction with a `coNP` oracle
   (`s12_proves_s22_witnessing_collapses_sigma2p`). -/
theorem bounded_arithmetic_hierarchy_synthesis :
    -- (1) Syntactic hierarchy inclusions `S¹₂ ⊆ T¹₂ ⊆ S²₂` and `S¹₂(Π₁ᵇ) ⊆ S²₂`
    ((∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, S12Proof Γ Δ → T12Proof Γ Δ) ∧
     (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, S12Proof Γ Δ → S22Proof Γ Δ) ∧
     (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, S12KPTProof Γ Δ → S22Proof Γ Δ) ∧
     (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, T12Proof Γ Δ → S22Proof Γ Δ)) ∧
    -- (2) Buss `S¹₂` (`BMPolyTimeFn`) and `S²₂` (`FP^{NP}`) witnessing
    ((∀ {t : PV1Term false 1} {φ : BussForm 2}, IsSigma1b φ = true →
        S12Proof [] [.exB t φ] →
        ∃ g : List Bool → List Bool, BMPolyTimeFn g ∧
          ∀ x : Nat,
            let y := bitsToNat (g (natToBits x))
            y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ) ∧
     (∀ {bd1 : PV1Term false 1} {bd2 : PV1Term false 2} {φ : BussForm 3},
        IsSigma0b φ = true → S22Proof [] [.exB bd1 (.allB bd2 φ)] →
        ∃ f : FPNPFunc,
          (∀ x : Nat,
            evalFPNP f x ≤ evalTermPure (fun _ => x) bd1 ∧
            ∀ z : Nat, z ≤ evalTermPure (consEnv (evalFPNP f x) (fun _ => x)) bd2 →
              Sat (consEnv z (consEnv (evalFPNP f x) (fun _ => x))) φ) ∧
          (∀ x : Nat, oracleQueriesOPV1 f (fun _ => x) ≤ (queryPolyOPV1 f).eval (bitLen x)) ∧
          (∀ x : Nat, bitLen (evalFPNP f x) ≤ (lenPolyOPV1 f).eval (bitLen x)))) ∧
    -- (3) Canonical totality: `T¹₂ ⊢ PLS` and `S²₂ ⊢ MaxWitness` / `MaxSATWitness`
    ((∀ inst : PV1PLSInstance, T12Proof [] [.exB inst.solBound inst.localOpt]) ∧
     (∀ P : MaxWitnessProblem, S22Proof [] [P.maxWitnessForm]) ∧
     (S22Proof [] [cnfMaxSAT.maxWitnessForm])) ∧
    -- (4) KPT Criterion 1: `S¹₂ ⊢ T¹₂` implies `PLS ⊆ FP` (both `InBMFP` and `InFP`)
    ((∀ {φ : BussForm 1}, IsSigma1b φ = true → T12Proof [] [φ] → S12Proof [] [φ]) →
      ∀ inst : PV1PLSInstance, InBMFP inst.toSearchProblem ∧ InFP inst.toSearchProblem) ∧
    -- (5) KPT Criterion 2: `S¹₂(Π₁ᵇ) ⊢ S²₂` on `∀Σ₂ᵇ` collapses `cnfMaxSAT` to `O(1)`-round `FP`
    ((∀ (bd1 : PV1Term false 1) (bd2 : PV1Term false 2) (φ : BussForm 3),
        IsSigma0b φ = true → S22Proof [] [.exB bd1 (.allB bd2 φ)] →
        S12KPTProof [] [.exB bd1 (.allB bd2 φ)]) →
      ∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
        1 ≤ K ∧ BMPolyTimeFn g ∧
        (∀ hist x : Nat, bitsToNat (g (natToBits (pairNat hist x))) =
          evalPV1Pure stepFn (vec2 hist x)) ∧
        (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
          IsHonestCoNPTeacher cnfMaxSAT.bound (cnfMaxSAT.bound.rename Fin.succ)
            cnfMaxSAT.maxWitnessMatrix x T →
          let y := (runKPTStudentRec stepFn (cnfMaxSAT.bound.rename Fin.succ)
            cnfMaxSAT.maxWitnessMatrix T x K []).1
          cnfMaxSAT.IsMaxWitness x y ∧
          (SATCertificate.satWord (SATCertificate.encodeFormula (decodeCNFFormula x)) = true ↔
            Sat (consEnv y (fun _ => x)) cnfSatForm))) :=
  ⟨⟨fun h => s12_to_t12 h, fun h => s12_to_s22 h, fun h => s12kpt_to_s22 h,
      fun h => t12_embeds_into_s22 h⟩,
   ⟨fun hφ h => s12_witnessing_extracts_bm_fp hφ h,
      fun h0 h => s22_sigma2b_witnessing_fpNP h0 h⟩,
   ⟨pls_totality_in_t12, s22_proves_max_witness, s22_proves_maxSATWitness⟩,
   fun hCons inst => kpt_s12_eq_t12_implies_pls_in_fp hCons inst,
   fun hCol => (s12_proves_s22_witnessing_collapses_sigma2p hCol).2.2⟩

end PNP.BoundedArithmeticCollapseTheorem

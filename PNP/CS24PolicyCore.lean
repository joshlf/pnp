/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFProofComplexityCore
import PNP.LongDistanceQResCore
import PNP.IRMCalcCore
import PNP.IRMStrategyExtraction
import PNP.ExtendedAndSubstitutionFregeCore
import PNP.QBFFregeStrategyCore
import PNP.QBFFregeAC0Compile
import PNP.FregeAndEFForallRedCore
import PNP.QBFFregeCircuitStrategy

/-!
# CS24 Local Policies, Universal-Reduction Peeling, and Base `IR(M)-calc` Rules

This module builds the shared local-policy infrastructure for formalizing Sections 4 and 5 of
Leroy Chew and Friedrich Slivovsky, *Towards Uniform Certification in QBF* (*LMCS* 20(1:14),
2024; `https://doi.org/10.46298/lmcs-20(1:14)2024`, `https://arxiv.org/abs/2210.07085`).

We represent a local policy `P` for a prenex CNF `Φ` via pairs of acyclic extension variables
`(Set^i_P, Val^i_P)` along the universal prefix `univVarsAsc Φ` (sorted by increasing prefix
level), prove prefix-monotonicity and dependency-level invariants (`extDepLevel_append_left`,
`PolicyValid`), construct bounded-tree propositional Frege schema combinators, peel universal
policy guards `(Set^i_P → (u_i ↔ Val^i_P))` via `QEFDerives.univRed` (`qef_ext_peel_guard`),
and bridge `QEFDerives` refutations to `QEFProof Φ` (`qefProof_of_qefDerives_bot`).
-/

namespace PNP.CS24PolicyCore

open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRMCalcCore
open PNP.IRMStrategyExtraction
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeAC0Compile
open PNP.FregeAndEFForallRedCore
open PNP.QBFFregeCircuitStrategy

/-! ## Universal Variable Ordering and Symbol-Size Metrics -/

/-- Universal variables of `Φ` sorted in strictly increasing prefix-level order. -/
def univVarsAsc (Φ : PCNF) : List Nat :=
  (univVarsRev Φ).reverse

/-- Length of `univVarsAsc Φ` is bounded by `Φ.qprefix.length`. -/
theorem univVarsAsc_length_le (Φ : PCNF) : (univVarsAsc Φ).length ≤ Φ.qprefix.length := by
  dsimp only [univVarsAsc]
  rw [List.length_reverse]
  exact univVarsRev_length_le Φ

/-- Membership in `univVarsAsc Φ` characterizes universally quantified variables of `Φ`. -/
theorem mem_univVarsAsc_iff {Φ : PCNF} {u : Nat} :
    u ∈ univVarsAsc Φ ↔ quantOf Φ.qprefix u = some .univ := by
  dsimp only [univVarsAsc]
  rw [List.mem_reverse]
  exact mem_univVarsRev_iff

/-- Elements of `univVarsAsc Φ` have no duplicates. -/
theorem univVarsAsc_nodup (Φ : PCNF) : (univVarsAsc Φ).Nodup := by
  dsimp only [univVarsAsc]
  exact List.nodup_reverse.mpr (univVarsRev_nodup Φ)

/-- `univVarsAsc Φ` is ordered by strictly increasing `levelOf Φ.qprefix`. -/
theorem univVarsAsc_strictly_increasing (Φ : PCNF) :
    ∀ (i j : Nat) (hi : i < (univVarsAsc Φ).length) (hj : j < (univVarsAsc Φ).length),
      i < j →
        let us := univVarsAsc Φ
        levelOf Φ.qprefix us[i] < levelOf Φ.qprefix us[j] := by
  intro i j hi hj hij
  dsimp only [univVarsAsc] at hi hj ⊢
  set r := univVarsRev Φ
  have hir : r.length - 1 - i < r.length := by
    rw [List.length_reverse] at hi; omega
  have hjr : r.length - 1 - j < r.length := by
    rw [List.length_reverse] at hj; omega
  rw [List.getElem_reverse hi, List.getElem_reverse hj]
  refine univVarsRev_strictly_decreasing Φ (r.length - 1 - j) (r.length - 1 - i) hjr hir ?_
  rw [List.length_reverse] at hj
  omega

/-- Index ordering along `univVarsAsc Φ` preserves `levelOf Φ.qprefix`. -/
theorem univVarsAsc_mono (Φ : PCNF) {i j : Nat}
    (hi : i < (univVarsAsc Φ).length) (hj : j < (univVarsAsc Φ).length) (hij : i ≤ j) :
    let us := univVarsAsc Φ
    levelOf Φ.qprefix us[i] ≤ levelOf Φ.qprefix us[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (univVarsAsc_strictly_increasing Φ i j hi hj hlt)

/-- An existential variable and a universal variable of `Φ` have distinct prefix levels. -/
theorem levelOf_ne_of_exist_univ (Φ : PCNF) {v u : Nat}
    (hv : isExistVar Φ.qprefix v = true) (hu : quantOf Φ.qprefix u = some .univ) :
    levelOf Φ.qprefix v ≠ levelOf Φ.qprefix u := by
  intro heq
  have hvq : quantOf Φ.qprefix v = some .exist := by
    dsimp only [isExistVar] at hv
    cases hq : quantOf Φ.qprefix v with
    | none => rw [hq] at hv; simp at hv
    | some q =>
        rw [hq] at hv
        cases q with
        | exist => rfl
        | univ => simp at hv
  have hv_mem : v ∈ prefixVars Φ.qprefix := mem_vars_of_quantOf_eq_some hvq
  have hu_mem : u ∈ prefixVars Φ.qprefix := mem_vars_of_quantOf_eq_some hu
  have hvu : v = u := levelOf_inj_of_nodup Φ.wf_prefix hv_mem hu_mem heq
  subst hvu
  rw [hvq] at hu
  cases hu

/-- Symbol size of a single `IRLit`. -/
def irLitSymSize (l : IRLit) : Nat :=
  l.annot.length + 1

/-- Symbol size of an `IRClause`. -/
def irClauseSymSize (c : IRClause) : Nat :=
  c.foldl (fun acc l => acc + irLitSymSize l) 0 + 1

/-- Symbol size of an `IRStep`. -/
def irStepSymSize : IRStep → Nat
  | .axiomClause raw c => raw.length + irClauseSymSize c + 1
  | .inst _ ξ c => ξ.length + irClauseSymSize c + 1
  | .resolve _ τ _ _ c => τ.length + irClauseSymSize c + 1

/-- Total symbol size of an `IRCalcProof`. -/
def irProofSymSize {Φ : PCNF} (π : IRCalcProof Φ) : Nat :=
  π.steps.foldl (fun acc s => acc + irStepSymSize s) 0 + 1

/-- Symbol size of a single `IRMLit`. -/
def irmLitSymSize (l : IRMLit) : Nat :=
  l.annot.length + 1

/-- Symbol size of an `IRMClause`. -/
def irmClauseSymSize (c : IRMClause) : Nat :=
  c.foldl (fun acc l => acc + irmLitSymSize l) 0 + 1

/-- Symbol size of an `IRMStep`. -/
def irmStepSymSize : IRMStep → Nat
  | .axiomClause raw c => raw.length + irmClauseSymSize c + 1
  | .inst _ ξ c => ξ.length + irmClauseSymSize c + 1
  | .resolve _ τ ξ σ _ _ c => τ.length + ξ.length + σ.length + irmClauseSymSize c + 1
  | .merge _ _ _ τ₁ τ₂ c => τ₁.length + τ₂.length + irmClauseSymSize c + 1

/-- Total symbol size of an `IRMCalcProof`. -/
def irmProofSymSize {Φ : PCNF} (π : IRMCalcProof Φ) : Nat :=
  π.steps.foldl (fun acc s => acc + irmStepSymSize s) 0 + 1

/-- Matrix symbol size of a prenex CNF formula `Φ`. -/
def pcnfMatrixSymSize (Φ : PCNF) : Nat :=
  Φ.matrix.foldl (fun acc c => acc + c.length + 1) 0 + 1

private theorem foldl_add_ge {α : Type*} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => acc + f x) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl init
  | cons x xs ih =>
      dsimp only [List.foldl]
      exact Nat.le_trans (Nat.le_add_right init (f x)) (ih (init + f x))

private theorem foldl_add_mem_le {α : Type*} (f : α → Nat) (xs : List α) {x : α}
    (hx : x ∈ xs) (init : Nat) :
    init + f x ≤ xs.foldl (fun acc y => acc + f y) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      dsimp only [List.foldl]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact foldl_add_ge f ys (init + f x)
      · have h1 := ih hmem (init + f y)
        omega

private theorem foldl_add_shift {α : Type*} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init =
      init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      dsimp only [List.foldl]
      rw [ih (init + f x), ih (0 + f x)]
      omega

private theorem foldl_add_length_le {α : Type*} (f : α → Nat) (hf : ∀ x, 1 ≤ f x)
    (xs : List α) :
    xs.length ≤ xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      dsimp only [List.foldl, List.length_cons]
      rw [foldl_add_shift]
      have hx := hf x
      omega

/-- Every literal count in `c` is bounded by `irmClauseSymSize c`. -/
theorem length_le_irmClauseSymSize (c : IRMClause) : c.length ≤ irmClauseSymSize c := by
  dsimp only [irmClauseSymSize]
  have h := foldl_add_length_le irmLitSymSize (fun l => by simp [irmLitSymSize]) c
  omega

/-- Step symbol size of any step in `π.steps` is bounded by `irmProofSymSize π`. -/
theorem irmStepSymSize_le_proofSymSize {Φ : PCNF} (π : IRMCalcProof Φ) {s : IRMStep}
    (hs : s ∈ π.steps) : irmStepSymSize s ≤ irmProofSymSize π := by
  dsimp only [irmProofSymSize]
  have h := foldl_add_mem_le irmStepSymSize π.steps hs 0
  omega

/-- Clause length of any step in `π.steps` is bounded by `irmProofSymSize π`. -/
theorem clause_length_le_irmProofSymSize {Φ : PCNF} (π : IRMCalcProof Φ) {s : IRMStep}
    (hs : s ∈ π.steps) : s.clause.length ≤ irmProofSymSize π := by
  have hs_le := irmStepSymSize_le_proofSymSize π hs
  cases s with
  | axiomClause raw c =>
      have hc_le := length_le_irmClauseSymSize c
      dsimp [irmStepSymSize, IRMStep.clause] at hs_le ⊢
      omega
  | inst idx ξ c =>
      have hc_le := length_le_irmClauseSymSize c
      dsimp [irmStepSymSize, IRMStep.clause] at hs_le ⊢
      omega
  | resolve v τ ξ σ iL iR c =>
      have hc_le := length_le_irmClauseSymSize c
      dsimp [irmStepSymSize, IRMStep.clause] at hs_le ⊢
      omega
  | merge idx v s τ₁ τ₂ c =>
      have hc_le := length_le_irmClauseSymSize c
      dsimp [irmStepSymSize, IRMStep.clause] at hs_le ⊢
      omega

/-! ## Right-Associated Conjunctions, Disjunctions, and `PForm` Helper Lemmas -/

/-- Right-associated conjunction of a list of propositional formulas. -/
def wrapAnd : List PForm → PForm
  | [] => PForm.top
  | a :: as => a.and (wrapAnd as)

/-- Right-associated disjunction of a list of propositional formulas. -/
def wrapOr : List PForm → PForm
  | [] => PForm.bot
  | a :: as => a.or (wrapOr as)

/-- Boolean literal translation matching `PForm.top` / `PForm.bot`. -/
def boolPForm (b : Bool) : PForm :=
  if b then PForm.top else PForm.bot

/-- `maxVarSucc` bound for `PForm.neg`. -/
theorem maxVarSucc_neg (φ : PForm) : φ.neg.maxVarSucc = φ.maxVarSucc := by
  simp [PForm.neg, PForm.maxVarSucc]

/-- `maxVarSucc` bound for `PForm.and`. -/
theorem maxVarSucc_and (φ ψ : PForm) :
    (φ.and ψ).maxVarSucc = max φ.maxVarSucc ψ.maxVarSucc := by
  simp [PForm.and, PForm.neg, PForm.maxVarSucc]

/-- `maxVarSucc` bound for `PForm.or`. -/
theorem maxVarSucc_or (φ ψ : PForm) :
    (φ.or ψ).maxVarSucc = max φ.maxVarSucc ψ.maxVarSucc := by
  simp [PForm.or, PForm.neg, PForm.maxVarSucc]

/-- `maxVarSucc` bound for `PForm.iff`. -/
theorem maxVarSucc_iff (φ ψ : PForm) :
    (φ.iff ψ).maxVarSucc = max φ.maxVarSucc ψ.maxVarSucc := by
  simp only [PForm.iff, maxVarSucc_and, PForm.maxVarSucc]
  omega

/-- `maxVarSucc` bound for `PForm.iteForm`. -/
theorem maxVarSucc_iteForm (c t e : PForm) :
    (PForm.iteForm c t e).maxVarSucc = max c.maxVarSucc (max t.maxVarSucc e.maxVarSucc) := by
  simp only [PForm.iteForm, maxVarSucc_and, maxVarSucc_neg, PForm.maxVarSucc]
  omega

/-- `maxVarSucc` of `PForm.top` is `0`. -/
theorem maxVarSucc_top : PForm.top.maxVarSucc = 0 := by
  simp [PForm.top, PForm.maxVarSucc]

/-- `maxVarSucc` of `boolPForm b` is `0`. -/
theorem maxVarSucc_boolPForm (b : Bool) : (boolPForm b).maxVarSucc = 0 := by
  cases b <;> simp [boolPForm, maxVarSucc_top, PForm.maxVarSucc]

/-- `maxVarSucc` bound for `wrapAnd`. -/
theorem maxVarSucc_wrapAnd_le {N : Nat} {fs : List PForm}
    (hf : ∀ f ∈ fs, f.maxVarSucc ≤ N) : (wrapAnd fs).maxVarSucc ≤ N := by
  induction fs with
  | nil => simp [wrapAnd, maxVarSucc_top]
  | cons f fs ih =>
      simp only [wrapAnd, maxVarSucc_and, Nat.max_le]
      exact ⟨hf f List.mem_cons_self, ih fun g hg => hf g (List.mem_cons_of_mem _ hg)⟩

/-- `maxVarSucc` bound for `wrapOr`. -/
theorem maxVarSucc_wrapOr_le {N : Nat} {fs : List PForm}
    (hf : ∀ f ∈ fs, f.maxVarSucc ≤ N) : (wrapOr fs).maxVarSucc ≤ N := by
  induction fs with
  | nil => simp [wrapOr, PForm.maxVarSucc]
  | cons f fs ih =>
      simp only [wrapOr, maxVarSucc_or, Nat.max_le]
      exact ⟨hf f List.mem_cons_self, ih fun g hg => hf g (List.mem_cons_of_mem _ hg)⟩

/-- `formSize` of `PForm.top` is `3`. -/
theorem formSize_top : PForm.top.formSize = 3 := rfl

/-- `formSize` of `PForm.neg`. -/
theorem formSize_neg (φ : PForm) : φ.neg.formSize = φ.formSize + 2 := by
  simp [PForm.neg, PForm.formSize]; omega

/-- `formSize` of `PForm.and`. -/
theorem formSize_and (φ ψ : PForm) :
    (φ.and ψ).formSize = φ.formSize + ψ.formSize + 5 := by
  simp [PForm.and, PForm.neg, PForm.formSize]; omega

/-- `formSize` of `PForm.or`. -/
theorem formSize_or (φ ψ : PForm) :
    (φ.or ψ).formSize = φ.formSize + ψ.formSize + 3 := by
  simp [PForm.or, PForm.neg, PForm.formSize]; omega

/-- `formSize` of `PForm.iff`. -/
theorem formSize_iff (φ ψ : PForm) :
    (φ.iff ψ).formSize = 2 * φ.formSize + 2 * ψ.formSize + 7 := by
  simp only [PForm.iff, formSize_and, PForm.formSize]
  omega

/-- `formSize` bound for `wrapAnd`. -/
theorem formSize_wrapAnd_le {K : Nat} {fs : List PForm}
    (hf : ∀ f ∈ fs, f.formSize ≤ K) :
    (wrapAnd fs).formSize ≤ fs.length * (K + 5) + 3 := by
  induction fs with
  | nil => simp [wrapAnd, PForm.top, PForm.formSize]
  | cons f fs ih =>
      have hf0 := hf f List.mem_cons_self
      have iht := ih fun g hg => hf g (List.mem_cons_of_mem _ hg)
      simp only [wrapAnd, formSize_and, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- `formSize` bound for `wrapOr`. -/
theorem formSize_wrapOr_le {K : Nat} {fs : List PForm}
    (hf : ∀ f ∈ fs, f.formSize ≤ K) :
    (wrapOr fs).formSize ≤ fs.length * (K + 3) + 1 := by
  induction fs with
  | nil => simp [wrapOr, PForm.formSize]
  | cons f fs ih =>
      have hf0 := hf f List.mem_cons_self
      have iht := ih fun g hg => hf g (List.mem_cons_of_mem _ hg)
      simp only [wrapOr, formSize_or, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- `formSize` of `PForm.wrapImp` when bounded pointwise. -/
theorem formSize_wrapImp_le {K : Nat} {ps : List PForm} {q : PForm}
    (hp : ∀ p ∈ ps, p.formSize ≤ K) :
    (PForm.wrapImp ps q).formSize ≤ ps.length * (K + 1) + q.formSize := by
  induction ps with
  | nil => simp [PForm.wrapImp_nil]
  | cons p ps ih =>
      have hp0 := hp p List.mem_cons_self
      have iht := ih fun r hr => hp r (List.mem_cons_of_mem _ hr)
      rw [PForm.wrapImp_cons]
      simp only [PForm.formSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- `PForm.wrapImp` commutes with list append. -/
theorem wrapImp_append (as bs : List PForm) (q : PForm) :
    PForm.wrapImp (as ++ bs) q = PForm.wrapImp as (PForm.wrapImp bs q) := by
  induction as with
  | nil => simp [PForm.wrapImp_nil]
  | cons a as ih => simp [List.cons_append, PForm.wrapImp_cons, ih]

/-- `pformDepLevel` of `PForm.top` is `0`. -/
theorem pformDepLevel_top (lvl : Nat → Nat) : pformDepLevel lvl PForm.top = 0 := by
  simp [PForm.top, pformDepLevel]

/-- `pformDepLevel` of `PForm.bot` is `0`. -/
theorem pformDepLevel_bot (lvl : Nat → Nat) : pformDepLevel lvl PForm.bot = 0 := rfl

/-- `pformDepLevel` of `PForm.var v` is `lvl v`. -/
theorem pformDepLevel_var (lvl : Nat → Nat) (v : Nat) :
    pformDepLevel lvl (PForm.var v) = lvl v := rfl

/-- `pformDepLevel` of `a.imp b`. -/
theorem pformDepLevel_imp (lvl : Nat → Nat) (a b : PForm) :
    pformDepLevel lvl (a.imp b) = max (pformDepLevel lvl a) (pformDepLevel lvl b) := rfl

/-- `pformDepLevel` of `a.neg`. -/
theorem pformDepLevel_neg (lvl : Nat → Nat) (a : PForm) :
    pformDepLevel lvl a.neg = pformDepLevel lvl a := by
  simp [PForm.neg, pformDepLevel_imp, pformDepLevel_bot]

/-- `pformDepLevel` of `a.and b`. -/
theorem pformDepLevel_and (lvl : Nat → Nat) (a b : PForm) :
    pformDepLevel lvl (a.and b) = max (pformDepLevel lvl a) (pformDepLevel lvl b) := by
  simp [PForm.and, pformDepLevel_neg, pformDepLevel_imp]

/-- `pformDepLevel` of `a.or b`. -/
theorem pformDepLevel_or (lvl : Nat → Nat) (a b : PForm) :
    pformDepLevel lvl (a.or b) = max (pformDepLevel lvl a) (pformDepLevel lvl b) := by
  simp [PForm.or, pformDepLevel_neg, pformDepLevel_imp]

/-- `pformDepLevel` of `PForm.iteForm c t e`. -/
theorem pformDepLevel_iteForm (lvl : Nat → Nat) (c t e : PForm) :
    pformDepLevel lvl (PForm.iteForm c t e) =
      max (pformDepLevel lvl c) (max (pformDepLevel lvl t) (pformDepLevel lvl e)) := by
  simp only [PForm.iteForm, pformDepLevel_and, pformDepLevel_neg, pformDepLevel_imp]
  omega

/-- Congruence of `pformDepLevel` when levels agree strictly below `maxVarSucc`. -/
theorem pformDepLevel_congr_lt (lvl₁ lvl₂ : Nat → Nat) (φ : PForm)
    (h : ∀ v, v < φ.maxVarSucc → lvl₁ v = lvl₂ v) :
    pformDepLevel lvl₁ φ = pformDepLevel lvl₂ φ := by
  induction φ with
  | var v => exact h v (by simp [PForm.maxVarSucc])
  | bot => rfl
  | imp a b iha ihb =>
      simp only [pformDepLevel_imp]
      have ha : ∀ v, v < a.maxVarSucc → lvl₁ v = lvl₂ v := fun v hv =>
        h v (Nat.lt_of_lt_of_le hv (by simp [PForm.maxVarSucc]))
      have hb : ∀ v, v < b.maxVarSucc → lvl₁ v = lvl₂ v := fun v hv =>
        h v (Nat.lt_of_lt_of_le hv (by simp [PForm.maxVarSucc]))
      rw [iha ha, ihb hb]

/-- `pformDepLevel` is bounded by `K` whenever all variables occurring in `φ` satisfy `lvl v ≤ K`. -/
theorem pformDepLevel_le_of_vars (lvl : Nat → Nat) (φ : PForm) (K : Nat)
    (h : ∀ v, φ.occursIn v = true → lvl v ≤ K) :
    pformDepLevel lvl φ ≤ K := by
  induction φ with
  | var v =>
      exact h v (by simp [PForm.occursIn])
  | bot => exact Nat.zero_le K
  | imp a b iha ihb =>
      simp only [pformDepLevel_imp, Nat.max_le]
      exact ⟨iha fun v hv => h v (by simp [PForm.occursIn, hv]),
             ihb fun v hv => h v (by simp [PForm.occursIn, hv])⟩

/-- Under `pefExtValid base defs`, every definition `defs[j]` has `maxVarSucc ≤ base + j`. -/
theorem pefExtValid_getElem_maxVarSucc (base : Nat) (defs : List PForm)
    (hval : pefExtValid base defs) (j : Nat) (hj : j < defs.length) :
    (defs[j]'hj).maxVarSucc ≤ base + j := by
  induction defs generalizing base j with
  | nil => cases hj
  | cons d rest ih =>
      simp only [pefExtValid] at hval
      cases j with
      | zero => exact hval.1
      | succ k =>
          have hk : k < rest.length := by simpa using hj
          have h := ih (base + 1) hval.2 k hk
          simp only [List.getElem_cons_succ]
          exact Nat.le_trans h (by omega)

/-- Appending extra definitions on the right preserves `extDepLevel` of existing variables. -/
theorem extDepLevel_append_left (Φ : PCNF) (base : Nat) (defs newDefs : List PForm)
    (hval1 : pefExtValid base defs) (hval2 : pefExtValid base (defs ++ newDefs)) :
    ∀ v < base + defs.length,
      extDepLevel Φ base (defs ++ newDefs) v = extDepLevel Φ base defs v := by
  intro v hv
  induction v using Nat.strong_induction_on with
  | h v ih =>
      by_cases hlt : v < base
      · rw [extDepLevel_lt_base Φ base (defs ++ newDefs) hlt,
            extDepLevel_lt_base Φ base defs hlt]
      · have hv_ge : base ≤ v := Nat.le_of_not_lt hlt
        let j := v - base
        have hj_def : v = base + j := by omega
        have hj1 : j < defs.length := by omega
        have hj2 : j < (defs ++ newDefs).length := by
          rw [List.length_append]; omega
        rw [hj_def, extDepLevel_ext_eq Φ base (defs ++ newDefs) hval2 j hj2,
            extDepLevel_ext_eq Φ base defs hval1 j hj1]
        let allDefs := defs ++ newDefs
        have hidx : allDefs[j] = defs[j] := List.getElem_append_left hj1
        change pformDepLevel (extDepLevel Φ base allDefs) allDefs[j] =
          pformDepLevel (extDepLevel Φ base defs) defs[j]
        rw [hidx]
        have hmax : defs[j].maxVarSucc ≤ base + j :=
          pefExtValid_getElem_maxVarSucc base defs hval1 j hj1
        refine pformDepLevel_congr_lt _ _ _ fun w hw => ?_
        have hw_lt : w < base + defs.length := by omega
        have hw_v : w < v := by omega
        exact ih w hw_v hw_lt

/-! ## Local Policy Structures and `anno`/`con` Formulas -/

/-- Extension variable indices `(setVars, valVars)` representing a local QBF policy for `Φ`. -/
structure PolicyVars where
  -- Extension variable indices for `Set^i_P` matching `univVarsAsc Φ`.
  setVars : List Nat
  -- Extension variable indices for `Val^i_P` matching `univVarsAsc Φ`.
  valVars : List Nat

/-- Safe lookup for `Set^i_P` at universal-prefix index `i`. -/
def PolicyVars.setAt (P : PolicyVars) (i : Nat) : Nat :=
  P.setVars.getD i 0

/-- Safe lookup for `Val^i_P` at universal-prefix index `i`. -/
def PolicyVars.valAt (P : PolicyVars) (i : Nat) : Nat :=
  P.valVars.getD i 0

/-- Well-formedness and dependency-level causality invariant for a local policy `P`. -/
structure PolicyValid (Φ : PCNF) (base : Nat) (defs : List PForm) (P : PolicyVars) : Prop where
  -- Exact length of `setVars` matches `univVarsAsc Φ`.
  setVars_len : P.setVars.length = (univVarsAsc Φ).length
  -- Exact length of `valVars` matches `univVarsAsc Φ`.
  valVars_len : P.valVars.length = (univVarsAsc Φ).length
  -- Every `Set^i_P` variable is in range `< base + defs.length`.
  setVars_lt : ∀ i, i < (univVarsAsc Φ).length → P.setAt i < base + defs.length
  -- Every `Val^i_P` variable is in range `< base + defs.length`.
  valVars_lt : ∀ i, i < (univVarsAsc Φ).length → P.valAt i < base + defs.length
  -- Every `Set^i_P` only depends on variables of prefix level `≤ levelOf u_i`.
  setVars_dep : ∀ (i : Nat) (hi : i < (univVarsAsc Φ).length),
    let us := univVarsAsc Φ
    extDepLevel Φ base defs (P.setAt i) ≤ levelOf Φ.qprefix us[i]
  -- Every `Val^i_P` only depends on variables of prefix level `≤ levelOf u_i`.
  valVars_dep : ∀ (i : Nat) (hi : i < (univVarsAsc Φ).length),
    let us := univVarsAsc Φ
    extDepLevel Φ base defs (P.valAt i) ≤ levelOf Φ.qprefix us[i]

/-- Policy validity is preserved when appending valid extension definitions on the right. -/
theorem PolicyValid.append_right {Φ : PCNF} {base : Nat} {defs newDefs : List PForm}
    {P : PolicyVars} (hp : PolicyValid Φ base defs P)
    (hval1 : pefExtValid base defs) (hval2 : pefExtValid base (defs ++ newDefs)) :
    PolicyValid Φ base (defs ++ newDefs) P where
  setVars_len := hp.setVars_len
  valVars_len := hp.valVars_len
  setVars_lt := fun i hi => by
    have h := hp.setVars_lt i hi
    rw [List.length_append]
    omega
  valVars_lt := fun i hi => by
    have h := hp.valVars_lt i hi
    rw [List.length_append]
    omega
  setVars_dep := fun i hi => by
    rw [extDepLevel_append_left Φ base defs newDefs hval1 hval2 (P.setAt i) (hp.setVars_lt i hi)]
    exact hp.setVars_dep i hi
  valVars_dep := fun i hi => by
    rw [extDepLevel_append_left Φ base defs newDefs hval1 hval2 (P.valAt i) (hp.valVars_lt i hi)]
    exact hp.valVars_dep i hi

/-- Single-coordinate 4-valued `IR(M)-calc` annotation compatibility formula `annoVar(S, i, a)`. -/
def annoVarPForm (setV valV : Nat) : Option LDPol → PForm
  | none => (PForm.var setV).neg
  | some .neg => (PForm.var setV).and (PForm.var valV).neg
  | some .pos => (PForm.var setV).and (PForm.var valV)
  | some .star => PForm.var setV

/-- `maxVarSucc` bound for `annoVarPForm`. -/
theorem maxVarSucc_annoVarPForm_le {N : Nat} {setV valV : Nat} {a : Option LDPol}
    (hs : setV < N) (hv : valV < N) : (annoVarPForm setV valV a).maxVarSucc ≤ N := by
  cases a with
  | none => simp [annoVarPForm, maxVarSucc_neg, PForm.maxVarSucc]; omega
  | some p =>
      cases p <;> simp [annoVarPForm, maxVarSucc_and, maxVarSucc_neg, PForm.maxVarSucc] <;> omega

/-- `formSize` bound for `annoVarPForm`. -/
theorem formSize_annoVarPForm_le (setV valV : Nat) (a : Option LDPol) :
    (annoVarPForm setV valV a).formSize ≤ 9 := by
  cases a with
  | none => simp [annoVarPForm, PForm.formSize, PForm.neg]
  | some p =>
      cases p with
      | neg => simp [annoVarPForm, PForm.neg, PForm.formSize]
      | pos => simp [annoVarPForm, PForm.formSize]
      | star => simp [annoVarPForm, PForm.formSize]

/-- Coordinate conjuncts of `anno_{x, P}(τ)` restricted to `levelOf u < levelOf x`. -/
def annoPrefixList (Φ : PCNF) (x : Nat) (P : PolicyVars) (τ : List (Nat × LDPol)) :
    List PForm :=
  ((univVarsAsc Φ).zipIdx).filterMap fun (u, i) =>
    if levelOf Φ.qprefix u < levelOf Φ.qprefix x then
      some (annoVarPForm (P.setAt i) (P.valAt i) (irmLookup τ u))
    else none

/-- Conjunction formula `anno_{x, P}(τ)` certifying consistency of `τ` with policy `P`. -/
def annoPForm (Φ : PCNF) (x : Nat) (P : PolicyVars) (τ : List (Nat × LDPol)) : PForm :=
  wrapAnd (annoPrefixList Φ x P τ)

/-- Underlying Boolean literal formula for an `IRMLit`. -/
def irmLitBasePForm (l : IRMLit) : PForm :=
  if l.sign then PForm.var l.var else (PForm.var l.var).neg

/-- Conditioned literal `con_P(l) := anno_{l.var, P}(l.annot) ∧ l` (CS24 Section 5). -/
def conLitPForm (Φ : PCNF) (P : PolicyVars) (l : IRMLit) : PForm :=
  (annoPForm Φ l.var P l.annot).and (irmLitBasePForm l)

/-- Conditioned clause `con_P(C) := ⋁_{l ∈ C} con_P(l)`. Notice `con_P([]) = PForm.bot`. -/
def conClausePForm (Φ : PCNF) (P : PolicyVars) (c : IRMClause) : PForm :=
  wrapOr (c.map (conLitPForm Φ P))

/-- Empty clause conditioning equals `PForm.bot` definitionally. -/
theorem conClausePForm_nil (Φ : PCNF) (P : PolicyVars) :
    conClausePForm Φ P [] = PForm.bot := rfl

/-- Single universal guard formula `Set^i_P → (u ↔ Val^i_P)`. -/
def polGuardAt (P : PolicyVars) (i u : Nat) : PForm :=
  (PForm.var (P.setAt i)).imp ((PForm.var u).iff (PForm.var (P.valAt i)))

/-- List of universal policy guards in increasing `univVarsAsc Φ` order. -/
def polGuards (Φ : PCNF) (P : PolicyVars) : List PForm :=
  ((univVarsAsc Φ).zipIdx).map fun (u, i) => polGuardAt P i u

/-- Full policy formula `⋀_i (Set^i_P → (u_i ↔ Val^i_P))`. -/
def polConj (Φ : PCNF) (P : PolicyVars) : PForm :=
  wrapAnd (polGuards Φ P)

private theorem mem_zipIdx_iff {α : Type*} {xs : List α} {a : α} {i : Nat} :
    (a, i) ∈ xs.zipIdx ↔ ∃ hi : i < xs.length, xs[i]'hi = a := by
  have h1 := @List.mem_zipIdx_iff_getElem? α (a, i) xs
  constructor
  · intro hm
    have hg := h1.mp hm
    obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hg
    exact ⟨hi, hval⟩
  · rintro ⟨hi, rfl⟩
    exact h1.mpr (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩)

/-- `maxVarSucc` bound for `annoPrefixList` entries under `PolicyValid`. -/
theorem maxVarSucc_annoPrefixList_le {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P : PolicyVars} (hp : PolicyValid Φ base defs P) (x : Nat) (τ : List (Nat × LDPol)) :
    ∀ f ∈ annoPrefixList Φ x P τ, f.maxVarSucc ≤ base + defs.length := by
  intro f hf
  dsimp only [annoPrefixList] at hf
  rcases List.mem_filterMap.mp hf with ⟨⟨u, i⟩, hmem, hf_eq⟩
  obtain ⟨hi, _⟩ := mem_zipIdx_iff.mp hmem
  by_cases hlt : levelOf Φ.qprefix u < levelOf Φ.qprefix x
  · simp only [hlt, ↓reduceIte, Option.some.injEq] at hf_eq
    subst hf_eq
    exact maxVarSucc_annoVarPForm_le (hp.setVars_lt i hi) (hp.valVars_lt i hi)
  · simp only [hlt, ↓reduceIte] at hf_eq; cases hf_eq

/-- `maxVarSucc` bound for `annoPForm` under `PolicyValid`. -/
theorem maxVarSucc_annoPForm_le {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P : PolicyVars} (hp : PolicyValid Φ base defs P) (x : Nat) (τ : List (Nat × LDPol)) :
    (annoPForm Φ x P τ).maxVarSucc ≤ base + defs.length :=
  maxVarSucc_wrapAnd_le (maxVarSucc_annoPrefixList_le hp x τ)

/-- `maxVarSucc` bound for `irmLitBasePForm` when `l.var < N`. -/
theorem maxVarSucc_irmLitBasePForm_le {N : Nat} {l : IRMLit} (hl : l.var < N) :
    (irmLitBasePForm l).maxVarSucc ≤ N := by
  cases hs : l.sign <;> simp [irmLitBasePForm, hs, maxVarSucc_neg, PForm.maxVarSucc] <;> omega

/-- `maxVarSucc` bound for `conLitPForm` under `PolicyValid` and well-formed literal. -/
theorem maxVarSucc_conLitPForm_le {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P : PolicyVars} (hge : pcnfVarBound Φ ≤ base) (hp : PolicyValid Φ base defs P)
    {l : IRMLit} (hl : isExistVar Φ.qprefix l.var = true) :
    (conLitPForm Φ P l).maxVarSucc ≤ base + defs.length := by
  have hvar_lt : l.var < base + defs.length := by
    have hv : l.var ∈ prefixVars Φ.qprefix := by
      dsimp only [isExistVar] at hl
      cases hq : quantOf Φ.qprefix l.var with
      | none => rw [hq] at hl; simp at hl
      | some q =>
          rw [hq] at hl
          cases q with
          | exist => exact mem_vars_of_quantOf_eq_some hq
          | univ => simp at hl
    have hlt := lt_pcnfVarBound_of_mem_prefixVars hv
    omega
  simp only [conLitPForm, maxVarSucc_and, Nat.max_le]
  exact ⟨maxVarSucc_annoPForm_le hp l.var l.annot, maxVarSucc_irmLitBasePForm_le hvar_lt⟩

/-- `maxVarSucc` bound for `conClausePForm` when clause is well-formed and `PolicyValid`. -/
theorem maxVarSucc_conClausePForm_le {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P : PolicyVars} (hge : pcnfVarBound Φ ≤ base) (hp : PolicyValid Φ base defs P)
    {c : IRMClause} (hc : irmClauseWF Φ.qprefix c = true) :
    (conClausePForm Φ P c).maxVarSucc ≤ base + defs.length := by
  refine maxVarSucc_wrapOr_le fun f hf => ?_
  rcases List.mem_map.mp hf with ⟨l, hl_mem, rfl⟩
  have hwf := List.all_eq_true.mp hc l hl_mem
  have hex := (Bool.and_eq_true_iff.mp hwf).1
  exact maxVarSucc_conLitPForm_le hge hp hex

/-- `maxVarSucc` bound for `polGuardAt`. -/
theorem maxVarSucc_polGuardAt_le {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P : PolicyVars} (hge : pcnfVarBound Φ ≤ base) (hp : PolicyValid Φ base defs P)
    {u i : Nat} (hi : i < (univVarsAsc Φ).length)
    (hu : (let us := univVarsAsc Φ; us[i] = u)) :
    (polGuardAt P i u).maxVarSucc ≤ base + defs.length := by
  have hu_q : quantOf Φ.qprefix u = some .univ :=
    mem_univVarsAsc_iff.mp (hu ▸ List.getElem_mem hi)
  have hu_lt : u < base + defs.length := by
    have hlt := lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu_q)
    omega
  have hs := hp.setVars_lt i hi
  have hv := hp.valVars_lt i hi
  simp only [polGuardAt, PForm.maxVarSucc, maxVarSucc_iff, Nat.max_le]
  exact ⟨by omega, ⟨by omega, by omega⟩⟩

/-- `maxVarSucc` bound for `polConj Φ P`. -/
theorem maxVarSucc_polConj_le {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P : PolicyVars} (hge : pcnfVarBound Φ ≤ base) (hp : PolicyValid Φ base defs P) :
    (polConj Φ P).maxVarSucc ≤ base + defs.length := by
  refine maxVarSucc_wrapAnd_le fun f hf => ?_
  rcases List.mem_map.mp hf with ⟨⟨u, i⟩, hmem, rfl⟩
  obtain ⟨hi, hu⟩ := mem_zipIdx_iff.mp hmem
  exact maxVarSucc_polGuardAt_le hge hp hi hu

/-- Length of `annoPrefixList` is bounded by `(univVarsAsc Φ).length`. -/
theorem annoPrefixList_length_le (Φ : PCNF) (x : Nat) (P : PolicyVars)
    (τ : List (Nat × LDPol)) :
    (annoPrefixList Φ x P τ).length ≤ (univVarsAsc Φ).length := by
  dsimp only [annoPrefixList]
  have h1 := List.length_filterMap_le (l := (univVarsAsc Φ).zipIdx)
    (f := fun p => if levelOf Φ.qprefix p.1 < levelOf Φ.qprefix x then
      some (annoVarPForm (P.setAt p.2) (P.valAt p.2) (irmLookup τ p.1)) else none)
  simpa [List.length_zipIdx] using h1

/-- `formSize` bound for `annoPForm`. -/
theorem formSize_annoPForm_le (Φ : PCNF) (x : Nat) (P : PolicyVars)
    (τ : List (Nat × LDPol)) :
    (annoPForm Φ x P τ).formSize ≤ (univVarsAsc Φ).length * 14 + 3 := by
  have h1 : ∀ f ∈ annoPrefixList Φ x P τ, f.formSize ≤ 9 := by
    intro f hf
    dsimp only [annoPrefixList] at hf
    rcases List.mem_filterMap.mp hf with ⟨⟨u, i⟩, _, hf_eq⟩
    by_cases hlt : levelOf Φ.qprefix u < levelOf Φ.qprefix x
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hf_eq
      subst hf_eq; exact formSize_annoVarPForm_le _ _ _
    · simp only [hlt, ↓reduceIte] at hf_eq; cases hf_eq
  have h2 := formSize_wrapAnd_le h1
  have hlen := annoPrefixList_length_le Φ x P τ
  calc (annoPForm Φ x P τ).formSize
      ≤ (annoPrefixList Φ x P τ).length * (9 + 5) + 3 := h2
    _ ≤ (univVarsAsc Φ).length * 14 + 3 := by nlinarith

/-- `formSize` bound for `conLitPForm`. -/
theorem formSize_conLitPForm_le (Φ : PCNF) (P : PolicyVars) (l : IRMLit) :
    (conLitPForm Φ P l).formSize ≤ (univVarsAsc Φ).length * 14 + 11 := by
  have h1 := formSize_annoPForm_le Φ l.var P l.annot
  have h2 : (irmLitBasePForm l).formSize ≤ 3 := by
    cases hs : l.sign <;> simp [irmLitBasePForm, hs, PForm.neg, PForm.formSize]
  simp only [conLitPForm, formSize_and]
  omega

/-- `formSize` bound for `conClausePForm`. -/
theorem formSize_conClausePForm_le (Φ : PCNF) (P : PolicyVars) (c : IRMClause) :
    (conClausePForm Φ P c).formSize ≤ c.length * ((univVarsAsc Φ).length * 14 + 14) + 1 := by
  have h1 := formSize_wrapOr_le (K := (univVarsAsc Φ).length * 14 + 11)
    (fs := c.map (conLitPForm Φ P)) fun f hf => by
      rcases List.mem_map.mp hf with ⟨l, _, rfl⟩
      exact formSize_conLitPForm_le Φ P l
  rw [List.length_map] at h1
  have h2 : c.length * ((univVarsAsc Φ).length * 14 + 11 + 3) + 1 =
      c.length * ((univVarsAsc Φ).length * 14 + 14) + 1 := by ring_nf
  rw [h2] at h1
  exact h1

/-- `formSize` of `polGuardAt` is `13`. -/
theorem formSize_polGuardAt (P : PolicyVars) (i u : Nat) :
    (polGuardAt P i u).formSize = 13 := by
  dsimp only [polGuardAt]
  rw [PForm.formSize, formSize_iff]
  simp [PForm.formSize]

/-- `formSize` bound for `polConj Φ P`. -/
theorem formSize_polConj_le (Φ : PCNF) (P : PolicyVars) :
    (polConj Φ P).formSize ≤ (univVarsAsc Φ).length * 18 + 3 := by
  have h1 := formSize_wrapAnd_le (K := 13) (fs := polGuards Φ P) fun f hf => by
    rcases List.mem_map.mp hf with ⟨⟨u, i⟩, _, rfl⟩
    rw [formSize_polGuardAt]
  dsimp only [polGuards] at h1
  rw [List.length_map, List.length_zipIdx] at h1
  exact h1

/-! ## Bounded-Tree Hilbert Schema Combinators (`schemaMaxTree`) -/

private def v0 : PForm := PForm.var 0
private def v1 : PForm := PForm.var 1
private def v2 : PForm := PForm.var 2
private def v3 : PForm := PForm.var 3

private theorem ded_cons_le {Γ : List PForm} (A : PForm) {B : PForm} {M : Nat}
    {d : FDeriv (A :: Γ) B} (hd : d.treeSize ≤ M) :
    (fDeriv_deduction_cons A d).treeSize ≤ 64 * (A.formSize + 1) * M := by
  have h := fDeriv_deduction_cons_treeSize_le A d
  exact Nat.le_trans h (Nat.mul_le_mul_left _ hd)

private theorem schemaImpRefl_ex :
    ∃ d : FDeriv [] (v0.imp v0), d.treeSize ≤ schemaMaxTree :=
  ⟨fDeriv_id [] v0, Nat.le_trans (fDeriv_id_treeSize_le [] v0)
    (by simp [v0, PForm.formSize, schemaMaxTree])⟩

private theorem schemaImpTrans_ex :
    ∃ d : FDeriv [] ((v0.imp v1).imp ((v1.imp v2).imp (v0.imp v2))),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [v1.imp v2, v0.imp v1]
  let d0 : FDeriv (v0 :: Γ) v2 :=
    .mp (.hyp _ (v1.imp v2) (by simp [Γ]))
      (.mp (.hyp _ (v0.imp v1) (by simp [Γ])) (.hyp _ v0 (by simp)))
  have h0 : d0.treeSize ≤ 100 := by
    simp [d0, v0, v1, v2, PForm.formSize, FDeriv.treeSize]
  have h1 := ded_cons_le v0 h0
  have h2 := ded_cons_le (v1.imp v2) h1
  have h3 := ded_cons_le (v0.imp v1) h2
  exact ⟨fDeriv_deduction_cons (v0.imp v1)
    (fDeriv_deduction_cons (v1.imp v2) (fDeriv_deduction_cons v0 d0)),
    Nat.le_trans h3 (by simp [v0, v1, v2, PForm.formSize, schemaMaxTree])⟩

private theorem schemaImpConst_ex :
    ∃ d : FDeriv [] (v1.imp (v0.imp v1)), d.treeSize ≤ schemaMaxTree := by
  refine ⟨.axK [] v1 v0, ?_⟩
  simp [v0, v1, PForm.formSize, FDeriv.treeSize, schemaMaxTree]

private theorem schemaBotImp_ex :
    ∃ d : FDeriv [] (PForm.bot.imp v0), d.treeSize ≤ schemaMaxTree :=
  ⟨fDeriv_efq [] v0, Nat.le_trans (fDeriv_efq_treeSize_le [] v0)
    (by simp [v0, PForm.formSize, schemaMaxTree])⟩

private theorem schemaImpTop_ex :
    ∃ d : FDeriv [] (v0.imp PForm.top), d.treeSize ≤ schemaMaxTree := by
  refine ⟨.mp (.axK [] PForm.top v0) (fDeriv_id [] PForm.bot), ?_⟩
  have hid := fDeriv_id_treeSize_le [] PForm.bot
  have h : (FDeriv.mp (FDeriv.axK [] PForm.top v0) (fDeriv_id [] PForm.bot)).treeSize =
      (FDeriv.axK [] PForm.top v0).treeSize + (fDeriv_id [] PForm.bot).treeSize +
        (v0.imp PForm.top).formSize := rfl
  rw [h]
  simp only [v0, PForm.top, PForm.formSize, FDeriv.treeSize, schemaMaxTree] at hid ⊢
  omega

private theorem schemaMpUnder_ex :
    ∃ d : FDeriv [] ((v0.imp (v1.imp v2)).imp ((v0.imp v1).imp (v0.imp v2))),
      d.treeSize ≤ schemaMaxTree := by
  refine ⟨.axS [] v0 v1 v2, ?_⟩
  simp [v0, v1, v2, PForm.formSize, FDeriv.treeSize, schemaMaxTree]

private theorem schemaAndIntro_ex :
    ∃ d : FDeriv [] (v0.imp (v1.imp (v0.and v1))), d.treeSize ≤ schemaMaxTree := by
  let d0 : FDeriv [(v0.imp v1.neg), v1, v0] PForm.bot :=
    .mp (.mp (.hyp _ (v0.imp v1.neg) (by simp)) (.hyp _ v0 (by simp))) (.hyp _ v1 (by simp))
  have h0 : d0.treeSize ≤ 100 := by
    simp [d0, v0, v1, PForm.formSize, FDeriv.treeSize]
  have h1 := ded_cons_le (v0.imp v1.neg) h0
  have h2 := ded_cons_le v1 h1
  have h3 := ded_cons_le v0 h2
  exact ⟨fDeriv_deduction_cons v0
    (fDeriv_deduction_cons v1 (fDeriv_deduction_cons (v0.imp v1.neg) d0)),
    Nat.le_trans h3 (by simp [v0, v1, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaAndLeft_ex :
    ∃ d : FDeriv [] ((v0.and v1).imp v0), d.treeSize ≤ schemaMaxTree := by
  have hid := fDeriv_efq_treeSize_le [v0, v0.neg, v0.and v1] v1.neg
  let dsub : FDeriv [v0, v0.neg, v0.and v1] v1.neg :=
    .mp (fDeriv_efq _ v1.neg) (.mp (.hyp _ v0.neg (by simp)) (.hyp _ v0 (by simp)))
  have hsub : dsub.treeSize ≤ 300 := by
    have heq : dsub.treeSize = (fDeriv_efq [v0, v0.neg, v0.and v1] v1.neg).treeSize +
        ((FDeriv.hyp [v0, v0.neg, v0.and v1] v0.neg (by simp)).treeSize +
          (FDeriv.hyp [v0, v0.neg, v0.and v1] v0 (by simp)).treeSize + PForm.bot.formSize) +
        v1.neg.formSize := rfl
    simp only [v0, v1, PForm.neg, PForm.formSize, FDeriv.treeSize] at hid heq ⊢
    omega
  have hsub_imp := ded_cons_le v0 hsub
  let dbot : FDeriv [v0.neg, v0.and v1] PForm.bot :=
    .mp (.hyp _ (v0.imp v1.neg).neg (by simp [PForm.and])) (fDeriv_deduction_cons v0 dsub)
  have hbot : dbot.treeSize ≤ 10 ^ 6 := by
    have heq : dbot.treeSize = (v0.imp v1.neg).neg.formSize +
        (fDeriv_deduction_cons v0 dsub).treeSize + PForm.bot.formSize := rfl
    simp only [v0, v1, PForm.neg, PForm.formSize] at hsub_imp heq ⊢
    omega
  have hnn := ded_cons_le v0.neg hbot
  let dfin : FDeriv [v0.and v1] v0 :=
    .mp (.axDN _ v0) (fDeriv_deduction_cons v0.neg dbot)
  have hfin : dfin.treeSize ≤ 10 ^ 10 := by
    have heq : dfin.treeSize = (((v0.imp PForm.bot).imp PForm.bot).imp v0).formSize +
        (fDeriv_deduction_cons v0.neg dbot).treeSize + v0.formSize := rfl
    simp only [v0, PForm.neg, PForm.formSize] at hnn heq ⊢
    omega
  have htot := ded_cons_le (v0.and v1) hfin
  exact ⟨fDeriv_deduction_cons (v0.and v1) dfin,
    Nat.le_trans htot (by simp [v0, v1, PForm.and, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaAndRight_ex :
    ∃ d : FDeriv [] ((v0.and v1).imp v1), d.treeSize ≤ schemaMaxTree := by
  let d0 : FDeriv [v1.neg, v0.and v1] PForm.bot :=
    .mp (.hyp _ (v0.imp v1.neg).neg (by simp [PForm.and]))
      (.mp (.axK _ v1.neg v0) (.hyp _ v1.neg (by simp)))
  have h0 : d0.treeSize ≤ 200 := by
    simp [d0, v0, v1, PForm.neg, PForm.formSize, FDeriv.treeSize]
  have h1 := ded_cons_le v1.neg h0
  let dfin : FDeriv [v0.and v1] v1 :=
    .mp (.axDN _ v1) (fDeriv_deduction_cons v1.neg d0)
  have hfin : dfin.treeSize ≤ 10 ^ 6 := by
    have heq : dfin.treeSize = (((v1.imp PForm.bot).imp PForm.bot).imp v1).formSize +
        (fDeriv_deduction_cons v1.neg d0).treeSize + v1.formSize := rfl
    simp only [v1, PForm.neg, PForm.formSize] at h1 heq ⊢
    omega
  have htot := ded_cons_le (v0.and v1) hfin
  exact ⟨fDeriv_deduction_cons (v0.and v1) dfin,
    Nat.le_trans htot (by simp [v0, v1, PForm.and, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaAndIntroUnder_ex :
    ∃ d : FDeriv [] ((v0.imp v1).imp ((v0.imp v2).imp (v0.imp (v1.and v2)))),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [v0, v0.imp v2, v0.imp v1]
  let dbot : FDeriv ((v1.imp v2.neg) :: Γ) PForm.bot :=
    .mp (.mp (.hyp _ (v1.imp v2.neg) (by simp))
      (.mp (.hyp _ (v0.imp v1) (by simp [Γ])) (.hyp _ v0 (by simp [Γ]))))
      (.mp (.hyp _ (v0.imp v2) (by simp [Γ])) (.hyp _ v0 (by simp [Γ])))
  have hbot : dbot.treeSize ≤ 200 := by
    simp [dbot, v0, v1, v2, PForm.formSize, FDeriv.treeSize]
  have h1 := ded_cons_le (v1.imp v2.neg) hbot
  have h2 := ded_cons_le v0 h1
  have h3 := ded_cons_le (v0.imp v2) h2
  have h4 := ded_cons_le (v0.imp v1) h3
  exact ⟨fDeriv_deduction_cons (v0.imp v1)
    (fDeriv_deduction_cons (v0.imp v2)
      (fDeriv_deduction_cons v0 (fDeriv_deduction_cons (v1.imp v2.neg) dbot))),
    Nat.le_trans h4 (by simp [v0, v1, v2, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaOrInlUnder_ex :
    ∃ d : FDeriv [] ((v0.imp v1).imp (v0.imp (v1.or v2))),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [v1.neg, v0, v0.imp v1]
  let d2 : FDeriv Γ v2 :=
    .mp (fDeriv_efq _ v2)
      (.mp (.hyp _ v1.neg (by simp [Γ]))
        (.mp (.hyp _ (v0.imp v1) (by simp [Γ])) (.hyp _ v0 (by simp [Γ]))))
  have hefq := fDeriv_efq_treeSize_le Γ v2
  have h2 : d2.treeSize ≤ 300 := by
    have heq : d2.treeSize = (fDeriv_efq Γ v2).treeSize +
        ((FDeriv.hyp Γ v1.neg (by simp [Γ])).treeSize +
          ((FDeriv.hyp Γ (v0.imp v1) (by simp [Γ])).treeSize +
            (FDeriv.hyp Γ v0 (by simp [Γ])).treeSize + v1.formSize) + PForm.bot.formSize) +
        v2.formSize := rfl
    simp only [v0, v1, v2, PForm.neg, PForm.formSize, FDeriv.treeSize] at hefq heq ⊢
    omega
  have ha := ded_cons_le v1.neg h2
  have hb := ded_cons_le v0 ha
  have hc := ded_cons_le (v0.imp v1) hb
  exact ⟨fDeriv_deduction_cons (v0.imp v1)
    (fDeriv_deduction_cons v0 (fDeriv_deduction_cons v1.neg d2)),
    Nat.le_trans hc (by simp [v0, v1, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaOrInrUnder_ex :
    ∃ d : FDeriv [] ((v0.imp v2).imp (v0.imp (v1.or v2))),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [v1.neg, v0, v0.imp v2]
  let d2 : FDeriv Γ v2 :=
    .mp (.hyp _ (v0.imp v2) (by simp [Γ])) (.hyp _ v0 (by simp [Γ]))
  have h2 : d2.treeSize ≤ 100 := by
    simp [d2, v0, v2, PForm.formSize, FDeriv.treeSize]
  have ha := ded_cons_le v1.neg h2
  have hb := ded_cons_le v0 ha
  have hc := ded_cons_le (v0.imp v2) hb
  exact ⟨fDeriv_deduction_cons (v0.imp v2)
    (fDeriv_deduction_cons v0 (fDeriv_deduction_cons v1.neg d2)),
    Nat.le_trans hc (by simp [v0, v1, v2, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaOrElim_ex :
    ∃ d : FDeriv [] ((v0.imp v2).imp ((v1.imp v2).imp ((v0.or v1).imp v2))),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [v2.neg, v0.or v1, v1.imp v2, v0.imp v2]
  let dnot0 : FDeriv (v0 :: Γ) PForm.bot :=
    .mp (.hyp _ v2.neg (by simp [Γ])) (.mp (.hyp _ (v0.imp v2) (by simp [Γ])) (.hyp _ v0 (by simp)))
  have hnot0 : dnot0.treeSize ≤ 100 := by
    simp [dnot0, v0, v2, PForm.formSize, FDeriv.treeSize]
  have hn0 := ded_cons_le v0 hnot0
  let d1 : FDeriv Γ v1 :=
    .mp (.hyp _ (v0.neg.imp v1) (by simp [Γ, PForm.or])) (fDeriv_deduction_cons v0 dnot0)
  have h1 : d1.treeSize ≤ 10 ^ 5 := by
    have heq : d1.treeSize = (v0.neg.imp v1).formSize +
        (fDeriv_deduction_cons v0 dnot0).treeSize + v1.formSize := rfl
    simp only [v0, v1, PForm.neg, PForm.formSize] at hn0 heq ⊢
    omega
  let dbot : FDeriv Γ PForm.bot :=
    .mp (.hyp _ v2.neg (by simp [Γ])) (.mp (.hyp _ (v1.imp v2) (by simp [Γ])) d1)
  have hbot : dbot.treeSize ≤ 2 * 10 ^ 5 := by
    have heq : dbot.treeSize = v2.neg.formSize +
        ((v1.imp v2).formSize + d1.treeSize + v2.formSize) + PForm.bot.formSize := rfl
    simp only [v1, v2, PForm.neg, PForm.formSize] at h1 heq ⊢
    omega
  have hnn := ded_cons_le v2.neg hbot
  let d2 : FDeriv [v0.or v1, v1.imp v2, v0.imp v2] v2 :=
    .mp (.axDN _ v2) (fDeriv_deduction_cons v2.neg dbot)
  have hd2 : d2.treeSize ≤ 10 ^ 9 := by
    have heq : d2.treeSize = (((v2.imp PForm.bot).imp PForm.bot).imp v2).formSize +
        (fDeriv_deduction_cons v2.neg dbot).treeSize + v2.formSize := rfl
    simp only [v2, PForm.neg, PForm.formSize] at hnn heq ⊢
    omega
  have ha := ded_cons_le (v0.or v1) hd2
  have hb := ded_cons_le (v1.imp v2) ha
  have hc := ded_cons_le (v0.imp v2) hb
  exact ⟨fDeriv_deduction_cons (v0.imp v2)
    (fDeriv_deduction_cons (v1.imp v2) (fDeriv_deduction_cons (v0.or v1) d2)),
    Nat.le_trans hc (by simp [v0, v1, v2, PForm.or, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaCaseSplit_ex :
    ∃ d : FDeriv [] ((v0.imp v1).imp ((v0.neg.imp v1).imp v1)),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [v1.neg, v0.neg.imp v1, v0.imp v1]
  let dnot0 : FDeriv (v0 :: Γ) PForm.bot :=
    .mp (.hyp _ v1.neg (by simp [Γ])) (.mp (.hyp _ (v0.imp v1) (by simp [Γ])) (.hyp _ v0 (by simp)))
  have hnot0 : dnot0.treeSize ≤ 100 := by
    simp [dnot0, v0, v1, PForm.formSize, FDeriv.treeSize]
  have hn0 := ded_cons_le v0 hnot0
  let dbot : FDeriv Γ PForm.bot :=
    .mp (.hyp _ v1.neg (by simp [Γ]))
      (.mp (.hyp _ (v0.neg.imp v1) (by simp [Γ])) (fDeriv_deduction_cons v0 dnot0))
  have hbot : dbot.treeSize ≤ 10 ^ 5 := by
    have heq : dbot.treeSize = v1.neg.formSize +
        ((v0.neg.imp v1).formSize + (fDeriv_deduction_cons v0 dnot0).treeSize + v1.formSize) +
        PForm.bot.formSize := rfl
    simp only [v0, v1, PForm.neg, PForm.formSize] at hn0 heq ⊢
    omega
  have hnn := ded_cons_le v1.neg hbot
  let d1 : FDeriv [v0.neg.imp v1, v0.imp v1] v1 :=
    .mp (.axDN _ v1) (fDeriv_deduction_cons v1.neg dbot)
  have hd1 : d1.treeSize ≤ 10 ^ 9 := by
    have heq : d1.treeSize = (((v1.imp PForm.bot).imp PForm.bot).imp v1).formSize +
        (fDeriv_deduction_cons v1.neg dbot).treeSize + v1.formSize := rfl
    simp only [v1, PForm.neg, PForm.formSize] at hnn heq ⊢
    omega
  have ha := ded_cons_le (v0.neg.imp v1) hd1
  have hb := ded_cons_le (v0.imp v1) ha
  exact ⟨fDeriv_deduction_cons (v0.imp v1) (fDeriv_deduction_cons (v0.neg.imp v1) d1),
    Nat.le_trans hb (by simp [v0, v1, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaExFalso_ex :
    ∃ d : FDeriv [] (v0.imp (v0.neg.imp v1)), d.treeSize ≤ schemaMaxTree := by
  let d1 : FDeriv [v0.neg, v0] v1 :=
    .mp (fDeriv_efq _ v1) (.mp (.hyp _ v0.neg (by simp)) (.hyp _ v0 (by simp)))
  have hefq := fDeriv_efq_treeSize_le [v0.neg, v0] v1
  have h1 : d1.treeSize ≤ 200 := by
    have heq : d1.treeSize = (fDeriv_efq [v0.neg, v0] v1).treeSize +
        ((v0.neg).formSize + v0.formSize + PForm.bot.formSize) + v1.formSize := rfl
    simp only [v0, v1, PForm.neg, PForm.formSize] at hefq heq ⊢
    omega
  have ha := ded_cons_le v0.neg h1
  have hb := ded_cons_le v0 ha
  exact ⟨fDeriv_deduction_cons v0 (fDeriv_deduction_cons v0.neg d1),
    Nat.le_trans hb (by simp [v0, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaAndCurryRev_ex :
    ∃ d : FDeriv [] (((v0.and v1).imp v2).imp (v1.imp (v0.imp v2))),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [v0, v1, (v0.and v1).imp v2]
  let dbot : FDeriv ((v0.imp v1.neg) :: Γ) PForm.bot :=
    .mp (.mp (.hyp _ (v0.imp v1.neg) (by simp)) (.hyp _ v0 (by simp [Γ])))
      (.hyp _ v1 (by simp [Γ]))
  have hbot : dbot.treeSize ≤ 200 := by
    simp [dbot, v0, v1, PForm.formSize, FDeriv.treeSize]
  have h0 := ded_cons_le (v0.imp v1.neg) hbot
  let d2 : FDeriv Γ v2 :=
    .mp (.hyp _ ((v0.and v1).imp v2) (by simp [Γ])) (fDeriv_deduction_cons (v0.imp v1.neg) dbot)
  have hd2 : d2.treeSize ≤ 10 ^ 6 := by
    have heq : d2.treeSize = ((v0.and v1).imp v2).formSize +
        (fDeriv_deduction_cons (v0.imp v1.neg) dbot).treeSize + v2.formSize := rfl
    simp only [v0, v1, v2, PForm.and, PForm.neg, PForm.formSize] at h0 heq ⊢
    omega
  have ha := ded_cons_le v0 hd2
  have hb := ded_cons_le v1 ha
  have hc := ded_cons_le ((v0.and v1).imp v2) hb
  exact ⟨fDeriv_deduction_cons ((v0.and v1).imp v2)
    (fDeriv_deduction_cons v1 (fDeriv_deduction_cons v0 d2)),
    Nat.le_trans hc (by simp [v0, v1, v2, PForm.and, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaIffMp_ex :
    ∃ d : FDeriv [] ((v0.iff v1).imp (v0.imp v1)), d.treeSize ≤ schemaMaxTree := by
  let A := v0.imp v1
  let B := v1.imp v0
  have hid := fDeriv_efq_treeSize_le [A, A.neg, A.and B] B.neg
  let dsub : FDeriv [A, A.neg, A.and B] B.neg :=
    .mp (fDeriv_efq _ B.neg) (.mp (.hyp _ A.neg (by simp)) (.hyp _ A (by simp)))
  have hsub : dsub.treeSize ≤ 500 := by
    have heq : dsub.treeSize = (fDeriv_efq [A, A.neg, A.and B] B.neg).treeSize +
        ((FDeriv.hyp [A, A.neg, A.and B] A.neg (by simp)).treeSize +
          (FDeriv.hyp [A, A.neg, A.and B] A (by simp)).treeSize + PForm.bot.formSize) +
        B.neg.formSize := rfl
    simp only [A, B, v0, v1, PForm.neg, PForm.formSize, FDeriv.treeSize] at hid heq ⊢
    omega
  have hsub_imp := ded_cons_le A hsub
  let dbot : FDeriv [A.neg, A.and B] PForm.bot :=
    .mp (.hyp _ (A.imp B.neg).neg (by simp [PForm.and])) (fDeriv_deduction_cons A dsub)
  have hbot : dbot.treeSize ≤ 10 ^ 6 := by
    have heq : dbot.treeSize = (A.imp B.neg).neg.formSize +
        (fDeriv_deduction_cons A dsub).treeSize + PForm.bot.formSize := rfl
    simp only [A, B, v0, v1, PForm.neg, PForm.formSize] at hsub_imp heq ⊢
    omega
  have hnn := ded_cons_le A.neg hbot
  let dfin : FDeriv [A.and B] A :=
    .mp (.axDN _ A) (fDeriv_deduction_cons A.neg dbot)
  have hfin : dfin.treeSize ≤ 10 ^ 10 := by
    have heq : dfin.treeSize = (((A.imp PForm.bot).imp PForm.bot).imp A).formSize +
        (fDeriv_deduction_cons A.neg dbot).treeSize + A.formSize := rfl
    simp only [A, v0, v1, PForm.neg, PForm.formSize] at hnn heq ⊢
    omega
  have htot := ded_cons_le (A.and B) hfin
  exact ⟨fDeriv_deduction_cons (A.and B) dfin,
    Nat.le_trans htot (by simp [A, B, v0, v1, PForm.and, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaIffMpr_ex :
    ∃ d : FDeriv [] ((v0.iff v1).imp (v1.imp v0)), d.treeSize ≤ schemaMaxTree := by
  let A := v0.imp v1
  let B := v1.imp v0
  let d0 : FDeriv [B.neg, A.and B] PForm.bot :=
    .mp (.hyp _ (A.imp B.neg).neg (by simp [PForm.and]))
      (.mp (.axK _ B.neg A) (.hyp _ B.neg (by simp)))
  have h0 : d0.treeSize ≤ 300 := by
    simp [d0, A, B, v0, v1, PForm.neg, PForm.formSize, FDeriv.treeSize]
  have h1 := ded_cons_le B.neg h0
  let dfin : FDeriv [A.and B] B :=
    .mp (.axDN _ B) (fDeriv_deduction_cons B.neg d0)
  have hfin : dfin.treeSize ≤ 10 ^ 7 := by
    have heq : dfin.treeSize = (((B.imp PForm.bot).imp PForm.bot).imp B).formSize +
        (fDeriv_deduction_cons B.neg d0).treeSize + B.formSize := rfl
    simp only [B, v0, v1, PForm.neg, PForm.formSize] at h1 heq ⊢
    omega
  have htot := ded_cons_le (A.and B) hfin
  exact ⟨fDeriv_deduction_cons (A.and B) dfin,
    Nat.le_trans htot (by simp [A, B, v0, v1, PForm.and, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaIffIntro_ex :
    ∃ d : FDeriv [] ((v0.imp v1).imp ((v1.imp v0).imp (v0.iff v1))),
      d.treeSize ≤ schemaMaxTree := by
  let A := v0.imp v1
  let B := v1.imp v0
  let d0 : FDeriv [(A.imp B.neg), B, A] PForm.bot :=
    .mp (.mp (.hyp _ (A.imp B.neg) (by simp)) (.hyp _ A (by simp))) (.hyp _ B (by simp))
  have h0 : d0.treeSize ≤ 200 := by
    simp [d0, A, B, v0, v1, PForm.formSize, FDeriv.treeSize]
  have h1 := ded_cons_le (A.imp B.neg) h0
  have h2 := ded_cons_le B h1
  have h3 := ded_cons_le A h2
  exact ⟨fDeriv_deduction_cons A
    (fDeriv_deduction_cons B (fDeriv_deduction_cons (A.imp B.neg) d0)),
    Nat.le_trans h3 (by simp [A, B, v0, v1, PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaTop_ex' :
    ∃ d : FDeriv [] PForm.top, d.treeSize ≤ schemaMaxTree :=
  ⟨fDeriv_id [] PForm.bot, Nat.le_trans (fDeriv_id_treeSize_le [] PForm.bot)
    (by simp [PForm.formSize, schemaMaxTree])⟩

private theorem schemaDne_ex :
    ∃ d : FDeriv [] (v0.neg.neg.imp v0), d.treeSize ≤ schemaMaxTree :=
  ⟨.axDN [] v0, by simp [v0, PForm.formSize, FDeriv.treeSize, schemaMaxTree]⟩

private theorem schemaDni_ex :
    ∃ d : FDeriv [] (v0.imp v0.neg.neg), d.treeSize ≤ schemaMaxTree := by
  let d0 : FDeriv [v0.neg, v0] PForm.bot :=
    .mp (.hyp _ v0.neg (by simp)) (.hyp _ v0 (by simp))
  have h0 : d0.treeSize ≤ 100 := by
    simp [d0, v0, PForm.formSize, FDeriv.treeSize]
  have h1 := ded_cons_le v0.neg h0
  have h2 := ded_cons_le v0 h1
  exact ⟨fDeriv_deduction_cons v0 (fDeriv_deduction_cons v0.neg d0),
    Nat.le_trans h2 (by simp [v0, PForm.neg, PForm.formSize, schemaMaxTree])⟩


private theorem schemaPeelUnivGuard_aux_ex :
    ∃ d : FDeriv [v2.neg, (v0.imp (PForm.top.iff v1)).imp v2, (v0.imp (PForm.bot.iff v1)).imp v2]
      v1.neg, d.treeSize ≤ 10 ^ 12 := by
  let X := v0
  let Y := v1
  let Z := v2
  let H1 := (X.imp (PForm.bot.iff Y)).imp Z
  let H2 := (X.imp (PForm.top.iff Y)).imp Z
  let Γ : List PForm := [Z.neg, H2, H1]
  let At := PForm.top.imp Y
  let Bt := Y.imp PForm.top
  let Γty : List PForm := [Y, Z.neg, H2, H1]
  let d_ty_in : FDeriv ((At.imp Bt.neg) :: Γty) PForm.bot :=
    .mp (.mp (.hyp _ (At.imp Bt.neg) (by simp))
      (.mp (.axK _ Y PForm.top) (.hyp _ Y (by simp [Γty]))))
      (.mp (.axK _ PForm.top Y) (fDeriv_id _ PForm.bot))
  have hid' := fDeriv_id_treeSize_le ((At.imp Bt.neg) :: Γty) PForm.bot
  have h_ty_in : d_ty_in.treeSize ≤ 1000 := by
    have hsub : d_ty_in.treeSize =
        ((At.imp Bt.neg).formSize + ((Y.imp (PForm.top.imp Y)).formSize + Y.formSize + At.formSize) +
          Bt.neg.formSize) +
        ((PForm.top.imp (Y.imp PForm.top)).formSize +
          (fDeriv_id ((At.imp Bt.neg) :: Γty) PForm.bot).treeSize + Bt.formSize) +
        PForm.bot.formSize := rfl
    simp only [At, Bt, Y, v1, PForm.top, PForm.neg, PForm.formSize] at hid' hsub ⊢
    omega
  have h_ty_iff := ded_cons_le (At.imp Bt.neg) h_ty_in
  let d_ty : FDeriv Γty (PForm.top.iff Y) := fDeriv_deduction_cons (At.imp Bt.neg) d_ty_in
  let d_x_ty : FDeriv Γty (X.imp (PForm.top.iff Y)) := .mp (.axK _ (PForm.top.iff Y) X) d_ty
  have hx_ty : d_x_ty.treeSize ≤ 10 ^ 6 := by
    have heq : d_x_ty.treeSize =
        ((PForm.top.iff Y).imp (X.imp (PForm.top.iff Y))).formSize + d_ty.treeSize +
          (X.imp (PForm.top.iff Y)).formSize := rfl
    simp only [d_ty, At, Bt, X, Y, v0, v1, PForm.iff, PForm.and, PForm.top, PForm.neg, PForm.formSize]
      at h_ty_iff heq ⊢
    omega
  let d_y_bot : FDeriv (Y :: Γ) PForm.bot :=
    .mp (.hyp _ Z.neg (by simp [Γ])) (.mp (.hyp _ H2 (by simp [Γ])) d_x_ty)
  have h_y_bot : d_y_bot.treeSize ≤ 2 * 10 ^ 6 := by
    have heq : d_y_bot.treeSize = Z.neg.formSize +
        (H2.formSize + d_x_ty.treeSize + Z.formSize) + PForm.bot.formSize := rfl
    simp only [H2, X, Y, Z, v0, v1, v2, PForm.iff, PForm.and, PForm.top, PForm.neg, PForm.formSize]
      at hx_ty heq ⊢
    omega
  have h_negy := ded_cons_le Y h_y_bot
  exact ⟨fDeriv_deduction_cons Y d_y_bot,
    Nat.le_trans h_negy (by simp [Y, v1, PForm.formSize])⟩

private theorem schemaPeelUnivGuard_ex :
    ∃ d : FDeriv []
      (((v0.imp (PForm.bot.iff v1)).imp v2).imp (((v0.imp (PForm.top.iff v1)).imp v2).imp v2)),
      d.treeSize ≤ schemaMaxTree := by
  let X := v0
  let Y := v1
  let Z := v2
  let H1 := (X.imp (PForm.bot.iff Y)).imp Z
  let H2 := (X.imp (PForm.top.iff Y)).imp Z
  let Γ : List PForm := [Z.neg, H2, H1]
  obtain ⟨d_negy, h_negy⟩ := schemaPeelUnivGuard_aux_ex
  let A_bot := PForm.bot.imp Y
  let B_bot := Y.imp PForm.bot
  let d_bot_in : FDeriv ((A_bot.imp B_bot.neg) :: Γ) PForm.bot :=
    .mp (.mp (.hyp _ (A_bot.imp B_bot.neg) (by simp)) (fDeriv_efq _ Y))
      (FDeriv.weaken (fun x hx => List.mem_cons_of_mem _ hx) d_negy)
  have hefq := fDeriv_efq_treeSize_le ((A_bot.imp B_bot.neg) :: Γ) Y
  have hwk : (FDeriv.weaken (Γ := Γ) (Γ' := (A_bot.imp B_bot.neg) :: Γ)
      (fun x hx => List.mem_cons_of_mem _ hx) d_negy).treeSize = d_negy.treeSize :=
    FDeriv.treeSize_weaken _ d_negy
  have h_bot_in : d_bot_in.treeSize ≤ 2 * 10 ^ 12 := by
    have heq : d_bot_in.treeSize =
        ((A_bot.imp B_bot.neg).formSize + (fDeriv_efq ((A_bot.imp B_bot.neg) :: Γ) Y).treeSize +
          B_bot.neg.formSize) +
        (FDeriv.weaken (fun x hx => List.mem_cons_of_mem _ hx) d_negy).treeSize +
        PForm.bot.formSize := rfl
    rw [hwk] at heq
    simp only [A_bot, B_bot, Y, v1, PForm.neg, PForm.formSize] at hefq h_negy heq ⊢
    omega
  have h_bot_iff := ded_cons_le (A_bot.imp B_bot.neg) h_bot_in
  let d_xb_iff : FDeriv Γ (PForm.bot.iff Y) := fDeriv_deduction_cons (A_bot.imp B_bot.neg) d_bot_in
  let d_x_bot : FDeriv Γ (X.imp (PForm.bot.iff Y)) := .mp (.axK _ (PForm.bot.iff Y) X) d_xb_iff
  have hx_bot : d_x_bot.treeSize ≤ 10 ^ 16 := by
    have heq : d_x_bot.treeSize =
        ((PForm.bot.iff Y).imp (X.imp (PForm.bot.iff Y))).formSize + d_xb_iff.treeSize +
          (X.imp (PForm.bot.iff Y)).formSize := rfl
    simp only [d_xb_iff, A_bot, B_bot, X, Y, v0, v1, PForm.iff, PForm.and, PForm.neg, PForm.formSize]
      at h_bot_iff heq ⊢
    omega
  let d_zbot : FDeriv Γ PForm.bot :=
    .mp (.hyp _ Z.neg (by simp [Γ])) (.mp (.hyp _ H1 (by simp [Γ])) d_x_bot)
  have h_zbot : d_zbot.treeSize ≤ 2 * 10 ^ 16 := by
    have heq : d_zbot.treeSize = Z.neg.formSize + (H1.formSize + d_x_bot.treeSize + Z.formSize) +
        PForm.bot.formSize := rfl
    simp only [H1, X, Y, Z, v0, v1, v2, PForm.iff, PForm.and, PForm.neg, PForm.formSize]
      at hx_bot heq ⊢
    omega
  have h_nnz := ded_cons_le Z.neg h_zbot
  let d_z : FDeriv [H2, H1] Z := .mp (.axDN _ Z) (fDeriv_deduction_cons Z.neg d_zbot)
  have h_z : d_z.treeSize ≤ 10 ^ 20 := by
    have heq : d_z.treeSize = (((Z.imp PForm.bot).imp PForm.bot).imp Z).formSize +
        (fDeriv_deduction_cons Z.neg d_zbot).treeSize + Z.formSize := rfl
    simp only [Z, v2, PForm.neg, PForm.formSize] at h_nnz heq ⊢
    omega
  have h_h2 := ded_cons_le H2 h_z
  have h_h1 := ded_cons_le H1 h_h2
  exact ⟨fDeriv_deduction_cons H1 (fDeriv_deduction_cons H2 d_z),
    Nat.le_trans h_h1 (by simp [H1, H2, X, Y, Z, v0, v1, v2, PForm.iff, PForm.and, PForm.top,
      PForm.neg, PForm.formSize, schemaMaxTree])⟩

private theorem schemaNotImp_ex :
    ∃ d : FDeriv [] (v0.neg.imp (v0.imp v1)), d.treeSize ≤ schemaMaxTree := by
  let d0 : FDeriv [v0, v0.neg] v1 :=
    .mp (fDeriv_efq _ v1) (.mp (.hyp _ v0.neg (by simp)) (.hyp _ v0 (by simp)))
  have hefq := fDeriv_efq_treeSize_le [v0, v0.neg] v1
  have h0 : d0.treeSize ≤ 200 := by
    have heq : d0.treeSize = (fDeriv_efq [v0, v0.neg] v1).treeSize +
        (v0.neg.formSize + v0.formSize + PForm.bot.formSize) + v1.formSize := rfl
    simp only [v0, v1, PForm.neg, PForm.formSize] at hefq heq ⊢
    omega
  have ha := ded_cons_le v0 h0
  have hb := ded_cons_le v0.neg ha
  exact ⟨fDeriv_deduction_cons v0.neg (fDeriv_deduction_cons v0 d0),
    Nat.le_trans hb (by simp [v0, PForm.neg, PForm.formSize, schemaMaxTree])⟩

/-! ### Reusable `QEFDerives` Combinators (`schemaMaxTree`) -/

private theorem sch_mul_le {a b : Nat} (h : a ≤ b) : schemaMaxTree * a ≤ schemaMaxTree * b :=
  Nat.mul_le_mul_left _ h

private theorem sch_k_le {k1 k2 : Nat} (a b : Nat) (hk : k1 ≤ k2) (hab : a ≤ b) :
    k1 * (schemaMaxTree * a) ≤ k2 * (schemaMaxTree * b) :=
  Nat.mul_le_mul hk (Nat.mul_le_mul_left _ hab)

private theorem sch_add2_le {k1 k2 M1 M2 M : Nat} (h1 : M1 ≤ M) (h2 : M2 ≤ M) :
    k1 * (schemaMaxTree * M1) + k2 * (schemaMaxTree * M2) ≤ (k1 + k2) * (schemaMaxTree * M) := by
  have p1 := Nat.mul_le_mul_left k1 (Nat.mul_le_mul_left schemaMaxTree h1)
  have p2 := Nat.mul_le_mul_left k2 (Nat.mul_le_mul_left schemaMaxTree h2)
  rw [Nat.add_mul]
  exact Nat.add_le_add p1 p2

private theorem qef_cost_step_le {n c C k1 k2 M1 M2 : Nat}
    (hc : c ≤ C) (hk : k1 ≤ k2) (hm : M1 ≤ M2) :
    n * (c + k1 * (schemaMaxTree * M1)) + (c + k1 * (schemaMaxTree * M1)) ≤
      (n + 1) * (C + k2 * (schemaMaxTree * M2)) := by
  have hs := sch_k_le M1 M2 hk hm
  have h1 : c + k1 * (schemaMaxTree * M1) ≤ C + k2 * (schemaMaxTree * M2) := Nat.add_le_add hc hs
  calc n * (c + k1 * (schemaMaxTree * M1)) + (c + k1 * (schemaMaxTree * M1))
      = (n + 1) * (c + k1 * (schemaMaxTree * M1)) := by ring
    _ ≤ (n + 1) * (C + k2 * (schemaMaxTree * M2)) := Nat.mul_le_mul_left _ h1

private def mkSub4 (a b c d : PForm) : Nat → PForm
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | n => PForm.var n

private theorem mkSub4_formSize {a b c d : PForm} {M : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hc : c.formSize ≤ M) (hd : d.formSize ≤ M)
    (hM : 1 ≤ M) : ∀ v, (mkSub4 a b c d v).formSize ≤ M := by
  intro v
  rcases v with _ | _ | _ | _ | v
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · simpa [mkSub4, PForm.formSize] using hM

private theorem mkSub4_maxVarSucc {a b c d : PForm} {N : Nat}
    (ha : a.maxVarSucc ≤ N) (hb : b.maxVarSucc ≤ N) (hc : c.maxVarSucc ≤ N)
    (hd : d.maxVarSucc ≤ N) :
    ∀ v, v < 4 → (mkSub4 a b c d v).maxVarSucc ≤ N := by
  intro v hv
  rcases v with _ | _ | _ | _ | v
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · omega

private theorem subst_congr_maxVarSucc (T : PForm) (k : Nat) (hk : T.maxVarSucc ≤ k)
    (σ₁ σ₂ : Nat → PForm) (h : ∀ v, v < k → σ₁ v = σ₂ v) :
    PForm.subst σ₁ T = PForm.subst σ₂ T := by
  induction T with
  | var v => exact h v (Nat.lt_of_lt_of_le (by simp [PForm.maxVarSucc]) hk)
  | bot => rfl
  | imp a b iha ihb =>
      simp only [PForm.maxVarSucc, Nat.max_le] at hk
      simp only [PForm.subst, iha hk.1, ihb hk.2]

private theorem maxVarSucc_subst_le_of_lt {T : PForm} {k N : Nat} (hk : T.maxVarSucc ≤ k)
    (σ : Nat → PForm) (hσ : ∀ v, v < k → (σ v).maxVarSucc ≤ N) :
    (PForm.subst σ T).maxVarSucc ≤ N := by
  induction T with
  | var v => exact hσ v (Nat.lt_of_lt_of_le (by simp [PForm.maxVarSucc]) hk)
  | bot => simp [PForm.subst, PForm.maxVarSucc]
  | imp a b iha ihb =>
      simp only [PForm.maxVarSucc, Nat.max_le] at hk
      simp only [PForm.subst, PForm.maxVarSucc, Nat.max_le]
      exact ⟨iha hk.1, ihb hk.2⟩

/-- Lift a `schemaMaxTree`-bounded closed `≤ 4`-variable schema with zero premises. -/
theorem qef_of_closed4 {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {T : PForm} (hex : ∃ d : FDeriv [] T, d.treeSize ≤ schemaMaxTree)
    (ht : T.maxVarSucc ≤ 4) (a b c dF : PForm) {M : Nat}
    (hM : 1 ≤ M) (ha : a.formSize ≤ M) (hb : b.formSize ≤ M)
    (hc : c.formSize ≤ M) (hd : dF.formSize ≤ M)
    (hva : a.maxVarSucc ≤ base + defs.length) (hvb : b.maxVarSucc ≤ base + defs.length)
    (hvc : c.maxVarSucc ≤ base + defs.length) (hvd : dF.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (PForm.subst (mkSub4 a b c dF) T) (schemaMaxTree * M) := by
  let σ : Nat → PForm := fun v => if v < 4 then mkSub4 a b c dF v else PForm.bot
  have heq : PForm.subst σ T = PForm.subst (mkSub4 a b c dF) T :=
    subst_congr_maxVarSucc T 4 ht σ (mkSub4 a b c dF) fun v hv => by simp [σ, hv]
  rw [← heq]
  refine QEFDerives.of_schema_le hex σ hM (fun v => ?_) (fun v => ?_)
  · by_cases hv : v < 4
    · simpa [σ, hv] using mkSub4_formSize ha hb hc hd hM v
    · simp only [σ, hv, ↓reduceIte, PForm.formSize]; exact hM
  · by_cases hv : v < 4
    · simpa [σ, hv] using mkSub4_maxVarSucc hva hvb hvc hvd v hv
    · simp [σ, hv, PForm.maxVarSucc]

/-- Apply a `schemaMaxTree`-bounded `≤ 4`-variable 1-premise schema. -/
theorem qef_schema1_closed4 {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P Q : PForm} (hex : ∃ d : FDeriv [] (P.imp Q), d.treeSize ≤ schemaMaxTree)
    (ht : (P.imp Q).maxVarSucc ≤ 4) (a b c dF : PForm) {M cost : Nat}
    (hM : 1 ≤ M) (ha : a.formSize ≤ M) (hb : b.formSize ≤ M)
    (hc : c.formSize ≤ M) (hd : dF.formSize ≤ M)
    (hva : a.maxVarSucc ≤ base + defs.length) (hvb : b.maxVarSucc ≤ base + defs.length)
    (hvc : c.maxVarSucc ≤ base + defs.length) (hvd : dF.maxVarSucc ≤ base + defs.length)
    (hP : QEFDerives Φ base defs avail (PForm.subst (mkSub4 a b c dF) P) cost) :
    QEFDerives Φ base defs avail (PForm.subst (mkSub4 a b c dF) Q)
      (cost + 2 * (schemaMaxTree * M)) := by
  have himp := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    hex ht a b c dF hM ha hb hc hd hva hvb hvc hvd
  simp only [PForm.subst] at himp
  simp only [PForm.maxVarSucc, Nat.max_le] at ht
  have hmaxQ : (PForm.subst (mkSub4 a b c dF) Q).maxVarSucc ≤ base + defs.length :=
    maxVarSucc_subst_le_of_lt ht.2 _ fun v hv => mkSub4_maxVarSucc hva hvb hvc hvd v (by omega)
  have hszQ : (PForm.subst (mkSub4 a b c dF) Q).formSize ≤ schemaMaxTree * M := by
    obtain ⟨d, hd_le⟩ := hex
    have hd_s := FDeriv.treeSize_subst_le (mkSub4 a b c dF) d (M := M) hM
      (mkSub4_formSize ha hb hc hd hM)
    have hgoal : (PForm.subst (mkSub4 a b c dF) (P.imp Q)).formSize ≤
        (d.subst (mkSub4 a b c dF)).treeSize := (d.subst (mkSub4 a b c dF)).goal_formSize_le_treeSize
    have hq_le : (PForm.subst (mkSub4 a b c dF) Q).formSize ≤
        (PForm.subst (mkSub4 a b c dF) (P.imp Q)).formSize := by
      simp only [PForm.subst, PForm.formSize]; omega
    exact Nat.le_trans hq_le (Nat.le_trans hgoal (Nat.le_trans hd_s (Nat.mul_le_mul_right M hd_le)))
  refine (QEFDerives.mp himp hP hmaxQ).mono (fun _ h => h) ?_
  omega

/-- Apply a `schemaMaxTree`-bounded `≤ 4`-variable 2-premise schema. -/
theorem qef_schema2_closed4 {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P₁ P₂ Q : PForm}
    (hex : ∃ d : FDeriv [] (P₁.imp (P₂.imp Q)), d.treeSize ≤ schemaMaxTree)
    (ht : (P₁.imp (P₂.imp Q)).maxVarSucc ≤ 4) (a b c dF : PForm) {M c1 c2 : Nat}
    (hM : 1 ≤ M) (ha : a.formSize ≤ M) (hb : b.formSize ≤ M)
    (hc : c.formSize ≤ M) (hd : dF.formSize ≤ M)
    (hva : a.maxVarSucc ≤ base + defs.length) (hvb : b.maxVarSucc ≤ base + defs.length)
    (hvc : c.maxVarSucc ≤ base + defs.length) (hvd : dF.maxVarSucc ≤ base + defs.length)
    (hP1 : QEFDerives Φ base defs avail (PForm.subst (mkSub4 a b c dF) P₁) c1)
    (hP2 : QEFDerives Φ base defs avail (PForm.subst (mkSub4 a b c dF) P₂) c2) :
    QEFDerives Φ base defs avail (PForm.subst (mkSub4 a b c dF) Q)
      (c1 + c2 + 3 * (schemaMaxTree * M)) := by
  have himp := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    hex ht a b c dF hM ha hb hc hd hva hvb hvc hvd
  simp only [PForm.subst] at himp
  simp only [PForm.maxVarSucc, Nat.max_le] at ht
  have hmaxP2Q : (PForm.subst (mkSub4 a b c dF) (P₂.imp Q)).maxVarSucc ≤ base + defs.length :=
    maxVarSucc_subst_le_of_lt (Nat.max_le.mpr ⟨ht.2.1, ht.2.2⟩) _ fun v hv =>
      mkSub4_maxVarSucc hva hvb hvc hvd v (by omega)
  have hmaxQ : (PForm.subst (mkSub4 a b c dF) Q).maxVarSucc ≤ base + defs.length :=
    maxVarSucc_subst_le_of_lt ht.2.2 _ fun v hv => mkSub4_maxVarSucc hva hvb hvc hvd v (by omega)
  have hszPQ : (PForm.subst (mkSub4 a b c dF) (P₂.imp Q)).formSize ≤ schemaMaxTree * M := by
    obtain ⟨d, hd_le⟩ := hex
    have hd_s := FDeriv.treeSize_subst_le (mkSub4 a b c dF) d (M := M) hM
      (mkSub4_formSize ha hb hc hd hM)
    have hgoal : (PForm.subst (mkSub4 a b c dF) (P₁.imp (P₂.imp Q))).formSize ≤
        (d.subst (mkSub4 a b c dF)).treeSize := (d.subst (mkSub4 a b c dF)).goal_formSize_le_treeSize
    have hle : (PForm.subst (mkSub4 a b c dF) (P₂.imp Q)).formSize ≤
        (PForm.subst (mkSub4 a b c dF) (P₁.imp (P₂.imp Q))).formSize := by
      simp only [PForm.subst, PForm.formSize]; omega
    exact Nat.le_trans hle (Nat.le_trans hgoal (Nat.le_trans hd_s (Nat.mul_le_mul_right M hd_le)))
  have hszQ : (PForm.subst (mkSub4 a b c dF) Q).formSize ≤ schemaMaxTree * M := by
    have : (PForm.subst (mkSub4 a b c dF) Q).formSize ≤
        (PForm.subst (mkSub4 a b c dF) (P₂.imp Q)).formSize := by
      simp only [PForm.subst, PForm.formSize]; omega
    exact Nat.le_trans this hszPQ
  have h1 := QEFDerives.mp himp hP1 hmaxP2Q
  have h2 := QEFDerives.mp h1 hP2 hmaxQ
  have hszPQ' : ((PForm.subst (mkSub4 a b c dF) P₂).imp (PForm.subst (mkSub4 a b c dF) Q)).formSize ≤
      schemaMaxTree * M := hszPQ
  refine h2.mono (fun _ h => h) ?_
  omega

/-- Retrieve the extension equivalence `(var (base + j)) ↔ defs[j]` into `QEFDerives`. -/
theorem qef_of_extDef {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (hval : pefExtValid base defs) (j : Nat) (hj : j < defs.length) :
    QEFDerives Φ base defs avail ((PForm.var (base + j)).iff defs[j])
      (2 * defs[j].formSize + 9) := by
  have hmem : (PForm.var (base + j)).iff defs[j] ∈
      avail ++ (pefExtHyps base defs ++ pcnfMatrixPForms Φ) :=
    List.mem_append_right _ (List.mem_append_left _ (mem_pefExtHyps_getElem base defs j hj))
  let hd : FDeriv (avail ++ (pefExtHyps base defs ++ pcnfMatrixPForms Φ))
      ((PForm.var (base + j)).iff defs[j]) := FDeriv.hyp _ _ hmem
  have hdef_max : defs[j].maxVarSucc ≤ base + j :=
    pefExtValid_getElem_maxVarSucc base defs hval j hj
  have hmax : ((PForm.var (base + j)).iff defs[j]).maxVarSucc ≤ base + defs.length := by
    rw [maxVarSucc_iff]
    simp only [PForm.maxVarSucc, Nat.max_le]
    omega
  have hok : FDerivVarOk (base + defs.length) hd := hmax
  refine (QEFDerives.of_fDeriv hd hok).mono (fun _ h => h) ?_
  have hsz : hd.treeSize = ((PForm.var (base + j)).iff defs[j]).formSize := rfl
  rw [hsz, formSize_iff]
  simp only [PForm.formSize]
  omega

/-- Reflexivity `A → A` in `QEFDerives`. -/
theorem qef_imp_refl {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (A : PForm) (hA : A.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (A.imp A) (schemaMaxTree * (A.formSize + 1)) := by
  simpa [v0, PForm.subst, mkSub4] using
    qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      schemaImpRefl_ex (by decide) A PForm.bot PForm.bot PForm.bot (by omega)
      (Nat.le_add_right _ 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
      (by simp [PForm.formSize]) hA (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
      (by simp [PForm.maxVarSucc])

/-- Transitivity `(A → B) → (B → C) → (A → C)` in `QEFDerives`. -/
theorem qef_imp_trans {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {A B C : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (A.imp B) c1)
    (h2 : QEFDerives Φ base defs avail (B.imp C) c2)
    (hA : A.maxVarSucc ≤ base + defs.length)
    (hB : B.maxVarSucc ≤ base + defs.length)
    (hC : C.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (A.imp C)
      (c1 + c2 + 3 * (schemaMaxTree * (max A.formSize (max B.formSize C.formSize) + 1))) := by
  let M := max A.formSize (max B.formSize C.formSize) + 1
  simpa [v0, v1, v2, PForm.subst, mkSub4] using
    qef_schema2_closed4 schemaImpTrans_ex (by decide) A B C PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by omega) (by simp [PForm.formSize]; omega)
      hA hB hC (by simp [PForm.maxVarSucc]) h1 h2

/-- Constant weakening `B → (A → B)` in `QEFDerives`. -/
theorem qef_imp_const {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {A B : PForm} {c : Nat}
    (hB : QEFDerives Φ base defs avail B c)
    (hA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (A.imp B)
      (c + 2 * (schemaMaxTree * (max A.formSize B.formSize + 1))) := by
  let M := max A.formSize B.formSize + 1
  simpa [v0, v1, PForm.subst, mkSub4] using
    qef_schema1_closed4 schemaImpConst_ex (by decide) A B PForm.bot PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by simp [PForm.formSize]; omega) (by simp [PForm.formSize]; omega)
      hA hmB (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc]) hB

/-- Derive `⊥ → A` in `QEFDerives`. -/
theorem qef_bot_imp {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (A : PForm) (hA : A.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (PForm.bot.imp A) (schemaMaxTree * (A.formSize + 1)) := by
  simpa [v0, PForm.subst, mkSub4] using
    qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      schemaBotImp_ex (by decide) A PForm.bot PForm.bot PForm.bot (by omega)
      (Nat.le_add_right _ 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
      (by simp [PForm.formSize]) hA (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
      (by simp [PForm.maxVarSucc])

/-- Derive `A → ⊤` in `QEFDerives`. -/
theorem qef_imp_top {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (A : PForm) (hA : A.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (A.imp PForm.top) (schemaMaxTree * (A.formSize + 1)) := by
  simpa [v0, PForm.top, PForm.subst, mkSub4] using
    qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      schemaImpTop_ex (by decide) A PForm.bot PForm.bot PForm.bot (by omega)
      (Nat.le_add_right _ 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
      (by simp [PForm.formSize]) hA (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
      (by simp [PForm.maxVarSucc])

/-- Derive `PForm.top` in `QEFDerives`. -/
theorem qef_top {Φ : PCNF} {base : Nat} {defs avail : List PForm} :
    QEFDerives Φ base defs avail PForm.top schemaMaxTree := by
  have h := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaTop_ex' (by decide) PForm.bot PForm.bot PForm.bot PForm.bot (M := 1) (by omega)
    (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by simp [PForm.formSize]) (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
    (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
  simpa [PForm.top, PForm.subst] using h

/-- Modus ponens under hypothesis `H`. -/
theorem qef_mp_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp B)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp A) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp B)
      (c1 + c2 + 3 * (schemaMaxTree * (max H.formSize (max A.formSize B.formSize) + 1))) := by
  let M := max H.formSize (max A.formSize B.formSize) + 1
  simpa [v0, v1, v2, PForm.subst, mkSub4] using
    qef_schema2_closed4 schemaMpUnder_ex (by decide) H A B PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by omega) (by simp [PForm.formSize]; omega)
      hmH hmA hmB (by simp [PForm.maxVarSucc]) h1 h2

/-- Direct conjunction introduction `A → B → A ∧ B`. -/
theorem qef_and_intro_direct {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {A B : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail A c1)
    (h2 : QEFDerives Φ base defs avail B c2)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (A.and B)
      (c1 + c2 + 3 * (schemaMaxTree * (max A.formSize B.formSize + 1))) := by
  let M := max A.formSize B.formSize + 1
  simpa [v0, v1, PForm.and, PForm.neg, PForm.subst, mkSub4] using
    qef_schema2_closed4 schemaAndIntro_ex (by decide) A B PForm.bot PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by simp [PForm.formSize]; omega) (by simp [PForm.formSize]; omega)
      hmA hmB (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc]) h1 h2

/-- Direct left projection `(A ∧ B) → A`. -/
theorem qef_and_left {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (A B : PForm) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail ((A.and B).imp A)
      (schemaMaxTree * (max A.formSize B.formSize + 1)) := by
  let M := max A.formSize B.formSize + 1
  simpa [v0, v1, PForm.and, PForm.neg, PForm.subst, mkSub4] using
    qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      schemaAndLeft_ex (by decide) A B PForm.bot PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by simp [PForm.formSize]; omega) (by simp [PForm.formSize]; omega)
      hmA hmB (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])

/-- Direct right projection `(A ∧ B) → B`. -/
theorem qef_and_right {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (A B : PForm) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail ((A.and B).imp B)
      (schemaMaxTree * (max A.formSize B.formSize + 1)) := by
  let M := max A.formSize B.formSize + 1
  simpa [v0, v1, PForm.and, PForm.neg, PForm.subst, mkSub4] using
    qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      schemaAndRight_ex (by decide) A B PForm.bot PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by simp [PForm.formSize]; omega) (by simp [PForm.formSize]; omega)
      hmA hmB (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])

/-- Conjunction introduction under `H`. -/
theorem qef_and_intro_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp A) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp B) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.and B))
      (c1 + c2 + 3 * (schemaMaxTree * (max H.formSize (max A.formSize B.formSize) + 1))) := by
  let M := max H.formSize (max A.formSize B.formSize) + 1
  simpa [v0, v1, v2, PForm.and, PForm.neg, PForm.subst, mkSub4] using
    qef_schema2_closed4 schemaAndIntroUnder_ex (by decide) H A B PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by omega) (by simp [PForm.formSize]; omega)
      hmH hmA hmB (by simp [PForm.maxVarSucc]) h1 h2

/-- Left projection under `H`: from `H → A ∧ B` derive `H → A`. -/
theorem qef_and_left_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.and B)) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp A)
      (c + 4 * (schemaMaxTree * (max H.formSize (A.formSize + B.formSize + 6) + 1))) := by
  have hl := qef_and_left (Φ := Φ) (base := base) (defs := defs) (avail := avail) A B hmA hmB
  have htr := qef_imp_trans h hl hmH (by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmA, hmB⟩) hmA
  refine htr.mono (fun _ h => h) ?_
  have hs1 := formSize_and A B
  let MB := max H.formSize (A.formSize + B.formSize + 6) + 1
  have hm1 := sch_k_le (k1 := 1) (k2 := 1) (max A.formSize B.formSize + 1) MB (by omega)
    (by dsimp [MB]; omega)
  have hm2 := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max (A.and B).formSize A.formSize) + 1) MB
    (by omega) (by dsimp [MB]; omega)
  dsimp only [MB] at hm1 hm2
  omega

/-- Right projection under `H`: from `H → A ∧ B` derive `H → B`. -/
theorem qef_and_right_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.and B)) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp B)
      (c + 4 * (schemaMaxTree * (max H.formSize (A.formSize + B.formSize + 6) + 1))) := by
  have hr := qef_and_right (Φ := Φ) (base := base) (defs := defs) (avail := avail) A B hmA hmB
  have htr := qef_imp_trans h hr hmH (by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmA, hmB⟩) hmB
  refine htr.mono (fun _ h => h) ?_
  have hs1 := formSize_and A B
  let MB := max H.formSize (A.formSize + B.formSize + 6) + 1
  have hm1 := sch_k_le (k1 := 1) (k2 := 1) (max A.formSize B.formSize + 1) MB (by omega)
    (by dsimp [MB]; omega)
  have hm2 := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max (A.and B).formSize B.formSize) + 1) MB
    (by omega) (by dsimp [MB]; omega)
  dsimp only [MB] at hm1 hm2
  omega

/-- Left disjunction introduction under `H`. -/
theorem qef_or_inl_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp A) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.or B))
      (c + 2 * (schemaMaxTree * (max H.formSize (max A.formSize B.formSize) + 1))) := by
  let M := max H.formSize (max A.formSize B.formSize) + 1
  simpa [v0, v1, v2, PForm.or, PForm.neg, PForm.subst, mkSub4] using
    qef_schema1_closed4 schemaOrInlUnder_ex (by decide) H A B PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by omega) (by simp [PForm.formSize]; omega)
      hmH hmA hmB (by simp [PForm.maxVarSucc]) h

/-- Right disjunction introduction under `H`. -/
theorem qef_or_inr_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp B) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.or B))
      (c + 2 * (schemaMaxTree * (max H.formSize (max A.formSize B.formSize) + 1))) := by
  let M := max H.formSize (max A.formSize B.formSize) + 1
  simpa [v0, v1, v2, PForm.or, PForm.neg, PForm.subst, mkSub4] using
    qef_schema1_closed4 schemaOrInrUnder_ex (by decide) H A B PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by omega) (by simp [PForm.formSize]; omega)
      hmH hmA hmB (by simp [PForm.maxVarSucc]) h

/-- Direct disjunction elimination `(A → C) → (B → C) → (A ∨ B → C)`. -/
theorem qef_or_elim {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {A B C : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (A.imp C) c1)
    (h2 : QEFDerives Φ base defs avail (B.imp C) c2)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length)
    (hmC : C.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail ((A.or B).imp C)
      (c1 + c2 + 3 * (schemaMaxTree * (max A.formSize (max B.formSize C.formSize) + 1))) := by
  let M := max A.formSize (max B.formSize C.formSize) + 1
  simpa [v0, v1, v2, PForm.or, PForm.neg, PForm.subst, mkSub4] using
    qef_schema2_closed4 schemaOrElim_ex (by decide) A B C PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by omega) (by simp [PForm.formSize]; omega)
      hmA hmB hmC (by simp [PForm.maxVarSucc]) h1 h2

/-- Case split under `H`: from `H → A → B` and `H → ¬A → B` derive `H → B`. -/
theorem qef_case_split_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp B)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp (A.neg.imp B)) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp B)
      (c1 + c2 + 24 * (schemaMaxTree * (max H.formSize (A.formSize + B.formSize + 6) + 1))) := by
  let M0 := max A.formSize B.formSize + 1
  have hcs := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaCaseSplit_ex (by decide) A B PForm.bot PForm.bot (M := M0) (by omega)
    (by omega) (by omega) (by simp [PForm.formSize]; omega) (by simp [PForm.formSize]; omega)
    hmA hmB (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
  simp only [v0, v1, PForm.neg, PForm.subst, mkSub4] at hcs
  have hcs_m : ((A.imp B).imp ((A.neg.imp B).imp B)).maxVarSucc ≤ base + defs.length := by
    simp only [PForm.maxVarSucc, maxVarSucc_neg, Nat.max_le]
    exact ⟨⟨hmA, hmB⟩, ⟨⟨hmA, hmB⟩, hmB⟩⟩
  have hlift := qef_imp_const hcs hmH hcs_m
  have hmp1 := qef_mp_under hlift h1 hmH (by simp [PForm.maxVarSucc, hmA, hmB])
    (by simp [PForm.maxVarSucc, hmA, hmB])
  have hmp2 := qef_mp_under hmp1 h2 hmH (by simp [PForm.maxVarSucc, hmA, hmB]) hmB
  refine hmp2.mono (fun _ h => h) ?_
  let MB := max H.formSize (A.formSize + B.formSize + 6) + 1
  have hs0 : ((A.imp B).imp ((A.neg.imp B).imp B)).formSize + 1 ≤ 3 * MB := by
    dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega
  have hs1 : (A.imp B).formSize + 1 ≤ MB := by dsimp [MB]; simp only [PForm.formSize]; omega
  have hs2 : ((A.neg.imp B).imp B).formSize + 1 ≤ 2 * MB := by
    dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega
  have hs3 : (A.neg.imp B).formSize + 1 ≤ MB := by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega
  have ha := sch_k_le (k1 := 1) (k2 := 1) M0 MB (by omega) (by dsimp [M0, MB]; omega)
  have hb := sch_k_le (k1 := 2) (k2 := 2) (max H.formSize ((A.imp B).imp ((A.neg.imp B).imp B)).formSize + 1)
    (3 * MB) (by omega) (by dsimp [MB] at hs0 ⊢; omega)
  have hc := sch_k_le (k1 := 3) (k2 := 3)
    (max H.formSize (max (A.imp B).formSize ((A.neg.imp B).imp B).formSize) + 1) (3 * MB)
    (by omega) (by dsimp [MB] at hs1 hs2 ⊢; omega)
  have hd := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max (A.neg.imp B).formSize B.formSize) + 1)
    MB (by omega) (by dsimp [MB] at hs3 ⊢; omega)
  have h_top : schemaMaxTree * (3 * MB) = 3 * (schemaMaxTree * MB) := by ring
  rw [h_top] at hb hc
  dsimp only [MB] at ha hb hc hd
  simp only [PForm.neg] at ha hb hc hd
  omega

/-- Ex falso under `H`: from `H → A` and `H → ¬A` derive `H → B`. -/
theorem qef_ex_falso_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp A) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp A.neg) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp B)
      (c1 + c2 + 16 * (schemaMaxTree * (max H.formSize (A.formSize + B.formSize + 6) + 1))) := by
  let M0 := max A.formSize B.formSize + 1
  have hef := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaExFalso_ex (by decide) A B PForm.bot PForm.bot (M := M0) (by omega)
    (by omega) (by omega) (by simp [PForm.formSize]; omega) (by simp [PForm.formSize]; omega)
    hmA hmB (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
  simp only [v0, v1, PForm.neg, PForm.subst, mkSub4] at hef
  have hef_m : (A.imp (A.neg.imp B)).maxVarSucc ≤ base + defs.length := by
    simp only [PForm.maxVarSucc, maxVarSucc_neg, Nat.max_le]
    exact ⟨hmA, ⟨hmA, hmB⟩⟩
  have hlift := qef_imp_const hef hmH hef_m
  have hmp1 := qef_mp_under hlift h1 hmH hmA (by simp [PForm.maxVarSucc, hmA, hmB])
  have hmp2 := qef_mp_under hmp1 h2 hmH (by simp [PForm.maxVarSucc, hmA]) hmB
  refine hmp2.mono (fun _ h => h) ?_
  let MB := max H.formSize (A.formSize + B.formSize + 6) + 1
  have ha := sch_k_le (k1 := 1) (k2 := 1) M0 MB (by omega) (by dsimp [M0, MB]; omega)
  have hb := sch_k_le (k1 := 2) (k2 := 4)
    (max H.formSize (A.imp (A.neg.imp B)).formSize + 1) (2 * MB) (by omega)
    (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have hc := sch_k_le (k1 := 3) (k2 := 3)
    (max H.formSize (max A.formSize (A.neg.imp B).formSize) + 1) MB (by omega)
    (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have hd := sch_k_le (k1 := 3) (k2 := 3)
    (max H.formSize (max A.neg.formSize B.formSize) + 1) MB (by omega)
    (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have h_top : schemaMaxTree * (2 * MB) = 2 * (schemaMaxTree * MB) := by ring
  rw [h_top] at hb
  dsimp only [MB, PForm.neg] at ha hb hc hd
  omega

/-- Extract `H → (A → B)` from `H → (A ↔ B)`. -/
theorem qef_iff_mp_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.iff B)) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.imp B))
      (c + 5 * (schemaMaxTree * (max H.formSize (2 * A.formSize + 2 * B.formSize + 8) + 1))) := by
  let M0 := max A.formSize B.formSize + 1
  have hf := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaIffMp_ex (by decide) A B PForm.bot PForm.bot (M := M0) (by omega)
    (by omega) (by omega) (by simp [PForm.formSize]; omega) (by simp [PForm.formSize]; omega)
    hmA hmB (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
  simp only [v0, v1, PForm.iff, PForm.and, PForm.neg, PForm.subst, mkSub4] at hf
  have htr := qef_imp_trans h hf hmH (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hmA, hmB⟩)
    (by simp [PForm.maxVarSucc, hmA, hmB])
  refine htr.mono (fun _ h => h) ?_
  have hs_iff := formSize_iff A B
  let MB := max H.formSize (2 * A.formSize + 2 * B.formSize + 8) + 1
  have ha := sch_k_le (k1 := 1) (k2 := 1) M0 MB (by omega) (by dsimp [M0, MB]; omega)
  have hb := sch_k_le (k1 := 3) (k2 := 3)
    (max H.formSize (max (A.iff B).formSize (A.imp B).formSize) + 1) MB (by omega)
    (by dsimp [MB]; simp only [PForm.formSize] at hs_iff ⊢; omega)
  dsimp only [MB] at ha hb
  omega

/-- Extract `H → (B → A)` from `H → (A ↔ B)`. -/
theorem qef_iff_mpr_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.iff B)) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (B.imp A))
      (c + 5 * (schemaMaxTree * (max H.formSize (2 * A.formSize + 2 * B.formSize + 8) + 1))) := by
  let M0 := max A.formSize B.formSize + 1
  have hf := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaIffMpr_ex (by decide) A B PForm.bot PForm.bot (M := M0) (by omega)
    (by omega) (by omega) (by simp [PForm.formSize]; omega) (by simp [PForm.formSize]; omega)
    hmA hmB (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
  simp only [v0, v1, PForm.iff, PForm.and, PForm.neg, PForm.subst, mkSub4] at hf
  have htr := qef_imp_trans h hf hmH (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hmA, hmB⟩)
    (by simp [PForm.maxVarSucc, hmA, hmB])
  refine htr.mono (fun _ h => h) ?_
  have hs_iff := formSize_iff A B
  let MB := max H.formSize (2 * A.formSize + 2 * B.formSize + 8) + 1
  have ha := sch_k_le (k1 := 1) (k2 := 1) M0 MB (by omega) (by dsimp [M0, MB]; omega)
  have hb := sch_k_le (k1 := 3) (k2 := 3)
    (max H.formSize (max (A.iff B).formSize (B.imp A).formSize) + 1) MB (by omega)
    (by dsimp [MB]; simp only [PForm.formSize] at hs_iff ⊢; omega)
  dsimp only [MB] at ha hb
  omega

/-- From `H → (A → B)` and `H → (B → A)` derive `H → (A ↔ B)`. -/
theorem qef_iff_intro_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp B)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp (B.imp A)) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.iff B))
      (c1 + c2 + 3 * (schemaMaxTree * (max H.formSize (max (A.imp B).formSize (B.imp A).formSize) + 1))) :=
  qef_and_intro_under h1 h2 hmH (by simp [PForm.maxVarSucc, hmA, hmB])
    (by simp [PForm.maxVarSucc, hmA, hmB])

/-- From `H → ¬¬A` derive `H → A`. -/
theorem qef_dne_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp A.neg.neg) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp A)
      (c + 5 * (schemaMaxTree * (max H.formSize (A.formSize + 6) + 1))) := by
  have hdne := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaDne_ex (by decide) A PForm.bot PForm.bot PForm.bot (M := A.formSize + 1) (by omega)
    (Nat.le_add_right _ 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by simp [PForm.formSize]) hmA (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
    (by simp [PForm.maxVarSucc])
  simp only [v0, PForm.neg, PForm.subst, mkSub4] at hdne
  have htr := qef_imp_trans h hdne hmH (by rw [maxVarSucc_neg, maxVarSucc_neg]; exact hmA) hmA
  refine htr.mono (fun _ h => h) ?_
  have hs : A.neg.neg.formSize = A.formSize + 4 := by simp [PForm.neg, PForm.formSize]; omega
  let MB := max H.formSize (A.formSize + 6) + 1
  have ha := sch_k_le (k1 := 1) (k2 := 1) (A.formSize + 1) MB (by omega) (by dsimp [MB]; omega)
  have hb := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max A.neg.neg.formSize A.formSize) + 1)
    MB (by omega) (by dsimp [MB]; omega)
  dsimp only [MB] at ha hb
  simp only [PForm.neg] at ha hb ⊢
  omega

/-- From `H → A` derive `H → ¬¬A`. -/
theorem qef_dni_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp A) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp A.neg.neg)
      (c + 5 * (schemaMaxTree * (max H.formSize (A.formSize + 6) + 1))) := by
  have hdni := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaDni_ex (by decide) A PForm.bot PForm.bot PForm.bot (M := A.formSize + 1) (by omega)
    (Nat.le_add_right _ 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by simp [PForm.formSize]) hmA (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
    (by simp [PForm.maxVarSucc])
  simp only [v0, PForm.neg, PForm.subst, mkSub4] at hdni
  have htr := qef_imp_trans h hdni hmH hmA (by simp [PForm.maxVarSucc, hmA])
  refine htr.mono (fun _ h => h) ?_
  have hs : A.neg.neg.formSize = A.formSize + 4 := by simp [PForm.neg, PForm.formSize]; omega
  let MB := max H.formSize (A.formSize + 6) + 1
  have ha := sch_k_le (k1 := 1) (k2 := 1) (A.formSize + 1) MB (by omega) (by dsimp [MB]; omega)
  have hb := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max A.formSize A.neg.neg.formSize) + 1)
    MB (by omega) (by dsimp [MB]; omega)
  dsimp only [MB, PForm.neg] at ha hb
  omega

/-- From `((A ∧ B) → C)` derive `(B → (A → C))`. -/
theorem qef_and_curry_rev {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {A B C : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail ((A.and B).imp C) c)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length)
    (hmC : C.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (B.imp (A.imp C))
      (c + 2 * (schemaMaxTree * (max A.formSize (max B.formSize C.formSize) + 1))) := by
  let M := max A.formSize (max B.formSize C.formSize) + 1
  simpa [v0, v1, v2, PForm.and, PForm.neg, PForm.subst, mkSub4] using
    qef_schema1_closed4 schemaAndCurryRev_ex (by decide) A B C PForm.bot (M := M) (by omega)
      (by omega) (by omega) (by omega) (by simp [PForm.formSize]; omega)
      hmA hmB hmC (by simp [PForm.maxVarSucc]) h

/-- Eliminate `c.iteForm t e` on its true branch. -/
theorem qef_ite_mp_true {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H c t e : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (PForm.iteForm c t e)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp c) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmc : c.maxVarSucc ≤ base + defs.length)
    (hmt : t.maxVarSucc ≤ base + defs.length) (hme : e.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp t)
      (c1 + c2 + 12 * (schemaMaxTree * (max H.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1))) := by
  have hct := qef_and_left_under h1 hmH (by simp [PForm.maxVarSucc, hmc, hmt])
    (by simp [PForm.maxVarSucc, maxVarSucc_neg, hmc, hme])
  have hmp := qef_mp_under hct h2 hmH hmc hmt
  refine hmp.mono (fun _ h => h) ?_
  let MB := max H.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1
  have hs1 : (c.imp t).formSize + (c.neg.imp e).formSize + 7 ≤ MB := by
    dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega
  have ha := sch_k_le (k1 := 4) (k2 := 4)
    (max H.formSize ((c.imp t).formSize + (c.neg.imp e).formSize + 6) + 1) MB (by omega)
    (by dsimp [MB] at hs1 ⊢; omega)
  have hb := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max c.formSize t.formSize) + 1) MB
    (by omega) (by dsimp [MB]; omega)
  dsimp only [MB] at ha hb
  omega

/-- Eliminate `c.iteForm t e` on its false branch. -/
theorem qef_ite_mp_false {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H c t e : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (PForm.iteForm c t e)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp c.neg) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmc : c.maxVarSucc ≤ base + defs.length)
    (hmt : t.maxVarSucc ≤ base + defs.length) (hme : e.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp e)
      (c1 + c2 + 12 * (schemaMaxTree * (max H.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1))) := by
  have hne := qef_and_right_under h1 hmH (by simp [PForm.maxVarSucc, hmc, hmt])
    (by simp [PForm.maxVarSucc, maxVarSucc_neg, hmc, hme])
  have hmp := qef_mp_under hne h2 hmH (by rw [maxVarSucc_neg]; exact hmc) hme
  refine hmp.mono (fun _ h => h) ?_
  let MB := max H.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1
  have hs1 : (c.imp t).formSize + (c.neg.imp e).formSize + 7 ≤ MB := by
    dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega
  have ha := sch_k_le (k1 := 4) (k2 := 4)
    (max H.formSize ((c.imp t).formSize + (c.neg.imp e).formSize + 6) + 1) MB (by omega)
    (by dsimp [MB] at hs1 ⊢; omega)
  have hb := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max c.neg.formSize e.formSize) + 1) MB
    (by omega) (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  dsimp only [MB] at ha hb
  simp only [PForm.neg] at ha hb ⊢
  omega

/-- Introduce `c.iteForm t e` on its true branch. -/
theorem qef_ite_mpr_true {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H c t e : PForm} {c1 c2 : Nat}
    (hc : QEFDerives Φ base defs avail (H.imp c) c1)
    (ht : QEFDerives Φ base defs avail (H.imp t) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmc : c.maxVarSucc ≤ base + defs.length)
    (hmt : t.maxVarSucc ≤ base + defs.length) (hme : e.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (PForm.iteForm c t e))
      (c1 + c2 + 24 * (schemaMaxTree * (max H.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1))) := by
  have hk := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaImpConst_ex (by decide) c t PForm.bot PForm.bot (M := max c.formSize t.formSize + 1)
    (by omega) (by omega) (by omega) (by simp [PForm.formSize]) (by simp [PForm.formSize])
    hmc hmt (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
  simp only [v0, v1, PForm.subst, mkSub4] at hk
  have hkH := qef_imp_const hk hmH (by simp [PForm.maxVarSucc, hmc, hmt])
  have hct := qef_mp_under hkH ht hmH hmt (by simp [PForm.maxVarSucc, hmc, hmt])
  have hef := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaExFalso_ex (by decide) c e PForm.bot PForm.bot (M := max c.formSize e.formSize + 1)
    (by omega) (by omega) (by omega) (by simp [PForm.formSize]) (by simp [PForm.formSize])
    hmc hme (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
  simp only [v0, v1, PForm.neg, PForm.subst, mkSub4] at hef
  have hefH := qef_imp_const hef hmH (by simp [PForm.maxVarSucc, hmc, hme])
  have hne := qef_mp_under hefH hc hmH hmc (by simp [PForm.maxVarSucc, hmc, hme])
  have hand := qef_and_intro_under hct hne hmH (by simp [PForm.maxVarSucc, hmc, hmt])
    (by simp [PForm.maxVarSucc, hmc, hme])
  refine hand.mono (fun _ h => h) ?_
  let MB := max H.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1
  have m1 := sch_k_le (k1 := 1) (k2 := 1) (max c.formSize t.formSize + 1) MB (by omega) (by dsimp [MB]; omega)
  have m2 := sch_k_le (k1 := 1) (k2 := 1) (max c.formSize e.formSize + 1) MB (by omega) (by dsimp [MB]; omega)
  have m3 := sch_k_le (k1 := 2) (k2 := 4) (max H.formSize (t.imp (c.imp t)).formSize + 1) (2 * MB) (by omega)
    (by dsimp [MB]; simp only [PForm.formSize]; omega)
  have m4 := sch_k_le (k1 := 2) (k2 := 2) (max H.formSize (c.imp (c.neg.imp e)).formSize + 1) MB (by omega)
    (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have m5 := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max t.formSize (c.imp t).formSize) + 1) MB
    (by omega) (by dsimp [MB]; simp only [PForm.formSize]; omega)
  have m6 := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max c.formSize (c.neg.imp e).formSize) + 1) MB
    (by omega) (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have m7 := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max (c.imp t).formSize (c.neg.imp e).formSize) + 1) MB
    (by omega) (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have h2 : schemaMaxTree * (2 * MB) = 2 * (schemaMaxTree * MB) := by ring
  rw [h2] at m3
  dsimp only [MB] at m1 m2 m3 m4 m5 m6 m7
  simp only [PForm.neg] at m1 m2 m3 m4 m5 m6 m7
  omega

/-- Introduce `c.iteForm t e` on its false branch. -/
theorem qef_ite_mpr_false {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H c t e : PForm} {c1 c2 : Nat}
    (hnc : QEFDerives Φ base defs avail (H.imp c.neg) c1)
    (he : QEFDerives Φ base defs avail (H.imp e) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmc : c.maxVarSucc ≤ base + defs.length)
    (hmt : t.maxVarSucc ≤ base + defs.length) (hme : e.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (PForm.iteForm c t e))
      (c1 + c2 + 24 * (schemaMaxTree * (max H.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1))) := by
  have hni := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaNotImp_ex (by decide) c t PForm.bot PForm.bot (M := max c.formSize t.formSize + 1)
    (by omega) (by omega) (by omega) (by simp [PForm.formSize]) (by simp [PForm.formSize])
    hmc hmt (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
  simp only [v0, v1, PForm.neg, PForm.subst, mkSub4] at hni
  have hniH := qef_imp_const hni hmH (by simp [PForm.maxVarSucc, hmc, hmt])
  have hct := qef_mp_under hniH hnc hmH (by simp [PForm.maxVarSucc, hmc])
    (by simp [PForm.maxVarSucc, hmc, hmt])
  have hk := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    schemaImpConst_ex (by decide) c.neg e PForm.bot PForm.bot (M := max c.neg.formSize e.formSize + 1)
    (by omega) (by omega) (by omega) (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by rw [maxVarSucc_neg]; exact hmc) hme (by simp [PForm.maxVarSucc]) (by simp [PForm.maxVarSucc])
  simp only [v0, v1, PForm.subst, mkSub4] at hk
  have hkH := qef_imp_const hk hmH (by simp [PForm.maxVarSucc, maxVarSucc_neg, hmc, hme])
  have hne := qef_mp_under hkH he hmH hme (by simp [PForm.maxVarSucc, maxVarSucc_neg, hmc, hme])
  have hand := qef_and_intro_under hct hne hmH (by simp [PForm.maxVarSucc, hmc, hmt])
    (by simp [PForm.maxVarSucc, maxVarSucc_neg, hmc, hme])
  refine hand.mono (fun _ h => h) ?_
  let MB := max H.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1
  have m1 := sch_k_le (k1 := 1) (k2 := 1) (max c.formSize t.formSize + 1) MB (by omega) (by dsimp [MB]; omega)
  have m2 := sch_k_le (k1 := 1) (k2 := 1) (max c.neg.formSize e.formSize + 1) MB (by omega)
    (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have m3 := sch_k_le (k1 := 2) (k2 := 2) (max H.formSize (c.neg.imp (c.imp t)).formSize + 1) MB (by omega)
    (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have m4 := sch_k_le (k1 := 2) (k2 := 2) (max H.formSize (e.imp (c.neg.imp e)).formSize + 1) (2 * MB) (by omega)
    (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have m5 := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max c.neg.formSize (c.imp t).formSize) + 1) MB
    (by omega) (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have m6 := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max e.formSize (c.neg.imp e).formSize) + 1) MB
    (by omega) (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have m7 := sch_k_le (k1 := 3) (k2 := 3) (max H.formSize (max (c.imp t).formSize (c.neg.imp e).formSize) + 1) MB
    (by omega) (by dsimp [MB]; simp only [PForm.neg, PForm.formSize]; omega)
  have h2 : schemaMaxTree * (2 * MB) = 2 * (schemaMaxTree * MB) := by ring
  rw [h2] at m4
  dsimp only [MB] at m1 m2 m3 m4 m5 m6 m7
  simp only [PForm.neg] at m1 m2 m3 m4 m5 m6 m7 ⊢
  omega

/-- Lookup one conjunct from `wrapAnd fs` (`wrapAnd fs → f` for `f ∈ fs`). -/
theorem qef_wrapAnd_mem {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (fs : List PForm) {f : PForm} (hf : f ∈ fs)
    (hmax : ∀ g ∈ fs, g.maxVarSucc ≤ base + defs.length)
    {K : Nat} (hK : ∀ g ∈ fs, g.formSize ≤ K) :
    QEFDerives Φ base defs avail ((wrapAnd fs).imp f)
      (fs.length * (10 * schemaMaxTree * (fs.length * (K + 5) + K + 15))) := by
  induction fs with
  | nil => cases hf
  | cons a rest ih =>
      have ha_m := hmax a List.mem_cons_self
      have hrest_m : ∀ g ∈ rest, g.maxVarSucc ≤ base + defs.length :=
        fun g hg => hmax g (List.mem_cons_of_mem _ hg)
      have ha_k := hK a List.mem_cons_self
      have hrest_k : ∀ g ∈ rest, g.formSize ≤ K :=
        fun g hg => hK g (List.mem_cons_of_mem _ hg)
      have hwr_m := maxVarSucc_wrapAnd_le hrest_m
      have hwr_s := formSize_wrapAnd_le hrest_k
      have hfull_m := maxVarSucc_wrapAnd_le hmax
      have hfull_s := formSize_wrapAnd_le hK
      have hrefl := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        (wrapAnd (a :: rest)) hfull_m
      have hwr_s' : (wrapAnd rest).formSize ≤ (rest.length + 1) * (K + 5) + 3 :=
        Nat.le_trans hwr_s (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) 3)
      let B := (a :: rest).length * (K + 5) + K + 15
      have hb_full : (wrapAnd (a :: rest)).formSize + 1 ≤ B := by
        dsimp [B]; simp only [List.length_cons] at hfull_s ⊢; omega
      have hb_and : max (wrapAnd (a :: rest)).formSize (a.formSize + (wrapAnd rest).formSize + 6) + 1 ≤ B := by
        dsimp [B]; simp only [List.length_cons] at hfull_s ⊢; omega
      rcases List.mem_cons.mp hf with rfl | hf_rest
      · have hproj := qef_and_left_under hrefl hfull_m ha_m hwr_m
        refine hproj.mono (fun _ h => h) ?_
        have m1 := sch_k_le (k1 := 1) (k2 := 1) ((wrapAnd (f :: rest)).formSize + 1) B (by omega) hb_full
        have m2 := sch_k_le (k1 := 4) (k2 := 4)
          (max (wrapAnd (f :: rest)).formSize (f.formSize + (wrapAnd rest).formSize + 6) + 1) B
          (by omega) hb_and
        have hstep : 5 * (schemaMaxTree * B) ≤
            (f :: rest).length * (10 * schemaMaxTree * B) := by
          have hs := sch_k_le (k1 := 5) (k2 := 10) B B (by omega) (Nat.le_refl _)
          have hpos : 0 < (f :: rest).length := by simp
          calc 5 * (schemaMaxTree * B) ≤ 10 * (schemaMaxTree * B) := hs
            _ = 10 * schemaMaxTree * B := by ring
            _ ≤ (f :: rest).length * (10 * schemaMaxTree * B) :=
                Nat.le_mul_of_pos_left (10 * schemaMaxTree * B) hpos
        have h5 : schemaMaxTree * ((wrapAnd (f :: rest)).formSize + 1) +
            4 * (schemaMaxTree * (max (wrapAnd (f :: rest)).formSize
              (f.formSize + (wrapAnd rest).formSize + 6) + 1)) ≤
            5 * (schemaMaxTree * B) := by omega
        dsimp only [B] at hstep
        have hstep' : 5 * (schemaMaxTree * B) ≤
            (f :: rest).length * (10 * schemaMaxTree * ((f :: rest).length * (K + 5) + K + 15)) :=
          hstep
        exact Nat.le_trans h5 hstep'
      · have hright := qef_and_right_under hrefl hfull_m ha_m hwr_m
        have iht := ih hf_rest hrest_m hrest_k
        have hf_m := hrest_m f hf_rest
        have hf_k := hrest_k f hf_rest
        have htr := qef_imp_trans hright iht hfull_m hwr_m hf_m
        refine htr.mono (fun _ h => h) ?_
        have hb_tr : max (wrapAnd (a :: rest)).formSize (max (wrapAnd rest).formSize f.formSize) + 1 ≤ B := by
          dsimp [B]; simp only [List.length_cons] at hfull_s ⊢; omega
        have m1 := sch_k_le (k1 := 1) (k2 := 1) ((wrapAnd (a :: rest)).formSize + 1) B (by omega) hb_full
        have m2 := sch_k_le (k1 := 4) (k2 := 4)
          (max (wrapAnd (a :: rest)).formSize (a.formSize + (wrapAnd rest).formSize + 6) + 1) B
          (by omega) hb_and
        have m3 := sch_k_le (k1 := 3) (k2 := 3)
          (max (wrapAnd (a :: rest)).formSize (max (wrapAnd rest).formSize f.formSize) + 1) B
          (by omega) hb_tr
        have h_mul : rest.length * (K + 5) ≤ (a :: rest).length * (K + 5) :=
          Nat.mul_le_mul_right _ (by simp [List.length_cons])
        have m_rec : rest.length * (10 * schemaMaxTree * (rest.length * (K + 5) + K + 15)) ≤
            rest.length * (10 * schemaMaxTree * B) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
          dsimp [B] at h_mul ⊢; exact Nat.add_le_add_right (Nat.add_le_add_right h_mul _) _
        have htot : rest.length * (10 * schemaMaxTree * (rest.length * (K + 5) + K + 15)) +
            8 * (schemaMaxTree * B) ≤ (rest.length + 1) * (10 * schemaMaxTree * B) := by
          have : 8 * (schemaMaxTree * B) ≤ 10 * schemaMaxTree * B := by
            have := sch_k_le (k1 := 8) (k2 := 10) B B (by omega) (Nat.le_refl _)
            calc 8 * (schemaMaxTree * B) ≤ 10 * (schemaMaxTree * B) := this
              _ = 10 * schemaMaxTree * B := by ring
          calc rest.length * (10 * schemaMaxTree * (rest.length * (K + 5) + K + 15)) + 8 * (schemaMaxTree * B)
              ≤ rest.length * (10 * schemaMaxTree * B) + 10 * schemaMaxTree * B :=
                Nat.add_le_add m_rec this
            _ = (rest.length + 1) * (10 * schemaMaxTree * B) := by ring
        have hpart : schemaMaxTree * ((wrapAnd (a :: rest)).formSize + 1) +
            4 * (schemaMaxTree * (max (wrapAnd (a :: rest)).formSize
              (a.formSize + (wrapAnd rest).formSize + 6) + 1)) +
            3 * (schemaMaxTree * (max (wrapAnd (a :: rest)).formSize
              (max (wrapAnd rest).formSize f.formSize) + 1)) ≤
            8 * (schemaMaxTree * B) := by omega
        calc _ ≤ rest.length * (10 * schemaMaxTree * (rest.length * (K + 5) + K + 15)) +
                8 * (schemaMaxTree * B) := by omega
          _ ≤ (rest.length + 1) * (10 * schemaMaxTree * B) := htot
          _ = (a :: rest).length * (10 * schemaMaxTree * B) := by simp [List.length_cons]

/-- Inject any `f ∈ fs` into `wrapOr fs`. -/
theorem qef_wrapOr_mem {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (fs : List PForm) {f : PForm} (hf : f ∈ fs)
    (hmax : ∀ g ∈ fs, g.maxVarSucc ≤ base + defs.length)
    {K : Nat} (hK : ∀ g ∈ fs, g.formSize ≤ K) :
    QEFDerives Φ base defs avail (f.imp (wrapOr fs))
      (fs.length * (6 * schemaMaxTree * (fs.length * (K + 3) + K + 10))) := by
  induction fs with
  | nil => cases hf
  | cons a rest ih =>
      have ha_m := hmax a List.mem_cons_self
      have hrest_m : ∀ g ∈ rest, g.maxVarSucc ≤ base + defs.length :=
        fun g hg => hmax g (List.mem_cons_of_mem _ hg)
      have ha_k := hK a List.mem_cons_self
      have hrest_k : ∀ g ∈ rest, g.formSize ≤ K :=
        fun g hg => hK g (List.mem_cons_of_mem _ hg)
      have hwr_m := maxVarSucc_wrapOr_le hrest_m
      have hwr_s := formSize_wrapOr_le hrest_k
      have hf_m := hmax f hf
      have hf_k := hK f hf
      have hwr_s' : (wrapOr rest).formSize ≤ (a :: rest).length * (K + 3) + 1 :=
        Nat.le_trans hwr_s (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simp [List.length_cons])) 1)
      let B := (a :: rest).length * (K + 3) + K + 10
      rcases List.mem_cons.mp hf with rfl | hf_rest
      · have hrefl := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) f hf_m
        have hinl := qef_or_inl_under hrefl hf_m hf_m hwr_m
        refine hinl.mono (fun _ h => h) ?_
        have h1 : f.formSize + 1 ≤ B := by dsimp [B]; omega
        have h2 : max f.formSize (max f.formSize (wrapOr rest).formSize) + 1 ≤ B := by
          dsimp [B]; simp only [List.length_cons] at hwr_s'; omega
        have m1 := sch_k_le (k1 := 1) (k2 := 1) (f.formSize + 1) B (by omega) h1
        have m2 := sch_k_le (k1 := 2) (k2 := 2) (max f.formSize (max f.formSize (wrapOr rest).formSize) + 1)
          B (by omega) h2
        have h3 : 3 * (schemaMaxTree * B) ≤ (f :: rest).length * (6 * schemaMaxTree * B) := by
          have hs := sch_k_le (k1 := 3) (k2 := 6) B B (by omega) (Nat.le_refl _)
          have hpos : 0 < (f :: rest).length := by simp
          calc 3 * (schemaMaxTree * B) ≤ 6 * (schemaMaxTree * B) := hs
            _ = 6 * schemaMaxTree * B := by ring
            _ ≤ (f :: rest).length * (6 * schemaMaxTree * B) :=
                Nat.le_mul_of_pos_left (6 * schemaMaxTree * B) hpos
        have h_sum : schemaMaxTree * (f.formSize + 1) +
            2 * (schemaMaxTree * (max f.formSize (max f.formSize (wrapOr rest).formSize) + 1)) ≤
            3 * (schemaMaxTree * B) := by omega
        dsimp only [B] at h3
        exact Nat.le_trans h_sum h3
      · have iht := ih hf_rest hrest_m hrest_k
        have hinr := qef_or_inr_under iht hf_m ha_m hwr_m
        refine hinr.mono (fun _ h => h) ?_
        have h1 : max f.formSize (max a.formSize (wrapOr rest).formSize) + 1 ≤ B := by
          dsimp [B]; simp only [List.length_cons] at hwr_s'; omega
        have m1 := sch_k_le (k1 := 2) (k2 := 2) (max f.formSize (max a.formSize (wrapOr rest).formSize) + 1)
          B (by omega) h1
        have h_mul : rest.length * (K + 3) ≤ (a :: rest).length * (K + 3) :=
          Nat.mul_le_mul_right _ (by simp [List.length_cons])
        have m_rec : rest.length * (6 * schemaMaxTree * (rest.length * (K + 3) + K + 10)) ≤
            rest.length * (6 * schemaMaxTree * B) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
          dsimp [B] at h_mul ⊢; exact Nat.add_le_add_right (Nat.add_le_add_right h_mul _) _
        have htot : rest.length * (6 * schemaMaxTree * (rest.length * (K + 3) + K + 10)) +
            2 * (schemaMaxTree * B) ≤ (rest.length + 1) * (6 * schemaMaxTree * B) := by
          have h26 := sch_k_le (k1 := 2) (k2 := 6) B B (by omega) (Nat.le_refl _)
          calc rest.length * (6 * schemaMaxTree * (rest.length * (K + 3) + K + 10)) + 2 * (schemaMaxTree * B)
              ≤ rest.length * (6 * schemaMaxTree * B) + 6 * schemaMaxTree * B := by
                have : 2 * (schemaMaxTree * B) ≤ 6 * schemaMaxTree * B := by
                  calc 2 * (schemaMaxTree * B) ≤ 6 * (schemaMaxTree * B) := h26
                    _ = 6 * schemaMaxTree * B := by ring
                exact Nat.add_le_add m_rec this
            _ = (rest.length + 1) * (6 * schemaMaxTree * B) := by ring
        calc _ ≤ rest.length * (6 * schemaMaxTree * (rest.length * (K + 3) + K + 10)) +
                2 * (schemaMaxTree * B) := by omega
          _ ≤ (rest.length + 1) * (6 * schemaMaxTree * B) := htot
          _ = (a :: rest).length * (6 * schemaMaxTree * B) := by simp [List.length_cons]

/-- Build `H → wrapAnd fs` from pointwise derivations `H → f` (`f ∈ fs`). -/
theorem qef_wrapAnd_intro {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length)
    (fs : List PForm) (hmax : ∀ g ∈ fs, g.maxVarSucc ≤ base + defs.length)
    {K cStep : Nat} (hK : ∀ g ∈ fs, g.formSize ≤ K)
    (hstep : ∀ f ∈ fs, QEFDerives Φ base defs avail (H.imp f) cStep) :
    QEFDerives Φ base defs avail (H.imp (wrapAnd fs))
      ((fs.length + 1) * (cStep + 4 * schemaMaxTree * (H.formSize + fs.length * (K + 5) + K + 10))) := by
  induction fs with
  | nil =>
      refine (qef_imp_top H hmH).mono (fun _ h => h) ?_
      have hm := sch_k_le (k1 := 1) (k2 := 4) (H.formSize + 1) (H.formSize + 0 * (K + 5) + K + 10)
        (by omega) (by omega)
      simpa [Nat.mul_assoc] using Nat.le_trans hm (Nat.le_add_left _ cStep)
  | cons a rest ih =>
      have ha_m := hmax a List.mem_cons_self
      have hrest_m : ∀ g ∈ rest, g.maxVarSucc ≤ base + defs.length :=
        fun g hg => hmax g (List.mem_cons_of_mem _ hg)
      have ha_k := hK a List.mem_cons_self
      have hrest_k : ∀ g ∈ rest, g.formSize ≤ K :=
        fun g hg => hK g (List.mem_cons_of_mem _ hg)
      have h1 := hstep a List.mem_cons_self
      have h2 := ih hrest_m hrest_k fun f hf => hstep f (List.mem_cons_of_mem _ hf)
      have hwr_m := maxVarSucc_wrapAnd_le hrest_m
      have hwr_s := formSize_wrapAnd_le hrest_k
      have hand := qef_and_intro_under h1 h2 hmH ha_m hwr_m
      refine hand.mono (fun _ h => h) ?_
      let B := H.formSize + (a :: rest).length * (K + 5) + K + 10
      have hle_mul : rest.length * (K + 5) ≤ (rest.length + 1) * (K + 5) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hwr_s' : (wrapAnd rest).formSize ≤ (rest.length + 1) * (K + 5) + 3 :=
        Nat.le_trans hwr_s (Nat.add_le_add_right hle_mul 3)
      have hm := sch_k_le (k1 := 3) (k2 := 4) (max H.formSize (max a.formSize (wrapAnd rest).formSize) + 1)
        B (by omega) (by dsimp [B]; omega)
      have hrec := qef_cost_step_le (n := rest.length + 1) (c := cStep) (C := cStep)
        (k1 := 4) (k2 := 4) (M1 := H.formSize + rest.length * (K + 5) + K + 10) (M2 := B)
        (Nat.le_refl _) (Nat.le_refl _) (by dsimp [B]; omega)
      have hsub : (rest.length + 1) * (cStep + 4 * schemaMaxTree * (H.formSize + rest.length * (K + 5) + K + 10)) ≤
          (rest.length + 1) * (cStep + 4 * schemaMaxTree * B) := by
        refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)
        have := sch_k_le (k1 := 4) (k2 := 4) (H.formSize + rest.length * (K + 5) + K + 10) B
          (by omega) (by dsimp [B]; omega)
        calc 4 * schemaMaxTree * (H.formSize + rest.length * (K + 5) + K + 10)
            = 4 * (schemaMaxTree * (H.formSize + rest.length * (K + 5) + K + 10)) := by ring
          _ ≤ 4 * (schemaMaxTree * B) := this
          _ = 4 * schemaMaxTree * B := by ring
      calc cStep + (rest.length + 1) * (cStep + 4 * schemaMaxTree *
              (H.formSize + rest.length * (K + 5) + K + 10)) +
              3 * (schemaMaxTree * (max H.formSize (max a.formSize (wrapAnd rest).formSize) + 1))
          ≤ cStep + (rest.length + 1) * (cStep + 4 * schemaMaxTree * B) + 4 * (schemaMaxTree * B) := by
            omega
        _ = (rest.length + 2) * (cStep + 4 * schemaMaxTree * B) := by ring
        _ = ((a :: rest).length + 1) * (cStep + 4 * schemaMaxTree * B) := by simp [List.length_cons]

/-- Eliminate `wrapOr fs` under `H` into goal `G`, given `H → (f → G)` for every `f ∈ fs`. -/
theorem qef_wrapOr_elim_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (H G : PForm) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmG : G.maxVarSucc ≤ base + defs.length)
    (fs : List PForm) (hmax : ∀ g ∈ fs, g.maxVarSucc ≤ base + defs.length)
    {K cStep : Nat} (hK : ∀ g ∈ fs, g.formSize ≤ K)
    (hstep : ∀ f ∈ fs, QEFDerives Φ base defs avail (H.imp (f.imp G)) cStep) :
    QEFDerives Φ base defs avail (H.imp ((wrapOr fs).imp G))
      ((fs.length + 1) * (cStep + 24 * schemaMaxTree *
        (H.formSize + G.formSize + fs.length * (K + 3) + K + 10))) := by
  induction fs with
  | nil =>
      refine (qef_imp_const (qef_bot_imp G hmG) hmH (by simp [PForm.maxVarSucc, hmG])).mono
        (fun _ h => h) ?_
      let B := H.formSize + G.formSize + 0 * (K + 3) + K + 10
      have m1 := sch_k_le (k1 := 1) (k2 := 1) (G.formSize + 1) B (by omega) (by dsimp [B]; omega)
      have m2 := sch_k_le (k1 := 2) (k2 := 2) (max H.formSize (PForm.bot.imp G).formSize + 1) B
        (by omega) (by dsimp [B]; simp only [PForm.formSize]; omega)
      have h24 : 3 * (schemaMaxTree * B) ≤ 24 * schemaMaxTree * B := by
        simpa [Nat.mul_assoc] using sch_k_le (k1 := 3) (k2 := 24) B B (by omega) (Nat.le_refl _)
      simp only [List.length_nil] at m1 m2 h24 ⊢
      dsimp only [B] at m1 m2 h24
      omega
  | cons a rest ih =>
      have ha_m := hmax a List.mem_cons_self
      have hrest_m : ∀ g ∈ rest, g.maxVarSucc ≤ base + defs.length :=
        fun g hg => hmax g (List.mem_cons_of_mem _ hg)
      have ha_k := hK a List.mem_cons_self
      have hrest_k : ∀ g ∈ rest, g.formSize ≤ K :=
        fun g hg => hK g (List.mem_cons_of_mem _ hg)
      have hwr_m := maxVarSucc_wrapOr_le hrest_m
      have hwr_s := formSize_wrapOr_le hrest_k
      have ha_step := hstep a List.mem_cons_self
      have hrest_step := ih hrest_m hrest_k fun f hf => hstep f (List.mem_cons_of_mem _ hf)
      let M0 := max a.formSize (max (wrapOr rest).formSize G.formSize) + 1
      have hbase_or := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        schemaOrElim_ex (by decide) a (wrapOr rest) G PForm.bot (M := M0) (by omega)
        (by omega) (by omega) (by omega) (by simp [PForm.formSize]; omega)
        ha_m hwr_m hmG (by simp [PForm.maxVarSucc])
      simp only [v0, v1, v2, PForm.or, PForm.neg, PForm.subst, mkSub4] at hbase_or
      have hlift_m : ((a.imp G).imp (((wrapOr rest).imp G).imp ((a.or (wrapOr rest)).imp G))).maxVarSucc ≤
          base + defs.length := by
        simp only [PForm.maxVarSucc, maxVarSucc_or, Nat.max_le]
        exact ⟨⟨ha_m, hmG⟩, ⟨⟨hwr_m, hmG⟩, ⟨⟨ha_m, hwr_m⟩, hmG⟩⟩⟩
      have hlift := qef_imp_const hbase_or hmH hlift_m
      have h1 := qef_mp_under hlift ha_step hmH (by simp [PForm.maxVarSucc, ha_m, hmG])
        (by simp [PForm.maxVarSucc, ha_m, hwr_m, hmG])
      have h2 := qef_mp_under h1 hrest_step hmH (by simp [PForm.maxVarSucc, hwr_m, hmG])
        (by simp [PForm.maxVarSucc, ha_m, hwr_m, hmG])
      refine h2.mono (fun _ h => h) ?_
      have hwr_s' : (wrapOr rest).formSize ≤ (rest.length + 1) * (K + 3) + 1 :=
        Nat.le_trans hwr_s (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) 1)
      let B := H.formSize + G.formSize + (a :: rest).length * (K + 3) + K + 10
      have hM0 : M0 ≤ B := by dsimp [M0, B]; omega
      have m0 := sch_mul_le hM0
      have m1 := sch_k_le (k1 := 2) (k2 := 2)
        (max H.formSize ((a.imp G).imp (((wrapOr rest).imp G).imp ((a.or (wrapOr rest)).imp G))).formSize + 1)
        (4 * B) (by omega) (by
          dsimp [B]; simp only [PForm.formSize, formSize_or] at hwr_s' ⊢; omega)
      have m2 := sch_k_le (k1 := 3) (k2 := 3)
        (max H.formSize (max (a.imp G).formSize (((wrapOr rest).imp G).imp ((a.or (wrapOr rest)).imp G)).formSize) + 1)
        (2 * B) (by omega) (by
          dsimp [B]; simp only [PForm.formSize, formSize_or] at hwr_s' ⊢; omega)
      have m3 := sch_k_le (k1 := 3) (k2 := 3)
        (max H.formSize (max ((wrapOr rest).imp G).formSize ((a.or (wrapOr rest)).imp G).formSize) + 1)
        (2 * B) (by omega) (by
          dsimp [B]; simp only [PForm.formSize, formSize_or] at hwr_s' ⊢; omega)
      have h_mul2 : schemaMaxTree * (2 * B) = 2 * (schemaMaxTree * B) := by ring
      have h_mul4 : schemaMaxTree * (4 * B) = 4 * (schemaMaxTree * B) := by ring
      have h_sub : (rest.length + 1) * (cStep + 24 * schemaMaxTree *
            (H.formSize + G.formSize + rest.length * (K + 3) + K + 10)) ≤
          (rest.length + 1) * (cStep + 24 * schemaMaxTree * B) := by
        refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)
        have h_mul : rest.length * (K + 3) ≤ (rest.length + 1) * (K + 3) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        have := sch_k_le (k1 := 24) (k2 := 24) (H.formSize + G.formSize + rest.length * (K + 3) + K + 10)
          B (by omega) (by dsimp [B]; omega)
        calc 24 * schemaMaxTree * (H.formSize + G.formSize + rest.length * (K + 3) + K + 10)
            = 24 * (schemaMaxTree * (H.formSize + G.formSize + rest.length * (K + 3) + K + 10)) := by ring
          _ ≤ 24 * (schemaMaxTree * B) := this
          _ = 24 * schemaMaxTree * B := by ring
      let t1 := (a.imp G).imp (((wrapOr rest).imp G).imp ((a.or (wrapOr rest)).imp G))
      let t2 := ((wrapOr rest).imp G).imp ((a.or (wrapOr rest)).imp G)
      let t3 := (a.or (wrapOr rest)).imp G
      have h_top : schemaMaxTree * M0 + 2 * (schemaMaxTree * (max H.formSize t1.formSize + 1)) +
          3 * (schemaMaxTree * (max H.formSize (max (a.imp G).formSize t2.formSize) + 1)) +
          3 * (schemaMaxTree * (max H.formSize (max ((wrapOr rest).imp G).formSize t3.formSize) + 1)) ≤
          24 * schemaMaxTree * B := by
        have hx : 21 * (schemaMaxTree * B) ≤ 24 * schemaMaxTree * B := by
          have := sch_k_le (k1 := 21) (k2 := 24) B B (by omega) (Nat.le_refl _)
          calc 21 * (schemaMaxTree * B) ≤ 24 * (schemaMaxTree * B) := this
            _ = 24 * schemaMaxTree * B := by ring
        have h1' : schemaMaxTree * M0 ≤ schemaMaxTree * B := m0
        have h2' : 2 * (schemaMaxTree * (max H.formSize t1.formSize + 1)) ≤ 8 * (schemaMaxTree * B) := by
          rw [h_mul4] at m1
          calc 2 * (schemaMaxTree * (max H.formSize t1.formSize + 1))
              ≤ 2 * (4 * (schemaMaxTree * B)) := m1
            _ = 8 * (schemaMaxTree * B) := by ring
        have h3' : 3 * (schemaMaxTree * (max H.formSize (max (a.imp G).formSize t2.formSize) + 1)) ≤
            6 * (schemaMaxTree * B) := by
          rw [h_mul2] at m2
          calc 3 * (schemaMaxTree * (max H.formSize (max (a.imp G).formSize t2.formSize) + 1))
              ≤ 3 * (2 * (schemaMaxTree * B)) := m2
            _ = 6 * (schemaMaxTree * B) := by ring
        have h4' : 3 * (schemaMaxTree * (max H.formSize (max ((wrapOr rest).imp G).formSize t3.formSize) + 1)) ≤
            6 * (schemaMaxTree * B) := by
          rw [h_mul2] at m3
          calc 3 * (schemaMaxTree * (max H.formSize (max ((wrapOr rest).imp G).formSize t3.formSize) + 1))
              ≤ 3 * (2 * (schemaMaxTree * B)) := m3
            _ = 6 * (schemaMaxTree * B) := by ring
        omega
      dsimp only [t1, t2, t3, PForm.or, PForm.neg] at h_top
      calc _ ≤ cStep + (rest.length + 1) * (cStep + 24 * schemaMaxTree * B) + 24 * schemaMaxTree * B := by
            omega
        _ = (rest.length + 2) * (cStep + 24 * schemaMaxTree * B) := by ring
        _ = ((a :: rest).length + 1) * (cStep + 24 * schemaMaxTree * B) := by simp [List.length_cons]

/-- Lift pointwise coordinate annotation compatibility over `wrapAnd (filterMap ...)`. -/
theorem qef_wrapAnd_filterMap_imp {α : Type*} {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length)
    (xs : List α) (f₁ f₂ : α → Option PForm) {K cStep : Nat}
    (hf1_max : ∀ a ∈ xs, ∀ p, f₁ a = some p → p.maxVarSucc ≤ base + defs.length)
    (hf2_max : ∀ a ∈ xs, ∀ p, f₂ a = some p → p.maxVarSucc ≤ base + defs.length)
    (hf1_k : ∀ a ∈ xs, ∀ p, f₁ a = some p → p.formSize ≤ K)
    (hf2_k : ∀ a ∈ xs, ∀ p, f₂ a = some p → p.formSize ≤ K)
    (hsame : ∀ a ∈ xs, (f₁ a).isSome = (f₂ a).isSome)
    (hstep : ∀ a ∈ xs, ∀ p₁ p₂, f₁ a = some p₁ → f₂ a = some p₂ →
      QEFDerives Φ base defs avail (H.imp (p₁.imp p₂)) cStep) :
    QEFDerives Φ base defs avail
      (H.imp ((wrapAnd (xs.filterMap f₁)).imp (wrapAnd (xs.filterMap f₂))))
      ((xs.length + 1) * (cStep + 250 * schemaMaxTree *
        (H.formSize + xs.length * (K + 5) + K + 10))) := by
  induction xs with
  | nil =>
      refine (qef_imp_const (qef_imp_refl PForm.top (by simp [maxVarSucc_top]))
        hmH (by simp [PForm.maxVarSucc, maxVarSucc_top])).mono (fun _ h => h) ?_
      let B := H.formSize + 0 * (K + 5) + K + 10
      have m1 := sch_k_le (k1 := 1) (k2 := 1) (PForm.top.formSize + 1) B (by omega)
        (by dsimp [B, PForm.top, PForm.formSize]; omega)
      have m2 := sch_k_le (k1 := 2) (k2 := 2) (max H.formSize (PForm.top.imp PForm.top).formSize + 1)
        B (by omega) (by dsimp [B, PForm.top, PForm.formSize]; omega)
      have h250 : 3 * (schemaMaxTree * B) ≤ 250 * schemaMaxTree * B := by
        have := sch_k_le (k1 := 3) (k2 := 250) B B (by omega) (Nat.le_refl _)
        calc 3 * (schemaMaxTree * B) ≤ 250 * (schemaMaxTree * B) := this
          _ = 250 * schemaMaxTree * B := by ring
      simp only [List.length_nil] at m1 m2 h250 ⊢
      dsimp only [B] at m1 m2 h250
      omega
  | cons x xs ih =>
      have ih_t := ih
        (fun a ha => hf1_max a (List.mem_cons_of_mem _ ha))
        (fun a ha => hf2_max a (List.mem_cons_of_mem _ ha))
        (fun a ha => hf1_k a (List.mem_cons_of_mem _ ha))
        (fun a ha => hf2_k a (List.mem_cons_of_mem _ ha))
        (fun a ha => hsame a (List.mem_cons_of_mem _ ha))
        (fun a ha => hstep a (List.mem_cons_of_mem _ ha))
      have hxs1_m : (wrapAnd (xs.filterMap f₁)).maxVarSucc ≤ base + defs.length :=
        maxVarSucc_wrapAnd_le fun p hp => by
          rcases List.mem_filterMap.mp hp with ⟨a, ha, hfa⟩
          exact hf1_max a (List.mem_cons_of_mem _ ha) p hfa
      have hxs2_m : (wrapAnd (xs.filterMap f₂)).maxVarSucc ≤ base + defs.length :=
        maxVarSucc_wrapAnd_le fun p hp => by
          rcases List.mem_filterMap.mp hp with ⟨a, ha, hfa⟩
          exact hf2_max a (List.mem_cons_of_mem _ ha) p hfa
      have hxs1_s : (wrapAnd (xs.filterMap f₁)).formSize ≤ xs.length * (K + 5) + 3 :=
        Nat.le_trans (formSize_wrapAnd_le fun p hp => by
          rcases List.mem_filterMap.mp hp with ⟨a, ha, hfa⟩
          exact hf1_k a (List.mem_cons_of_mem _ ha) p hfa)
          (by have := List.length_filterMap_le (l := xs) (f := f₁); nlinarith)
      have hxs2_s : (wrapAnd (xs.filterMap f₂)).formSize ≤ xs.length * (K + 5) + 3 :=
        Nat.le_trans (formSize_wrapAnd_le fun p hp => by
          rcases List.mem_filterMap.mp hp with ⟨a, ha, hfa⟩
          exact hf2_k a (List.mem_cons_of_mem _ ha) p hfa)
          (by have := List.length_filterMap_le (l := xs) (f := f₂); nlinarith)
      have hs := hsame x List.mem_cons_self
      let B := H.formSize + (x :: xs).length * (K + 5) + K + 10
      have hle_mul : xs.length * (K + 5) ≤ (xs.length + 1) * (K + 5) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      cases hf1 : f₁ x with
      | none =>
          cases hf2 : f₂ x with
          | none =>
              simp only [List.filterMap_cons, hf1, hf2]
              refine ih_t.mono (fun _ h => h) ?_
              have hsub : (xs.length + 1) * (cStep + 250 * schemaMaxTree *
                    (H.formSize + xs.length * (K + 5) + K + 10)) ≤
                  (xs.length + 1) * (cStep + 250 * schemaMaxTree * B) := by
                refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)
                have := sch_k_le (k1 := 250) (k2 := 250)
                  (H.formSize + xs.length * (K + 5) + K + 10) B (by omega)
                  (by dsimp [B]; omega)
                calc 250 * schemaMaxTree * (H.formSize + xs.length * (K + 5) + K + 10)
                    = 250 * (schemaMaxTree * (H.formSize + xs.length * (K + 5) + K + 10)) := by ring
                  _ ≤ 250 * (schemaMaxTree * B) := this
                  _ = 250 * schemaMaxTree * B := by ring
              dsimp only [B] at hsub
              exact Nat.le_trans hsub (Nat.mul_le_mul_right _ (by simp [List.length_cons]))
          | some p2 => rw [hf1, hf2] at hs; simp at hs
      | some p1 =>
          cases hf2 : f₂ x with
          | none => rw [hf1, hf2] at hs; simp at hs
          | some p2 =>
              simp only [List.filterMap_cons, hf1, hf2, wrapAnd]
              have hp1_m := hf1_max x List.mem_cons_self p1 hf1
              have hp2_m := hf2_max x List.mem_cons_self p2 hf2
              have hp1_k := hf1_k x List.mem_cons_self p1 hf1
              have hp2_k := hf2_k x List.mem_cons_self p2 hf2
              have hxy := hstep x List.mem_cons_self p1 p2 hf1 hf2
              let w1 := wrapAnd (xs.filterMap f₁)
              let w2 := wrapAnd (xs.filterMap f₂)
              have hw1_m : w1.maxVarSucc ≤ base + defs.length := hxs1_m
              have hw2_m : w2.maxVarSucc ≤ base + defs.length := hxs2_m
              have h_lhs_m : (p1.and w1).maxVarSucc ≤ base + defs.length := by
                rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hp1_m, hw1_m⟩
              have hl0 := qef_and_left (Φ := Φ) (base := base) (defs := defs) (avail := avail)
                p1 w1 hp1_m hw1_m
              have hl := qef_imp_const hl0 hmH (by simp [PForm.maxVarSucc, h_lhs_m, hp1_m])
              have hr0 := qef_and_right (Φ := Φ) (base := base) (defs := defs) (avail := avail)
                p1 w1 hp1_m hw1_m
              have hr := qef_imp_const hr0 hmH (by simp [PForm.maxVarSucc, h_lhs_m, hw1_m])
              have h_t1 := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
                schemaImpTrans_ex (by decide) (p1.and w1) p1 p2 PForm.bot
                (M := max (p1.and w1).formSize (max p1.formSize p2.formSize) + 1) (by omega)
                (by omega) (by omega) (by omega) (by simp only [PForm.formSize]; omega)
                h_lhs_m hp1_m hp2_m (by simp [PForm.maxVarSucc])
              simp only [v0, v1, v2, PForm.subst, mkSub4] at h_t1
              have h_t1H := qef_imp_const h_t1 hmH (by simp [PForm.maxVarSucc, h_lhs_m, hp1_m, hp2_m])
              have h_to_p2 := qef_mp_under (qef_mp_under h_t1H hl hmH
                (by simp [PForm.maxVarSucc, h_lhs_m, hp1_m])
                (by simp [PForm.maxVarSucc, h_lhs_m, hp1_m, hp2_m])) hxy hmH
                (by simp [PForm.maxVarSucc, hp1_m, hp2_m])
                (by simp [PForm.maxVarSucc, h_lhs_m, hp2_m])
              have h_t2 := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
                schemaImpTrans_ex (by decide) (p1.and w1) w1 w2 PForm.bot
                (M := max (p1.and w1).formSize (max w1.formSize w2.formSize) + 1) (by omega)
                (by omega) (by omega) (by omega) (by simp only [PForm.formSize]; omega)
                h_lhs_m hw1_m hw2_m (by simp [PForm.maxVarSucc])
              simp only [v0, v1, v2, PForm.subst, mkSub4] at h_t2
              have h_t2H := qef_imp_const h_t2 hmH (by simp [PForm.maxVarSucc, h_lhs_m, hw1_m, hw2_m])
              have h_to_w2 := qef_mp_under (qef_mp_under h_t2H hr hmH
                (by simp [PForm.maxVarSucc, h_lhs_m, hw1_m])
                (by simp [PForm.maxVarSucc, h_lhs_m, hw1_m, hw2_m])) ih_t hmH
                (by simp [PForm.maxVarSucc, hw1_m, hw2_m])
                (by simp [PForm.maxVarSucc, h_lhs_m, hw2_m])
              have h_comb := qef_of_closed4 (Φ := Φ) (base := base) (defs := defs) (avail := avail)
                schemaAndIntroUnder_ex (by decide) (p1.and w1) p2 w2 PForm.bot
                (M := max (p1.and w1).formSize (max p2.formSize w2.formSize) + 1) (by omega)
                (by omega) (by omega) (by omega) (by simp only [PForm.formSize]; omega)
                h_lhs_m hp2_m hw2_m (by simp [PForm.maxVarSucc])
              change QEFDerives Φ base defs avail
                (((p1.and w1).imp p2).imp (((p1.and w1).imp w2).imp ((p1.and w1).imp (p2.and w2)))) _ at h_comb
              have h_pw2_m : (p2.and w2).maxVarSucc ≤ base + defs.length := by
                rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hp2_m, hw2_m⟩
              have h_combH := qef_imp_const h_comb hmH
                (by simp [PForm.maxVarSucc, h_lhs_m, hp2_m, hw2_m, h_pw2_m])
              have h_fin := qef_mp_under (qef_mp_under h_combH h_to_p2 hmH
                (by simp [PForm.maxVarSucc, h_lhs_m, hp2_m])
                (by simp [PForm.maxVarSucc, h_lhs_m, hw2_m, h_pw2_m])) h_to_w2 hmH
                (by simp [PForm.maxVarSucc, h_lhs_m, hw2_m])
                (by simp [PForm.maxVarSucc, h_lhs_m, h_pw2_m])
              refine h_fin.mono (fun _ h => h) ?_
              have hw1_s : w1.formSize ≤ xs.length * (K + 5) + 3 := hxs1_s
              have hw2_s : w2.formSize ≤ xs.length * (K + 5) + 3 := hxs2_s
              have h_w1_B : w1.formSize + 1 ≤ B := by dsimp [B]; omega
              have h_w2_B : w2.formSize + 1 ≤ B := by dsimp [B]; omega
              have h_p1_B : p1.formSize + 1 ≤ B := by dsimp [B]; omega
              have h_p2_B : p2.formSize + 1 ≤ B := by dsimp [B]; omega
              have h_H_B : H.formSize + 1 ≤ B := by dsimp [B]; omega
              have h_pw1 : (p1.and w1).formSize + 1 ≤ B := by
                have := formSize_and p1 w1
                dsimp [B]; omega
              have h_pw2 : (p2.and w2).formSize + 1 ≤ B := by
                have := formSize_and p2 w2
                dsimp [B]; omega
              have s_sub : (xs.length + 1) * (cStep + 250 * schemaMaxTree *
                    (H.formSize + xs.length * (K + 5) + K + 10)) ≤
                  (xs.length + 1) * (cStep + 250 * schemaMaxTree * B) := by
                refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)
                have := sch_k_le (k1 := 250) (k2 := 250)
                  (H.formSize + xs.length * (K + 5) + K + 10) B (by omega)
                  (by dsimp [B]; omega)
                calc 250 * schemaMaxTree * (H.formSize + xs.length * (K + 5) + K + 10)
                    = 250 * (schemaMaxTree * (H.formSize + xs.length * (K + 5) + K + 10)) := by ring
                  _ ≤ 250 * (schemaMaxTree * B) := this
                  _ = 250 * schemaMaxTree * B := by ring
              have bound_le : ∀ {k M : Nat}, M ≤ 8 * B →
                  k * (schemaMaxTree * M) ≤ (8 * k) * (schemaMaxTree * B) := by
                intro k M hMB
                have := sch_k_le (k1 := k) (k2 := k) M (8 * B) (by omega) hMB
                calc k * (schemaMaxTree * M) ≤ k * (schemaMaxTree * (8 * B)) := this
                  _ = (8 * k) * (schemaMaxTree * B) := by ring
              have l1 := sch_mul_le (a := max p1.formSize w1.formSize + 1) (b := B)
                (by omega)
              have l2 := @bound_le 2 (max H.formSize ((p1.and w1).imp p1).formSize + 1)
                (by simp only [PForm.formSize]; omega)
              have r1 := sch_mul_le (a := max p1.formSize w1.formSize + 1) (b := B)
                (by omega)
              have r2 := @bound_le 2 (max H.formSize ((p1.and w1).imp w1).formSize + 1)
                (by simp only [PForm.formSize]; omega)
              have t1_1 := sch_mul_le
                (a := max (p1.and w1).formSize (max p1.formSize p2.formSize) + 1) (b := B)
                (by omega)
              have t1_2 := @bound_le 2 (max H.formSize (((p1.and w1).imp p1).imp
                ((p1.imp p2).imp ((p1.and w1).imp p2))).formSize + 1)
                (by simp only [PForm.formSize]; omega)
              have t1_3 := @bound_le 3 (max H.formSize (max ((p1.and w1).imp p1).formSize
                ((p1.imp p2).imp ((p1.and w1).imp p2)).formSize) + 1)
                (by simp only [PForm.formSize]; omega)
              have t1_4 := @bound_le 3 (max H.formSize (max (p1.imp p2).formSize
                ((p1.and w1).imp p2).formSize) + 1)
                (by simp only [PForm.formSize]; omega)
              have t2_1 := sch_mul_le
                (a := max (p1.and w1).formSize (max w1.formSize w2.formSize) + 1) (b := B)
                (by omega)
              have t2_2 := @bound_le 2 (max H.formSize (((p1.and w1).imp w1).imp
                ((w1.imp w2).imp ((p1.and w1).imp w2))).formSize + 1)
                (by simp only [PForm.formSize]; omega)
              have t2_3 := @bound_le 3 (max H.formSize (max ((p1.and w1).imp w1).formSize
                ((w1.imp w2).imp ((p1.and w1).imp w2)).formSize) + 1)
                (by simp only [PForm.formSize]; omega)
              have t2_4 := @bound_le 3 (max H.formSize (max (w1.imp w2).formSize
                ((p1.and w1).imp w2).formSize) + 1)
                (by simp only [PForm.formSize]; omega)
              have c_1 := sch_mul_le
                (a := max (p1.and w1).formSize (max p2.formSize w2.formSize) + 1) (b := B)
                (by omega)
              have c_2 := @bound_le 2 (max H.formSize (((p1.and w1).imp p2).imp
                (((p1.and w1).imp w2).imp ((p1.and w1).imp (p2.and w2)))).formSize + 1)
                (by simp only [PForm.formSize]; omega)
              have c_3 := @bound_le 3 (max H.formSize (max ((p1.and w1).imp p2).formSize
                (((p1.and w1).imp w2).imp ((p1.and w1).imp (p2.and w2))).formSize) + 1)
                (by simp only [PForm.formSize]; omega)
              have c_4 := @bound_le 3 (max H.formSize (max ((p1.and w1).imp w2).formSize
                ((p1.and w1).imp (p2.and w2)).formSize) + 1)
                (by simp only [PForm.formSize]; omega)
              have h_step : cStep + 229 * (schemaMaxTree * B) ≤ cStep + 250 * schemaMaxTree * B := by
                have := sch_k_le (k1 := 229) (k2 := 250) B B (by omega) (Nat.le_refl _)
                calc cStep + 229 * (schemaMaxTree * B) ≤ cStep + 250 * (schemaMaxTree * B) :=
                    Nat.add_le_add_left this cStep
                  _ = cStep + 250 * schemaMaxTree * B := by ring
              calc _ ≤ (xs.length + 1) * (cStep + 250 * schemaMaxTree * B) +
                    (cStep + 250 * schemaMaxTree * B) := by omega
                _ = (xs.length + 2) * (cStep + 250 * schemaMaxTree * B) := by ring
                _ = ((x :: xs).length + 1) * (cStep + 250 * schemaMaxTree * B) := by
                    simp [List.length_cons]
                _ = ((x :: xs).length + 1) *
                    (cStep + 250 * schemaMaxTree * (H.formSize + (x :: xs).length * (K + 5) + K + 10)) := rfl

/-! ## Local Policy Clause Size Bounds (`Φ.qprefix.length`-Parameterized) -/

/-- Upper bound `formSize (annoVarPForm s v a) ≤ 9`. -/
theorem formSize_annoVarPForm_le_nine (s v : Nat) (a : Option LDPol) :
    (annoVarPForm s v a).formSize ≤ 9 := by
  cases a with
  | none => simp [annoVarPForm, PForm.neg, PForm.formSize]
  | some p =>
      cases p <;> simp [annoVarPForm, PForm.and, PForm.neg, PForm.formSize]

/-- Prefix length of `annoPrefixList Φ x P τ` is at most `Φ.qprefix.length`. -/
theorem annoPrefixList_length_le_qprefix (Φ : PCNF) (x : Nat) (P : PolicyVars)
    (τ : List (Nat × LDPol)) :
    (annoPrefixList Φ x P τ).length ≤ Φ.qprefix.length := by
  dsimp only [annoPrefixList]
  have h1 : (((univVarsAsc Φ).zipIdx).filterMap fun (u, i) =>
      if levelOf Φ.qprefix u < levelOf Φ.qprefix x then
        some (annoVarPForm (P.setAt i) (P.valAt i) (irmLookup τ u))
      else none).length ≤ ((univVarsAsc Φ).zipIdx).length :=
    List.length_filterMap_le _ ((univVarsAsc Φ).zipIdx)
  rw [List.length_zipIdx] at h1
  exact Nat.le_trans h1 (univVarsAsc_length_le Φ)

/-- Clean `qprefix.length`-based `formSize` bound for `annoPForm`. -/
theorem cs24_annoPForm_formSize_le (Φ : PCNF) (x : Nat) (P : PolicyVars)
    (τ : List (Nat × LDPol)) :
    (annoPForm Φ x P τ).formSize ≤ Φ.qprefix.length * 14 + 3 := by
  have h1 := formSize_wrapAnd_le (K := 9) (fs := annoPrefixList Φ x P τ) fun f hf => by
    dsimp only [annoPrefixList] at hf
    rcases List.mem_filterMap.mp hf with ⟨⟨u, i⟩, _, hfeq⟩
    by_cases hlt : levelOf Φ.qprefix u < levelOf Φ.qprefix x
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hfeq
      subst hfeq
      exact formSize_annoVarPForm_le_nine _ _ _
    · simp only [hlt, ↓reduceIte] at hfeq; cases hfeq
  have hlen := annoPrefixList_length_le_qprefix Φ x P τ
  have hmul := Nat.mul_le_mul_right 14 hlen
  dsimp only [annoPForm]
  omega

/-- Clean `qprefix.length`-based `formSize` bound for `conLitPForm`. -/
theorem cs24_conLitPForm_formSize_le (Φ : PCNF) (P : PolicyVars) (l : IRMLit) :
    (conLitPForm Φ P l).formSize ≤ Φ.qprefix.length * 14 + 11 := by
  have ha := cs24_annoPForm_formSize_le Φ l.var P l.annot
  have hb : (irmLitBasePForm l).formSize ≤ 3 := by
    cases hs : l.sign <;> simp [irmLitBasePForm, hs, PForm.neg, PForm.formSize]
  have hcon : (conLitPForm Φ P l).formSize =
      (annoPForm Φ l.var P l.annot).formSize + (irmLitBasePForm l).formSize + 5 := by
    dsimp only [conLitPForm]; exact formSize_and _ _
  omega

/-- Clean `qprefix.length`-based `formSize` bound for `conClausePForm`. -/
theorem cs24_conClausePForm_formSize_le (Φ : PCNF) (P : PolicyVars) (c : IRMClause) :
    (conClausePForm Φ P c).formSize ≤ c.length * (Φ.qprefix.length * 14 + 14) + 1 := by
  have h1 := formSize_wrapOr_le (K := Φ.qprefix.length * 14 + 11)
    (fs := c.map (conLitPForm Φ P)) fun f hf => by
    rcases List.mem_map.mp hf with ⟨l, _, rfl⟩
    exact cs24_conLitPForm_formSize_le Φ P l
  dsimp only [conClausePForm] at h1 ⊢
  rw [List.length_map] at h1
  exact h1

/-! ## Universal Policy-Guard Peeling (`EF + ∀-red`) -/

/-- Nested right-associated implications `f₀ → (f₁ → ... → G)`. -/
def cs24WrapImp : List PForm → PForm → PForm
  | [], G => G
  | f :: fs, G => f.imp (cs24WrapImp fs G)

/-- Splitting an implication list over concatenation nests `cs24WrapImp`. -/
theorem cs24WrapImp_append (xs ys : List PForm) (G : PForm) :
    cs24WrapImp (xs ++ ys) G = cs24WrapImp xs (cs24WrapImp ys G) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cs24WrapImp, ih]

/-- Variable bound for `cs24WrapImp xs G` from bounds on `xs` and `G`. -/
theorem cs24WrapImp_maxVarSucc_le {xs : List PForm} {G : PForm} {N : Nat}
    (hx : ∀ f ∈ xs, f.maxVarSucc ≤ N) (hG : G.maxVarSucc ≤ N) :
    (cs24WrapImp xs G).maxVarSucc ≤ N := by
  induction xs with
  | nil => exact hG
  | cons x xs ih =>
      simp only [cs24WrapImp, PForm.maxVarSucc, Nat.max_le]
      exact ⟨hx x List.mem_cons_self, ih fun f hf => hx f (List.mem_cons_of_mem _ hf)⟩

/-- Formula-size upper bound for `cs24WrapImp xs G` when each antecedent has size `≤ K`. -/
theorem cs24WrapImp_formSize_le {xs : List PForm} {G : PForm} {K : Nat}
    (hx : ∀ f ∈ xs, f.formSize ≤ K) :
    (cs24WrapImp xs G).formSize ≤ xs.length * (K + 1) + G.formSize := by
  induction xs with
  | nil => simp [cs24WrapImp]
  | cons x xs ih =>
      have hx0 := hx x List.mem_cons_self
      have ih1 := ih fun f hf => hx f (List.mem_cons_of_mem _ hf)
      simp only [cs24WrapImp, PForm.formSize, List.length_cons]
      nlinarith

/-- Variable occurrence characterization for `cs24WrapImp xs G`. -/
theorem cs24WrapImp_occursIn_iff (v : Nat) (xs : List PForm) (G : PForm) :
    PForm.occursIn v (cs24WrapImp xs G) = true ↔
      (∃ f ∈ xs, PForm.occursIn v f = true) ∨ PForm.occursIn v G = true := by
  induction xs with
  | nil => simp [cs24WrapImp]
  | cons x xs ih =>
      simp only [cs24WrapImp, PForm.occursIn.eq_3, Bool.or_eq_true, ih]
      constructor
      · rintro (hx | ⟨f, hf, hfv⟩ | hG)
        · exact Or.inl ⟨x, List.mem_cons_self, hx⟩
        · exact Or.inl ⟨f, List.mem_cons_of_mem _ hf, hfv⟩
        · exact Or.inr hG
      · rintro (⟨f, hf, hfv⟩ | hG)
        · rcases List.mem_cons.mp hf with rfl | hf_rest
          · exact Or.inl hfv
          · exact Or.inr (Or.inl ⟨f, hf_rest, hfv⟩)
        · exact Or.inr (Or.inr hG)

/-- Substituting a Boolean for a non-occurring variable leaves `φ` unchanged. -/
theorem pformSubstBool_of_occursIn_false (u : Nat) (b : Bool) (φ : PForm)
    (h : PForm.occursIn u φ = false) : pformSubstBool u b φ = φ := by
  induction φ with
  | var v =>
      simp only [PForm.occursIn.eq_1, decide_eq_false_iff_not] at h
      by_cases hv : v = u
      · subst hv; exact absurd rfl h
      · simp [pformSubstBool.eq_1, PForm.subst, hv]
  | bot => simp [pformSubstBool.eq_1, PForm.subst]
  | imp a c iha ihc =>
      simp only [PForm.occursIn.eq_3, Bool.or_eq_false_eq_eq_false_and_eq_false] at h
      simp only [pformSubstBool.eq_1, PForm.subst] at iha ihc ⊢
      rw [iha h.1, ihc h.2]

/-- Boolean substitution distributes over implication. -/
theorem pformSubstBool_imp (u : Nat) (b : Bool) (A B : PForm) :
    pformSubstBool u b (A.imp B) = (pformSubstBool u b A).imp (pformSubstBool u b B) := by
  simp [pformSubstBool.eq_1, PForm.subst]

/-- Substituting `false` for `u` in `polGuardAt P i u` replaces `u` with `⊥`. -/
theorem pformSubstBool_polGuardAt_false (P : PolicyVars) (i u : Nat)
    (hs : P.setAt i ≠ u) (hv : P.valAt i ≠ u) :
    pformSubstBool u false (polGuardAt P i u) =
      (PForm.var (P.setAt i)).imp (PForm.bot.iff (PForm.var (P.valAt i))) := by
  simp only [pformSubstBool.eq_1, polGuardAt, PForm.iff, PForm.and, PForm.neg, PForm.subst]
  simp [hs, hv]

/-- Substituting `true` for `u` in `polGuardAt P i u` replaces `u` with `⊤`. -/
theorem pformSubstBool_polGuardAt_true (P : PolicyVars) (i u : Nat)
    (hs : P.setAt i ≠ u) (hv : P.valAt i ≠ u) :
    pformSubstBool u true (polGuardAt P i u) =
      (PForm.var (P.setAt i)).imp (PForm.top.iff (PForm.var (P.valAt i))) := by
  simp only [pformSubstBool.eq_1, polGuardAt, PForm.iff, PForm.and, PForm.neg, PForm.subst]
  simp [hs, hv]

/-- Curry `(wrapAnd gs) → G` into `cs24WrapImp gs.reverse G`. -/
theorem qef_wrapAnd_imp_to_wrapImp_reverse {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (gs : List PForm) (hmax : ∀ g ∈ gs, g.maxVarSucc ≤ base + defs.length)
    {K : Nat} (hK : ∀ g ∈ gs, g.formSize ≤ K)
    (G : PForm) (hmG : G.maxVarSucc ≤ base + defs.length) {c : Nat}
    (h : QEFDerives Φ base defs avail ((wrapAnd gs).imp G) c) :
    QEFDerives Φ base defs avail (cs24WrapImp gs.reverse G)
      (c + (gs.length + 1) * (4 * schemaMaxTree * (G.formSize + gs.length * (K + 5) + K + 10))) := by
  induction gs generalizing G c with
  | nil =>
      have hfin := QEFDerives.mp h (qef_top (Φ := Φ) (base := base) (defs := defs) (avail := avail)) hmG
      refine hfin.mono (fun _ h => h) ?_
      simp only [List.length_nil]
      have h1 : schemaMaxTree + G.formSize ≤ 4 * schemaMaxTree * (G.formSize + 0 * (K + 5) + K + 10) := by
        have hm := sch_k_le (k1 := 2) (k2 := 4) (G.formSize + 1) (G.formSize + 0 * (K + 5) + K + 10)
          (by omega) (by omega)
        have hpos : 0 < schemaMaxTree := Nat.pow_pos (by omega)
        have hg_le : G.formSize ≤ schemaMaxTree * G.formSize := Nat.le_mul_of_pos_left _ hpos
        calc schemaMaxTree + G.formSize ≤ schemaMaxTree + schemaMaxTree * G.formSize := by omega
          _ = schemaMaxTree * (G.formSize + 1) := by ring
          _ ≤ 4 * (schemaMaxTree * (G.formSize + 0 * (K + 5) + K + 10)) := by omega
          _ = 4 * schemaMaxTree * (G.formSize + 0 * (K + 5) + K + 10) := by ring
      omega
  | cons a rest ih =>
      have ha_m := hmax a List.mem_cons_self
      have hrest_m : ∀ g ∈ rest, g.maxVarSucc ≤ base + defs.length :=
        fun g hg => hmax g (List.mem_cons_of_mem _ hg)
      have ha_k := hK a List.mem_cons_self
      have hrest_k : ∀ g ∈ rest, g.formSize ≤ K :=
        fun g hg => hK g (List.mem_cons_of_mem _ hg)
      have hwr_m := maxVarSucc_wrapAnd_le hrest_m
      have hwr_s := formSize_wrapAnd_le hrest_k
      have hc := qef_and_curry_rev h ha_m hwr_m hmG
      have hih := ih hrest_m hrest_k (a.imp G) (by simp [PForm.maxVarSucc, ha_m, hmG]) hc
      rw [List.reverse_cons, cs24WrapImp_append]
      dsimp only [cs24WrapImp] at hih ⊢
      refine hih.mono (fun _ h => h) ?_
      let B := G.formSize + (a :: rest).length * (K + 5) + K + 10
      have hle_mul : rest.length * (K + 5) ≤ (rest.length + 1) * (K + 5) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      have haG : (a.imp G).formSize + rest.length * (K + 5) + K + 10 ≤ B := by
        simp only [PForm.formSize, List.length_cons, B]
        have hmul : (rest.length + 1) * (K + 5) = rest.length * (K + 5) + (K + 5) := by ring
        omega
      have hstep : 2 * (schemaMaxTree * (max a.formSize (max (wrapAnd rest).formSize G.formSize) + 1)) ≤
          4 * schemaMaxTree * B := by
        have := sch_k_le (k1 := 2) (k2 := 4)
          (max a.formSize (max (wrapAnd rest).formSize G.formSize) + 1) B (by omega)
          (by dsimp only [B]; simp only [List.length_cons]; omega)
        calc 2 * (schemaMaxTree * _) ≤ 4 * (schemaMaxTree * B) := this
          _ = 4 * schemaMaxTree * B := by ring
      have hrec : (rest.length + 1) * (4 * schemaMaxTree *
            ((a.imp G).formSize + rest.length * (K + 5) + K + 10)) ≤
          (rest.length + 1) * (4 * schemaMaxTree * B) := by
        refine Nat.mul_le_mul_left _ ?_
        have := sch_k_le (k1 := 4) (k2 := 4) _ B (by omega) haG
        calc 4 * schemaMaxTree * _ = 4 * (schemaMaxTree * _) := by ring
          _ ≤ 4 * (schemaMaxTree * B) := this
          _ = 4 * schemaMaxTree * B := by ring
      calc c + 2 * (schemaMaxTree * (max a.formSize (max (wrapAnd rest).formSize G.formSize) + 1)) +
            (rest.length + 1) * (4 * schemaMaxTree * ((a.imp G).formSize + rest.length * (K + 5) + K + 10))
          ≤ c + (rest.length + 1) * (4 * schemaMaxTree * B) + 4 * schemaMaxTree * B := by omega
        _ = c + (rest.length + 2) * (4 * schemaMaxTree * B) := by ring
        _ = c + ((a :: rest).length + 1) * (4 * schemaMaxTree * B) := by simp [List.length_cons]

/-- Peel a single universal policy guard `((Set → (u ↔ Val)) → ψ) ⊢ ψ` via `∀-red` (`false` & `true`)
and `schemaPeelUnivGuard_ex` using `QEFDerives.chain`. -/
theorem qef_ext_peel_guard {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P : PolicyVars} {i u : Nat} {ψ : PForm} {c : Nat}
    (hu : quantOf Φ.qprefix u = some .univ)
    (hsu : P.setAt i ≠ u) (hvu : P.valAt i ≠ u)
    (hs_lt : P.setAt i < base + defs.length) (hv_lt : P.valAt i < base + defs.length)
    (hallowed : pformVarsAllowed u (extDepLevel Φ base defs) (levelOf Φ.qprefix u)
      ((polGuardAt P i u).imp ψ) = true)
    (hno : PForm.occursIn u ψ = false)
    (hmψ : ψ.maxVarSucc ≤ base + defs.length)
    (hder : QEFDerives Φ base defs avail ((polGuardAt P i u).imp ψ) c) :
    QEFDerives Φ base defs avail ψ (c + 4 * (schemaMaxTree * (ψ.formSize + 20))) := by
  let g := polGuardAt P i u
  let φ0 := g.imp ψ
  have hf_sub : pformSubstBool u false φ0 =
      ((PForm.var (P.setAt i)).imp (PForm.bot.iff (PForm.var (P.valAt i)))).imp ψ := by
    dsimp only [φ0, g]
    rw [pformSubstBool_imp, pformSubstBool_polGuardAt_false P i u hsu hvu,
      pformSubstBool_of_occursIn_false u false ψ hno]
  have ht_sub : pformSubstBool u true φ0 =
      ((PForm.var (P.setAt i)).imp (PForm.top.iff (PForm.var (P.valAt i)))).imp ψ := by
    dsimp only [φ0, g]
    rw [pformSubstBool_imp, pformSubstBool_polGuardAt_true P i u hsu hvu,
      pformSubstBool_of_occursIn_false u true ψ hno]
  have hf_ur : QEFDerives Φ base defs (φ0 :: avail)
      (((PForm.var (P.setAt i)).imp (PForm.bot.iff (PForm.var (P.valAt i)))).imp ψ)
      (ψ.formSize + 14) := by
    have h0 := QEFDerives.univRed (avail := φ0 :: avail) u false hu hallowed
      (QEFDerives.of_avail (Φ := Φ) (base := base) (defs := defs) (avail := φ0 :: avail)
        (@List.mem_cons_self _ φ0 avail))
    rw [hf_sub] at h0
    refine h0.mono (fun _ h => h) ?_
    simp only [PForm.formSize, PForm.iff, PForm.and, PForm.neg]
    omega
  have ht_ur : QEFDerives Φ base defs (φ0 :: avail)
      (((PForm.var (P.setAt i)).imp (PForm.top.iff (PForm.var (P.valAt i)))).imp ψ)
      (ψ.formSize + 18) := by
    have h0 := QEFDerives.univRed (avail := φ0 :: avail) u true hu hallowed
      (QEFDerives.of_avail (Φ := Φ) (base := base) (defs := defs) (avail := φ0 :: avail)
        (@List.mem_cons_self _ φ0 avail))
    rw [ht_sub] at h0
    refine h0.mono (fun _ h => h) ?_
    simp only [PForm.formSize, PForm.iff, PForm.and, PForm.neg, PForm.top]
    omega
  have hpeel := qef_schema2_closed4 schemaPeelUnivGuard_ex (by decide)
    (PForm.var (P.setAt i)) (PForm.var (P.valAt i)) ψ PForm.bot (M := ψ.formSize + 1)
    (by omega) (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by omega)
    (by simp [PForm.formSize]) (by simp [PForm.maxVarSucc]; omega)
    (by simp [PForm.maxVarSucc]; omega) hmψ (by simp [PForm.maxVarSucc]) hf_ur ht_ur
  dsimp only [v0, v1, v2, mkSub4] at hpeel
  simp only [PForm.subst] at hpeel
  have hfin := QEFDerives.chain hder hpeel
  refine hfin.mono (fun _ h => h) ?_
  have hlin : (ψ.formSize + 14) + (ψ.formSize + 18) ≤ schemaMaxTree * (ψ.formSize + 20) := by
    have : 2 * (ψ.formSize + 20) ≤ schemaMaxTree * (ψ.formSize + 20) :=
      Nat.mul_le_mul_right _ (by simp [schemaMaxTree])
    omega
  have hsch := sch_k_le (k1 := 3) (k2 := 3) (ψ.formSize + 1) (ψ.formSize + 20) (by omega) (by omega)
  omega

/-- Peel an entire `polConj Φ P → ⊥` refutation into an unconditional `QEFDerives ... PForm.bot`. -/
theorem qef_peel_polConj {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (hge : pcnfVarBound Φ ≤ base) {P : PolicyVars} (hp : PolicyValid Φ base defs P)
    {c : Nat} (h : QEFDerives Φ base defs avail ((polConj Φ P).imp PForm.bot) c) :
    QEFDerives Φ base defs avail PForm.bot
      (c + (Φ.qprefix.length + 1) * (10 * schemaMaxTree * (Φ.qprefix.length * 18 + 30))) := by
  have hmax : ∀ g ∈ polGuards Φ P, g.maxVarSucc ≤ base + defs.length := by
    intro g hg
    dsimp only [polGuards] at hg
    rcases List.mem_map.mp hg with ⟨⟨u, i⟩, hmem, rfl⟩
    obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.mp hmem
    exact maxVarSucc_polGuardAt_le hge hp hi rfl
  have hK : ∀ g ∈ polGuards Φ P, g.formSize ≤ 13 := by
    intro g hg
    dsimp only [polGuards] at hg
    rcases List.mem_map.mp hg with ⟨⟨u, i⟩, _, rfl⟩
    rw [formSize_polGuardAt]
  have hrev := qef_wrapAnd_imp_to_wrapImp_reverse (polGuards Φ P) hmax hK PForm.bot
    (by simp [PForm.maxVarSucc]) h
  have hrev_eq : ((polGuards Φ P).reverse) =
      (((univVarsAsc Φ).zipIdx).reverse).map fun (u, i) => polGuardAt P i u := by
    dsimp only [polGuards]; rw [List.map_reverse]
  rw [hrev_eq] at hrev
  have hpeel_gen : ∀ (ps : List (Nat × Nat)),
      (∀ p ∈ ps, let us := univVarsAsc Φ; ∃ hi : p.2 < us.length, us[p.2]'hi = p.1) →
      (∀ (a b : Nat) (ha : a < ps.length) (hb : b < ps.length), a < b →
        let pa := ps[a]'ha
        let pb := ps[b]'hb
        levelOf Φ.qprefix pb.1 < levelOf Φ.qprefix pa.1) →
      ∀ {c₀ : Nat},
      QEFDerives Φ base defs avail (cs24WrapImp (ps.map fun (u, i) => polGuardAt P i u) PForm.bot) c₀ →
      QEFDerives Φ base defs avail PForm.bot
        (c₀ + ps.length * (4 * schemaMaxTree * (ps.length * 14 + 20))) := by
    intro ps hps_idx hps_dec
    induction ps with
    | nil =>
        intro c₀ hd
        exact hd.mono (fun _ h => h) (Nat.le_add_right _ _)
    | cons p rest ih =>
        intro c₀ hd
        obtain ⟨u, i⟩ := p
        obtain ⟨hi, hu_eq⟩ := hps_idx (u, i) List.mem_cons_self
        dsimp only at hi hu_eq
        have hu_mem : u ∈ univVarsAsc Φ := hu_eq ▸ List.getElem_mem hi
        have hu_q : quantOf Φ.qprefix u = some .univ := mem_univVarsAsc_iff.mp hu_mem
        have hu_pv : u ∈ prefixVars Φ.qprefix := mem_vars_of_quantOf_eq_some hu_q
        have hu_lt : u < base := Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars hu_pv) hge
        have h_u_dep : extDepLevel Φ base defs u = levelOf Φ.qprefix u + 1 :=
          extDepLevel_lt_base Φ base defs hu_lt
        have h_s_dep := hp.setVars_dep i hi
        have h_v_dep := hp.valVars_dep i hi
        dsimp only at h_s_dep h_v_dep
        rw [hu_eq] at h_s_dep h_v_dep
        have hsu : P.setAt i ≠ u := by intro heq; rw [heq, h_u_dep] at h_s_dep; omega
        have hvu : P.valAt i ≠ u := by intro heq; rw [heq, h_u_dep] at h_v_dep; omega
        have hrest_idx : ∀ q ∈ rest, let us := univVarsAsc Φ;
            ∃ hj : q.2 < us.length, us[q.2]'hj = q.1 :=
          fun q hq => hps_idx q (List.mem_cons_of_mem _ hq)
        have hrest_dec : ∀ (a b : Nat) (ha : a < rest.length) (hb : b < rest.length), a < b →
            let ra := rest[a]'ha
            let rb := rest[b]'hb
            levelOf Φ.qprefix rb.1 < levelOf Φ.qprefix ra.1 := by
          intro a b ha hb hab
          exact hps_dec (a + 1) (b + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) (Nat.succ_lt_succ hab)
        have hrest_lt : ∀ q ∈ rest, levelOf Φ.qprefix q.1 < levelOf Φ.qprefix u := by
          intro q hq
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
          exact hps_dec 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) (Nat.zero_lt_succ _)
        let ψ := cs24WrapImp (rest.map fun (u', j) => polGuardAt P j u') PForm.bot
        have hno : PForm.occursIn u ψ = false := by
          by_contra htrue
          have hpos : PForm.occursIn u ψ = true := Bool.eq_true_of_not_eq_false htrue
          rw [cs24WrapImp_occursIn_iff] at hpos
          rcases hpos with ⟨f, hf, hfv⟩ | hbot
          · rcases List.mem_map.mp hf with ⟨⟨u', j⟩, hq_mem, rfl⟩
            obtain ⟨hj, hq_eq⟩ := hrest_idx (u', j) hq_mem
            dsimp only at hq_eq
            have hlt_q := hrest_lt (u', j) hq_mem
            dsimp only at hlt_q
            have hq_mem_u : u' ∈ univVarsAsc Φ := hq_eq ▸ List.getElem_mem hj
            have hq_univ : quantOf Φ.qprefix u' = some .univ := mem_univVarsAsc_iff.mp hq_mem_u
            have hq_lt_b : u' < base :=
              Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hq_univ)) hge
            have hq_s_dep := hp.setVars_dep j hj
            have hq_v_dep := hp.valVars_dep j hj
            dsimp only at hq_s_dep hq_v_dep
            rw [hq_eq] at hq_s_dep hq_v_dep
            have hs_ne : P.setAt j ≠ u := by intro heq; rw [heq, h_u_dep] at hq_s_dep; omega
            have hv_ne : P.valAt j ≠ u := by intro heq; rw [heq, h_u_dep] at hq_v_dep; omega
            have hu_ne : u' ≠ u := by intro heq; subst heq; omega
            simp [polGuardAt, PForm.iff, PForm.and, PForm.neg, PForm.occursIn.eq_1,
              PForm.occursIn.eq_2, PForm.occursIn.eq_3, hs_ne.symm, hv_ne.symm, hu_ne.symm] at hfv
          · simp [PForm.occursIn.eq_2] at hbot
        have hallowed : pformVarsAllowed u (extDepLevel Φ base defs) (levelOf Φ.qprefix u)
            ((polGuardAt P i u).imp ψ) = true := by
          rw [pformVarsAllowed_iff]
          intro v hv
          simp only [PForm.occursIn.eq_3, Bool.or_eq_true] at hv
          rcases hv with hguard | hψ
          · have hcases : v = P.setAt i ∨ v = u ∨ v = P.valAt i := by
              simp only [polGuardAt, PForm.iff, PForm.and, PForm.neg, PForm.occursIn.eq_1,
                PForm.occursIn.eq_2, PForm.occursIn.eq_3, Bool.or_eq_true, Bool.false_eq_true,
                decide_eq_true_eq, or_false] at hguard
              tauto
            rcases hcases with rfl | rfl | rfl
            · exact Or.inr (by omega)
            · exact Or.inl rfl
            · exact Or.inr (by omega)
          · rw [cs24WrapImp_occursIn_iff] at hψ
            rcases hψ with ⟨f, hf, hfv⟩ | hbot
            · rcases List.mem_map.mp hf with ⟨⟨u', j⟩, hq_mem, rfl⟩
              obtain ⟨hj, hq_eq⟩ := hrest_idx (u', j) hq_mem
              dsimp only at hq_eq
              have hlt_q := hrest_lt (u', j) hq_mem
              dsimp only at hlt_q
              have hq_mem_u : u' ∈ univVarsAsc Φ := hq_eq ▸ List.getElem_mem hj
              have hq_univ : quantOf Φ.qprefix u' = some .univ := mem_univVarsAsc_iff.mp hq_mem_u
              have hq_lt_b : u' < base :=
                Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hq_univ)) hge
              have hq_s_dep := hp.setVars_dep j hj
              have hq_v_dep := hp.valVars_dep j hj
              dsimp only at hq_s_dep hq_v_dep
              rw [hq_eq] at hq_s_dep hq_v_dep
              have hq_dep : extDepLevel Φ base defs u' = levelOf Φ.qprefix u' + 1 :=
                extDepLevel_lt_base Φ base defs hq_lt_b
              have hcases : v = P.setAt j ∨ v = u' ∨ v = P.valAt j := by
                simp only [polGuardAt, PForm.iff, PForm.and, PForm.neg, PForm.occursIn.eq_1,
                  PForm.occursIn.eq_2, PForm.occursIn.eq_3, Bool.or_eq_true, Bool.false_eq_true,
                  decide_eq_true_eq, or_false] at hfv
                tauto
              rcases hcases with rfl | rfl | rfl <;> exact Or.inr (by omega)
            · simp [PForm.occursIn.eq_2] at hbot
        have hmψ : ψ.maxVarSucc ≤ base + defs.length := by
          refine cs24WrapImp_maxVarSucc_le (fun f hf => ?_) (by simp [PForm.maxVarSucc])
          rcases List.mem_map.mp hf with ⟨⟨u', j⟩, hq_mem, rfl⟩
          obtain ⟨hj, hq_eq⟩ := hrest_idx (u', j) hq_mem
          dsimp only at hq_eq
          exact maxVarSucc_polGuardAt_le hge hp hj hq_eq
        have hpeel_one := qef_ext_peel_guard hu_q hsu hvu (hp.setVars_lt i hi) (hp.valVars_lt i hi)
          hallowed hno hmψ hd
        have hih := ih hrest_idx hrest_dec hpeel_one
        refine hih.mono (fun _ h => h) ?_
        have hψ_sz : ψ.formSize ≤ rest.length * 14 + 1 := by
          have hsz := cs24WrapImp_formSize_le (K := 13)
            (xs := rest.map fun (u', j) => polGuardAt P j u') (G := PForm.bot) fun f hf => by
            rcases List.mem_map.mp hf with ⟨⟨u', j⟩, _, rfl⟩; rw [formSize_polGuardAt]
          rw [List.length_map] at hsz; simp only [PForm.formSize] at hsz; omega
        have hm1 := sch_k_le (k1 := 4) (k2 := 4) (ψ.formSize + 20) ((rest.length + 1) * 14 + 20)
          (by omega) (by simp only [Nat.succ_mul]; omega)
        have hmul : rest.length * (4 * schemaMaxTree * (rest.length * 14 + 20)) ≤
            rest.length * (4 * schemaMaxTree * ((rest.length + 1) * 14 + 20)) := by
          refine Nat.mul_le_mul_left _ ?_
          have := sch_k_le (k1 := 4) (k2 := 4) (rest.length * 14 + 20) ((rest.length + 1) * 14 + 20)
            (by omega) (by simp only [Nat.succ_mul]; omega)
          calc 4 * schemaMaxTree * _ = 4 * (schemaMaxTree * _) := by ring
            _ ≤ 4 * (schemaMaxTree * _) := this
            _ = 4 * schemaMaxTree * _ := by ring
        calc c₀ + 4 * (schemaMaxTree * (ψ.formSize + 20)) +
              rest.length * (4 * schemaMaxTree * (rest.length * 14 + 20))
            ≤ c₀ + 4 * (schemaMaxTree * ((rest.length + 1) * 14 + 20)) +
                rest.length * (4 * schemaMaxTree * ((rest.length + 1) * 14 + 20)) := by omega
          _ = c₀ + ((u, i) :: rest).length *
                (4 * schemaMaxTree * (((u, i) :: rest).length * 14 + 20)) := by
              simp only [List.length_cons]; ring
  let ps := ((univVarsAsc Φ).zipIdx).reverse
  have hps_idx : ∀ p ∈ ps, let us := univVarsAsc Φ; ∃ hi : p.2 < us.length, us[p.2]'hi = p.1 := by
    intro ⟨u, i⟩ hmem
    have := List.mem_reverse.mp hmem
    exact mem_zipIdx_iff.mp this
  have hps_dec : ∀ (a b : Nat) (ha : a < ps.length) (hb : b < ps.length), a < b →
      let pa := ps[a]'ha
      let pb := ps[b]'hb
      levelOf Φ.qprefix pb.1 < levelOf Φ.qprefix pa.1 := by
    intro a b ha hb hab
    let us := univVarsAsc Φ
    let zs := us.zipIdx
    have hzs_len : zs.length = us.length := List.length_zipIdx
    have hps_len : ps.length = zs.length := by dsimp only [ps]; exact List.length_reverse
    have ha_rev : zs.length - 1 - a < zs.length := by omega
    have hb_rev : zs.length - 1 - b < zs.length := by omega
    have hps_z : ps = zs.reverse := rfl
    have hget_a : (ps[a]'ha) = zs[zs.length - 1 - a]'ha_rev := by
      simp only [hps_z, List.getElem_reverse]
    have hget_b : (ps[b]'hb) = zs[zs.length - 1 - b]'hb_rev := by
      simp only [hps_z, List.getElem_reverse]
    have hza : zs[zs.length - 1 - a]'ha_rev =
        (us[zs.length - 1 - a]'(hzs_len ▸ ha_rev), zs.length - 1 - a) := by
      dsimp only [zs]; simp
    have hzb : zs[zs.length - 1 - b]'hb_rev =
        (us[zs.length - 1 - b]'(hzs_len ▸ hb_rev), zs.length - 1 - b) := by
      dsimp only [zs]; simp
    dsimp only
    rw [hget_a, hza, hget_b, hzb]
    exact univVarsAsc_strictly_increasing Φ (zs.length - 1 - b) (zs.length - 1 - a)
      (hzs_len ▸ hb_rev) (hzs_len ▸ ha_rev) (by omega)
  have hpeeled := hpeel_gen ps hps_idx hps_dec hrev
  refine hpeeled.mono (fun _ h => h) ?_
  have hlen1 : (polGuards Φ P).length ≤ Φ.qprefix.length := by
    dsimp only [polGuards]; rw [List.length_map, List.length_zipIdx]; exact univVarsAsc_length_le Φ
  have hlen2 : ps.length ≤ Φ.qprefix.length := by
    dsimp only [ps]; rw [List.length_reverse, List.length_zipIdx]; exact univVarsAsc_length_le Φ
  let B := Φ.qprefix.length * 18 + 30
  have h1 : PForm.bot.formSize + (polGuards Φ P).length * (13 + 5) + 13 + 10 ≤ B := by
    simp only [PForm.formSize]; dsimp only [B]; have := Nat.mul_le_mul_right 18 hlen1; omega
  have h2 : ps.length * 14 + 20 ≤ B := by
    dsimp only [B]; have := Nat.mul_le_mul_right 14 hlen2; omega
  have m1 := sch_k_le (k1 := 4) (k2 := 4)
    (PForm.bot.formSize + (polGuards Φ P).length * (13 + 5) + 13 + 10) B (by omega) h1
  have m2 := sch_k_le (k1 := 4) (k2 := 4) (ps.length * 14 + 20) B (by omega) h2
  have hp1 : ((polGuards Φ P).length + 1) * (4 * schemaMaxTree * (PForm.bot.formSize +
        (polGuards Φ P).length * (13 + 5) + 13 + 10)) ≤
      (Φ.qprefix.length + 1) * (4 * schemaMaxTree * B) := by
    refine Nat.mul_le_mul (Nat.succ_le_succ hlen1) ?_
    calc 4 * schemaMaxTree * (PForm.bot.formSize + (polGuards Φ P).length * (13 + 5) + 13 + 10)
        = 4 * (schemaMaxTree * (PForm.bot.formSize + (polGuards Φ P).length * (13 + 5) + 13 + 10)) := by ring
      _ ≤ 4 * (schemaMaxTree * B) := m1
      _ = 4 * schemaMaxTree * B := by ring
  have hp2 : ps.length * (4 * schemaMaxTree * (ps.length * 14 + 20)) ≤
      (Φ.qprefix.length + 1) * (4 * schemaMaxTree * B) := by
    refine Nat.mul_le_mul (Nat.le_trans hlen2 (Nat.le_succ _)) ?_
    calc 4 * schemaMaxTree * (ps.length * 14 + 20)
        = 4 * (schemaMaxTree * (ps.length * 14 + 20)) := by ring
      _ ≤ 4 * (schemaMaxTree * B) := m2
      _ = 4 * schemaMaxTree * B := by ring
  have h10 : 8 * schemaMaxTree * B ≤ 10 * schemaMaxTree * B := by
    have := sch_k_le (k1 := 8) (k2 := 10) B B (by omega) (Nat.le_refl _)
    calc 8 * schemaMaxTree * B = 8 * (schemaMaxTree * B) := by ring
      _ ≤ 10 * (schemaMaxTree * B) := this
      _ = 10 * schemaMaxTree * B := by ring
  have hmul8 : (Φ.qprefix.length + 1) * (4 * schemaMaxTree * B) +
      (Φ.qprefix.length + 1) * (4 * schemaMaxTree * B) =
      (Φ.qprefix.length + 1) * (8 * schemaMaxTree * B) := by ring
  have hsum_le : ((polGuards Φ P).length + 1) * (4 * schemaMaxTree *
        (PForm.bot.formSize + (polGuards Φ P).length * (13 + 5) + 13 + 10)) +
      ps.length * (4 * schemaMaxTree * (ps.length * 14 + 20)) ≤
      (Φ.qprefix.length + 1) * (10 * schemaMaxTree * B) := by
    calc ((polGuards Φ P).length + 1) * (4 * schemaMaxTree *
          (PForm.bot.formSize + (polGuards Φ P).length * (13 + 5) + 13 + 10)) +
        ps.length * (4 * schemaMaxTree * (ps.length * 14 + 20))
        ≤ (Φ.qprefix.length + 1) * (4 * schemaMaxTree * B) +
          (Φ.qprefix.length + 1) * (4 * schemaMaxTree * B) := Nat.add_le_add hp1 hp2
      _ = (Φ.qprefix.length + 1) * (8 * schemaMaxTree * B) := hmul8
      _ ≤ (Φ.qprefix.length + 1) * (10 * schemaMaxTree * B) := Nat.mul_le_mul_left _ h10
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left hsum_le c

/-! ## Incremental Extension Validation and `QEFProof` Construction -/

/-- Acyclic extension validity under `defs ++ newDefs`. -/
theorem pefExtValid_append (base : Nat) (defs newDefs : List PForm)
    (h1 : pefExtValid base defs) (h2 : pefExtValid (base + defs.length) newDefs) :
    pefExtValid base (defs ++ newDefs) := by
  induction defs generalizing base with
  | nil => simpa using h2
  | cons d rest ih =>
      simp only [pefExtValid.eq_2, List.cons_append] at h1 ⊢
      refine ⟨h1.1, ih (base + 1) h1.2 ?_⟩
      rw [show base + 1 + rest.length = base + (d :: rest).length by simp [List.length_cons]; omega]
      exact h2

/-- Any list of formulas whose `maxVarSucc ≤ B` is extension-valid starting at `B`. -/
theorem pefExtValid_of_forall_maxVarSucc_le (B : Nat) (defs : List PForm)
    (h : ∀ d ∈ defs, d.maxVarSucc ≤ B) : pefExtValid B defs := by
  induction defs generalizing B with
  | nil => simp [pefExtValid.eq_1]
  | cons d rest ih =>
      simp only [pefExtValid.eq_2]
      exact ⟨h d List.mem_cons_self,
        ih (B + 1) fun x hx => Nat.le_trans (h x (List.mem_cons_of_mem _ hx)) (Nat.le_succ _)⟩

/-- Extension hypotheses over concatenated definition lists split by base offset. -/
theorem pefExtHyps_append (base : Nat) (defs newDefs : List PForm) :
    pefExtHyps base (defs ++ newDefs) =
      pefExtHyps base defs ++ pefExtHyps (base + defs.length) newDefs := by
  induction defs generalizing base with
  | nil => simp [pefExtHyps.eq_1]
  | cons d rest ih =>
      simp only [List.cons_append, pefExtHyps.eq_2, List.length_cons, ih]
      rw [show base + (rest.length + 1) = base + 1 + rest.length by omega]

/-- Exact size formula for `pefExtHyps base defs`. -/
theorem listFormSize_pefExtHyps (base : Nat) (defs : List PForm) :
    PForm.listFormSize (pefExtHyps base defs) = 2 * PForm.listFormSize defs + 9 * defs.length := by
  induction defs generalizing base with
  | nil => simp [pefExtHyps.eq_1, PForm.listFormSize]
  | cons d rest ih =>
      have hih := ih (base + 1)
      simp only [pefExtHyps.eq_2, PForm.listFormSize, List.map_cons, List.sum_cons, List.length_cons] at hih ⊢
      have hs := formSize_iff (PForm.var base) d
      simp only [PForm.formSize] at hs
      omega

/-- Formula dependency level is bounded by `k` when every occurring variable has level `≤ k`. -/
theorem pformDepLevel_le_of_forall (lvl : Nat → Nat) (φ : PForm) (k : Nat)
    (h : ∀ v, PForm.occursIn v φ = true → lvl v ≤ k) :
    pformDepLevel lvl φ ≤ k := by
  induction φ with
  | var v => rw [pformDepLevel.eq_1]; exact h v (by simp [PForm.occursIn.eq_1])
  | bot => rw [pformDepLevel.eq_2]; exact Nat.zero_le _
  | imp a b iha ihb =>
      rw [pformDepLevel.eq_3]
      exact Nat.max_le.mpr
        ⟨iha fun v hv => h v (by simp [PForm.occursIn.eq_3, hv]),
         ihb fun v hv => h v (by simp [PForm.occursIn.eq_3, hv])⟩

/-- Boolean substitution does not increase `maxVarSucc`. -/
theorem maxVarSucc_pformSubstBool_le (u : Nat) (b : Bool) (φ : PForm) :
    (pformSubstBool u b φ).maxVarSucc ≤ φ.maxVarSucc := by
  induction φ with
  | var v =>
      simp only [pformSubstBool.eq_1, PForm.subst]
      by_cases hv : v = u
      · cases b <;> simp [hv, PForm.top, PForm.maxVarSucc]
      · simp [hv, PForm.maxVarSucc]
  | bot => simp [pformSubstBool.eq_1, PForm.subst, PForm.maxVarSucc]
  | imp a c iha ihc =>
      simp only [pformSubstBool.eq_1, PForm.subst, PForm.maxVarSucc] at iha ihc ⊢
      exact Nat.max_le.mpr ⟨Nat.le_trans iha (Nat.le_max_left _ _), Nat.le_trans ihc (Nat.le_max_right _ _)⟩

private theorem occursIn_lt_maxVarSucc {v : Nat} {φ : PForm}
    (h : PForm.occursIn v φ = true) : v < φ.maxVarSucc := by
  induction φ with
  | var w =>
      simp only [PForm.occursIn.eq_1, decide_eq_true_eq] at h; subst h; simp [PForm.maxVarSucc]
  | bot => simp [PForm.occursIn.eq_2] at h
  | imp a b iha ihb =>
      simp only [PForm.occursIn.eq_3, Bool.or_eq_true] at h
      simp only [PForm.maxVarSucc]
      rcases h with ha | hb
      · exact Nat.lt_of_lt_of_le (iha ha) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ihb hb) (Nat.le_max_right _ _)

private theorem genFregeStep_isValid_mono_hyps {hyps hyps' : List PForm}
    {prev : List PForm} {s : GenFregeStep pformLang}
    (hsub : ∀ φ ∈ hyps, φ ∈ hyps')
    (hval : GenFregeStep.isValid hyps stdPFormRules prev s = true) :
    GenFregeStep.isValid hyps' stdPFormRules prev s = true := by
  cases s with
  | hyp φ =>
      simp only [GenFregeStep.isValid, decide_eq_true_eq] at hval ⊢
      exact hsub φ hval
  | rule idx premIdxs σ => exact hval

private theorem qefStepsValid_append_defs_aux (Φ : PCNF) (base : Nat) (defs newDefs : List PForm)
    (hval1 : pefExtValid base defs) (hval2 : pefExtValid base (defs ++ newDefs)) :
    ∀ (steps : List QEFStep) (prev : List PForm),
      (∀ φ ∈ prev, φ.maxVarSucc ≤ base + defs.length) →
      qefStepsValid Φ base defs prev steps = true →
      qefStepsValid Φ base (defs ++ newDefs) prev steps = true := by
  intro steps
  induction steps with
  | nil => intro prev _ _; simp [qefStepsValid.eq_1]
  | cons s ss ih =>
      intro prev hprev hv
      rw [qefStepsValid.eq_2, Bool.and_eq_true] at hv ⊢
      have hs : QEFStep.isValid Φ base (defs ++ newDefs) prev s = true := by
        cases s with
        | prop gs =>
            simp only [QEFStep.isValid.eq_1, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
            refine ⟨genFregeStep_isValid_mono_hyps (fun φ hφ => ?_) hv.1.1, ?_⟩
            · rcases List.mem_append.mp hφ with h1 | h2
              · exact List.mem_append_left _ (pefExtHyps_append base defs newDefs ▸ List.mem_append_left _ h1)
              · exact List.mem_append_right _ h2
            · rw [List.length_append]; omega
        | univRed u b idx concl =>
            simp only [QEFStep.isValid.eq_2] at hv ⊢
            cases hget : prev[idx]? with
            | none => rw [hget] at hv; simp at hv
            | some φ₀ =>
                rw [hget] at hv
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv ⊢
                have hmφ₀ : φ₀.maxVarSucc ≤ base + defs.length :=
                  hprev φ₀ (List.mem_of_getElem? hget)
                refine ⟨⟨hv.1.1.1, ?_⟩, hv.1.2⟩
                rw [pformVarsAllowed_iff] at hv ⊢
                intro v hvocc
                have hv_lt : v < base + defs.length :=
                  Nat.lt_of_lt_of_le (occursIn_lt_maxVarSucc hvocc) hmφ₀
                rw [extDepLevel_append_left Φ base defs newDefs hval1 hval2 v hv_lt]
                exact hv.1.1.2 v hvocc
      have hsf_max : s.formula.maxVarSucc ≤ base + defs.length := by
        cases s with
        | prop gs =>
            have h1 := hv.1
            simp only [QEFStep.isValid.eq_1, Bool.and_eq_true, decide_eq_true_eq] at h1
            exact h1.2
        | univRed u b idx concl =>
            have h1 := hv.1
            simp only [QEFStep.isValid.eq_2] at h1
            cases hget : prev[idx]? with
            | none => rw [hget] at h1; simp at h1
            | some φ₀ =>
                rw [hget] at h1
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                have hmφ₀ := hprev φ₀ (List.mem_of_getElem? hget)
                dsimp only [QEFStep.formula]
                rw [h1.2]
                exact Nat.le_trans (maxVarSucc_pformSubstBool_le u b φ₀) hmφ₀
      have hprev' : ∀ φ ∈ prev ++ [s.formula], φ.maxVarSucc ≤ base + defs.length := by
        intro φ hφ
        rcases List.mem_append.mp hφ with h1 | h2
        · exact hprev φ h1
        · rw [List.mem_singleton.mp h2]; exact hsf_max
      exact ⟨hs, ih (prev ++ [s.formula]) hprev' hv.2⟩

/-- Appending valid extension definitions preserves validity of existing `QEFStep` lists. -/
theorem qefStepsValid_append_defs (Φ : PCNF) (base : Nat) (defs newDefs : List PForm)
    (hval1 : pefExtValid base defs) (hval2 : pefExtValid base (defs ++ newDefs))
    (steps : List QEFStep) (hv : qefStepsValid Φ base defs [] steps = true) :
    qefStepsValid Φ base (defs ++ newDefs) [] steps = true :=
  qefStepsValid_append_defs_aux Φ base defs newDefs hval1 hval2 steps [] (fun _ h => by cases h) hv

/-- Truncate a `QEFStep` trace at its first `PForm.bot` conclusion. -/
def takeUntilBot : List QEFStep → List QEFStep
  | [] => []
  | s :: ss => if s.formula = PForm.bot then [s] else s :: takeUntilBot ss

/-- Truncating a step list at `⊥` produces a nonempty list when `⊥` occurs. -/
theorem takeUntilBot_ne_nil {steps : List QEFStep}
    (hmem : PForm.bot ∈ steps.map QEFStep.formula) : takeUntilBot steps ≠ [] := by
  cases steps with
  | nil => simp at hmem
  | cons s ss =>
      dsimp only [takeUntilBot]
      split <;> simp

/-- The last step of `takeUntilBot steps` derives `⊥` when `⊥` occurs in `steps`. -/
theorem takeUntilBot_getLast {steps : List QEFStep}
    (hmem : PForm.bot ∈ steps.map QEFStep.formula) :
    ((takeUntilBot steps).getLast (takeUntilBot_ne_nil hmem)).formula = PForm.bot := by
  induction steps with
  | nil => simp at hmem
  | cons s ss ih =>
      dsimp only [takeUntilBot]
      by_cases hs : s.formula = PForm.bot
      · simp [hs]
      · simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with heq | htail
        · exact absurd heq.symm hs
        · simp only [hs, ↓reduceIte]
          have hne := takeUntilBot_ne_nil htail
          have hlast := ih htail
          have hcons : (s :: takeUntilBot ss).getLast (by simp) = (takeUntilBot ss).getLast hne :=
            List.getLast_cons hne
          rw [hcons, hlast]

/-- `takeUntilBot steps` is a prefix of `steps`. -/
theorem takeUntilBot_isPrefix (steps : List QEFStep) :
    ∃ tail, steps = takeUntilBot steps ++ tail := by
  induction steps with
  | nil => exact ⟨[], rfl⟩
  | cons s ss ih =>
      dsimp only [takeUntilBot]
      by_cases hs : s.formula = PForm.bot
      · simp [hs]
      · obtain ⟨t, ht⟩ := ih
        refine ⟨t, ?_⟩
        simp only [hs, ↓reduceIte, List.cons_append]
        exact congrArg (s :: ·) ht

/-- Any prefix of a valid `QEF` step list is itself valid. -/
theorem qefStepsValid_append_left {Φ : PCNF} {base : Nat} {defs prev : List PForm}
    {a b : List QEFStep} (hv : qefStepsValid Φ base defs prev (a ++ b) = true) :
    qefStepsValid Φ base defs prev a = true := by
  induction a generalizing prev with
  | nil => simp [qefStepsValid.eq_1]
  | cons s ss ih =>
      rw [List.cons_append, qefStepsValid.eq_2, Bool.and_eq_true] at hv
      rw [qefStepsValid.eq_2, Bool.and_eq_true]
      exact ⟨hv.1, ih hv.2⟩

/-- Left-fold summation of `formSize` equals `PForm.listFormSize`. -/
theorem foldl_formSize_eq_listFormSize (fs : List PForm) :
    List.foldl (fun acc φ => acc + φ.formSize) 0 fs = PForm.listFormSize fs := by
  have gen : ∀ (init : Nat) (xs : List PForm),
      List.foldl (fun acc φ => acc + φ.formSize) init xs = init + PForm.listFormSize xs := by
    intro init xs
    induction xs generalizing init with
    | nil => simp [PForm.listFormSize]
    | cons x xs ih =>
        simp only [List.foldl, PForm.listFormSize, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih (init + x.formSize)]
        omega
  simpa using gen 0 fs

/-- Build a genuine `QEFProof Φ` directly from a `qefStepsValid` trace containing `PForm.bot`. -/
theorem qefProof_of_valid_steps {Φ : PCNF} {base : Nat} (hge : pcnfVarBound Φ ≤ base)
    {defs : List PForm} (hval : pefExtValid base defs) {steps : List QEFStep}
    (hv : qefStepsValid Φ base defs [] steps = true)
    (hmem : PForm.bot ∈ steps.map QEFStep.formula) :
    ∃ π : QEFProof Φ,
      π.proofSize ≤ 2 * PForm.listFormSize defs + 9 * defs.length +
        PForm.listFormSize (steps.map QEFStep.formula) + 1 := by
  let ts := takeUntilBot steps
  have hne : ts ≠ [] := takeUntilBot_ne_nil hmem
  have hlast : (ts.getLast hne).formula = PForm.bot := takeUntilBot_getLast hmem
  obtain ⟨tail, hsplit⟩ := takeUntilBot_isPrefix steps
  have hts_val : qefStepsValid Φ base defs [] ts = true := by
    rw [hsplit] at hv; exact qefStepsValid_append_left hv
  let π : QEFProof Φ :=
    { base := base
      base_ge := hge
      defs := defs
      extValid := hval
      steps := ts
      valid := hts_val
      nonempty := hne
      last_bot := hlast }
  refine ⟨π, ?_⟩
  dsimp only [QEFProof.proofSize, π]
  rw [listFormSize_pefExtHyps, foldl_formSize_eq_listFormSize]
  have hts_sz : PForm.listFormSize (ts.map QEFStep.formula) ≤
      PForm.listFormSize (steps.map QEFStep.formula) := by
    have h1 := congrArg (List.map QEFStep.formula) hsplit
    rw [List.map_append] at h1
    have h2 := congrArg PForm.listFormSize h1
    rw [PForm.listFormSize_append] at h2
    dsimp only [ts]
    omega
  omega

end PNP.CS24PolicyCore

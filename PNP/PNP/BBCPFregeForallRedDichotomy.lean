/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FregeAndEFForallRedCore

/-!
# Reverse Transfer & the `Frege + ∀-red` Formula-Strategy Dichotomy

This module (`PNP.BBCPFregeForallRedDichotomy`) completes the extension-free analogue of the
Beyersdorff–Bonacina–Chew–Pich (*ITCS 2016* / *J. ACM* 67(2), 2020) characterization of
`C-Frege + ∀-red` for `C = NC¹`: a `Frege + ∀-red` refutation is, up to polynomial factors, the
same thing as a formula (`NC¹`) universal strategy together with a classical Frege proof that the
strategy wins. The forward half (`qfrege_from_formula_strategy_and_frege`) and the formula
strategy model (`FormulaUnivStrategy`, `extractFormulaStrategy`) are in
`PNP.FregeAndEFForallRedCore`; the published `EF + ∀-red` / Boolean-circuit version is
`PNP.QBFFregeGenuineTransfer`.

## Main Results

1. **Reverse transfer (`qfrege_to_formula_strategy_fregeDeriv`).** For every
   `π : QFregeProof Φ`, the hypotheses `formulaSubstHyps Φ (extractFormulaStrategy π)` (response
   equations of the extracted decision-list formulas plus the matrix clauses) have a classical
   Frege refutation `GenFregeDeriv stdPFormRules _ ⊥` of size at most
   `100000 * reverseSchemaConst * (|Φ.qprefix| + π.proofSize + 2) ^ 3`. No extension variables
   are used on either side.
2. **Exact polynomial equivalence
   (`qfrege_poly_iff_formula_strategy_poly_and_frege_poly`).** For a `PCNF` family with
   polynomially long prefixes, `HasPolyQFrege Φ ↔ HasPolyFormulaStrategyAndFrege Φ`.
3. **Lower-bound dichotomy
   (`qfrege_superpoly_iff_frege_hard_or_strategy_not_in_formulaPoly`).** Super-polynomial
   `Frege + ∀-red` hardness of `Φ` holds iff no polynomial-size formula strategy family has
   polynomial-size classical Frege refutations of its substituted matrices; and in that case
   either `Φ` has no polynomial-size winning formula strategies at all
   (`¬ HasPolyWinningFormulaStrategy Φ`, a formula-size lower bound for the strategies), or some
   polynomial-size winning formula strategy family yields unsatisfiable propositional formulas
   without polynomial-size classical Frege refutations (a classical Frege lower bound).

## Proof Architecture of the Reverse Transfer

* **`GFDerives` (Section 1):** `Prop`-valued classical Frege derivability with formula-size cost
  over `stdPFormRules`, with modus ponens, chaining, Hilbert-tree compilation, schema
  instantiation, and packaging into `GenFregeDeriv`.
* **Substitution congruence (`gf_substBool_congr`):** for a Boolean constant `c`, the line
  `(u ↔ c) → (φ ↔ φ[u := c])` has a derivation of size quadratic in `φ.formSize`.
* **Replay (`gf_replay_qfrege`):** propositional steps of `π` are replayed verbatim. A `∀-red`
  step `φ₀ ↦ φ₀[u := b]` is replayed by contradiction: the decision list of `u` returns `b` as
  soon as this conclusion is the first falsified one, so `u ↔ b` and substitution congruence
  turn the already derived premise `φ₀` into the conclusion; the response equation of `u` is then
  advanced past this step.

## Scope

"Classical Frege" is the Hilbert system `stdPFormRules` (`K`, `S`, double negation, modus
ponens) over `{→, ⊥}`. The schema constants `reverseSchemaConst` and `forwardSchemaConst` are
fixed natural numbers (sums of explicit Kalmar derivation tree sizes) whose numeral values are
not computed. The dichotomy is a transfer statement: this module does not establish the
hypothesis `¬ HasPolyQFrege Φ` for any false QBF family, and it proves no classical Frege or
formula-size lower bound. Inhabitation of both sides of the polynomial equivalence (by the
`QParity` family) and of the dichotomy hypothesis (by true QBFs only) is recorded in
`PNP.HigherQBFProofComplexityAtlas`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BBCPFregeForallRedDichotomy

open PNP.QBFProofComplexityCore
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeAC0Compile
open PNP.QBFFregeCircuitStrategy
open PNP.FregeAndEFForallRedCore

/-! ## Section 1: Cost-Tracked Classical Frege Derivability (`GFDerives`) -/

/-- **Classical Frege derivability with formula-size cost (`GFDerives`):** every valid standard
Frege step list over `hyps` whose lines contain `avail` extends, at added total formula size at
most `cost`, to a valid step list whose lines contain `φ`. -/
def GFDerives (hyps avail : List PForm) (φ : PForm) (cost : Nat) : Prop :=
  ∀ pre : List (GenFregeStep pformLang),
    genFregeStepsValid hyps stdPFormRules [] pre = true →
    (∀ x ∈ avail, x ∈ pre.map (GenFregeStep.formula stdPFormRules)) →
    ∃ ext : List (GenFregeStep pformLang),
      genFregeStepsValid hyps stdPFormRules [] (pre ++ ext) = true ∧
      PForm.listFormSize (ext.map (GenFregeStep.formula stdPFormRules)) ≤ cost ∧
      φ ∈ (pre ++ ext).map (GenFregeStep.formula stdPFormRules)

/-- Monotonicity of `GFDerives` in available lines and cost. -/
theorem GFDerives.mono {hyps avail avail' : List PForm} {φ : PForm} {c c' : Nat}
    (h : GFDerives hyps avail φ c) (hsub : ∀ x ∈ avail, x ∈ avail') (hc : c ≤ c') :
    GFDerives hyps avail' φ c' := by
  intro pre hv hpre
  obtain ⟨ext, hv', hsz, hm⟩ := h pre hv (fun x hx => hpre x (hsub x hx))
  exact ⟨ext, hv', Nat.le_trans hsz hc, hm⟩

/-- Any available line is derivable at zero cost. -/
theorem GFDerives.of_avail {hyps avail : List PForm} {φ : PForm} (h : φ ∈ avail) :
    GFDerives hyps avail φ 0 := fun pre hv hpre =>
  ⟨[], by simpa using hv, Nat.le_refl 0, by simpa using hpre φ h⟩

/-- Validity of an appended step list, with the history given by the lines of the prefix. -/
theorem genFregeStepsValid_append_nil (hyps : List PForm)
    (s₁ s₂ : List (GenFregeStep pformLang)) :
    genFregeStepsValid hyps stdPFormRules ([] : List pformLang.Form) (s₁ ++ s₂) =
      (genFregeStepsValid hyps stdPFormRules ([] : List pformLang.Form) s₁ &&
        genFregeStepsValid hyps stdPFormRules
          (s₁.map (GenFregeStep.formula stdPFormRules)) s₂) := by
  rw [genFregeStepsValid_append hyps stdPFormRules [] s₁ s₂,
    PNP.QBFFregeReverseTransfer.genFregeRun_nil_eq_map_local]

/-- Total line size is additive over appended step lists. -/
theorem gf_listFormSize_append (s₁ s₂ : List (GenFregeStep pformLang)) :
    PForm.listFormSize ((s₁ ++ s₂).map (GenFregeStep.formula stdPFormRules)) =
      PForm.listFormSize (s₁.map (GenFregeStep.formula stdPFormRules)) +
      PForm.listFormSize (s₂.map (GenFregeStep.formula stdPFormRules)) := by
  induction s₁ with
  | nil =>
      change PForm.listFormSize (s₂.map (GenFregeStep.formula stdPFormRules)) =
        0 + PForm.listFormSize (s₂.map (GenFregeStep.formula stdPFormRules))
      omega
  | cons a as ih =>
      change PForm.formSize (a.formula stdPFormRules) +
          PForm.listFormSize ((as ++ s₂).map (GenFregeStep.formula stdPFormRules)) =
        PForm.formSize (a.formula stdPFormRules) +
          PForm.listFormSize (as.map (GenFregeStep.formula stdPFormRules)) +
          PForm.listFormSize (s₂.map (GenFregeStep.formula stdPFormRules))
      rw [ih]; omega

/-- Size of a single-step line list. -/
theorem gf_listFormSize_singleton (s : GenFregeStep pformLang) :
    PForm.listFormSize ([s].map (GenFregeStep.formula stdPFormRules)) =
      (s.formula stdPFormRules).formSize := by
  change (s.formula stdPFormRules).formSize + 0 = (s.formula stdPFormRules).formSize
  omega

/-- Appending one locally valid step derives its formula at cost equal to its size. -/
theorem GFDerives.of_step {hyps avail : List PForm} (s : GenFregeStep pformLang)
    (hval : ∀ prev : List PForm, (∀ x ∈ avail, x ∈ prev) →
      s.isValid hyps stdPFormRules prev = true) :
    GFDerives hyps avail (s.formula stdPFormRules) (s.formula stdPFormRules).formSize := by
  intro pre hv hpre
  refine ⟨[s], ?_, ?_, ?_⟩
  · rw [genFregeStepsValid_append_nil, hv, Bool.true_and]
    dsimp only [genFregeStepsValid]
    simp only [Bool.and_eq_true]
    exact ⟨hval _ hpre, trivial⟩
  · exact Nat.le_of_eq (gf_listFormSize_singleton s)
  · rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

/-- Any hypothesis is derivable at cost equal to its size. -/
theorem GFDerives.of_hyp {hyps avail : List PForm} {φ : PForm} (h : φ ∈ hyps) :
    GFDerives hyps avail φ φ.formSize := by
  have hdecT : ∀ {p : Prop} {d : Decidable p}, p → @decide p d = true :=
    fun h => decide_eq_true h
  exact GFDerives.of_step (.hyp φ) (fun _ _ => hdecT h)

/-- Axiom `K` instance. -/
theorem GFDerives.axK {hyps avail : List PForm} (A B : PForm) :
    GFDerives hyps avail (A.imp (B.imp A)) (A.imp (B.imp A)).formSize :=
  GFDerives.of_step (.rule 0 [] (fun v => if v = 0 then A else B)) (fun _ _ => rfl)

/-- Axiom `S` instance. -/
theorem GFDerives.axS {hyps avail : List PForm} (A B C : PForm) :
    GFDerives hyps avail ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
      ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).formSize :=
  GFDerives.of_step (.rule 1 [] (fun v => if v = 0 then A else if v = 1 then B else C))
    (fun _ _ => rfl)

/-- Axiom `DN` instance. -/
theorem GFDerives.axDN {hyps avail : List PForm} (A : PForm) :
    GFDerives hyps avail (((A.imp PForm.bot).imp PForm.bot).imp A)
      (((A.imp PForm.bot).imp PForm.bot).imp A).formSize :=
  GFDerives.of_step (.rule 2 [] (fun _ => A)) (fun _ _ => rfl)

/-- Modus ponens inside `GFDerives`. -/
theorem GFDerives.mp {hyps avail : List PForm} {φ ψ : PForm} {c₁ c₂ : Nat}
    (h₁ : GFDerives hyps avail (φ.imp ψ) c₁) (h₂ : GFDerives hyps avail φ c₂) :
    GFDerives hyps avail ψ (c₁ + c₂ + ψ.formSize) := by
  intro pre hv hpre
  obtain ⟨ext₁, hv₁, hsz₁, hm₁⟩ := h₁ pre hv hpre
  obtain ⟨ext₂, hv₂, hsz₂, hm₂⟩ := h₂ (pre ++ ext₁) hv₁
    (fun x hx => by rw [List.map_append]; exact List.mem_append_left _ (hpre x hx))
  have hm₁' : φ.imp ψ ∈ (pre ++ ext₁ ++ ext₂).map (GenFregeStep.formula stdPFormRules) := by
    rw [List.map_append]; exact List.mem_append_left _ hm₁
  let prev : List PForm := (pre ++ ext₁ ++ ext₂).map (GenFregeStep.formula stdPFormRules)
  obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp (show φ.imp ψ ∈ prev from hm₁')
  obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp (show φ ∈ prev from hm₂)
  let τ : Nat → PForm := fun v => if v = 0 then φ else ψ
  let s : GenFregeStep pformLang := .rule 3 [i₁, i₂] τ
  have hs_f : s.formula stdPFormRules = ψ := rfl
  have hdecT : ∀ {p : Prop} {d : Decidable p}, p → @decide p d = true :=
    fun h => decide_eq_true h
  have hs_val : s.isValid hyps stdPFormRules prev = true := by
    have hgd1 : prev.getD i₁ pformLang.botForm =
        pformLang.subst τ ((PForm.var 0).imp (PForm.var 1)) := by
      change prev[i₁]?.getD PForm.bot = φ.imp ψ
      rw [List.getElem?_eq_getElem hi₁, Option.getD_some]; exact hget₁
    have hgd2 : prev.getD i₂ pformLang.botForm = pformLang.subst τ (PForm.var 0) := by
      change prev[i₂]?.getD PForm.bot = φ
      rw [List.getElem?_eq_getElem hi₂, Option.getD_some]; exact hget₂
    dsimp only [s, GenFregeStep.isValid, stdPFormRules]
    simp only [List.length_cons, List.length_nil, show (3 : Nat) < 4 by decide, ↓reduceDIte,
      List.getElem_cons_succ, List.getElem_cons_zero, List.zip, List.zipWith, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_true, Bool.true_and]
    exact ⟨rfl, ⟨hdecT hi₁, hdecT hgd1⟩, ⟨hdecT hi₂, hdecT hgd2⟩⟩
  refine ⟨ext₁ ++ ext₂ ++ [s], ?_, ?_, ?_⟩
  · rw [← List.append_assoc, ← List.append_assoc, genFregeStepsValid_append_nil, hv₂,
      Bool.true_and]
    dsimp only [genFregeStepsValid]
    simp only [Bool.and_eq_true]
    exact ⟨hs_val, trivial⟩
  · rw [gf_listFormSize_append, gf_listFormSize_append, gf_listFormSize_singleton, hs_f]
    omega
  · rw [← List.append_assoc, ← List.append_assoc, List.map_append, List.map_singleton, hs_f]
    exact List.mem_append_right _ List.mem_cons_self

/-- Sequential chaining of two `GFDerives` derivations. -/
theorem GFDerives.chain {hyps avail : List PForm} {φ ψ : PForm} {c₁ c₂ : Nat}
    (h₁ : GFDerives hyps avail φ c₁) (h₂ : GFDerives hyps (φ :: avail) ψ c₂) :
    GFDerives hyps avail ψ (c₁ + c₂) := by
  intro pre hv hpre
  obtain ⟨ext₁, hv₁, hsz₁, hm₁⟩ := h₁ pre hv hpre
  have hav' : ∀ x ∈ φ :: avail,
      x ∈ (pre ++ ext₁).map (GenFregeStep.formula stdPFormRules) := by
    intro x hx
    rcases List.mem_cons.mp hx with hxφ | hx'
    · rw [hxφ]; exact hm₁
    · rw [List.map_append]; exact List.mem_append_left _ (hpre x hx')
  obtain ⟨ext₂, hv₂, hsz₂, hm₂⟩ := h₂ (pre ++ ext₁) hv₁ hav'
  refine ⟨ext₁ ++ ext₂, by rwa [← List.append_assoc], ?_, by rwa [← List.append_assoc]⟩
  rw [gf_listFormSize_append]; omega

/-- Compile a Hilbert tree over `avail ++ hyps` into `GFDerives` at cost `treeSize`. -/
theorem GFDerives.of_fDeriv {hyps avail : List PForm} {φ : PForm}
    (d : FDeriv (avail ++ hyps) φ) : GFDerives hyps avail φ d.treeSize := by
  induction d with
  | hyp ψ hm =>
      rcases List.mem_append.mp hm with hav | hhy
      · exact (GFDerives.of_avail hav).mono (fun _ h => h) (Nat.zero_le _)
      · exact GFDerives.of_hyp hhy
  | axK A B => exact GFDerives.axK A B
  | axS A B C => exact GFDerives.axS A B C
  | axDN A => exact GFDerives.axDN A
  | mp d₁ d₂ ih₁ ih₂ => exact GFDerives.mp ih₁ ih₂

/-- Instantiate a closed Hilbert schema inside `GFDerives` at cost `treeSize * M`. -/
theorem GFDerives.of_schema {hyps avail : List PForm} {T : PForm}
    (d : FDeriv [] T) (σ : Nat → PForm) {M : Nat} (hM : 1 ≤ M)
    (hσ_sz : ∀ v, (σ v).formSize ≤ M) :
    GFDerives hyps avail (T.subst σ) (d.treeSize * M) := by
  let d' : FDeriv (avail ++ hyps) (T.subst σ) :=
    (d.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
  have hsz : d'.treeSize ≤ d.treeSize * M := by
    rw [FDeriv.treeSize_weaken]
    exact FDeriv.treeSize_subst_le σ d M hM hσ_sz
  exact (GFDerives.of_fDeriv d').mono (fun _ h => h) hsz

/-- Peel the premises of an instantiated schema inside `GFDerives`. -/
theorem GFDerives.peelPremises {hyps avail : List PForm}
    (σ : Nat → PForm) {M K : Nat} (hM : 1 ≤ M) (hσ_sz : ∀ v, (σ v).formSize ≤ M) (Q : PForm) :
    ∀ (Ps : List PForm) (c : Nat),
      GFDerives hyps avail ((PForm.wrapImp Ps Q).subst σ) c →
      (∀ P ∈ Ps, P.subst σ ∈ avail) → (PForm.wrapImp Ps Q).formSize ≤ K →
      GFDerives hyps avail (Q.subst σ) (c + Ps.length * (K * M))
  | [], c, h, _, _ => by simpa using h
  | P :: Ps, c, h, hprem, hK => by
      have hW_le : (PForm.wrapImp Ps Q).formSize ≤ K := by
        simp only [PForm.wrapImp_cons, PForm.formSize] at hK; omega
      have hWσ_sz : ((PForm.wrapImp Ps Q).subst σ).formSize ≤ K * M :=
        Nat.le_trans (formSize_subst_le_mul σ _ hM hσ_sz) (Nat.mul_le_mul_right M hW_le)
      have hmp : GFDerives hyps avail ((PForm.wrapImp Ps Q).subst σ)
          (c + 0 + ((PForm.wrapImp Ps Q).subst σ).formSize) :=
        GFDerives.mp (φ := P.subst σ) h (GFDerives.of_avail (hprem P List.mem_cons_self))
      have hrec := GFDerives.peelPremises σ hM hσ_sz Q Ps _ hmp
        (fun P' hP' => hprem P' (List.mem_cons_of_mem _ hP')) hW_le
      refine hrec.mono (fun _ h => h) ?_
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **Budgeted schema application in classical Frege:** instantiate a fixed schema with at most
three available premises by `listSubst fs`, at cost at most `4 * (K * M)`. -/
theorem GFDerives.schemaApply {hyps avail : List PForm} {Ps : List PForm} {Q : PForm}
    (d : FDeriv [] (PForm.wrapImp Ps Q)) {K : Nat} (hd : d.treeSize ≤ K)
    (fs : List PForm) {M : Nat} (hM : 1 ≤ M) (hfs_sz : ∀ f ∈ fs, f.formSize ≤ M)
    (hprem : ∀ P ∈ Ps, P.subst (listSubst fs) ∈ avail) (hk : Ps.length + 1 ≤ 4) :
    GFDerives hyps avail (Q.subst (listSubst fs)) (4 * (K * M)) := by
  have hσ_sz := listSubst_formSize_le hM hfs_sz
  have h0 : GFDerives hyps avail ((PForm.wrapImp Ps Q).subst (listSubst fs)) (d.treeSize * M) :=
    GFDerives.of_schema d (listSubst fs) hM hσ_sz
  have h1 := GFDerives.peelPremises (listSubst fs) hM hσ_sz Q Ps _ h0 hprem
    d.goal_formSize_le_treeSize
  refine h1.mono (fun _ h => h) ?_
  have h2 : d.treeSize * M + Ps.length * (d.treeSize * M) = (Ps.length + 1) * (d.treeSize * M) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [h2]
  exact Nat.mul_le_mul hk (Nat.mul_le_mul_right M hd)

/-- Truncating a valid classical Frege step list at its first `⊥` line yields a `GenFregeDeriv`
refutation whose `proofSize` is at most the total line size of the original list. -/
theorem exists_genFregeDeriv_of_valid_bot {hyps : List PForm}
    (steps : List (GenFregeStep pformLang))
    (hv : genFregeStepsValid hyps stdPFormRules [] steps = true)
    (hmem : PForm.bot ∈ steps.map (GenFregeStep.formula stdPFormRules)) :
    ∃ π : GenFregeDeriv stdPFormRules hyps PForm.bot,
      π.proofSize ≤ PForm.listFormSize (steps.map (GenFregeStep.formula stdPFormRules)) := by
  obtain ⟨s, hs_mem, hs_bot⟩ := List.mem_map.mp hmem
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hs_mem
  have hsplit : l₁ ++ s :: l₂ = (l₁ ++ [s]) ++ l₂ := by
    rw [List.append_assoc, List.singleton_append]
  rw [hsplit, genFregeStepsValid_append_nil, Bool.and_eq_true] at hv
  have hne : l₁ ++ [s] ≠ [] := by simp
  have hrun : genFregeRun stdPFormRules [] (l₁ ++ [s]) =
      (l₁ ++ [s]).map (GenFregeStep.formula stdPFormRules) :=
    PNP.QBFFregeReverseTransfer.genFregeRun_nil_eq_map_local _ _
  have hlast : (genFregeRun stdPFormRules [] (l₁ ++ [s])).getD ((l₁ ++ [s]).length - 1)
      pformLang.botForm = PForm.bot := by
    rw [hrun, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.map_append, List.map_singleton,
      List.getElem?_append_right (by rw [List.length_map]),
      List.length_map, Nat.sub_self]
    exact hs_bot
  refine ⟨⟨l₁ ++ [s], hv.1, hne, hlast⟩, ?_⟩
  rw [genFregeDeriv_proofSize_eq]
  rw [hsplit, gf_listFormSize_append (l₁ ++ [s]) l₂]
  exact Nat.le_add_right _ _

/-- **Packaging:** a cost-`c` classical Frege derivation of `⊥` from no available lines yields a
`GenFregeDeriv` refutation of `proofSize ≤ c`. -/
theorem exists_genFregeDeriv_of_gfDerives_bot {hyps : List PForm} {c : Nat}
    (h : GFDerives hyps [] PForm.bot c) :
    ∃ π : GenFregeDeriv stdPFormRules hyps PForm.bot, π.proofSize ≤ c := by
  obtain ⟨ext, hv, hsz, hmem⟩ := h [] rfl (fun _ hψ => by cases hψ)
  rw [List.nil_append] at hv hmem
  obtain ⟨π, hπ⟩ := exists_genFregeDeriv_of_valid_bot ext hv hmem
  exact ⟨π, Nat.le_trans hπ hsz⟩

/-- Hypotheses can be turned into available lines at cost equal to their total size. -/
theorem GFDerives.of_hyps_avail {hyps : List PForm} :
    ∀ (hs : List PForm), (∀ h ∈ hs, h ∈ hyps) → ∀ {avail : List PForm} {φ : PForm} {c : Nat},
      GFDerives hyps (hs ++ avail) φ c → GFDerives hyps avail φ (PForm.listFormSize hs + c)
  | [], _, _, _, _, h => by simpa [PForm.listFormSize] using h
  | x :: xs, hsub, avail, φ, c, h => by
      have h1 : GFDerives hyps avail x x.formSize := GFDerives.of_hyp (hsub x List.mem_cons_self)
      have h2 : GFDerives hyps (xs ++ (x :: avail)) φ c :=
        h.mono (fun y hy => by
          rcases List.mem_append.mp hy with hy' | hy'
          · rcases List.mem_cons.mp hy' with hyx | hyxs
            · rw [hyx]; exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_left _ hyxs
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy')) (Nat.le_refl _)
      have h3 := GFDerives.of_hyps_avail xs (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) h2
      refine (GFDerives.chain h1 h3).mono (fun _ h => h) ?_
      simp only [PForm.listFormSize, List.map_cons, List.sum_cons]; omega

/-! ## Section 2: Reverse Transfer — `Frege + ∀-red` ⇒ Classical Frege on the Extracted Strategy -/

/-- Schema `X → (Y ↔ Y)`. -/
@[irreducible]
def congReflSchema : FDeriv [] ((PForm.var 0).imp ((PForm.var 1).iff (PForm.var 1))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval_iff, PForm.eval]; cases ρ 0 <;> cases ρ 1 <;> rfl

/-- Guarded implication congruence:
`(X → (A ↔ A')) → ((X → (B ↔ B')) → (X → ((A → B) ↔ (A' → B'))))`. -/
@[irreducible]
def congImpSchema : FDeriv []
    (((PForm.var 0).imp ((PForm.var 1).iff (PForm.var 2))).imp
      (((PForm.var 0).imp ((PForm.var 3).iff (PForm.var 4))).imp
        ((PForm.var 0).imp (((PForm.var 1).imp (PForm.var 3)).iff
          ((PForm.var 2).imp (PForm.var 4)))))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval_iff, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> cases ρ 4 <;> rfl

/-- `∀-red` replay with `b = true`:
`(U ↔ (X → Y)) → (F → (((U ↔ ⊤) → (F ↔ X)) → X))`. -/
@[irreducible]
def redTrueSchema : FDeriv []
    (((PForm.var 0).iff ((PForm.var 1).imp (PForm.var 2))).imp
      ((PForm.var 3).imp
        ((((PForm.var 0).iff PForm.top).imp ((PForm.var 3).iff (PForm.var 1))).imp
          (PForm.var 1)))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval_iff, PForm.eval_top, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

/-- `∀-red` replay with `b = false`:
`(U ↔ (X ∧ Y)) → (F → (((U ↔ ⊥) → (F ↔ X)) → X))`. -/
@[irreducible]
def redFalseSchema : FDeriv []
    (((PForm.var 0).iff ((PForm.var 1).and (PForm.var 2))).imp
      ((PForm.var 3).imp
        ((((PForm.var 0).iff PForm.bot).imp ((PForm.var 3).iff (PForm.var 1))).imp
          (PForm.var 1)))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

/-- Decision-list advance with `b = true`: `(U ↔ (X → Y)) → (X → (U ↔ Y))`. -/
@[irreducible]
def advTrueSchema : FDeriv []
    (((PForm.var 0).iff ((PForm.var 1).imp (PForm.var 2))).imp
      ((PForm.var 1).imp ((PForm.var 0).iff (PForm.var 2)))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval_iff, PForm.eval]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

/-- Decision-list advance with `b = false`: `(U ↔ (X ∧ Y)) → (X → (U ↔ Y))`. -/
@[irreducible]
def advFalseSchema : FDeriv []
    (((PForm.var 0).iff ((PForm.var 1).and (PForm.var 2))).imp
      ((PForm.var 1).imp ((PForm.var 0).iff (PForm.var 2)))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

/-- Uniform bound on the Kalmar tree sizes of the seven fixed schemas used by the reverse
transfer (the sum of their explicit `FDeriv.treeSize`s, plus one). -/
@[irreducible]
def reverseSchemaConst : Nat :=
  ([guardIdSchema.treeSize, congReflSchema.treeSize, congImpSchema.treeSize,
    redTrueSchema.treeSize, redFalseSchema.treeSize, advTrueSchema.treeSize,
    advFalseSchema.treeSize, 1] : List Nat).sum

/-- Unfolding equation of the irreducible constant `reverseSchemaConst`. -/
theorem reverseSchemaConst_eq :
    reverseSchemaConst =
      ([guardIdSchema.treeSize, congReflSchema.treeSize, congImpSchema.treeSize,
        redTrueSchema.treeSize, redFalseSchema.treeSize, advTrueSchema.treeSize,
        advFalseSchema.treeSize, 1] : List Nat).sum := by
  unfold reverseSchemaConst; rfl

/-- **Schema budget of the reverse transfer:** `C` is positive and bounds the tree size of each
of the seven fixed schemas. All cost lemmas below are stated for an arbitrary such `C`, so that
arithmetic never inspects the concrete Kalmar derivations. -/
structure ReverseSchemaBound (C : Nat) : Prop where
  pos : 1 ≤ C
  id : guardIdSchema.treeSize ≤ C
  congRefl : congReflSchema.treeSize ≤ C
  congImp : congImpSchema.treeSize ≤ C
  redTrue : redTrueSchema.treeSize ≤ C
  redFalse : redFalseSchema.treeSize ≤ C
  advTrue : advTrueSchema.treeSize ≤ C
  advFalse : advFalseSchema.treeSize ≤ C

/-- `reverseSchemaConst` is a valid schema budget. -/
theorem reverseSchemaBound_const : ReverseSchemaBound reverseSchemaConst := by
  have hmem : ∀ x : Nat, x ∈ ([guardIdSchema.treeSize, congReflSchema.treeSize,
      congImpSchema.treeSize, redTrueSchema.treeSize, redFalseSchema.treeSize,
      advTrueSchema.treeSize, advFalseSchema.treeSize, 1] : List Nat) →
      x ≤ reverseSchemaConst := fun x hx => by
    rw [reverseSchemaConst_eq]; exact le_list_sum_of_mem hx
  have m0 : ∀ {a : Nat} {l : List Nat}, a ∈ a :: l := List.mem_cons_self
  have mS : ∀ {a b : Nat} {l : List Nat}, a ∈ l → a ∈ b :: l := fun h => List.mem_cons_of_mem _ h
  exact
    { pos := hmem 1 (mS (mS (mS (mS (mS (mS (mS m0)))))))
      id := hmem _ m0
      congRefl := hmem _ (mS m0)
      congImp := hmem _ (mS (mS m0))
      redTrue := hmem _ (mS (mS (mS m0)))
      redFalse := hmem _ (mS (mS (mS (mS m0))))
      advTrue := hmem _ (mS (mS (mS (mS (mS m0)))))
      advFalse := hmem _ (mS (mS (mS (mS (mS (mS m0)))))) }

/-- `reverseSchemaConst` is positive. -/
theorem reverseSchemaConst_pos : 1 ≤ reverseSchemaConst := reverseSchemaBound_const.pos

/-- A property of five listed elements holds for every member of the five-element list. -/
theorem forall_mem_five {α : Type} {p : α → Prop} {a b c d e : α} (ha : p a) (hb : p b)
    (hc : p c) (hd : p d) (he : p e) : ∀ f ∈ [a, b, c, d, e], p f := by
  intro f hf
  rcases List.mem_cons.mp hf with h | h
  · rw [h]; exact ha
  · exact forall_mem_four hb hc hd he f h

/-- Substituting a Boolean constant at most triples formula size. -/
theorem formSize_pformSubstBool_le (u : Nat) (b : Bool) (φ : PForm) :
    (pformSubstBool u b φ).formSize ≤ 3 * φ.formSize := by
  have h := PForm.formSize_subst_le
    (fun v => if v = u then (if b then PForm.top else PForm.bot) else PForm.var v) φ 3
    (by omega) (fun v _ => by
      by_cases hv : v = u
      · simp only [hv, ↓reduceIte]; cases b <;> decide
      · simp only [hv, ↓reduceIte, PForm.formSize]; omega)
  have heq : pformSubstBool u b φ =
      φ.subst (fun v => if v = u then (if b then PForm.top else PForm.bot) else PForm.var v) :=
    rfl
  rw [heq]; omega

/-- The guard `u ↔ c` for a Boolean constant `c` has size at most `15`. -/
theorem formSize_iff_boolConst_le (u : Nat) (b : Bool) :
    ((PForm.var u).iff (if b then PForm.top else PForm.bot)).formSize ≤ 15 := by
  have h1 := PForm.formSize_iff (PForm.var u) PForm.top
  have h2 := PForm.formSize_iff (PForm.var u) PForm.bot
  have h3 : (PForm.var u).formSize = 1 := rfl
  have h4 : PForm.top.formSize = 3 := rfl
  have h5 : PForm.bot.formSize = 1 := rfl
  cases b
  · show ((PForm.var u).iff PForm.bot).formSize ≤ 15
    omega
  · show ((PForm.var u).iff PForm.top).formSize ≤ 15
    omega

/-- Cost recurrence of the congruence derivation: the quadratic budget of an implication covers
the budgets of both immediate subformulas plus one schema instance. -/
theorem congr_cost_le (K a b : Nat) :
    240 * K * (a * a) + (240 * K * (b * b) + 4 * (K * (15 * (1 + a + b)))) ≤
      240 * K * ((1 + a + b) * (1 + a + b)) := by
  have h : 240 * K * ((1 + a + b) * (1 + a + b)) =
      240 * K * (a * a) + (240 * K * (b * b) + 4 * (K * (15 * (1 + a + b)))) +
        (180 * (K * (1 + a + b)) + 240 * K * (a + b + 2 * (a * b))) := by ring
  rw [h]; exact Nat.le_add_right _ _

/-- **Substitution congruence in classical Frege:** for a Boolean constant `c` (`⊤` if `b`, else
`⊥`), the line `(u ↔ c) → (φ ↔ φ[u := c])` has a classical Frege derivation of size quadratic in
`φ.formSize`. -/
theorem gf_substBool_congr {C : Nat} (hB : ReverseSchemaBound C) {hyps avail : List PForm}
    (u : Nat) (b : Bool) :
    ∀ φ : PForm,
      GFDerives hyps avail
        (((PForm.var u).iff (if b then PForm.top else PForm.bot)).imp
          (φ.iff (pformSubstBool u b φ)))
        (240 * C * (φ.formSize * φ.formSize))
  | .var v => by
      have hK := hB.pos
      have hH := formSize_iff_boolConst_le u b
      have hbase : 4 * (C * 15) ≤
          240 * C * ((PForm.var v).formSize * (PForm.var v).formSize) := by
        simp only [PForm.formSize]; omega
      by_cases hv : v = u
      · have heq : pformSubstBool u b (PForm.var v) = (if b then PForm.top else PForm.bot) := by
          simp only [pformSubstBool, PForm.subst, hv, ↓reduceIte]
        rw [heq, hv]
        exact (GFDerives.schemaApply (Ps := []) (Q := (PForm.var 0).imp (PForm.var 0))
          guardIdSchema hB.id [(PForm.var u).iff (if b then PForm.top else PForm.bot)]
          (by omega) (forall_mem_one hH) (fun _ h => by cases h) (by decide)).mono
          (fun _ h => h) (by rw [hv] at hbase; exact hbase)
      · have heq : pformSubstBool u b (PForm.var v) = PForm.var v := by
          simp only [pformSubstBool, PForm.subst, hv, ↓reduceIte]
        rw [heq]
        exact (GFDerives.schemaApply (Ps := [])
          (Q := (PForm.var 0).imp ((PForm.var 1).iff (PForm.var 1)))
          congReflSchema hB.congRefl [(PForm.var u).iff (if b then PForm.top else PForm.bot), PForm.var v]
          (by omega) (forall_mem_two hH (by simp only [PForm.formSize]; omega))
          (fun _ h => by cases h) (by decide)).mono (fun _ h => h) hbase
  | .bot => by
      have hK := hB.pos
      have hH := formSize_iff_boolConst_le u b
      have hbase : 4 * (C * 15) ≤
          240 * C * (PForm.bot.formSize * PForm.bot.formSize) := by
        simp only [PForm.formSize]; omega
      exact (GFDerives.schemaApply (Ps := [])
        (Q := (PForm.var 0).imp ((PForm.var 1).iff (PForm.var 1)))
        congReflSchema hB.congRefl [(PForm.var u).iff (if b then PForm.top else PForm.bot), PForm.bot]
        (by omega) (forall_mem_two hH (by simp only [PForm.formSize]; omega))
        (fun _ h => by cases h) (by decide)).mono (fun _ h => h) hbase
  | .imp α β => by
      have hH := formSize_iff_boolConst_le u b
      have hα := gf_substBool_congr hB (hyps := hyps) (avail := avail) u b α
      have hβ := gf_substBool_congr hB (hyps := hyps) (avail := avail) u b β
      have hα' := formSize_pformSubstBool_le u b α
      have hβ' := formSize_pformSubstBool_le u b β
      have hαpos := α.formSize_pos
      have hβpos := β.formSize_pos
      have hsch : GFDerives hyps
          ((((PForm.var u).iff (if b then PForm.top else PForm.bot)).imp
              (β.iff (pformSubstBool u b β))) ::
            (((PForm.var u).iff (if b then PForm.top else PForm.bot)).imp
              (α.iff (pformSubstBool u b α))) :: avail)
          (((PForm.var u).iff (if b then PForm.top else PForm.bot)).imp
            ((α.imp β).iff (pformSubstBool u b (α.imp β))))
          (4 * (C * (15 * (1 + α.formSize + β.formSize)))) :=
        GFDerives.schemaApply
          (Ps := [(PForm.var 0).imp ((PForm.var 1).iff (PForm.var 2)),
            (PForm.var 0).imp ((PForm.var 3).iff (PForm.var 4))])
          (Q := (PForm.var 0).imp (((PForm.var 1).imp (PForm.var 3)).iff
            ((PForm.var 2).imp (PForm.var 4))))
          congImpSchema hB.congImp
          [(PForm.var u).iff (if b then PForm.top else PForm.bot), α, pformSubstBool u b α, β,
            pformSubstBool u b β]
          (by omega)
          (forall_mem_five (by omega) (by omega) (by omega) (by omega) (by omega))
          (fun P hP => by
            rcases List.mem_cons.mp hP with h | h
            · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
          (by decide)
      have hβw := hβ.mono (avail' := (((PForm.var u).iff (if b then PForm.top else PForm.bot)).imp
        (α.iff (pformSubstBool u b α))) :: avail) (fun _ h => List.mem_cons_of_mem _ h)
        (Nat.le_refl _)
      exact (GFDerives.chain hα (GFDerives.chain hβw hsch)).mono (fun _ h => h)
        (congr_cost_le C α.formSize β.formSize)

/-- Dropping the head step never enlarges a decision-list formula. -/
theorem decisionListForm_tail_formSize_le (u : Nat) (s : QEFStep) (ss : List QEFStep) :
    (decisionListForm u ss).formSize ≤ (decisionListForm u (s :: ss)).formSize := by
  cases s with
  | prop gs => exact Nat.le_refl _
  | univRed u' b idx concl =>
      by_cases hu : u' = u
      · subst hu
        have hand := PForm.formSize_and concl (decisionListForm u' ss)
        have himp : (concl.imp (decisionListForm u' ss)).formSize =
            1 + concl.formSize + (decisionListForm u' ss).formSize := rfl
        cases b
        · simp only [decisionListForm, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [decisionListForm, ↓reduceIte]; omega
      · have h : decisionListForm u (.univRed u' b idx concl :: ss) = decisionListForm u ss := by
          simp only [decisionListForm, hu, ↓reduceIte]
        exact Nat.le_of_eq (congrArg PForm.formSize h.symm)

/-- **Replaying a `Frege + ∀-red` trace in classical Frege:** given the response equations
`u ↔ decisionListForm u todo` of all universal variables for the *remaining* steps `todo`, every
line of the trace (already derived lines `prev` or lines of `todo`) is derivable in classical
Frege from the matrix clauses. A `∀-red` step `φ₀ ↦ φ₀[u := b]` is replayed by contradiction:
if its conclusion failed, the decision list would force `u = b`, and substitution congruence
would turn the premise `φ₀` into the conclusion. -/
theorem gf_replay_qfrege {Φ : PCNF} {hyps : List PForm}
    (hmat : ∀ ψ ∈ pcnfMatrixPForms Φ, ψ ∈ hyps) {W : Nat} (hW : 16 ≤ W) {C : Nat}
    (hB : ReverseSchemaBound C) :
    ∀ (todo : List QEFStep) (prev avail : List PForm),
      qefStepsValid Φ (pcnfVarBound Φ) [] prev todo = true →
      (∀ p ∈ prev, p ∈ avail) →
      (∀ u ∈ univVarsRev Φ, (PForm.var u).iff (decisionListForm u todo) ∈ avail) →
      (∀ p ∈ prev, p.formSize ≤ W) →
      (∀ s ∈ todo, s.formula.formSize ≤ W) →
      (∀ u ∈ univVarsRev Φ, (decisionListForm u todo).formSize ≤ W) →
      ∀ φ, φ ∈ prev ∨ φ ∈ todo.map QEFStep.formula →
        GFDerives hyps avail φ (todo.length * (1000 * C * (W * W)))
  | [], prev, avail, _, hprev, _, _, _, _, φ, hφ => by
      rcases hφ with h | h
      · exact (GFDerives.of_avail (hprev φ h)).mono (fun _ h => h) (Nat.zero_le _)
      · cases h
  | s :: todo', prev, avail, hv, hprev, hiff, hsz_prev, hsz_todo, hsz_D, φ, hφ => by
      have hK := hB.pos
      simp only [qefStepsValid, Bool.and_eq_true] at hv
      have hWW : W ≤ W * W := Nat.le_mul_of_pos_left W (by omega)
      have hKWW : W * W ≤ C * (W * W) := Nat.le_mul_of_pos_left _ hK
      have hstep_cost : ∀ c : Nat, c ≤ 1000 * C * (W * W) →
          c + todo'.length * (1000 * C * (W * W)) ≤
            (s :: todo').length * (1000 * C * (W * W)) := by
        intro c hc
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      have hsz_todo' : ∀ s' ∈ todo', s'.formula.formSize ≤ W :=
        fun s' hs' => hsz_todo s' (List.mem_cons_of_mem _ hs')
      have hsz_D' : ∀ u ∈ univVarsRev Φ, (decisionListForm u todo').formSize ≤ W :=
        fun u hu => Nat.le_trans (decisionListForm_tail_formSize_le u s todo') (hsz_D u hu)
      have hsz_s : s.formula.formSize ≤ W := hsz_todo s List.mem_cons_self
      have hsz_prev' : ∀ p ∈ prev ++ [s.formula], p.formSize ≤ W := by
        intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact hsz_prev p h
        · rw [List.mem_singleton.mp h]; exact hsz_s
      have hφ' : φ ∈ prev ++ [s.formula] ∨ φ ∈ todo'.map QEFStep.formula := by
        rcases hφ with h | h
        · exact Or.inl (List.mem_append_left _ h)
        · rcases List.mem_cons.mp h with h' | h'
          · exact Or.inl (List.mem_append_right _ (List.mem_singleton.mpr h'))
          · exact Or.inr h'
      cases s with
      | prop gs =>
          have hv1 := hv.1
          simp only [QEFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv1
          have hshape := stdStepShape_of_isValid hv1.1
          have hder : GFDerives hyps avail (gs.formula stdPFormRules)
              (gs.formula stdPFormRules).formSize := by
            generalize gs.formula stdPFormRules = F at hshape
            cases hshape with
            | hyp h =>
                rcases List.mem_append.mp h with h' | h'
                · simp only [pefExtHyps] at h'; cases h'
                · exact GFDerives.of_hyp (hmat _ h')
            | axK A B => exact GFDerives.axK A B
            | axS A B C => exact GFDerives.axS A B C
            | axDN A => exact GFDerives.axDN A
            | mp h₁ h₂ =>
                exact (GFDerives.mp (GFDerives.of_avail (hprev _ h₁))
                  (GFDerives.of_avail (hprev _ h₂))).mono (fun _ h => h) (by omega)
          have ih := gf_replay_qfrege hmat hW hB todo'
            (prev ++ ([gs.formula stdPFormRules] : List PForm))
            (gs.formula stdPFormRules :: avail) hv.2
            (fun p hp => by
              rcases List.mem_append.mp hp with h | h
              · exact List.mem_cons_of_mem _ (hprev p h)
              · rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
            (fun u hu => List.mem_cons_of_mem _ (hiff u hu))
            hsz_prev' hsz_todo' hsz_D' φ hφ'
          refine (GFDerives.chain hder ih).mono (fun _ h => h) (hstep_cost _ ?_)
          have hsz_s' : (gs.formula stdPFormRules).formSize ≤ W := hsz_s
          have h1000 : C * (W * W) ≤ 1000 * C * (W * W) := by
            rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
          omega
      | univRed u b idx concl =>
          have hv1 := hv.1
          dsimp only [QEFStep.isValid] at hv1
          cases hget : prev[idx]? with
          | none => rw [hget] at hv1; cases hv1
          | some φ₀ =>
              rw [hget] at hv1
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv1
              obtain ⟨⟨hu, _⟩, hconcl⟩ := hv1
              have hφ₀_mem : φ₀ ∈ prev := List.mem_of_getElem? hget
              have hφ₀_av : φ₀ ∈ avail := hprev φ₀ hφ₀_mem
              have hφ₀_sz : φ₀.formSize ≤ W := hsz_prev φ₀ hφ₀_mem
              have hconcl_sz : concl.formSize ≤ W := hsz_s
              have hu_mem : u ∈ univVarsRev Φ := mem_univVarsRev_iff.mpr hu
              have hD'_sz : (decisionListForm u todo').formSize ≤ W := hsz_D' u hu_mem
              have hD_av := hiff u hu_mem
              have hDeq : decisionListForm u (.univRed u b idx concl :: todo') =
                  (if b then concl.imp (decisionListForm u todo')
                    else concl.and (decisionListForm u todo')) := by
                simp only [decisionListForm, ↓reduceIte]
              rw [hDeq] at hD_av
              have hcong := gf_substBool_congr hB (hyps := hyps) (avail := avail) u b φ₀
              rw [← hconcl] at hcong
              have hcong_cost : 240 * C * (φ₀.formSize * φ₀.formSize) ≤
                  240 * C * (W * W) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hφ₀_sz hφ₀_sz)
              have hfs_sz : ∀ f ∈ [PForm.var u, concl, decisionListForm u todo', φ₀],
                  f.formSize ≤ W :=
                forall_mem_four (by simp only [PForm.formSize]; omega) hconcl_sz hD'_sz hφ₀_sz
              have hfs3_sz : ∀ f ∈ [PForm.var u, concl, decisionListForm u todo'],
                  f.formSize ≤ W :=
                forall_mem_three (by simp only [PForm.formSize]; omega) hconcl_sz hD'_sz
              -- (i) the conclusion of the `∀-red` step
              have h_concl : GFDerives hyps avail concl
                  (240 * C * (W * W) + 4 * (C * W)) := by
                cases b with
                | true =>
                    have hsch : GFDerives hyps
                        ((((PForm.var u).iff PForm.top).imp (φ₀.iff concl)) :: avail) concl
                        (4 * (C * W)) :=
                      GFDerives.schemaApply
                        (Ps := [(PForm.var 0).iff ((PForm.var 1).imp (PForm.var 2)), PForm.var 3,
                          ((PForm.var 0).iff PForm.top).imp ((PForm.var 3).iff (PForm.var 1))])
                        (Q := PForm.var 1) redTrueSchema hB.redTrue
                        [PForm.var u, concl, decisionListForm u todo', φ₀] (by omega) hfs_sz
                        (fun P hP => by
                          rcases List.mem_cons.mp hP with h | h
                          · rw [h]; exact List.mem_cons_of_mem _ hD_av
                          · rcases List.mem_cons.mp h with h' | h'
                            · rw [h']; exact List.mem_cons_of_mem _ hφ₀_av
                            · rw [List.mem_singleton.mp h']; exact List.mem_cons_self)
                        (by decide)
                    exact (GFDerives.chain hcong hsch).mono (fun _ h => h) (by omega)
                | false =>
                    have hsch : GFDerives hyps
                        ((((PForm.var u).iff PForm.bot).imp (φ₀.iff concl)) :: avail) concl
                        (4 * (C * W)) :=
                      GFDerives.schemaApply
                        (Ps := [(PForm.var 0).iff ((PForm.var 1).and (PForm.var 2)), PForm.var 3,
                          ((PForm.var 0).iff PForm.bot).imp ((PForm.var 3).iff (PForm.var 1))])
                        (Q := PForm.var 1) redFalseSchema hB.redFalse
                        [PForm.var u, concl, decisionListForm u todo', φ₀] (by omega) hfs_sz
                        (fun P hP => by
                          rcases List.mem_cons.mp hP with h | h
                          · rw [h]; exact List.mem_cons_of_mem _ hD_av
                          · rcases List.mem_cons.mp h with h' | h'
                            · rw [h']; exact List.mem_cons_of_mem _ hφ₀_av
                            · rw [List.mem_singleton.mp h']; exact List.mem_cons_self)
                        (by decide)
                    exact (GFDerives.chain hcong hsch).mono (fun _ h => h) (by omega)
              -- (ii) the advanced response equation of `u`
              have h_iff : GFDerives hyps (concl :: avail)
                  ((PForm.var u).iff (decisionListForm u todo'))
                  (4 * (C * W)) := by
                cases b with
                | true =>
                    exact GFDerives.schemaApply
                      (Ps := [(PForm.var 0).iff ((PForm.var 1).imp (PForm.var 2)), PForm.var 1])
                      (Q := (PForm.var 0).iff (PForm.var 2)) advTrueSchema hB.advTrue
                      [PForm.var u, concl, decisionListForm u todo'] (by omega) hfs3_sz
                      (fun P hP => by
                        rcases List.mem_cons.mp hP with h | h
                        · rw [h]; exact List.mem_cons_of_mem _ hD_av
                        · rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
                      (by decide)
                | false =>
                    exact GFDerives.schemaApply
                      (Ps := [(PForm.var 0).iff ((PForm.var 1).and (PForm.var 2)), PForm.var 1])
                      (Q := (PForm.var 0).iff (PForm.var 2)) advFalseSchema hB.advFalse
                      [PForm.var u, concl, decisionListForm u todo'] (by omega) hfs3_sz
                      (fun P hP => by
                        rcases List.mem_cons.mp hP with h | h
                        · rw [h]; exact List.mem_cons_of_mem _ hD_av
                        · rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
                      (by decide)
              have ih := gf_replay_qfrege hmat hW hB todo' (prev ++ [concl])
                ((PForm.var u).iff (decisionListForm u todo') :: concl :: avail) hv.2
                (fun p hp => by
                  rcases List.mem_append.mp hp with h | h
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hprev p h))
                  · rw [List.mem_singleton.mp h]
                    exact List.mem_cons_of_mem _ List.mem_cons_self)
                (fun u' hu' => by
                  by_cases huu : u = u'
                  · rw [← huu]; exact List.mem_cons_self
                  · have hE : decisionListForm u' (.univRed u b idx concl :: todo') =
                        decisionListForm u' todo' := by
                      simp only [decisionListForm, huu, ↓reduceIte]
                    have hmem := hiff u' hu'
                    rw [hE] at hmem
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
                hsz_prev' hsz_todo' hsz_D' φ hφ'
              refine (GFDerives.chain h_concl (GFDerives.chain h_iff ih)).mono (fun _ h => h) ?_
              have hKW : C * W ≤ C * (W * W) :=
                Nat.mul_le_mul_left _ hWW
              have h1000 : 1000 * C * (W * W) =
                  240 * C * (W * W) + 760 * (C * (W * W)) := by
                ring
              have hc : 240 * C * (W * W) + 4 * (C * W) +
                  4 * (C * W) ≤ 1000 * C * (W * W) := by
                rw [h1000]; omega
              have hfin := hstep_cost _ hc
              omega

/-- Total size of the response equations of a formula strategy. -/
theorem listFormSize_eqHyps (resp : Nat → PForm) :
    ∀ us : List Nat,
      PForm.listFormSize (us.map fun u => (PForm.var u).iff (resp u)) =
        9 * us.length + 2 * PForm.listFormSize (us.map resp)
  | [] => rfl
  | u :: rest => by
      have ih := listFormSize_eqHyps resp rest
      simp only [List.map_cons, PForm.listFormSize, List.sum_cons, List.length_cons,
        PForm.formSize_iff, PForm.formSize] at ih ⊢
      omega

/-- Reverse transfer for an arbitrary schema budget `C` (see
`qfrege_to_formula_strategy_fregeDeriv`). -/
theorem qfrege_to_formula_strategy_fregeDeriv_aux {Φ : PCNF} (π : QFregeProof Φ) {C : Nat}
    (hB : ReverseSchemaBound C) :
    ∃ π_f : GenFregeDeriv stdPFormRules
        (formulaSubstHyps Φ (extractFormulaStrategy π)) PForm.bot,
      π_f.proofSize ≤ 100000 * C *
        (Φ.qprefix.length + π.proofSize + 2) ^ 3 := by
  have hK := hB.pos
  have hSsz := extractFormulaStrategy_size_le π
  have hP : π.proofSize = PForm.listFormSize (π.steps.map QEFStep.formula) + 1 := by
    dsimp only [QFregeProof.proofSize]; rw [foldl_formSize_eq, Nat.zero_add]
  obtain ⟨W, hWdef⟩ : ∃ W, W = Φ.qprefix.length + 6 * π.proofSize + 16 := ⟨_, rfl⟩
  have hbot_mem : PForm.bot ∈ π.steps.map QEFStep.formula := by
    rw [← π.last_bot]
    exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
  have hD_le : ∀ u ∈ univVarsRev Φ, (decisionListForm u π.steps).formSize ≤
      (extractFormulaStrategy π).size := fun u hu =>
    PForm.formSize_le_listFormSize
      (List.mem_map_of_mem (f := (extractFormulaStrategy π).resp) hu)
  have hreplay := gf_replay_qfrege (Φ := Φ)
    (hyps := formulaSubstHyps Φ (extractFormulaStrategy π))
    (fun ψ hψ => List.mem_append_right _ hψ) (W := W) (by omega) hB π.steps []
    (formulaEqHyps Φ (extractFormulaStrategy π) ++ []) π.valid (fun _ h => by cases h)
    (fun u hu => List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
    (fun _ h => by cases h)
    (fun s hs => by
      have h1 := PForm.formSize_le_listFormSize (List.mem_map_of_mem (f := QEFStep.formula) hs)
      omega)
    (fun u hu => by have := hD_le u hu; omega)
    PForm.bot (Or.inr hbot_mem)
  have hall := GFDerives.of_hyps_avail (formulaEqHyps Φ (extractFormulaStrategy π))
    (fun h hh => List.mem_append_left _ hh) hreplay
  obtain ⟨π_f, hπ_f⟩ := exists_genFregeDeriv_of_gfDerives_bot hall
  refine ⟨π_f, Nat.le_trans hπ_f ?_⟩
  have heq_sz : PForm.listFormSize (formulaEqHyps Φ (extractFormulaStrategy π)) =
      9 * (univVarsRev Φ).length + 2 * (extractFormulaStrategy π).size :=
    listFormSize_eqHyps (extractFormulaStrategy π).resp (univVarsRev Φ)
  have hm_le := univVarsRev_length_le Φ
  have hL_le : π.steps.length ≤ PForm.listFormSize (π.steps.map QEFStep.formula) := by
    have hgen : ∀ l : List QEFStep, l.length ≤ PForm.listFormSize (l.map QEFStep.formula) := by
      intro l
      induction l with
      | nil => exact Nat.zero_le _
      | cons a l ih =>
          have hpos := (a.formula).formSize_pos
          simp only [List.map_cons, PForm.listFormSize, List.sum_cons, List.length_cons] at ih ⊢
          omega
    exact hgen π.steps
  obtain ⟨N, hN⟩ : ∃ N, N = Φ.qprefix.length + π.proofSize + 2 := ⟨_, rfl⟩
  rw [← hN]
  have hW8 : W ≤ 8 * N := by omega
  have hLN : π.steps.length ≤ 1 * N := by omega
  have hWW : W * W ≤ 64 * (N * N) := by
    calc W * W ≤ (8 * N) * (8 * N) := Nat.mul_le_mul hW8 hW8
      _ = 64 * (N * N) := by ring
  have hmain : π.steps.length * (1000 * C * (W * W)) ≤
      64000 * (C * (N * N * N)) := by
    calc π.steps.length * (1000 * C * (W * W))
        ≤ (1 * N) * (1000 * C * (64 * (N * N))) :=
          Nat.mul_le_mul hLN (Nat.mul_le_mul_left _ hWW)
      _ = 64000 * (C * (N * N * N)) := by ring
  have hNNN : N ≤ C * (N * N * N) := by
    have h1 : N ≤ N * N * N := by
      have hN1 : 1 ≤ N := by omega
      calc N = 1 * 1 * N := by omega
        _ ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hN1 hN1) (Nat.le_refl N)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ hK)
  have hgoal : 100000 * C * N ^ 3 =
      100000 * (C * (N * N * N)) := by ring
  rw [hgoal]
  omega

/-- **Reverse transfer for `Frege + ∀-red` (extension-free):** every `QFregeProof Φ` yields a
classical Frege refutation of `formulaSubstHyps Φ (extractFormulaStrategy π)`, i.e. a classical
Frege proof that the extracted decision-list formula strategy defeats every existential
assignment, of size cubic in `|Φ.qprefix| + π.proofSize`. -/
theorem qfrege_to_formula_strategy_fregeDeriv {Φ : PCNF} (π : QFregeProof Φ) :
    ∃ π_f : GenFregeDeriv stdPFormRules
        (formulaSubstHyps Φ (extractFormulaStrategy π)) PForm.bot,
      π_f.proofSize ≤ 100000 * reverseSchemaConst *
        (Φ.qprefix.length + π.proofSize + 2) ^ 3 :=
  qfrege_to_formula_strategy_fregeDeriv_aux π reverseSchemaBound_const

/-! ## Section 3: The Exact `Frege + ∀-red` ⟺ Formula Strategy + Classical Frege Dichotomy -/

/-- Polynomial-size `Frege + ∀-red` refutability of a `PCNF` family. -/
def HasPolyQFrege (Φ : Nat → PCNF) : Prop :=
  ∃ (C k : Nat), ∀ n : Nat, ∃ π : QFregeProof (Φ n), π.proofSize ≤ C * (n + 2) ^ k

/-- Joint polynomial-size formula `∀`-strategy and classical Frege refutability of the
strategy-substituted matrix for a `PCNF` family. -/
def HasPolyFormulaStrategyAndFrege (Φ : Nat → PCNF) : Prop :=
  ∃ (C k : Nat), ∀ n : Nat,
    ∃ (S : FormulaUnivStrategy (Φ n))
      (π_f : GenFregeDeriv stdPFormRules (formulaSubstHyps (Φ n) S) PForm.bot),
      S.size ≤ C * (n + 2) ^ k ∧ π_f.proofSize ≤ C * (n + 2) ^ k

/-- Existence of polynomial-size *winning* formula `∀`-strategies for a `PCNF` family
(non-uniform `NC¹` strategies). -/
def HasPolyWinningFormulaStrategy (Φ : Nat → PCNF) : Prop :=
  ∃ (C k : Nat), ∀ n : Nat,
    ∃ S : FormulaUnivStrategy (Φ n), S.Winning ∧ S.size ≤ C * (n + 2) ^ k

/-- A classical Frege refutation of `formulaSubstHyps Φ S` certifies that `S` is winning. -/
theorem winning_of_fregeDeriv {Φ : PCNF} (S : FormulaUnivStrategy Φ)
    (π_f : GenFregeDeriv stdPFormRules (formulaSubstHyps Φ S) PForm.bot) : S.Winning :=
  (formulaSubstHyps_unsat_iff_winning S).mp (fun ρ hall => by
    have h := genFregeDeriv_sound stdPFormFrege π_f ρ hall
    cases h)

/-- Monotone rescaling of a polynomial bound `C₁ (n+2)^k₁ ≤ (C₁ + C₂) (n+2)^(max k₁ k₂)`. -/
theorem poly_bound_mono_left (C₁ C₂ k₁ k₂ n : Nat) :
    C₁ * (n + 2) ^ k₁ ≤ (C₁ + C₂) * (n + 2) ^ max k₁ k₂ :=
  Nat.mul_le_mul (Nat.le_add_right _ _)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_left k₁ k₂))

/-- Monotone rescaling of a polynomial bound `C₂ (n+2)^k₂ ≤ (C₁ + C₂) (n+2)^(max k₁ k₂)`. -/
theorem poly_bound_mono_right (C₁ C₂ k₁ k₂ n : Nat) :
    C₂ * (n + 2) ^ k₂ ≤ (C₁ + C₂) * (n + 2) ^ max k₁ k₂ :=
  Nat.mul_le_mul (Nat.le_add_left _ _)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k₁ k₂))

/-- **Exact polynomial equivalence for `Frege + ∀-red` (extension-free analogue of the
`EF + ∀-red` characterization):** a `PCNF` family with polynomially long prefixes has
polynomial-size `Frege + ∀-red` refutations iff it has polynomial-size formula `∀`-strategies
`S n` whose substituted matrices `formulaSubstHyps (Φ n) (S n)` have polynomial-size classical
Frege refutations. -/
theorem qfrege_poly_iff_formula_strategy_poly_and_frege_poly (Φ : Nat → PCNF)
    (hpoly : ∃ (C₀ k₀ : Nat), ∀ n : Nat, (Φ n).qprefix.length ≤ C₀ * (n + 2) ^ k₀) :
    HasPolyQFrege Φ ↔ HasPolyFormulaStrategyAndFrege Φ := by
  obtain ⟨C₀, k₀, hC₀⟩ := hpoly
  constructor
  · rintro ⟨C, k, hQ⟩
    refine ⟨100000 * reverseSchemaConst * (C₀ + C + 2) ^ 3, 3 * max k₀ k, fun n => ?_⟩
    obtain ⟨π, hπ⟩ := hQ n
    have hbase : (Φ n).qprefix.length + π.proofSize + 2 ≤
        (C₀ + C + 2) * (n + 2) ^ max k₀ k := by
      have h1 : (Φ n).qprefix.length ≤ C₀ * (n + 2) ^ max k₀ k :=
        Nat.le_trans (hC₀ n)
          (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left k₀ k)))
      have h2 : π.proofSize ≤ C * (n + 2) ^ max k₀ k :=
        Nat.le_trans hπ
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k₀ k)))
      have h3 : 2 ≤ 2 * (n + 2) ^ max k₀ k :=
        Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by omega))
      simp only [Nat.add_mul]; omega
    have hcub : ((Φ n).qprefix.length + π.proofSize + 2) ^ 3 ≤
        (C₀ + C + 2) ^ 3 * (n + 2) ^ (3 * max k₀ k) := by
      have h1 := Nat.pow_le_pow_left hbase 3
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max k₀ k) 3] at h1
      exact h1
    have h2 : (Φ n).qprefix.length + π.proofSize + 2 ≤
        ((Φ n).qprefix.length + π.proofSize + 2) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_two]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    have hsz := extractFormulaStrategy_size_le π
    have h1 : (extractFormulaStrategy π).size ≤
        6 * ((Φ n).qprefix.length + π.proofSize + 2) := by omega
    obtain ⟨π_f, hπ_f⟩ := qfrege_to_formula_strategy_fregeDeriv π
    refine ⟨extractFormulaStrategy π, π_f, ?_, ?_⟩
    · have h6 : 6 ≤ 100000 * reverseSchemaConst :=
        Nat.le_trans (by decide : 6 ≤ 100000)
          (Nat.le_mul_of_pos_right 100000 reverseSchemaConst_pos)
      rw [Nat.mul_assoc (100000 * reverseSchemaConst)]
      exact Nat.le_trans h1 (Nat.mul_le_mul h6 (Nat.le_trans h2 hcub))
    · rw [Nat.mul_assoc (100000 * reverseSchemaConst)]
      exact Nat.le_trans hπ_f (Nat.mul_le_mul_left (100000 * reverseSchemaConst) hcub)
  · rintro ⟨C, k, hSE⟩
    refine ⟨1000 * forwardSchemaConst * (C₀ + 2 * C + 2) ^ 2, 2 * max k₀ k, fun n => ?_⟩
    obtain ⟨S, π_f, hS, hE⟩ := hSE n
    have hbase : (Φ n).qprefix.length + S.size + π_f.proofSize + 2 ≤
        (C₀ + 2 * C + 2) * (n + 2) ^ max k₀ k := by
      have h1 : (Φ n).qprefix.length ≤ C₀ * (n + 2) ^ max k₀ k :=
        Nat.le_trans (hC₀ n)
          (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left k₀ k)))
      have h2 : S.size ≤ C * (n + 2) ^ max k₀ k :=
        Nat.le_trans hS
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k₀ k)))
      have h3 : π_f.proofSize ≤ C * (n + 2) ^ max k₀ k :=
        Nat.le_trans hE
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k₀ k)))
      have h4 : 2 ≤ 2 * (n + 2) ^ max k₀ k :=
        Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by omega))
      simp only [Nat.add_mul, show 2 * C = C + C by omega]; omega
    have hsq : ((Φ n).qprefix.length + S.size + π_f.proofSize + 2) ^ 2 ≤
        (C₀ + 2 * C + 2) ^ 2 * (n + 2) ^ (2 * max k₀ k) := by
      have h := Nat.pow_le_pow_left hbase 2
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max k₀ k) 2] at h
      exact h
    obtain ⟨π, hπ⟩ := qfrege_from_formula_strategy_and_frege S π_f
    refine ⟨π, Nat.le_trans hπ ?_⟩
    rw [Nat.mul_assoc (1000 * forwardSchemaConst)]
    exact Nat.mul_le_mul_left (1000 * forwardSchemaConst) hsq

/-- **The `Frege + ∀-red` lower-bound dichotomy (formula-strategy form):** for a `PCNF` family
with polynomially long prefixes,

1. super-polynomial `Frege + ∀-red` hardness holds iff no polynomial-size formula `∀`-strategy
   family comes with polynomial-size classical Frege refutations of its substituted matrices;
2. under super-polynomial `Frege + ∀-red` hardness, for *every* polynomial-size formula strategy
   family `S` the substituted matrices `formulaSubstHyps (Φ n) (S n)` have no polynomial-size
   classical Frege refutations;
3. hence either no polynomial-size winning formula strategy family exists (a formula-size /
   `NC¹` lower bound for the strategies of `Φ`), or some polynomial-size *winning* formula
   strategy family `S` yields propositionally unsatisfiable formulas
   `formulaSubstHyps (Φ n) (S n)` with no polynomial-size classical Frege refutations (a
   classical Frege lower bound). -/
theorem qfrege_superpoly_iff_frege_hard_or_strategy_not_in_formulaPoly (Φ : Nat → PCNF)
    (hpoly : ∃ (C₀ k₀ : Nat), ∀ n : Nat, (Φ n).qprefix.length ≤ C₀ * (n + 2) ^ k₀) :
    (¬ HasPolyQFrege Φ ↔ ¬ HasPolyFormulaStrategyAndFrege Φ) ∧
    (¬ HasPolyQFrege Φ →
      ∀ (S : ∀ n : Nat, FormulaUnivStrategy (Φ n)),
        (∃ C₁ k₁ : Nat, ∀ n : Nat, (S n).size ≤ C₁ * (n + 2) ^ k₁) →
        ¬ (∃ C₂ k₂ : Nat, ∀ n : Nat,
            ∃ π_f : GenFregeDeriv stdPFormRules (formulaSubstHyps (Φ n) (S n)) PForm.bot,
              π_f.proofSize ≤ C₂ * (n + 2) ^ k₂)) ∧
    (¬ HasPolyQFrege Φ →
      ¬ HasPolyWinningFormulaStrategy Φ ∨
      ∃ (S : ∀ n : Nat, FormulaUnivStrategy (Φ n)),
        (∀ n : Nat, (S n).Winning) ∧
        (∀ n : Nat, ∀ ρ : Nat → Bool,
          ¬ (∀ h ∈ formulaSubstHyps (Φ n) (S n), h.eval ρ = true)) ∧
        (∃ C₁ k₁ : Nat, ∀ n : Nat, (S n).size ≤ C₁ * (n + 2) ^ k₁) ∧
        ¬ (∃ C₂ k₂ : Nat, ∀ n : Nat,
            ∃ π_f : GenFregeDeriv stdPFormRules (formulaSubstHyps (Φ n) (S n)) PForm.bot,
              π_f.proofSize ≤ C₂ * (n + 2) ^ k₂)) := by
  have hiff := qfrege_poly_iff_formula_strategy_poly_and_frege_poly Φ hpoly
  have hsecond : ¬ HasPolyQFrege Φ →
      ∀ (S : ∀ n : Nat, FormulaUnivStrategy (Φ n)),
        (∃ C₁ k₁ : Nat, ∀ n : Nat, (S n).size ≤ C₁ * (n + 2) ^ k₁) →
        ¬ (∃ C₂ k₂ : Nat, ∀ n : Nat,
            ∃ π_f : GenFregeDeriv stdPFormRules (formulaSubstHyps (Φ n) (S n)) PForm.bot,
              π_f.proofSize ≤ C₂ * (n + 2) ^ k₂) := by
    intro hnot S hS hE
    apply hnot
    apply hiff.mpr
    obtain ⟨C₁, k₁, hC₁⟩ := hS
    obtain ⟨C₂, k₂, hC₂⟩ := hE
    refine ⟨C₁ + C₂, max k₁ k₂, fun n => ?_⟩
    obtain ⟨π_f, hπ_f⟩ := hC₂ n
    exact ⟨S n, π_f, Nat.le_trans (hC₁ n) (poly_bound_mono_left C₁ C₂ k₁ k₂ n),
      Nat.le_trans hπ_f (poly_bound_mono_right C₁ C₂ k₁ k₂ n)⟩
  refine ⟨Iff.not hiff, hsecond, fun hnot => ?_⟩
  by_cases hw : HasPolyWinningFormulaStrategy Φ
  · right
    obtain ⟨C, k, hCk⟩ := hw
    refine ⟨fun n => Classical.choose (hCk n), fun n => (Classical.choose_spec (hCk n)).1,
      fun n => (formulaSubstHyps_unsat_iff_winning _).mpr (Classical.choose_spec (hCk n)).1,
      ⟨C, k, fun n => (Classical.choose_spec (hCk n)).2⟩, ?_⟩
    exact hsecond hnot _ ⟨C, k, fun n => (Classical.choose_spec (hCk n)).2⟩
  · exact Or.inl hw

end PNP.BBCPFregeForallRedDichotomy

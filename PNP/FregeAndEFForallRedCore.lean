/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFFregeGenuineTransfer

/-!
# Formula (`NC¹`) Universal Strategies for `Frege + ∀-red` (`PNP.FregeAndEFForallRedCore`)

The published line-based QBF calculi `QFregeProof Φ` (`Frege + ∀-red`) and `QEFProof Φ`
(`EF + ∀-red`) of `PNP.QBFFregeStrategyCore` come with Boolean *circuit* strategy extraction and
the `EF + ∀-red` circuit-versus-propositional characterization
(`PNP.QBFFregeCircuitStrategy`, `PNP.QBFFregeReverseTransfer`, `PNP.QBFFregeGenuineTransfer`).
Circuits are the right strategy model for `EF`, whose extension variables name circuit gates.
For the extension-free system `Frege + ∀-red`, Beyersdorff–Bonacina–Chew–Pich (*ITCS 2016* /
*J. ACM* 67(2), 2020) identify the matching model: one propositional *formula* per universal
variable, i.e. non-uniform `NC¹` strategies. This module develops that extension-free side and
proves the forward half of the characterization; the reverse half and the dichotomy are in
`PNP.BBCPFregeForallRedDichotomy`.

## Main Definitions

* `FormulaUnivStrategy Φ`: a response formula `resp u : PForm` for every universal variable `u`
  of a prenex CNF `Φ`, mentioning only variables quantified strictly to the left of `u`
  (existential *or* universal, as in the round-by-round QBF game). `S.size` is the total formula
  size, `S.play e` the round-by-round play against an existential assignment `e`,
  `S.toUnivStrategy` the induced causal `UnivStrategy Φ`, and `S.Winning` its `falsifies`.
* `formulaSubstHyps Φ S`: the response equations `u ↔ resp u` followed by the matrix clauses.
  A classical Frege refutation of this list is a Frege proof of `¬ Matrix(Φ)[u ↦ S]`; no
  Tseitin or extension variables are involved.
* `decisionListForm u steps` and `extractFormulaStrategy π`: the decision-list formula strategy
  read off the `∀-red` steps of a `QFregeProof Φ`.
* `ForwardSchemaBound C` and `forwardSchemaConst`: an abstract budget `C` for the ten fixed
  propositional schemas used below. Each schema is a closed Hilbert derivation produced by Kalmar
  completeness (`tautSchema`), and `forwardSchemaConst` is the sum of their explicit tree sizes.
  It is a fixed natural number independent of `Φ`, of the strategy, and of all proofs, but its
  numeral value is not computed.

## Main Results

1. **Semantics (`formulaSubstHyps_unsat_iff_winning`).** `formulaSubstHyps Φ S` is
   propositionally unsatisfiable iff `S` is winning; `S.toUnivStrategy` is a genuine causal
   `UnivStrategy Φ` (`formulaPlayAux_congr`), so a winning formula strategy certifies
   `evalPCNF Φ = false`.
2. **Linear-size formula strategy extraction (`qFrege_extracts_formula_strategy`).** For every
   `π : QFregeProof Φ`, `extractFormulaStrategy π` is winning and
   `(extractFormulaStrategy π).size ≤ |Φ.qprefix| + 6 * π.proofSize`. Winning is inherited from
   the published semantic extractor: the decision-list formulas compute exactly
   `extractQEFStrategy π.toQEF` (`extractFormulaStrategy_resp_eq`). Consequently formula-size
   lower bounds for winning strategies lift to `Frege + ∀-red` size lower bounds
   (`qfrege_lower_bound_of_formula_strategy_lower_bound`).
3. **Formula strategy + classical Frege ⇒ `Frege + ∀-red`
   (`qfrege_from_formula_strategy_and_frege`).** From any `S : FormulaUnivStrategy Φ` and any
   classical Frege refutation `π_f` of `formulaSubstHyps Φ S` there is a `QFregeProof Φ` of size
   at most `1000 * forwardSchemaConst * (|Φ.qprefix| + S.size + π_f.proofSize + 2) ^ 2`.
   The construction guards every line of `π_f` by the conjunction `S.guard` of all response
   equations, derives `S.guard → ⊥`, and peels the equations innermost-first with two `∀-red`
   steps per universal variable (`qef_peel_guard`).

## Reusable Toolkit

Section 1 provides schema-instantiation combinators for the published `QEFDerives` layer
(`listSubst`, `tautSchema`, `QEFDerives.schemaApply`, `QEFDerives.schema1`/`schema2`/`schema3`,
`QEFDerives.of_matrix`) and the packaging lemma `exists_qFregeProof_of_qefDerives_bot`; they are
also used by `PNP.QParityFregeForallRedUpperBound`.

## Scope

All statements are about prenex CNFs (`PCNF`) and the published `QFregeProof` calculus over the
`{→, ⊥}` Hilbert basis `stdPFormRules`. Polynomial bounds are stated with the uncomputed constant
`forwardSchemaConst`. No lower bound for `Frege + ∀-red` on a false QBF family is proved in this
module; a quadratic bound for `QParity` is derived from formula strategy extraction in
`PNP.HigherQBFProofComplexityAtlas`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FregeAndEFForallRedCore

open PNP.QBFProofComplexityCore
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeAC0Compile
open PNP.QBFFregeCircuitStrategy

/-! ## Section 1: Schema-Instantiation Toolkit for `Frege + ∀-red` Derivations -/

/-- Positional finite substitution: variable `i` is replaced by `fs[i]`, and by `⊥` beyond `fs`. -/
def listSubst (fs : List PForm) (v : Nat) : PForm :=
  fs.getD v PForm.bot

/-- Every formula substituted by `listSubst fs` has size at most `M` when all entries do. -/
theorem listSubst_formSize_le {fs : List PForm} {M : Nat} (hM : 1 ≤ M)
    (h : ∀ f ∈ fs, f.formSize ≤ M) (v : Nat) : (listSubst fs v).formSize ≤ M := by
  unfold listSubst
  rw [List.getD_eq_getElem?_getD]
  cases hv : fs[v]? with
  | none => exact hM
  | some f => exact h f (List.mem_of_getElem? hv)

/-- Every formula substituted by `listSubst fs` stays below variable bound `B` when all entries do. -/
theorem listSubst_maxVarSucc_le {fs : List PForm} {B : Nat}
    (h : ∀ f ∈ fs, f.maxVarSucc ≤ B) (v : Nat) : (listSubst fs v).maxVarSucc ≤ B := by
  unfold listSubst
  rw [List.getD_eq_getElem?_getD]
  cases hv : fs[v]? with
  | none => exact Nat.zero_le B
  | some f => exact h f (List.mem_of_getElem? hv)

/-- Closed Hilbert derivation of any propositional tautology via Kalmar completeness. -/
def tautSchema (T : PForm) (hsem : ∀ ρ : Nat → Bool, T.eval ρ = true) : FDeriv [] T :=
  fDeriv_complete (fun ρ _ => hsem ρ)

/-- Substituted formulas are bounded in size by `formSize * M`. -/
theorem formSize_subst_le_mul (σ : Nat → PForm) (φ : PForm) {M : Nat} (hM : 1 ≤ M)
    (hσ : ∀ v, (σ v).formSize ≤ M) : (φ.subst σ).formSize ≤ φ.formSize * M :=
  PForm.formSize_subst_le σ φ M hM (fun v _ => hσ v)

/-- Peel the premises of an instantiated schema `P₁ → ⋯ → Pₖ → Q` whose instantiated premises are
all available, charging at most `K * M` formula symbols per modus ponens. -/
theorem QEFDerives.peelPremises {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (σ : Nat → PForm) {M K : Nat} (hM : 1 ≤ M) (hσ_sz : ∀ v, (σ v).formSize ≤ M)
    (hσ_var : ∀ v, (σ v).maxVarSucc ≤ base + defs.length) (Q : PForm) :
    ∀ (Ps : List PForm) (c : Nat),
      QEFDerives Φ base defs avail ((PForm.wrapImp Ps Q).subst σ) c →
      (∀ P ∈ Ps, P.subst σ ∈ avail) → (PForm.wrapImp Ps Q).formSize ≤ K →
      QEFDerives Φ base defs avail (Q.subst σ) (c + Ps.length * (K * M))
  | [], c, h, _, _ => by simpa using h
  | P :: Ps, c, h, hprem, hK => by
      have hW_le : (PForm.wrapImp Ps Q).formSize ≤ K := by
        simp only [PForm.wrapImp_cons, PForm.formSize] at hK; omega
      have hWσ_sz : ((PForm.wrapImp Ps Q).subst σ).formSize ≤ K * M :=
        Nat.le_trans (formSize_subst_le_mul σ _ hM hσ_sz) (Nat.mul_le_mul_right M hW_le)
      have hmp : QEFDerives Φ base defs avail ((PForm.wrapImp Ps Q).subst σ)
          (c + 0 + ((PForm.wrapImp Ps Q).subst σ).formSize) :=
        QEFDerives.mp (A := P.subst σ) h
          (QEFDerives.of_avail (hprem P List.mem_cons_self))
          (maxVarSucc_subst_le σ _ hσ_var _)
      have hrec := QEFDerives.peelPremises σ hM hσ_sz hσ_var Q Ps _ hmp
        (fun P' hP' => hprem P' (List.mem_cons_of_mem _ hP')) hW_le
      refine hrec.mono (fun _ h => h) ?_
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **Schema application:** instantiate a closed schema `P₁ → ⋯ → Pₖ → Q` under `σ` and discharge
all `k` instantiated premises (already available) by modus ponens. -/
theorem QEFDerives.schemaApply {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {Ps : List PForm} {Q : PForm} (d : FDeriv [] (PForm.wrapImp Ps Q)) (σ : Nat → PForm)
    {M : Nat} (hM : 1 ≤ M) (hσ_sz : ∀ v, (σ v).formSize ≤ M)
    (hσ_var : ∀ v, (σ v).maxVarSucc ≤ base + defs.length)
    (hprem : ∀ P ∈ Ps, P.subst σ ∈ avail) :
    QEFDerives Φ base defs avail (Q.subst σ) ((Ps.length + 1) * (d.treeSize * M)) := by
  have h0 : QEFDerives Φ base defs avail ((PForm.wrapImp Ps Q).subst σ) (d.treeSize * M) :=
    QEFDerives.of_schema d σ hM hσ_sz hσ_var
  have h1 := QEFDerives.peelPremises σ hM hσ_sz hσ_var Q Ps _ h0 hprem
    d.goal_formSize_le_treeSize
  refine h1.mono (fun _ h => h) ?_
  simp only [Nat.add_mul, Nat.one_mul]; omega

/-- Schema application with one premise supplied by a derivation. -/
theorem QEFDerives.schema1 {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P Q : PForm} (d : FDeriv [] (P.imp Q)) (σ : Nat → PForm)
    {M : Nat} (hM : 1 ≤ M) (hσ_sz : ∀ v, (σ v).formSize ≤ M)
    (hσ_var : ∀ v, (σ v).maxVarSucc ≤ base + defs.length) {c : Nat}
    (h : QEFDerives Φ base defs avail (P.subst σ) c) :
    QEFDerives Φ base defs avail (Q.subst σ) (c + 2 * (d.treeSize * M)) :=
  QEFDerives.chain h
    (QEFDerives.schemaApply (Ps := [P]) (Q := Q) d σ hM hσ_sz hσ_var
      (fun P' hP' => by
        obtain rfl := List.mem_singleton.mp hP'
        exact List.mem_cons_self))

/-- Schema application with two premises supplied by derivations. -/
theorem QEFDerives.schema2 {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P₁ P₂ Q : PForm} (d : FDeriv [] (P₁.imp (P₂.imp Q))) (σ : Nat → PForm)
    {M : Nat} (hM : 1 ≤ M) (hσ_sz : ∀ v, (σ v).formSize ≤ M)
    (hσ_var : ∀ v, (σ v).maxVarSucc ≤ base + defs.length) {c₁ c₂ : Nat}
    (h₁ : QEFDerives Φ base defs avail (P₁.subst σ) c₁)
    (h₂ : QEFDerives Φ base defs avail (P₂.subst σ) c₂) :
    QEFDerives Φ base defs avail (Q.subst σ) (c₁ + c₂ + 3 * (d.treeSize * M)) := by
  have h₂' : QEFDerives Φ base defs (P₁.subst σ :: avail) (P₂.subst σ) c₂ :=
    h₂.mono (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_refl _)
  have h₃ : QEFDerives Φ base defs (P₂.subst σ :: P₁.subst σ :: avail) (Q.subst σ)
      (3 * (d.treeSize * M)) :=
    QEFDerives.schemaApply (Ps := [P₁, P₂]) (Q := Q) d σ hM hσ_sz hσ_var
      (fun P' hP' => by
        rcases List.mem_cons.mp hP' with rfl | hP''
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp hP''
          exact List.mem_cons_self)
  exact (QEFDerives.chain h₁ (QEFDerives.chain h₂' h₃)).mono (fun _ h => h) (by omega)

/-- Schema application with three premises supplied by derivations. -/
theorem QEFDerives.schema3 {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P₁ P₂ P₃ Q : PForm} (d : FDeriv [] (P₁.imp (P₂.imp (P₃.imp Q)))) (σ : Nat → PForm)
    {M : Nat} (hM : 1 ≤ M) (hσ_sz : ∀ v, (σ v).formSize ≤ M)
    (hσ_var : ∀ v, (σ v).maxVarSucc ≤ base + defs.length) {c₁ c₂ c₃ : Nat}
    (h₁ : QEFDerives Φ base defs avail (P₁.subst σ) c₁)
    (h₂ : QEFDerives Φ base defs avail (P₂.subst σ) c₂)
    (h₃ : QEFDerives Φ base defs avail (P₃.subst σ) c₃) :
    QEFDerives Φ base defs avail (Q.subst σ) (c₁ + c₂ + c₃ + 4 * (d.treeSize * M)) := by
  have h₂' : QEFDerives Φ base defs (P₁.subst σ :: avail) (P₂.subst σ) c₂ :=
    h₂.mono (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_refl _)
  have h₃' : QEFDerives Φ base defs (P₂.subst σ :: P₁.subst σ :: avail) (P₃.subst σ) c₃ :=
    h₃.mono (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (Nat.le_refl _)
  have h₄ : QEFDerives Φ base defs (P₃.subst σ :: P₂.subst σ :: P₁.subst σ :: avail) (Q.subst σ)
      (4 * (d.treeSize * M)) :=
    QEFDerives.schemaApply (Ps := [P₁, P₂, P₃]) (Q := Q) d σ hM hσ_sz hσ_var
      (fun P' hP' => by
        rcases List.mem_cons.mp hP' with rfl | hP''
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp hP'' with rfl | hP'''
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp hP'''
            exact List.mem_cons_self)
  exact (QEFDerives.chain h₁ (QEFDerives.chain h₂' (QEFDerives.chain h₃' h₄))).mono
    (fun _ h => h) (by omega)

/-- Any matrix clause of `Φ` is derivable as a `Frege + ∀-red` axiom line. -/
theorem QEFDerives.of_matrix {Φ : PCNF} {base : Nat} {defs avail : List PForm} {φ : PForm}
    (hφ : φ ∈ pcnfMatrixPForms Φ) (hvar : φ.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail φ φ.formSize :=
  QEFDerives.of_fDeriv
    (.hyp _ φ (List.mem_append_right _ (List.mem_append_right _ hφ))) hvar

/-- Folding `formSize` over a list from accumulator `acc` adds `PForm.listFormSize`. -/
theorem foldl_formSize_eq (fs : List PForm) (acc : Nat) :
    fs.foldl (fun a φ => a + φ.formSize) acc = acc + PForm.listFormSize fs := by
  induction fs generalizing acc with
  | nil => simp [PForm.listFormSize]
  | cons f fs ih =>
      simp only [List.foldl_cons, ih, PForm.listFormSize, List.map_cons, List.sum_cons]
      omega

/-- **Packaging:** a cost-`c` `Frege + ∀-red` derivation of `⊥` from no available lines yields a
`QFregeProof Φ` of `proofSize ≤ c + 1`. -/
theorem exists_qFregeProof_of_qefDerives_bot {Φ : PCNF} {c : Nat}
    (h : QEFDerives Φ (pcnfVarBound Φ) [] [] PForm.bot c) :
    ∃ π : QFregeProof Φ, π.proofSize ≤ c + 1 := by
  obtain ⟨ext, hv, hsz, hmem⟩ := h [] rfl (fun _ hψ => by cases hψ)
  rw [List.nil_append] at hv hmem
  obtain ⟨s, hs_mem, hs_bot⟩ := List.mem_map.mp hmem
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hs_mem
  have hsplit : l₁ ++ s :: l₂ = (l₁ ++ [s]) ++ l₂ := by
    rw [List.append_assoc, List.singleton_append]
  rw [hsplit, qefStepsValid_append, Bool.and_eq_true] at hv
  have hne : l₁ ++ [s] ≠ [] := by simp
  refine ⟨⟨l₁ ++ [s], hv.1, hne, ?_⟩, ?_⟩
  · rw [List.getLast_append_singleton]; exact hs_bot
  · dsimp only [QFregeProof.proofSize]
    rw [foldl_formSize_eq, Nat.zero_add]
    rw [hsplit, List.map_append, PForm.listFormSize_append] at hsz
    omega

/-! ## Section 2: Formula Universal Strategies (`FormulaUnivStrategy Φ`) -/

/-- Membership in the bound variables of a prefix with head `(q, w)`. -/
theorem mem_prefixVars_cons {q : Quant} {w v : Nat} {rest : Prefix} :
    v ∈ prefixVars ((q, w) :: rest) ↔ v = w ∨ v ∈ prefixVars rest := by
  simp only [prefixVars, List.map_cons, List.mem_cons]

/-- Positional facts about the head `(q, w)` of the unprocessed suffix when `Φ.qprefix` is split
as `P₁ ++ (q, w) :: rest`: `w` is fresh on both sides, sits at level `P₁.length` with quantifier
`q`, every later variable has a strictly larger level, and every strictly smaller level lies in
`P₁`. -/
theorem prefix_split_facts {Φ : PCNF} {P₁ rest : Prefix} {q : Quant} {w : Nat}
    (heq : Φ.qprefix = P₁ ++ (q, w) :: rest) :
    w ∉ prefixVars P₁ ∧ w ∉ prefixVars rest ∧ levelOf Φ.qprefix w = P₁.length ∧
    quantOf Φ.qprefix w = some q ∧
    (∀ z ∈ prefixVars rest, P₁.length < levelOf Φ.qprefix z) ∧
    (∀ z, levelOf Φ.qprefix z < P₁.length → z ∈ prefixVars P₁) := by
  have hnd : (prefixVars P₁ ++ prefixVars ((q, w) :: rest)).Nodup := by
    have h1 := Φ.wf_prefix
    rw [heq] at h1
    simpa only [prefixVars, List.map_append] using h1
  obtain ⟨_, hnd₂, hdisj⟩ := List.nodup_append.mp hnd
  have hw₁ : w ∉ prefixVars P₁ := fun hm =>
    hdisj w hm w (mem_prefixVars_cons.mpr (Or.inl rfl)) rfl
  have hw₂ : w ∉ prefixVars rest := (List.nodup_cons.mp hnd₂).1
  refine ⟨hw₁, hw₂, ?_, ?_, ?_, ?_⟩
  · rw [heq, levelOf_append_right hw₁]; simp only [levelOf, ↓reduceIte, Nat.add_zero]
  · rw [heq, quantOf_append_right hw₁]; simp only [quantOf, ↓reduceIte]
  · intro z hz
    have hz₁ : z ∉ prefixVars P₁ := fun hm =>
      hdisj z hm z (mem_prefixVars_cons.mpr (Or.inr hz)) rfl
    have hzw : z ≠ w := fun h => hw₂ (h ▸ hz)
    rw [heq, levelOf_append_right hz₁]
    simp only [levelOf, hzw, ↓reduceIte]; omega
  · intro z hz
    by_cases hm : z ∈ prefixVars P₁
    · exact hm
    · rw [heq, levelOf_append_right hm] at hz; omega

/-- **Formula universal strategy (`FormulaUnivStrategy Φ`):** one extension-free propositional
formula `resp u` per universal variable `u`, mentioning only variables quantified strictly to the
left of `u` in `Φ.qprefix` (existential *or* universal). Polynomial-size families of such
strategies are exactly non-uniform `NC¹` strategies. -/
structure FormulaUnivStrategy (Φ : PCNF) where
  resp : Nat → PForm
  resp_causal : ∀ u : Nat, quantOf Φ.qprefix u = some .univ →
    ∀ v : Nat, (resp u).occursIn v = true → levelOf Φ.qprefix v < levelOf Φ.qprefix u

/-- Total formula size of a `FormulaUnivStrategy Φ`: the sum of `formSize` of the response
formulas of all universal variables of `Φ`. -/
def FormulaUnivStrategy.size {Φ : PCNF} (S : FormulaUnivStrategy Φ) : Nat :=
  PForm.listFormSize ((univVarsRev Φ).map S.resp)

/-- Round-by-round play along a prefix: existential variables copy the existential assignment `e`,
and each universal variable `u` is set to the value of its response formula `resp u` on the
assignment built so far. -/
def formulaPlayAux (resp : Nat → PForm) : Prefix → QAssign → QAssign → QAssign
  | [], cur, _ => cur
  | (.exist, x) :: rest, cur, e => formulaPlayAux resp rest (updateAssign cur x (e x)) e
  | (.univ, u) :: rest, cur, e =>
      formulaPlayAux resp rest (updateAssign cur u ((resp u).eval cur)) e

/-- `formulaPlayAux` never changes a variable that is not bound in the processed prefix. -/
theorem formulaPlayAux_of_not_mem (resp : Nat → PForm) (e : QAssign) :
    ∀ (P : Prefix) (cur : QAssign) (v : Nat), v ∉ prefixVars P →
      formulaPlayAux resp P cur e v = cur v
  | [], _, _, _ => rfl
  | (q, w) :: rest, cur, v, hv => by
      have hvw : v ≠ w := fun h => hv (mem_prefixVars_cons.mpr (Or.inl h))
      have hvr : v ∉ prefixVars rest := fun h => hv (mem_prefixVars_cons.mpr (Or.inr h))
      cases q with
      | exist =>
          simp only [formulaPlayAux]
          rw [formulaPlayAux_of_not_mem resp e rest _ v hvr, updateAssign_ne _ hvw]
      | univ =>
          simp only [formulaPlayAux]
          rw [formulaPlayAux_of_not_mem resp e rest _ v hvr, updateAssign_ne _ hvw]

/-- **Fixed-point specification of the play:** along any suffix `P₂` of `Φ.qprefix`, the play
copies `e` on existential variables and satisfies `u = resp u` on universal variables. -/
theorem formulaPlayAux_spec {Φ : PCNF} (S : FormulaUnivStrategy Φ) (e : QAssign) :
    ∀ (P₂ P₁ : Prefix), Φ.qprefix = P₁ ++ P₂ → ∀ cur : QAssign,
      (∀ x ∈ prefixVars P₂, quantOf Φ.qprefix x = some .exist →
        formulaPlayAux S.resp P₂ cur e x = e x) ∧
      (∀ u ∈ prefixVars P₂, quantOf Φ.qprefix u = some .univ →
        formulaPlayAux S.resp P₂ cur e u = (S.resp u).eval (formulaPlayAux S.resp P₂ cur e))
  | [], _, _, _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | (q, w) :: rest, P₁, heq, cur => by
      obtain ⟨hw₁, hw₂, hlev, hqw, hrest_lev, hlt_mem⟩ := prefix_split_facts heq
      have heq' : Φ.qprefix = (P₁ ++ [(q, w)]) ++ rest := by
        rw [heq, List.append_assoc, List.singleton_append]
      cases q with
      | exist =>
          have ih := formulaPlayAux_spec S e rest (P₁ ++ [(.exist, w)]) heq'
            (updateAssign cur w (e w))
          simp only [formulaPlayAux]
          refine ⟨fun x hx hqx => ?_, fun u hu hqu => ?_⟩
          · rcases mem_prefixVars_cons.mp hx with hxw | hx'
            · rw [hxw, formulaPlayAux_of_not_mem S.resp e rest _ w hw₂, updateAssign_self]
            · exact ih.1 x hx' hqx
          · rcases mem_prefixVars_cons.mp hu with huw | hu'
            · rw [huw, hqw] at hqu; cases hqu
            · exact ih.2 u hu' hqu
      | univ =>
          have ih := formulaPlayAux_spec S e rest (P₁ ++ [(.univ, w)]) heq'
            (updateAssign cur w ((S.resp w).eval cur))
          simp only [formulaPlayAux]
          refine ⟨fun x hx hqx => ?_, fun u hu hqu => ?_⟩
          · rcases mem_prefixVars_cons.mp hx with hxw | hx'
            · rw [hxw, hqw] at hqx; cases hqx
            · exact ih.1 x hx' hqx
          · rcases mem_prefixVars_cons.mp hu with huw | hu'
            · rw [huw, formulaPlayAux_of_not_mem S.resp e rest _ w hw₂, updateAssign_self]
              apply PForm.eval_congr_occurs
              intro v hv
              have hv_lt := S.resp_causal w hqw v hv
              rw [hlev] at hv_lt
              have hv₁ : v ∈ prefixVars P₁ := hlt_mem v hv_lt
              have hv_rest : v ∉ prefixVars rest := fun hm => by
                have := hrest_lev v hm; omega
              have hvw : v ≠ w := fun h => hw₁ (h ▸ hv₁)
              rw [formulaPlayAux_of_not_mem S.resp e rest _ v hv_rest, updateAssign_ne _ hvw]
            · exact ih.2 u hu' hqu

/-- **Causality of the play:** the value played for a universal variable `u` depends only on the
existential variables strictly preceding `u`. -/
theorem formulaPlayAux_congr {Φ : PCNF} (S : FormulaUnivStrategy Φ) (u : Nat)
    (hu : quantOf Φ.qprefix u = some .univ) {e₁ e₂ : QAssign}
    (hag : AgreeBeforeExist Φ.qprefix u e₁ e₂) :
    ∀ (P₂ P₁ : Prefix), Φ.qprefix = P₁ ++ P₂ → ∀ cur₁ cur₂ : QAssign,
      (∀ z ∈ prefixVars P₁, cur₁ z = cur₂ z) → u ∈ prefixVars P₂ →
      formulaPlayAux S.resp P₂ cur₁ e₁ u = formulaPlayAux S.resp P₂ cur₂ e₂ u
  | [], _, _, _, _, _, hu₂ => by cases hu₂
  | (q, w) :: rest, P₁, heq, cur₁, cur₂, hcur, hu₂ => by
      obtain ⟨hw₁, hw₂, hlev, hqw, hrest_lev, hlt_mem⟩ := prefix_split_facts heq
      have heq' : Φ.qprefix = (P₁ ++ [(q, w)]) ++ rest := by
        rw [heq, List.append_assoc, List.singleton_append]
      have hmem_snoc : ∀ z, z ∈ prefixVars (P₁ ++ [(q, w)]) → z ∈ prefixVars P₁ ∨ z = w := by
        intro z hz
        simp only [prefixVars, List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton] at hz
        exact hz
      have hresp : quantOf Φ.qprefix w = some .univ →
          (S.resp w).eval cur₁ = (S.resp w).eval cur₂ := by
        intro hqw'
        apply PForm.eval_congr_occurs
        intro v hv
        have hv_lt := S.resp_causal w hqw' v hv
        rw [hlev] at hv_lt
        exact hcur v (hlt_mem v hv_lt)
      have hupd : ∀ b₁ b₂ : Bool, b₁ = b₂ → ∀ z ∈ prefixVars (P₁ ++ [(q, w)]),
          updateAssign cur₁ w b₁ z = updateAssign cur₂ w b₂ z := by
        intro b₁ b₂ hb z hz
        rcases hmem_snoc z hz with hz₁ | hzw
        · have hne : z ≠ w := fun h => hw₁ (h ▸ hz₁)
          rw [updateAssign_ne _ hne, updateAssign_ne _ hne]; exact hcur z hz₁
        · rw [hzw, updateAssign_self, updateAssign_self]; exact hb
      by_cases huw : u = w
      · have hqu : quantOf Φ.qprefix w = some .univ := huw ▸ hu
        have hq : q = .univ := by
          rw [hqw] at hqu; exact Option.some.inj hqu
        subst hq
        simp only [formulaPlayAux]
        rw [huw, formulaPlayAux_of_not_mem S.resp e₁ rest _ w hw₂,
          formulaPlayAux_of_not_mem S.resp e₂ rest _ w hw₂, updateAssign_self, updateAssign_self]
        exact hresp hqu
      · have hu_rest : u ∈ prefixVars rest := (mem_prefixVars_cons.mp hu₂).resolve_left huw
        have hlev_u : P₁.length < levelOf Φ.qprefix u := hrest_lev u hu_rest
        cases q with
        | exist =>
            simp only [formulaPlayAux]
            exact formulaPlayAux_congr S u hu hag rest (P₁ ++ [(.exist, w)]) heq' _ _
              (hupd _ _ (hag w hqw (by omega))) hu_rest
        | univ =>
            simp only [formulaPlayAux]
            exact formulaPlayAux_congr S u hu hag rest (P₁ ++ [(.univ, w)]) heq' _ _
              (hupd _ _ (hresp hqw)) hu_rest

/-- Complete play of a formula strategy `S` against the existential assignment `e`. -/
def FormulaUnivStrategy.play {Φ : PCNF} (S : FormulaUnivStrategy Φ) (e : QAssign) : QAssign :=
  formulaPlayAux S.resp Φ.qprefix e e

/-- The play copies the existential assignment on existential variables. -/
theorem FormulaUnivStrategy.play_exist {Φ : PCNF} (S : FormulaUnivStrategy Φ) (e : QAssign)
    {x : Nat} (hx : quantOf Φ.qprefix x = some .exist) : S.play e x = e x :=
  (formulaPlayAux_spec S e Φ.qprefix [] (List.nil_append _).symm e).1 x
    (mem_vars_of_quantOf_eq_some hx) hx

/-- The play satisfies every response equation `u = resp u` on universal variables. -/
theorem FormulaUnivStrategy.play_univ {Φ : PCNF} (S : FormulaUnivStrategy Φ) (e : QAssign)
    {u : Nat} (hu : quantOf Φ.qprefix u = some .univ) :
    S.play e u = (S.resp u).eval (S.play e) :=
  (formulaPlayAux_spec S e Φ.qprefix [] (List.nil_append _).symm e).2 u
    (mem_vars_of_quantOf_eq_some hu) hu

/-- The play leaves variables outside the prefix at their `e`-values. -/
theorem FormulaUnivStrategy.play_of_not_mem {Φ : PCNF} (S : FormulaUnivStrategy Φ) (e : QAssign)
    {v : Nat} (hv : v ∉ prefixVars Φ.qprefix) : S.play e v = e v :=
  formulaPlayAux_of_not_mem S.resp e Φ.qprefix e v hv

/-- Semantic causal `UnivStrategy Φ` induced by a formula strategy. -/
def FormulaUnivStrategy.toUnivStrategy {Φ : PCNF} (S : FormulaUnivStrategy Φ) :
    UnivStrategy Φ where
  resp u e := S.play e u
  respects_prefix u hu a₁ a₂ hag :=
    formulaPlayAux_congr S u hu hag Φ.qprefix [] (List.nil_append _).symm a₁ a₂
      (fun _ h => by cases h) (mem_vars_of_quantOf_eq_some hu)

/-- A quantifier lookup different from `some .univ` fails the Boolean universal test. -/
theorem beq_univ_eq_false {o : Option Quant} (h : o ≠ some Quant.univ) :
    (o == some Quant.univ) = false := by
  cases hb : o == some Quant.univ with
  | false => rfl
  | true => exact absurd (eq_of_beq hb) h

/-- The combined play assignment of `S.toUnivStrategy` is exactly `S.play`. -/
theorem FormulaUnivStrategy.toUnivStrategy_playAssign {Φ : PCNF} (S : FormulaUnivStrategy Φ)
    (e : QAssign) (v : Nat) : S.toUnivStrategy.playAssign e v = S.play e v := by
  by_cases hu : quantOf Φ.qprefix v = some .univ
  · simp only [UnivStrategy.playAssign, FormulaUnivStrategy.toUnivStrategy, hu,
      beq_self_eq_true, ↓reduceIte]
  · simp only [UnivStrategy.playAssign, FormulaUnivStrategy.toUnivStrategy,
      beq_univ_eq_false hu, Bool.false_eq_true, ↓reduceIte]
    cases hq : quantOf Φ.qprefix v with
    | none => exact (S.play_of_not_mem e (quantOf_eq_none_iff_not_mem.mp hq)).symm
    | some q =>
        cases q with
        | exist => exact (S.play_exist e hq).symm
        | univ => exact absurd hq hu

/-- A formula strategy is winning iff its induced `UnivStrategy` falsifies `Φ`. -/
def FormulaUnivStrategy.Winning {Φ : PCNF} (S : FormulaUnivStrategy Φ) : Prop :=
  S.toUnivStrategy.falsifies

/-- `S.Winning` iff the play against every existential assignment falsifies the matrix. -/
theorem FormulaUnivStrategy.winning_iff {Φ : PCNF} (S : FormulaUnivStrategy Φ) :
    S.Winning ↔ ∀ e : QAssign, evalMatrix Φ.matrix (S.play e) = false := by
  have hcongr : ∀ e : QAssign, evalMatrix Φ.matrix (S.toUnivStrategy.playAssign e) =
      evalMatrix Φ.matrix (S.play e) :=
    fun e => evalMatrix_congr (fun _ _ l _ => S.toUnivStrategy_playAssign e l.var)
  constructor
  · intro h e; rw [← hcongr e]; exact h e
  · intro h e; rw [hcongr e]; exact h e

/-- A winning formula strategy certifies that `Φ` is false. -/
theorem FormulaUnivStrategy.evalPCNF_eq_false_of_winning {Φ : PCNF} (S : FormulaUnivStrategy Φ)
    (h : S.Winning) : evalPCNF Φ = false :=
  (evalPCNF_eq_false_iff_exists_strategy Φ).mpr ⟨S.toUnivStrategy, h⟩

/-- Response equations `u ↔ resp u` of all universal variables, innermost first. -/
def formulaEqHyps (Φ : PCNF) (S : FormulaUnivStrategy Φ) : List PForm :=
  (univVarsRev Φ).map fun u => (PForm.var u).iff (S.resp u)

/-- Extension-free propositional hypotheses for `Φ` under formula strategy `S`: the response
equations `formulaEqHyps Φ S` followed by the matrix clauses `pcnfMatrixPForms Φ`. A classical
Frege refutation of this list is a Frege proof of `¬ Matrix(Φ)[u ↦ S]`. -/
def formulaSubstHyps (Φ : PCNF) (S : FormulaUnivStrategy Φ) : List PForm :=
  formulaEqHyps Φ S ++ pcnfMatrixPForms Φ

/-- If `ρ` already satisfies every response equation, replaying the strategy from any assignment
agreeing with `ρ` reproduces `ρ`. -/
theorem formulaPlayAux_fixed (resp : Nat → PForm) (ρ : QAssign) :
    ∀ (P : Prefix) (cur : QAssign), (∀ v, cur v = ρ v) →
      (∀ u, (Quant.univ, u) ∈ P → ρ u = (resp u).eval ρ) →
      ∀ v, formulaPlayAux resp P cur ρ v = ρ v
  | [], _, hcur, _, v => hcur v
  | (.exist, x) :: rest, cur, hcur, hfix, v => by
      simp only [formulaPlayAux]
      refine formulaPlayAux_fixed resp ρ rest _ (fun z => ?_)
        (fun u hu => hfix u (List.mem_cons_of_mem _ hu)) v
      by_cases hz : z = x
      · rw [hz, updateAssign_self]
      · rw [updateAssign_ne _ hz]; exact hcur z
  | (.univ, u) :: rest, cur, hcur, hfix, v => by
      simp only [formulaPlayAux]
      refine formulaPlayAux_fixed resp ρ rest _ (fun z => ?_)
        (fun u' hu' => hfix u' (List.mem_cons_of_mem _ hu')) v
      by_cases hz : z = u
      · rw [hz, updateAssign_self, hfix u List.mem_cons_self]
        exact PForm.eval_congr_occurs _ (fun w _ => hcur w)
      · rw [updateAssign_ne _ hz]; exact hcur z

/-- **Exact semantic equivalence:** `formulaSubstHyps Φ S` is propositionally unsatisfiable iff
`S` is a winning universal strategy for `Φ`. -/
theorem formulaSubstHyps_unsat_iff_winning {Φ : PCNF} (S : FormulaUnivStrategy Φ) :
    (∀ ρ : Nat → Bool, ¬ (∀ h ∈ formulaSubstHyps Φ S, h.eval ρ = true)) ↔ S.Winning := by
  rw [S.winning_iff]
  constructor
  · intro hunsat e
    cases hmat : evalMatrix Φ.matrix (S.play e) with
    | false => rfl
    | true =>
        exfalso
        apply hunsat (S.play e)
        intro h hm
        rcases List.mem_append.mp hm with heq | hmx
        · obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp heq
          have hu := mem_univVarsRev_iff.mp hu_mem
          simp only [PForm.eval_iff, PForm.eval, beq_iff_eq]
          exact S.play_univ e hu
        · exact (pcnfMatrixPForms_eval_iff Φ (S.play e)).mpr hmat h hmx
  · intro hwin ρ hall
    have hfix : ∀ u, (Quant.univ, u) ∈ Φ.qprefix → ρ u = (S.resp u).eval ρ := by
      intro u hu
      have hu_mem : u ∈ univVarsRev Φ := by
        dsimp only [univVarsRev]
        exact List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨(.univ, u), hu, by simp⟩)
      have h := hall ((PForm.var u).iff (S.resp u))
        (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu_mem, rfl⟩))
      simpa only [PForm.eval_iff, PForm.eval, beq_iff_eq] using h
    have hplay : ∀ v, S.play ρ v = ρ v :=
      formulaPlayAux_fixed S.resp ρ Φ.qprefix ρ (fun _ => rfl) hfix
    have hmat : evalMatrix Φ.matrix ρ = true :=
      (pcnfMatrixPForms_eval_iff Φ ρ).mp (fun h hm => hall h (List.mem_append_right _ hm))
    have hfalse := hwin ρ
    rw [evalMatrix_congr (fun _ _ l _ => hplay l.var), hmat] at hfalse
    cases hfalse

/-! ## Section 3: Linear-Size Decision-List Formula Strategy Extraction -/

/-- **Decision-list response formula** of universal variable `u` extracted from a
`Frege + ∀-red` step list: scanning the `∀-red` steps on `u` in proof order, the first step whose
conclusion is falsified determines the response (`b = true` contributes `concl → rest`,
`b = false` contributes `concl ∧ rest`); the default response is `⊥`. -/
def decisionListForm (u : Nat) : List QEFStep → PForm
  | [] => PForm.bot
  | .prop _ :: ss => decisionListForm u ss
  | .univRed u' b _ concl :: ss =>
      if u' = u then
        (if b then concl.imp (decisionListForm u ss) else concl.and (decisionListForm u ss))
      else decisionListForm u ss

/-- The decision-list formula evaluates to the first-falsified `∀-red` selector. -/
theorem eval_decisionListForm (u : Nat) (ρ : QAssign) :
    ∀ steps : List QEFStep,
      (decisionListForm u steps).eval ρ = (firstFalsifiedQEF u ρ steps).getD false
  | [] => rfl
  | .prop _ :: ss => by
      simp only [decisionListForm, firstFalsifiedQEF]
      exact eval_decisionListForm u ρ ss
  | .univRed u' b _ concl :: ss => by
      have ih := eval_decisionListForm u ρ ss
      by_cases hu : u' = u
      · subst hu
        cases hc : concl.eval ρ <;> cases b <;>
          simp [decisionListForm, firstFalsifiedQEF, PForm.eval, hc, ih]
      · simp [decisionListForm, firstFalsifiedQEF, hu, ih]

/-- Every variable of a decision-list formula occurs in the conclusion of a `∀-red` step on `u`. -/
theorem occursIn_decisionListForm (u v : Nat) :
    ∀ steps : List QEFStep, (decisionListForm u steps).occursIn v = true →
      ∃ b idx concl, QEFStep.univRed u b idx concl ∈ steps ∧ concl.occursIn v = true
  | [], h => by cases h
  | .prop _ :: ss, h => by
      obtain ⟨b, idx, concl, hm, hc⟩ := occursIn_decisionListForm u v ss
        (by simpa only [decisionListForm] using h)
      exact ⟨b, idx, concl, List.mem_cons_of_mem _ hm, hc⟩
  | .univRed u' b idx concl :: ss, h => by
      by_cases hu : u' = u
      · subst hu
        have hsplit : concl.occursIn v = true ∨ (decisionListForm u' ss).occursIn v = true := by
          cases b <;>
            simpa [decisionListForm, PForm.occursIn, PForm.and, PForm.neg] using h
        rcases hsplit with hc | hrest
        · exact ⟨b, idx, concl, List.mem_cons_self, hc⟩
        · obtain ⟨b', idx', concl', hm, hc⟩ := occursIn_decisionListForm u' v ss hrest
          exact ⟨b', idx', concl', List.mem_cons_of_mem _ hm, hc⟩
      · obtain ⟨b', idx', concl', hm, hc⟩ := occursIn_decisionListForm u v ss
          (by simpa only [decisionListForm, hu, ↓reduceIte] using h)
        exact ⟨b', idx', concl', List.mem_cons_of_mem _ hm, hc⟩

/-- Substituting a Boolean constant never raises the variable bound of a formula. -/
theorem pformSubstBool_maxVarSucc_le (u : Nat) (b : Bool) {φ : PForm} {N : Nat}
    (h : φ.maxVarSucc ≤ N) : (pformSubstBool u b φ).maxVarSucc ≤ N := by
  apply PForm.maxVarSucc_le_of_all_lt
  intro v hv
  have hvu : v ≠ u := fun heq => by
    rw [heq, occursIn_pformSubstBool_self] at hv; cases hv
  rw [occursIn_pformSubstBool_of_ne hvu] at hv
  exact Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) h

/-- Side information carried by a valid `Frege + ∀-red` step: a `∀-red` step reduces a universal
variable `u`, and its conclusion mentions only variables strictly to the left of `u`. -/
def UnivRedStepOK (Φ : PCNF) : QEFStep → Prop
  | .prop _ => True
  | .univRed u _ _ concl =>
      quantOf Φ.qprefix u = some .univ ∧
      ∀ v, concl.occursIn v = true → levelOf Φ.qprefix v < levelOf Φ.qprefix u

/-- Every step of a valid extension-free `Frege + ∀-red` trace derives a formula over the
variables of `Φ` and satisfies `UnivRedStepOK`. -/
theorem qfregeSteps_info {Φ : PCNF} :
    ∀ (steps : List QEFStep) (prev : List PForm),
      qefStepsValid Φ (pcnfVarBound Φ) [] prev steps = true →
      (∀ ψ ∈ prev, ψ.maxVarSucc ≤ pcnfVarBound Φ) →
      ∀ s ∈ steps, s.formula.maxVarSucc ≤ pcnfVarBound Φ ∧ UnivRedStepOK Φ s
  | [], _, _, _ => fun _ h => by cases h
  | s :: ss, prev, hv, hprev => by
      simp only [qefStepsValid, Bool.and_eq_true] at hv
      have hs : s.formula.maxVarSucc ≤ pcnfVarBound Φ ∧ UnivRedStepOK Φ s := by
        cases s with
        | prop gs =>
            have hv1 := hv.1
            simp only [QEFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv1
            exact ⟨hv1.2, trivial⟩
        | univRed u b idx concl =>
            have hv1 := hv.1
            dsimp only [QEFStep.isValid] at hv1
            cases hget : prev[idx]? with
            | none => rw [hget] at hv1; cases hv1
            | some φ₀ =>
                rw [hget] at hv1
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv1
                obtain ⟨⟨hu, hall⟩, hconcl⟩ := hv1
                have hφ₀ : φ₀.maxVarSucc ≤ pcnfVarBound Φ :=
                  hprev φ₀ (List.mem_of_getElem? hget)
                have hall' := (pformVarsAllowed_iff u _ _ φ₀).mp hall
                refine ⟨?_, hu, fun v hv_occ => ?_⟩
                · dsimp only [QEFStep.formula]
                  rw [hconcl]; exact pformSubstBool_maxVarSucc_le u b hφ₀
                · rw [hconcl] at hv_occ
                  have hvu : v ≠ u := fun h => by
                    rw [h, occursIn_pformSubstBool_self] at hv_occ; cases hv_occ
                  rw [occursIn_pformSubstBool_of_ne hvu] at hv_occ
                  have hv_lt : v < pcnfVarBound Φ :=
                    Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv_occ) hφ₀
                  have h := (hall' v hv_occ).resolve_left hvu
                  rw [extDepLevel_lt_base Φ _ [] hv_lt] at h
                  omega
      have hprev' : ∀ ψ ∈ prev ++ [s.formula], ψ.maxVarSucc ≤ pcnfVarBound Φ := by
        intro ψ hψ
        rcases List.mem_append.mp hψ with h1 | h2
        · exact hprev ψ h1
        · rw [List.mem_singleton.mp h2]; exact hs.1
      have ih := qfregeSteps_info ss (prev ++ [s.formula]) hv.2 hprev'
      intro s' hs'
      rcases List.mem_cons.mp hs' with h | h
      · rw [h]; exact hs
      · exact ih s' h

/-- **Formula strategy extraction:** the decision-list formulas of a `QFregeProof Φ` form a causal
`FormulaUnivStrategy Φ`. -/
def extractFormulaStrategy {Φ : PCNF} (π : QFregeProof Φ) : FormulaUnivStrategy Φ where
  resp u := decisionListForm u π.steps
  resp_causal u _ v hv := by
    obtain ⟨b, idx, concl, hm, hc⟩ := occursIn_decisionListForm u v π.steps hv
    exact ((qfregeSteps_info π.steps [] π.valid (fun _ h => by cases h)) _ hm).2.2 v hc

/-- The published round-by-round extractor agrees with the play of the decision-list formulas. -/
theorem extractQEFRespAux_eq_formulaPlayAux {Φ : PCNF} (B : Nat) (steps : List QEFStep)
    (e : QAssign) (u : Nat) (hu : quantOf Φ.qprefix u = some .univ) :
    ∀ (P₂ P₁ : Prefix), Φ.qprefix = P₁ ++ P₂ → ∀ cur : QAssign, u ∈ prefixVars P₂ →
      extractQEFRespAux B [] steps P₂ cur u e =
        formulaPlayAux (fun w => decisionListForm w steps) P₂ cur e u
  | [], _, _, _, hu₂ => by cases hu₂
  | (q, w) :: rest, P₁, heq, cur, hu₂ => by
      obtain ⟨_, hw₂, _, hqw, _, _⟩ := prefix_split_facts heq
      have heq' : Φ.qprefix = (P₁ ++ [(q, w)]) ++ rest := by
        rw [heq, List.append_assoc, List.singleton_append]
      cases q with
      | exist =>
          have huw : u ≠ w := fun h => by rw [h, hqw] at hu; cases hu
          simp only [extractQEFRespAux, formulaPlayAux]
          exact extractQEFRespAux_eq_formulaPlayAux B steps e u hu rest _ heq' _
            ((mem_prefixVars_cons.mp hu₂).resolve_left huw)
      | univ =>
          simp only [extractQEFRespAux, formulaPlayAux, pefExtEval]
          rw [← eval_decisionListForm w cur steps]
          by_cases huw : u = w
          · simp only [huw, ↓reduceIte]
            rw [formulaPlayAux_of_not_mem _ e rest _ w hw₂, updateAssign_self]
          · simp only [huw, ↓reduceIte]
            exact extractQEFRespAux_eq_formulaPlayAux B steps e u hu rest _ heq' _
              ((mem_prefixVars_cons.mp hu₂).resolve_left huw)

/-- On universal variables, the extracted formula strategy computes exactly the published
semantic strategy `extractQEFStrategy π.toQEF`. -/
theorem extractFormulaStrategy_resp_eq {Φ : PCNF} (π : QFregeProof Φ) {u : Nat}
    (hu : quantOf Φ.qprefix u = some .univ) (e : QAssign) :
    (extractFormulaStrategy π).toUnivStrategy.resp u e =
      (extractQEFStrategy π.toQEF).resp u e := by
  have h1 := extractQEFRespAux_eq_formulaPlayAux (Φ := Φ) (pcnfVarBound Φ) π.steps e u hu
    Φ.qprefix [] (List.nil_append _).symm (fun _ => false) (mem_vars_of_quantOf_eq_some hu)
  have h2 := formulaPlayAux_congr (extractFormulaStrategy π) u hu (e₁ := e) (e₂ := e)
    (fun _ _ _ => rfl) Φ.qprefix [] (List.nil_append _).symm e (fun _ => false)
    (fun _ h => by cases h) (mem_vars_of_quantOf_eq_some hu)
  exact h2.trans h1.symm

/-- **Winning formula strategy extraction:** the decision-list formula strategy extracted from
any `Frege + ∀-red` refutation of `Φ` is winning. -/
theorem extractFormulaStrategy_winning {Φ : PCNF} (π : QFregeProof Φ) :
    (extractFormulaStrategy π).Winning := by
  intro e
  refine (evalMatrix_congr (fun c _ l _ => ?_)).trans (qFrege_extracts_winning_strategy π e)
  by_cases hq : quantOf Φ.qprefix l.var = some .univ
  · simp only [UnivStrategy.playAssign, hq, beq_self_eq_true, ↓reduceIte]
    exact extractFormulaStrategy_resp_eq π hq e
  · simp only [UnivStrategy.playAssign, beq_univ_eq_false hq, Bool.false_eq_true, ↓reduceIte]

/-- Formula-size budget of all `∀-red` conclusions of a step list (`5` extra symbols each). -/
def univRedBudget : List QEFStep → Nat
  | [] => 0
  | .prop _ :: ss => univRedBudget ss
  | .univRed _ _ _ concl :: ss => concl.formSize + 5 + univRedBudget ss

/-- The `∀-red` budget is at most six times the total line size of the step list. -/
theorem univRedBudget_le :
    ∀ steps : List QEFStep,
      univRedBudget steps ≤ 6 * PForm.listFormSize (steps.map QEFStep.formula)
  | [] => Nat.zero_le _
  | .prop gs :: ss => by
      have ih := univRedBudget_le ss
      simp only [univRedBudget, List.map_cons, PForm.listFormSize, List.sum_cons] at ih ⊢
      omega
  | .univRed _ _ _ concl :: ss => by
      have ih := univRedBudget_le ss
      have hpos := concl.formSize_pos
      simp only [univRedBudget, List.map_cons, PForm.listFormSize, List.sum_cons,
        QEFStep.formula] at ih ⊢
      omega

/-- A `∀-red` step on a variable outside `us` leaves all decision lists of `us` unchanged. -/
theorem decisionListForm_cons_of_not_mem (u' : Nat) (b : Bool) (idx : Nat) (concl : PForm)
    (ss : List QEFStep) (us : List Nat) (h : u' ∉ us) :
    (us.map fun u => decisionListForm u (.univRed u' b idx concl :: ss)) =
      us.map fun u => decisionListForm u ss :=
  List.map_congr_left (fun u hu => by
    have hne : u' ≠ u := fun h' => h (h' ▸ hu)
    simp only [decisionListForm, hne, ↓reduceIte])

/-- One `∀-red` step enlarges the decision lists of a duplicate-free variable list by at most
the size of its conclusion plus `5`. -/
theorem decisionListForm_cons_sum_le (u' : Nat) (b : Bool) (idx : Nat) (concl : PForm)
    (ss : List QEFStep) :
    ∀ us : List Nat, us.Nodup →
      PForm.listFormSize (us.map fun u => decisionListForm u (.univRed u' b idx concl :: ss)) ≤
        PForm.listFormSize (us.map fun u => decisionListForm u ss) + (concl.formSize + 5)
  | [], _ => Nat.zero_le _
  | a :: us, hnd => by
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      by_cases hu : u' = a
      · subst hu
        have hrest := decisionListForm_cons_of_not_mem u' b idx concl ss us ha
        have hhead : (decisionListForm u' (.univRed u' b idx concl :: ss)).formSize ≤
            concl.formSize + (decisionListForm u' ss).formSize + 5 := by
          have hand := PForm.formSize_and concl (decisionListForm u' ss)
          have himp : (concl.imp (decisionListForm u' ss)).formSize =
              1 + concl.formSize + (decisionListForm u' ss).formSize := rfl
          cases b
          · simp only [decisionListForm, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [decisionListForm, ↓reduceIte]; omega
        simp only [List.map_cons, PForm.listFormSize, List.sum_cons]
        rw [hrest]
        omega
      · have ih := decisionListForm_cons_sum_le u' b idx concl ss us hnd'
        have hhead : decisionListForm a (.univRed u' b idx concl :: ss) =
            decisionListForm a ss := by
          simp only [decisionListForm, hu, ↓reduceIte]
        simp only [List.map_cons, PForm.listFormSize, List.sum_cons] at ih ⊢
        rw [hhead]
        omega

/-- The constant-`⊥` response list has total size equal to its length. -/
theorem listFormSize_map_bot (us : List Nat) :
    PForm.listFormSize (us.map fun _ => PForm.bot) = us.length := by
  induction us with
  | nil => rfl
  | cons a us ih =>
      simp only [List.map_cons, PForm.listFormSize, List.sum_cons, List.length_cons,
        PForm.formSize] at ih ⊢
      omega

/-- **Linear size of decision lists:** over a duplicate-free variable list, the decision-list
formulas have total size at most the list length plus the `∀-red` budget of the proof. -/
theorem decisionListForm_sum_le (us : List Nat) (hnd : us.Nodup) :
    ∀ steps : List QEFStep,
      PForm.listFormSize (us.map fun u => decisionListForm u steps) ≤
        us.length + univRedBudget steps
  | [] => by
      have h := listFormSize_map_bot us
      simp only [decisionListForm, univRedBudget]; omega
  | .prop _ :: ss => by
      have ih := decisionListForm_sum_le us hnd ss
      simpa only [decisionListForm, univRedBudget] using ih
  | .univRed u' b idx concl :: ss => by
      have ih := decisionListForm_sum_le us hnd ss
      have h := decisionListForm_cons_sum_le u' b idx concl ss us hnd
      simp only [univRedBudget]; omega

/-- Universal variables are listed by `univVarsRev Φ` in strictly decreasing quantifier level. -/
theorem univVarsRev_pairwise (Φ : PCNF) :
    (univVarsRev Φ).Pairwise (fun a b => levelOf Φ.qprefix b < levelOf Φ.qprefix a) :=
  List.pairwise_iff_getElem.mpr
    (fun i j hi hj hij => univVarsRev_strictly_decreasing Φ i j hi hj hij)

/-- `univVarsRev Φ` has no duplicates. -/
theorem univVarsRev_nodup (Φ : PCNF) : (univVarsRev Φ).Nodup :=
  (univVarsRev_pairwise Φ).imp (fun h hab => by rw [hab] at h; exact Nat.lt_irrefl _ h)

/-- There are at most `Φ.qprefix.length` universal variables. -/
theorem univVarsRev_length_le (Φ : PCNF) : (univVarsRev Φ).length ≤ Φ.qprefix.length := by
  dsimp only [univVarsRev]
  rw [List.length_reverse]
  exact List.length_filterMap_le _ _

/-- **Linear-size formula strategy extraction:** the extracted decision-list strategy has total
formula size at most `|Φ.qprefix| + 6 * π.proofSize`. -/
theorem extractFormulaStrategy_size_le {Φ : PCNF} (π : QFregeProof Φ) :
    (extractFormulaStrategy π).size ≤ Φ.qprefix.length + 6 * π.proofSize := by
  have h1 := decisionListForm_sum_le (univVarsRev Φ) (univVarsRev_nodup Φ) π.steps
  have h2 := univRedBudget_le π.steps
  have h3 := univVarsRev_length_le Φ
  have h4 : π.proofSize = PForm.listFormSize (π.steps.map QEFStep.formula) + 1 := by
    dsimp only [QFregeProof.proofSize]; rw [foldl_formSize_eq, Nat.zero_add]
  have h5 : (extractFormulaStrategy π).size =
      PForm.listFormSize ((univVarsRev Φ).map fun u => decisionListForm u π.steps) := rfl
  omega

/-- **Formula (`NC¹`) strategy extraction for `Frege + ∀-red`:** every `QFregeProof Φ` yields a
winning `FormulaUnivStrategy Φ` of linear total formula size. -/
theorem qFrege_extracts_formula_strategy {Φ : PCNF} (π : QFregeProof Φ) :
    (extractFormulaStrategy π).Winning ∧
    (extractFormulaStrategy π).size ≤ Φ.qprefix.length + 6 * π.proofSize :=
  ⟨extractFormulaStrategy_winning π, extractFormulaStrategy_size_le π⟩

/-- **Formula-size lower-bound lifting:** if every winning formula strategy of `Φ` has size
above `B`, then every `Frege + ∀-red` refutation `π` of `Φ` satisfies
`B < |Φ.qprefix| + 6 * π.proofSize`. -/
theorem qfrege_lower_bound_of_formula_strategy_lower_bound {Φ : PCNF} {B : Nat}
    (hlb : ∀ S : FormulaUnivStrategy Φ, S.Winning → B < S.size) (π : QFregeProof Φ) :
    B < Φ.qprefix.length + 6 * π.proofSize :=
  Nat.lt_of_lt_of_le (hlb _ (extractFormulaStrategy_winning π)) (extractFormulaStrategy_size_le π)

/-! ## Section 4: Formula Strategy + Classical Frege ⇒ `Frege + ∀-red` -/

/-- **Multi-target derivability:** every valid trace containing `avail` extends, at total added
formula size at most `cost`, to a trace containing every formula of `targets`. -/
def QEFDerivesAll (Φ : PCNF) (base : Nat) (defs avail targets : List PForm) (cost : Nat) : Prop :=
  ∀ pre : List QEFStep,
    qefStepsValid Φ base defs [] pre = true →
    (∀ ψ ∈ avail, ψ ∈ pre.map QEFStep.formula) →
    ∃ ext : List QEFStep,
      qefStepsValid Φ base defs [] (pre ++ ext) = true ∧
      PForm.listFormSize (ext.map QEFStep.formula) ≤ cost ∧
      ∀ t ∈ targets, t ∈ (pre ++ ext).map QEFStep.formula

/-- The empty target list is derivable at zero cost. -/
theorem QEFDerivesAll.nil {Φ : PCNF} {base : Nat} {defs avail : List PForm} :
    QEFDerivesAll Φ base defs avail [] 0 := by
  intro pre hv _
  exact ⟨[], by rw [List.append_nil]; exact hv, Nat.le_refl 0, fun _ h => by cases h⟩

/-- Monotonicity of `QEFDerivesAll` in available lines, targets, and cost. -/
theorem QEFDerivesAll.mono {Φ : PCNF} {base : Nat} {defs avail avail' ts ts' : List PForm}
    {c c' : Nat} (h : QEFDerivesAll Φ base defs avail ts c)
    (hav : ∀ ψ ∈ avail, ψ ∈ avail') (hts : ∀ t ∈ ts', t ∈ ts) (hc : c ≤ c') :
    QEFDerivesAll Φ base defs avail' ts' c' := by
  intro pre hv hpre
  obtain ⟨ext, hv', hsz, hmem⟩ := h pre hv (fun ψ hψ => hpre ψ (hav ψ hψ))
  exact ⟨ext, hv', Nat.le_trans hsz hc, fun t ht => hmem t (hts t ht)⟩

/-- Derive one more target first, keeping it available for the remaining targets. -/
theorem QEFDerivesAll.cons {Φ : PCNF} {base : Nat} {defs avail ts : List PForm} {φ : PForm}
    {c₁ c₂ : Nat} (h₁ : QEFDerives Φ base defs avail φ c₁)
    (h₂ : QEFDerivesAll Φ base defs (φ :: avail) ts c₂) :
    QEFDerivesAll Φ base defs avail (φ :: ts) (c₁ + c₂) := by
  intro pre hv hpre
  obtain ⟨ext₁, hv₁, hsz₁, hm₁⟩ := h₁ pre hv hpre
  have hav' : ∀ x ∈ φ :: avail, x ∈ (pre ++ ext₁).map QEFStep.formula := by
    intro x hx
    rcases List.mem_cons.mp hx with hxφ | hx'
    · rw [hxφ]; exact hm₁
    · rw [List.map_append]; exact List.mem_append_left _ (hpre x hx')
  obtain ⟨ext₂, hv₂, hsz₂, hm₂⟩ := h₂ (pre ++ ext₁) hv₁ hav'
  refine ⟨ext₁ ++ ext₂, by rwa [← List.append_assoc], ?_, fun t ht => ?_⟩
  · simp only [List.map_append, PForm.listFormSize_append]; omega
  · rw [← List.append_assoc]
    rcases List.mem_cons.mp ht with htφ | ht'
    · rw [htφ, List.map_append]; exact List.mem_append_left _ hm₁
    · exact hm₂ t ht'

/-- Use a derived target list as available lines of a subsequent single-formula derivation. -/
theorem QEFDerivesAll.chain {Φ : PCNF} {base : Nat} {defs avail ts : List PForm} {ψ : PForm}
    {c₁ c₂ : Nat} (h₁ : QEFDerivesAll Φ base defs avail ts c₁)
    (h₂ : QEFDerives Φ base defs (ts ++ avail) ψ c₂) :
    QEFDerives Φ base defs avail ψ (c₁ + c₂) := by
  intro pre hv hpre
  obtain ⟨ext₁, hv₁, hsz₁, hm₁⟩ := h₁ pre hv hpre
  have hav' : ∀ x ∈ ts ++ avail, x ∈ (pre ++ ext₁).map QEFStep.formula := by
    intro x hx
    rcases List.mem_append.mp hx with hx' | hx'
    · exact hm₁ x hx'
    · rw [List.map_append]; exact List.mem_append_left _ (hpre x hx')
  obtain ⟨ext₂, hv₂, hsz₂, hm₂⟩ := h₂ (pre ++ ext₁) hv₁ hav'
  refine ⟨ext₁ ++ ext₂, by rwa [← List.append_assoc], ?_, by rwa [← List.append_assoc]⟩
  simp only [List.map_append, PForm.listFormSize_append]; omega

/-- **Strategy guard:** left-nested conjunction of the response equations of a list of universal
variables, with the equation of the head (innermost) variable as the outermost conjunct. -/
def strategyGuard (resp : Nat → PForm) : List Nat → PForm
  | [] => PForm.top
  | u :: rest => (strategyGuard resp rest).and ((PForm.var u).iff (resp u))

/-- Exact size of the strategy guard. -/
theorem strategyGuard_formSize (resp : Nat → PForm) :
    ∀ us : List Nat, (strategyGuard resp us).formSize =
      3 + 14 * us.length + 2 * PForm.listFormSize (us.map resp)
  | [] => rfl
  | u :: rest => by
      have ih := strategyGuard_formSize resp rest
      simp only [strategyGuard, PForm.formSize_and, PForm.formSize_iff, PForm.formSize,
        List.length_cons, List.map_cons, PForm.listFormSize, List.sum_cons] at ih ⊢
      omega

/-- The strategy guard stays below any variable bound respected by its equations. -/
theorem strategyGuard_maxVarSucc_le {resp : Nat → PForm} {B : Nat} :
    ∀ us : List Nat, (∀ u ∈ us, u < B ∧ (resp u).maxVarSucc ≤ B) →
      (strategyGuard resp us).maxVarSucc ≤ B
  | [], _ => by simp only [strategyGuard, PForm.top, PForm.maxVarSucc, Nat.max_self]; omega
  | u :: rest, h => by
      have ih := strategyGuard_maxVarSucc_le rest
        (fun u' hu' => h u' (List.mem_cons_of_mem _ hu'))
      obtain ⟨hu, hr⟩ := h u List.mem_cons_self
      simp only [strategyGuard, PForm.and, PForm.iff, PForm.neg, PForm.maxVarSucc, Nat.max_le]
      omega

/-- Every variable of the strategy guard is a listed variable or occurs in its response formula. -/
theorem occursIn_strategyGuard {resp : Nat → PForm} {v : Nat} :
    ∀ us : List Nat, (strategyGuard resp us).occursIn v = true →
      ∃ u ∈ us, v = u ∨ (resp u).occursIn v = true
  | [], h => by simp [strategyGuard, PForm.top, PForm.occursIn] at h
  | u :: rest, h => by
      have hsplit : (strategyGuard resp rest).occursIn v = true ∨ v = u ∨
          (resp u).occursIn v = true := by
        simp only [strategyGuard, PForm.and, PForm.iff, PForm.neg, PForm.occursIn,
          Bool.or_eq_true, Bool.or_false, decide_eq_true_eq] at h
        tauto
      rcases hsplit with hrest | hvu | hr
      · obtain ⟨u', hu', hor⟩ := occursIn_strategyGuard rest hrest
        exact ⟨u', List.mem_cons_of_mem _ hu', hor⟩
      · exact ⟨u, List.mem_cons_self, Or.inl hvu⟩
      · exact ⟨u, List.mem_cons_self, Or.inr hr⟩

/-- Response formulas of universal variables only mention variables of `Φ`. -/
theorem FormulaUnivStrategy.resp_maxVarSucc_le {Φ : PCNF} (S : FormulaUnivStrategy Φ) {u : Nat}
    (hu : quantOf Φ.qprefix u = some .univ) : (S.resp u).maxVarSucc ≤ pcnfVarBound Φ := by
  apply PForm.maxVarSucc_le_of_all_lt
  intro v hv
  have hlt := S.resp_causal u hu v hv
  have hu_lt : levelOf Φ.qprefix u < Φ.qprefix.length :=
    levelOf_lt_length_iff_mem_vars.mpr (mem_vars_of_quantOf_eq_some hu)
  exact lt_pcnfVarBound_of_mem_prefixVars (levelOf_lt_length_iff_mem_vars.mp (by omega))

/-- Variable-clamping substitution: variables below `B` are kept and all others become `⊥`. -/
def clampSubst (B : Nat) (v : Nat) : PForm :=
  if v < B then PForm.var v else PForm.bot

/-- Clamped variables stay below the bound. -/
theorem clampSubst_maxVarSucc_le (B v : Nat) : (clampSubst B v).maxVarSucc ≤ B := by
  unfold clampSubst
  split
  · simp only [PForm.maxVarSucc]; omega
  · exact Nat.zero_le B

/-- Clamped variables are atoms of size one. -/
theorem clampSubst_formSize_le (B v : Nat) : (clampSubst B v).formSize ≤ 1 := by
  unfold clampSubst
  split <;> exact Nat.le_refl 1

/-- Clamping fixes every formula already below the bound. -/
theorem subst_clampSubst_of_le {B : Nat} {φ : PForm} (h : φ.maxVarSucc ≤ B) :
    φ.subst (clampSubst B) = φ := by
  calc φ.subst (clampSubst B) = φ.subst PForm.var := PForm.subst_congr_occurs φ (fun v hv => by
        have hlt : v < B := Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) h
        simp only [clampSubst, hlt, ↓reduceIte])
    _ = φ := PForm.subst_var φ

/-- Clamping never increases formula size. -/
theorem formSize_subst_clampSubst_le (B : Nat) (φ : PForm) :
    (φ.subst (clampSubst B)).formSize ≤ φ.formSize := by
  have h := formSize_subst_le_mul (clampSubst B) φ (M := 1) (Nat.le_refl 1)
    (clampSubst_formSize_le B)
  omega

/-- Clamped formulas stay below the bound. -/
theorem maxVarSucc_subst_clampSubst_le (B : Nat) (φ : PForm) :
    (φ.subst (clampSubst B)).maxVarSucc ≤ B :=
  maxVarSucc_subst_le (clampSubst B) B (clampSubst_maxVarSucc_le B) φ

/-- Schema `X → X`. -/
@[irreducible]
def guardIdSchema : FDeriv [] ((PForm.var 0).imp (PForm.var 0)) :=
  tautSchema _ fun ρ => by simp only [PForm.eval]; cases ρ 0 <;> rfl

/-- Schema `(X → (Y ∧ Z)) → (X → Y)`. -/
@[irreducible]
def guardProjLSchema : FDeriv [] (((PForm.var 0).imp ((PForm.var 1).and (PForm.var 2))).imp
    ((PForm.var 0).imp (PForm.var 1))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_and]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

/-- Schema `(X → (Y ∧ Z)) → (X → Z)`. -/
@[irreducible]
def guardProjRSchema : FDeriv [] (((PForm.var 0).imp ((PForm.var 1).and (PForm.var 2))).imp
    ((PForm.var 0).imp (PForm.var 2))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_and]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

/-- Schema `Y → (X → Y)`. -/
@[irreducible]
def guardLiftSchema : FDeriv [] ((PForm.var 1).imp ((PForm.var 0).imp (PForm.var 1))) :=
  tautSchema _ fun ρ => by simp only [PForm.eval]; cases ρ 0 <;> cases ρ 1 <;> rfl

/-- Guarded axiom `K`: `X → (A → (B → A))`. -/
@[irreducible]
def guardKSchema : FDeriv [] ((PForm.var 0).imp
    ((PForm.var 1).imp ((PForm.var 2).imp (PForm.var 1)))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

/-- Guarded axiom `S`: `X → ((A → (B → C)) → ((A → B) → (A → C)))`. -/
@[irreducible]
def guardSSchema : FDeriv [] ((PForm.var 0).imp
    (((PForm.var 1).imp ((PForm.var 2).imp (PForm.var 3))).imp
      (((PForm.var 1).imp (PForm.var 2)).imp ((PForm.var 1).imp (PForm.var 3))))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

/-- Guarded axiom `DN`: `X → (((A → ⊥) → ⊥) → A)`. -/
@[irreducible]
def guardDNSchema : FDeriv [] ((PForm.var 0).imp
    ((((PForm.var 1).imp PForm.bot).imp PForm.bot).imp (PForm.var 1))) :=
  tautSchema _ fun ρ => by simp only [PForm.eval]; cases ρ 0 <;> cases ρ 1 <;> rfl

/-- Guarded modus ponens: `(X → (A → B)) → ((X → A) → (X → B))`. -/
@[irreducible]
def guardMPSchema : FDeriv [] (((PForm.var 0).imp ((PForm.var 1).imp (PForm.var 2))).imp
    (((PForm.var 0).imp (PForm.var 1)).imp ((PForm.var 0).imp (PForm.var 2)))) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

/-- Universal peeling under a guard:
`((X ∧ (⊥ ↔ R)) → ⊥) → (((X ∧ (⊤ ↔ R)) → ⊥) → (X → ⊥))`. -/
@[irreducible]
def guardPeelSchema : FDeriv []
    ((((PForm.var 0).and (PForm.bot.iff (PForm.var 1))).neg).imp
      ((((PForm.var 0).and (PForm.top.iff (PForm.var 1))).neg).imp (PForm.var 0).neg)) :=
  tautSchema _ fun ρ => by
    simp only [PForm.eval_neg, PForm.eval_and, PForm.eval_iff, PForm.eval_top, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

/-- Closing schema `(⊤ → ⊥) → ⊥`. -/
@[irreducible]
def guardTopSchema : FDeriv [] ((PForm.top.neg).imp PForm.bot) :=
  tautSchema _ fun ρ => by simp only [PForm.eval_neg, PForm.eval_top, PForm.eval]; rfl

/-- Every member of a list of naturals is bounded by the list sum. -/
theorem le_list_sum_of_mem {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hx with hxy | htail
      · rw [hxy]; exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih htail) (Nat.le_add_left _ _)

/-- Uniform bound on the Kalmar tree sizes of the ten fixed schemas used by the forward
construction (the sum of their explicit `FDeriv.treeSize`s, plus one). -/
@[irreducible]
def forwardSchemaConst : Nat :=
  ([guardIdSchema.treeSize, guardProjLSchema.treeSize, guardProjRSchema.treeSize,
    guardLiftSchema.treeSize, guardKSchema.treeSize, guardSSchema.treeSize,
    guardDNSchema.treeSize, guardMPSchema.treeSize, guardPeelSchema.treeSize,
    guardTopSchema.treeSize, 1] : List Nat).sum

/-- Unfolding equation of the irreducible constant `forwardSchemaConst`. -/
theorem forwardSchemaConst_eq :
    forwardSchemaConst =
      ([guardIdSchema.treeSize, guardProjLSchema.treeSize, guardProjRSchema.treeSize,
        guardLiftSchema.treeSize, guardKSchema.treeSize, guardSSchema.treeSize,
        guardDNSchema.treeSize, guardMPSchema.treeSize, guardPeelSchema.treeSize,
        guardTopSchema.treeSize, 1] : List Nat).sum := by
  unfold forwardSchemaConst; rfl

/-- **Schema budget:** `C` is positive and bounds the tree size of each of the ten fixed schemas
of the forward construction. All cost lemmas below are stated for an arbitrary such `C`, so that
arithmetic never inspects the concrete Kalmar derivations. -/
structure ForwardSchemaBound (C : Nat) : Prop where
  pos : 1 ≤ C
  id : guardIdSchema.treeSize ≤ C
  projL : guardProjLSchema.treeSize ≤ C
  projR : guardProjRSchema.treeSize ≤ C
  lift : guardLiftSchema.treeSize ≤ C
  axK : guardKSchema.treeSize ≤ C
  axS : guardSSchema.treeSize ≤ C
  axDN : guardDNSchema.treeSize ≤ C
  mp : guardMPSchema.treeSize ≤ C
  peel : guardPeelSchema.treeSize ≤ C
  top : guardTopSchema.treeSize ≤ C

/-- `forwardSchemaConst` is a valid schema budget. -/
theorem forwardSchemaBound_const : ForwardSchemaBound forwardSchemaConst := by
  have hmem : ∀ x : Nat, x ∈ ([guardIdSchema.treeSize, guardProjLSchema.treeSize,
      guardProjRSchema.treeSize, guardLiftSchema.treeSize, guardKSchema.treeSize,
      guardSSchema.treeSize, guardDNSchema.treeSize, guardMPSchema.treeSize,
      guardPeelSchema.treeSize, guardTopSchema.treeSize, 1] : List Nat) →
      x ≤ forwardSchemaConst := fun x hx => by
    rw [forwardSchemaConst_eq]; exact le_list_sum_of_mem hx
  have m0 : ∀ {a : Nat} {l : List Nat}, a ∈ a :: l := List.mem_cons_self
  have mS : ∀ {a b : Nat} {l : List Nat}, a ∈ l → a ∈ b :: l := fun h => List.mem_cons_of_mem _ h
  exact
    { pos := hmem 1 (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m0))))))))))
      id := hmem _ m0
      projL := hmem _ (mS m0)
      projR := hmem _ (mS (mS m0))
      lift := hmem _ (mS (mS (mS m0)))
      axK := hmem _ (mS (mS (mS (mS m0))))
      axS := hmem _ (mS (mS (mS (mS (mS m0)))))
      axDN := hmem _ (mS (mS (mS (mS (mS (mS m0))))))
      mp := hmem _ (mS (mS (mS (mS (mS (mS (mS m0)))))))
      peel := hmem _ (mS (mS (mS (mS (mS (mS (mS (mS m0))))))))
      top := hmem _ (mS (mS (mS (mS (mS (mS (mS (mS (mS m0))))))))) }

/-- `forwardSchemaConst` is positive. -/
theorem forwardSchemaConst_pos : 1 ≤ forwardSchemaConst := forwardSchemaBound_const.pos

/-- A property of one listed element holds for every member of the singleton list. -/
theorem forall_mem_one {α : Type} {p : α → Prop} {a : α} (ha : p a) : ∀ f ∈ [a], p f := by
  intro f hf
  rw [List.mem_singleton.mp hf]; exact ha

/-- A property of two listed elements holds for every member of the two-element list. -/
theorem forall_mem_two {α : Type} {p : α → Prop} {a b : α} (ha : p a) (hb : p b) :
    ∀ f ∈ [a, b], p f := by
  intro f hf
  rcases List.mem_cons.mp hf with h | h
  · rw [h]; exact ha
  · exact forall_mem_one hb f h

/-- A property of three listed elements holds for every member of the three-element list. -/
theorem forall_mem_three {α : Type} {p : α → Prop} {a b c : α} (ha : p a) (hb : p b)
    (hc : p c) : ∀ f ∈ [a, b, c], p f := by
  intro f hf
  rcases List.mem_cons.mp hf with h | h
  · rw [h]; exact ha
  · exact forall_mem_two hb hc f h

/-- A property of four listed elements holds for every member of the four-element list. -/
theorem forall_mem_four {α : Type} {p : α → Prop} {a b c d : α} (ha : p a) (hb : p b)
    (hc : p c) (hd : p d) : ∀ f ∈ [a, b, c, d], p f := by
  intro f hf
  rcases List.mem_cons.mp hf with h | h
  · rw [h]; exact ha
  · exact forall_mem_three hb hc hd f h

/-- **Budgeted schema application:** instantiate a fixed schema with at most three premises
(all available) by `listSubst fs`, at cost at most `4 * (K * M)` whenever the schema tree size is
at most `K` and every substituted formula has size at most `M`. -/
theorem QEFDerives.guardedSchema {Φ : PCNF} {avail : List PForm} {Ps : List PForm} {Q : PForm}
    (d : FDeriv [] (PForm.wrapImp Ps Q)) {K : Nat} (hd : d.treeSize ≤ K)
    (fs : List PForm) {M : Nat} (hM : 1 ≤ M) (hfs_sz : ∀ f ∈ fs, f.formSize ≤ M)
    (hfs_var : ∀ f ∈ fs, f.maxVarSucc ≤ pcnfVarBound Φ)
    (hprem : ∀ P ∈ Ps, P.subst (listSubst fs) ∈ avail) (hk : Ps.length + 1 ≤ 4) :
    QEFDerives Φ (pcnfVarBound Φ) [] avail (Q.subst (listSubst fs)) (4 * (K * M)) :=
  (QEFDerives.schemaApply d (listSubst fs) hM (listSubst_formSize_le hM hfs_sz)
    (listSubst_maxVarSucc_le hfs_var) hprem).mono (fun _ h => h)
    (Nat.mul_le_mul hk (Nat.mul_le_mul_right M hd))

/-- Shape of a valid step of the standard Hilbert Frege system `[K, S, DN, MP]`: a hypothesis,
an axiom instance, or modus ponens from two earlier lines. -/
inductive StdStepShape (hyps prev : List PForm) : PForm → Prop
  | hyp {ψ : PForm} (h : ψ ∈ hyps) : StdStepShape hyps prev ψ
  | axK (A B : PForm) : StdStepShape hyps prev (A.imp (B.imp A))
  | axS (A B C : PForm) :
      StdStepShape hyps prev ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axDN (A : PForm) : StdStepShape hyps prev (((A.imp PForm.bot).imp PForm.bot).imp A)
  | mp {A B : PForm} (h₁ : A.imp B ∈ prev) (h₂ : A ∈ prev) : StdStepShape hyps prev B

/-- Every locally valid `stdPFormRules` step has one of the five `StdStepShape`s. -/
theorem stdStepShape_of_isValid {hyps prev : List PForm} {s : GenFregeStep pformLang}
    (hv : s.isValid hyps stdPFormRules prev = true) :
    StdStepShape hyps prev (s.formula stdPFormRules) := by
  cases s with
  | hyp ψ =>
      have hdec : ∀ {p : Prop} {d : Decidable p}, @decide p d = true → p :=
        fun h => of_decide_eq_true h
      exact StdStepShape.hyp (hdec hv)
  | rule idx prems τ =>
      dsimp only [GenFregeStep.isValid] at hv
      split at hv
      next hlt =>
        match idx with
        | 0 => exact StdStepShape.axK (τ 0) (τ 1)
        | 1 => exact StdStepShape.axS (τ 0) (τ 1) (τ 2)
        | 2 => exact StdStepShape.axDN (τ 0)
        | 3 =>
            match prems, hv with
            | [i₁, i₂], hv =>
              simp only [stdPFormRules, List.getElem_cons_succ, List.getElem_cons_zero,
                List.length_cons, List.length_nil, List.zip, List.zipWith,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq] at hv
              obtain ⟨_, ⟨hi₁, hgd₁⟩, ⟨hi₂, hgd₂⟩⟩ := hv
              have hmem₁ : PForm.imp (τ 0) (τ 1) ∈ prev := by
                have hget : prev[i₁]'hi₁ = PForm.imp (τ 0) (τ 1) := by
                  have he : prev[i₁]? = some (prev[i₁]'hi₁) := List.getElem?_eq_getElem hi₁
                  have hgd : prev[i₁]?.getD PForm.bot = PForm.imp (τ 0) (τ 1) := by
                    simpa [List.getD_eq_getElem?_getD, pformLang, PForm.subst] using hgd₁
                  rw [he] at hgd; exact hgd
                rw [← hget]; exact List.getElem_mem hi₁
              have hmem₂ : (τ 0 : PForm) ∈ prev := by
                have hget : prev[i₂]'hi₂ = (τ 0 : PForm) := by
                  have he : prev[i₂]? = some (prev[i₂]'hi₂) := List.getElem?_eq_getElem hi₂
                  have hgd : prev[i₂]?.getD PForm.bot = (τ 0 : PForm) := by
                    simpa [List.getD_eq_getElem?_getD, pformLang, PForm.subst] using hgd₂
                  rw [he] at hgd; exact hgd
                rw [← hget]; exact List.getElem_mem hi₂
              exact StdStepShape.mp hmem₁ hmem₂
            | [], hv | [_], hv | _ :: _ :: _ :: _, hv =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              have hlen3 : (stdPFormRules[3]'hlt).premises.length = 2 := rfl
              have hl := hv.1
              rw [hlen3] at hl
              simp only [List.length_cons, List.length_nil] at hl
              omega
        | idx + 4 =>
            have hlen : stdPFormRules.length = 4 := rfl
            omega
      next => cases hv

/-- Every response equation of `formulaEqHyps Φ S` only mentions variables of `Φ`. -/
theorem formulaEqHyps_maxVarSucc_le {Φ : PCNF} (S : FormulaUnivStrategy Φ) :
    ∀ h ∈ formulaEqHyps Φ S, h.maxVarSucc ≤ pcnfVarBound Φ := by
  intro h hm
  obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hm
  have hu := mem_univVarsRev_iff.mp hu_mem
  have hu_lt : u < pcnfVarBound Φ :=
    lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu)
  have hr := S.resp_maxVarSucc_le hu
  simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, Nat.max_le]; omega

/-- **Guarded simulation of one classical Frege step:** if all earlier lines `p` are available in
guarded form `G → p[clamp]` together with all guarded response equations, then the guarded form
of the line derived by a valid standard Frege step is derivable in `Frege + ∀-red`. -/
theorem guardedShape_to_qefDerives {Φ : PCNF} (S : FormulaUnivStrategy Φ) (G : PForm)
    (hG_var : G.maxVarSucc ≤ pcnfVarBound Φ) {C : Nat} (hB : ForwardSchemaBound C)
    {avail prev : List PForm} {φ : PForm}
    (hshape : StdStepShape (formulaSubstHyps Φ S) prev φ)
    (heq_av : ∀ h ∈ formulaEqHyps Φ S, G.imp h ∈ avail)
    (hprev_av : ∀ p ∈ prev, G.imp (p.subst (clampSubst (pcnfVarBound Φ))) ∈ avail) :
    QEFDerives Φ (pcnfVarBound Φ) [] avail
      (G.imp (φ.subst (clampSubst (pcnfVarBound Φ))))
      (8 * (C * (G.formSize + PForm.listFormSize prev + φ.formSize))) := by
  have hC := hB.pos
  have hGpos := G.formSize_pos
  have h48 : ∀ X : Nat, 4 * X ≤ 8 * X := fun X => Nat.mul_le_mul_right X (by decide)
  cases hshape with
  | hyp h =>
      have hM : 1 ≤ G.formSize + PForm.listFormSize prev + φ.formSize := by omega
      have hXM := Nat.le_mul_of_pos_left (G.formSize + PForm.listFormSize prev + φ.formSize) hC
      rcases List.mem_append.mp h with heq | hmx
      · rw [subst_clampSubst_of_le (formulaEqHyps_maxVarSucc_le S φ heq)]
        exact (QEFDerives.of_avail (heq_av φ heq)).mono (fun _ h => h) (Nat.zero_le _)
      · have hvar : φ.maxVarSucc ≤ pcnfVarBound Φ := pcnfMatrixPForms_maxVarSucc_le Φ φ hmx
        rw [subst_clampSubst_of_le hvar]
        have h0 : QEFDerives Φ (pcnfVarBound Φ) [] avail φ φ.formSize :=
          QEFDerives.of_matrix hmx hvar
        have h1 : QEFDerives Φ (pcnfVarBound Φ) [] (φ :: avail) (G.imp φ)
            (4 * (C * (G.formSize + PForm.listFormSize prev + φ.formSize))) :=
          QEFDerives.guardedSchema (Ps := [PForm.var 1])
            (Q := (PForm.var 0).imp (PForm.var 1)) guardLiftSchema hB.lift [G, φ] hM
            (forall_mem_two (by omega) (by omega)) (forall_mem_two hG_var hvar)
            (fun P hP => by rw [List.mem_singleton.mp hP]; exact List.mem_cons_self)
            (by decide)
        refine (QEFDerives.chain h0 h1).mono (fun _ h => h) ?_
        omega
  | axK A B' =>
      have hA := formSize_subst_clampSubst_le (pcnfVarBound Φ) A
      have hB' := formSize_subst_clampSubst_le (pcnfVarBound Φ) B'
      have hφ : (A.imp (B'.imp A)).formSize = 1 + A.formSize + (1 + B'.formSize + A.formSize) :=
        rfl
      exact (QEFDerives.guardedSchema (Ps := [])
        (Q := (PForm.var 0).imp ((PForm.var 1).imp ((PForm.var 2).imp (PForm.var 1))))
        guardKSchema hB.axK
        [G, A.subst (clampSubst (pcnfVarBound Φ)), B'.subst (clampSubst (pcnfVarBound Φ))]
        (by omega) (forall_mem_three (by omega) (by omega) (by omega))
        (forall_mem_three hG_var (maxVarSucc_subst_clampSubst_le _ _)
          (maxVarSucc_subst_clampSubst_le _ _))
        (fun _ h => by cases h) (by decide)).mono (fun _ h => h) (h48 _)
  | axS A B' C' =>
      have hA := formSize_subst_clampSubst_le (pcnfVarBound Φ) A
      have hB' := formSize_subst_clampSubst_le (pcnfVarBound Φ) B'
      have hCC := formSize_subst_clampSubst_le (pcnfVarBound Φ) C'
      have hφ : ((A.imp (B'.imp C')).imp ((A.imp B').imp (A.imp C'))).formSize =
          1 + (1 + A.formSize + (1 + B'.formSize + C'.formSize)) +
            (1 + (1 + A.formSize + B'.formSize) + (1 + A.formSize + C'.formSize)) := rfl
      exact (QEFDerives.guardedSchema (Ps := [])
        (Q := (PForm.var 0).imp (((PForm.var 1).imp ((PForm.var 2).imp (PForm.var 3))).imp
          (((PForm.var 1).imp (PForm.var 2)).imp ((PForm.var 1).imp (PForm.var 3)))))
        guardSSchema hB.axS
        [G, A.subst (clampSubst (pcnfVarBound Φ)), B'.subst (clampSubst (pcnfVarBound Φ)),
          C'.subst (clampSubst (pcnfVarBound Φ))]
        (by omega) (forall_mem_four (by omega) (by omega) (by omega) (by omega))
        (forall_mem_four hG_var (maxVarSucc_subst_clampSubst_le _ _)
          (maxVarSucc_subst_clampSubst_le _ _) (maxVarSucc_subst_clampSubst_le _ _))
        (fun _ h => by cases h) (by decide)).mono (fun _ h => h) (h48 _)
  | axDN A =>
      have hA := formSize_subst_clampSubst_le (pcnfVarBound Φ) A
      have hφ : (((A.imp PForm.bot).imp PForm.bot).imp A).formSize =
          1 + (1 + (1 + A.formSize + 1) + 1) + A.formSize := rfl
      exact (QEFDerives.guardedSchema (Ps := [])
        (Q := (PForm.var 0).imp
          ((((PForm.var 1).imp PForm.bot).imp PForm.bot).imp (PForm.var 1)))
        guardDNSchema hB.axDN [G, A.subst (clampSubst (pcnfVarBound Φ))]
        (by omega) (forall_mem_two (by omega) (by omega))
        (forall_mem_two hG_var (maxVarSucc_subst_clampSubst_le _ _))
        (fun _ h => by cases h) (by decide)).mono (fun _ h => h) (h48 _)
  | @mp A _ h₁ h₂ =>
      have hA := formSize_subst_clampSubst_le (pcnfVarBound Φ) A
      have hφτ := formSize_subst_clampSubst_le (pcnfVarBound Φ) φ
      have hA_prev : A.formSize ≤ PForm.listFormSize prev := PForm.formSize_le_listFormSize h₂
      refine (QEFDerives.guardedSchema
        (Ps := [(PForm.var 0).imp ((PForm.var 1).imp (PForm.var 2)),
          (PForm.var 0).imp (PForm.var 1)])
        (Q := (PForm.var 0).imp (PForm.var 2))
        guardMPSchema hB.mp
        [G, A.subst (clampSubst (pcnfVarBound Φ)), φ.subst (clampSubst (pcnfVarBound Φ))]
        (by omega) (forall_mem_three (by omega) (by omega) (by omega))
        (forall_mem_three hG_var (maxVarSucc_subst_clampSubst_le _ _)
          (maxVarSucc_subst_clampSubst_le _ _))
        (fun P hP => ?_) (by decide)).mono (fun _ h => h) (h48 _)
      rcases List.mem_cons.mp hP with h | h
      · rw [h]; exact hprev_av _ h₁
      · rw [List.mem_singleton.mp h]; exact hprev_av _ h₂

/-- Total size of a list of formulas with a head element. -/
theorem listFormSize_cons (x : PForm) (xs : List PForm) :
    PForm.listFormSize (x :: xs) = x.formSize + PForm.listFormSize xs := rfl

/-- Total size of a list of formulas with one element appended. -/
theorem listFormSize_snoc (xs : List PForm) (x : PForm) :
    PForm.listFormSize (xs ++ [x]) = PForm.listFormSize xs + x.formSize := by
  rw [PForm.listFormSize_append, listFormSize_cons]
  exact congrArg (PForm.listFormSize xs + ·) (Nat.add_zero x.formSize)

/-- Cost bookkeeping for one more simulated step: `8Ka + n(8Kb) ≤ (n + 1)(8Kb)` when `a ≤ b`. -/
theorem step_cost_le {n K a b : Nat} (h : a ≤ b) :
    8 * (K * a) + n * (8 * (K * b)) ≤ (n + 1) * (8 * (K * b)) := by
  have h1 := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left K h)
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **Guarded simulation of a classical Frege derivation:** every line `φ` of a valid standard
Frege step list over `formulaSubstHyps Φ S` is derivable in guarded form `G → φ[clamp]` inside
`Frege + ∀-red`, at cost linear in the number of steps times the guard and total line size. -/
theorem guardedFregeSteps_to_qefDerives {Φ : PCNF} (S : FormulaUnivStrategy Φ) (G : PForm)
    (hG_var : G.maxVarSucc ≤ pcnfVarBound Φ) {C : Nat} (hB : ForwardSchemaBound C) :
    ∀ (steps : List (GenFregeStep pformLang)) (prev avail : List PForm),
      genFregeStepsValid (formulaSubstHyps Φ S) stdPFormRules prev steps = true →
      (∀ h ∈ formulaEqHyps Φ S, G.imp h ∈ avail) →
      (∀ p ∈ prev, G.imp (p.subst (clampSubst (pcnfVarBound Φ))) ∈ avail) →
      ∀ φ ∈ genFregeRun stdPFormRules prev steps,
        QEFDerives Φ (pcnfVarBound Φ) [] avail
          (G.imp (φ.subst (clampSubst (pcnfVarBound Φ))))
          (steps.length * (8 * (C * (G.formSize + PForm.listFormSize prev +
            PForm.listFormSize (steps.map (GenFregeStep.formula stdPFormRules))))))
  | [], prev, avail, _, _, hprev, φ, hφ =>
      (QEFDerives.of_avail (hprev φ hφ)).mono (fun _ h => h) (Nat.zero_le _)
  | s :: ss, prev, avail, hv, heq, hprev, φ, hφ => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      have h1 := guardedShape_to_qefDerives S G hG_var hB (stdStepShape_of_isValid hv.1) heq
        hprev
      have h2 := guardedFregeSteps_to_qefDerives S G hG_var hB ss
        (prev ++ ([s.formula stdPFormRules] : List PForm))
        (G.imp ((s.formula stdPFormRules).subst (clampSubst (pcnfVarBound Φ))) :: avail) hv.2
        (fun h hh => List.mem_cons_of_mem _ (heq h hh))
        (fun p hp => by
          rcases List.mem_append.mp hp with h | h
          · exact List.mem_cons_of_mem _ (hprev p h)
          · rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
        φ hφ
      have hT2 : G.formSize + PForm.listFormSize (prev ++ ([s.formula stdPFormRules] : List PForm)) +
          PForm.listFormSize (ss.map (GenFregeStep.formula stdPFormRules)) =
          G.formSize + PForm.listFormSize prev +
            PForm.listFormSize ((s :: ss).map (GenFregeStep.formula stdPFormRules)) := by
        have e1 := listFormSize_snoc prev (s.formula stdPFormRules)
        have e2 : PForm.listFormSize ((s :: ss).map (GenFregeStep.formula stdPFormRules)) =
            (s.formula stdPFormRules).formSize +
              PForm.listFormSize (ss.map (GenFregeStep.formula stdPFormRules)) := rfl
        omega
      rw [hT2] at h2
      have hT1 : G.formSize + PForm.listFormSize prev + (s.formula stdPFormRules).formSize ≤
          G.formSize + PForm.listFormSize prev +
            PForm.listFormSize ((s :: ss).map (GenFregeStep.formula stdPFormRules)) := by
        have e2 : PForm.listFormSize ((s :: ss).map (GenFregeStep.formula stdPFormRules)) =
            (s.formula stdPFormRules).formSize +
              PForm.listFormSize (ss.map (GenFregeStep.formula stdPFormRules)) := rfl
        omega
      exact (QEFDerives.chain h1 h2).mono (fun _ h => h) (step_cost_le hT1)

/-- The full strategy guard of `S`: the conjunction of all response equations of `Φ`. -/
def FormulaUnivStrategy.guard {Φ : PCNF} (S : FormulaUnivStrategy Φ) : PForm :=
  strategyGuard S.resp (univVarsRev Φ)

/-- **Projecting the guard:** from the available line `G → guard us`, all guarded response
equations `G → (u ↔ resp u)` for `u ∈ us` are derivable at cost linear in `|us|`. -/
theorem qef_guard_projections {Φ : PCNF} (resp : Nat → PForm) (G : PForm) {M : Nat}
    (hGM : G.formSize ≤ M) (hG_var : G.maxVarSucc ≤ pcnfVarBound Φ) {C : Nat}
    (hB : ForwardSchemaBound C) :
    ∀ (us : List Nat) (avail : List PForm),
      (∀ u ∈ us, u < pcnfVarBound Φ ∧ (resp u).maxVarSucc ≤ pcnfVarBound Φ) →
      (strategyGuard resp us).formSize ≤ M →
      G.imp (strategyGuard resp us) ∈ avail →
      QEFDerivesAll Φ (pcnfVarBound Φ) [] avail
        (us.map fun u => G.imp ((PForm.var u).iff (resp u)))
        (us.length * (8 * (C * M)))
  | [], avail, _, _, _ => by
      simpa using (QEFDerivesAll.nil (Φ := Φ) (base := pcnfVarBound Φ) (defs := [])
        (avail := avail))
  | u :: rest, avail, hvars, hsz, hin => by
      have hM : 1 ≤ M := Nat.le_trans G.formSize_pos hGM
      have hsz' := hsz
      simp only [strategyGuard, PForm.formSize_and] at hsz'
      have hR_sz : (strategyGuard resp rest).formSize ≤ M := by omega
      have hE_sz : ((PForm.var u).iff (resp u)).formSize ≤ M := by omega
      obtain ⟨hu_lt, hr_var⟩ := hvars u List.mem_cons_self
      have hR_var : (strategyGuard resp rest).maxVarSucc ≤ pcnfVarBound Φ :=
        strategyGuard_maxVarSucc_le rest (fun u' hu' => hvars u' (List.mem_cons_of_mem _ hu'))
      have hE_var : ((PForm.var u).iff (resp u)).maxVarSucc ≤ pcnfVarBound Φ := by
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, Nat.max_le]; omega
      have h₁ : QEFDerives Φ (pcnfVarBound Φ) [] avail
          (G.imp ((PForm.var u).iff (resp u))) (4 * (C * M)) :=
        QEFDerives.guardedSchema
          (Ps := [(PForm.var 0).imp ((PForm.var 1).and (PForm.var 2))])
          (Q := (PForm.var 0).imp (PForm.var 2)) guardProjRSchema hB.projR
          [G, strategyGuard resp rest, (PForm.var u).iff (resp u)] hM
          (forall_mem_three hGM hR_sz hE_sz) (forall_mem_three hG_var hR_var hE_var)
          (fun P hP => by rw [List.mem_singleton.mp hP]; exact hin) (by decide)
      have h₂ : QEFDerives Φ (pcnfVarBound Φ) []
          (G.imp ((PForm.var u).iff (resp u)) :: avail)
          (G.imp (strategyGuard resp rest)) (4 * (C * M)) :=
        QEFDerives.guardedSchema
          (Ps := [(PForm.var 0).imp ((PForm.var 1).and (PForm.var 2))])
          (Q := (PForm.var 0).imp (PForm.var 1)) guardProjLSchema hB.projL
          [G, strategyGuard resp rest, (PForm.var u).iff (resp u)] hM
          (forall_mem_three hGM hR_sz hE_sz) (forall_mem_three hG_var hR_var hE_var)
          (fun P hP => by
            rw [List.mem_singleton.mp hP]; exact List.mem_cons_of_mem _ hin) (by decide)
      have ih := qef_guard_projections resp G hGM hG_var hB rest
        (G.imp (strategyGuard resp rest) :: G.imp ((PForm.var u).iff (resp u)) :: avail)
        (fun u' hu' => hvars u' (List.mem_cons_of_mem _ hu')) hR_sz List.mem_cons_self
      have h₃ : QEFDerivesAll Φ (pcnfVarBound Φ) []
          (G.imp ((PForm.var u).iff (resp u)) :: avail)
          (rest.map fun u => G.imp ((PForm.var u).iff (resp u)))
          (4 * (C * M) + rest.length * (8 * (C * M))) :=
        (QEFDerivesAll.cons h₂ ih).mono (fun _ h => h)
          (fun t ht => List.mem_cons_of_mem _ ht) (Nat.le_refl _)
      refine (QEFDerivesAll.cons h₁ h₃).mono (fun _ h => h) (fun t ht => ht) ?_
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Universal reduction of the innermost response equation: substituting a Boolean constant for
`u` in `¬(R ∧ (u ↔ r))` only touches the variable `u` itself when `u` occurs in neither `R`
nor `r`. -/
theorem pformSubstBool_guard_neg {u : Nat} (b : Bool) {R r : PForm}
    (hR : R.occursIn u = false) (hr : r.occursIn u = false) :
    pformSubstBool u b ((R.and ((PForm.var u).iff r)).neg) =
      (R.and ((if b then PForm.top else PForm.bot).iff r)).neg := by
  have hR' := PForm.subst_single_unused (if b then PForm.top else PForm.bot) hR
  have hr' := PForm.subst_single_unused (if b then PForm.top else PForm.bot) hr
  simp only [pformSubstBool, PForm.and, PForm.iff, PForm.neg, PForm.subst, eq_self, ↓reduceIte,
    hR', hr']

/-- **One peeling round:** from `¬(R ∧ (u ↔ r))`, where every variable of `R` and `r` is
quantified strictly left of the universal variable `u`, two `∀-red` steps on `u` and one schema
application derive `¬R`. -/
theorem qef_peel_step {Φ : PCNF} {avail : List PForm} {u : Nat} {R r : PForm} {M C : Nat}
    (hB : ForwardSchemaBound C)
    (hu : quantOf Φ.qprefix u = some .univ)
    (hR : ∀ v, R.occursIn v = true → levelOf Φ.qprefix v < levelOf Φ.qprefix u)
    (hr : ∀ v, r.occursIn v = true → levelOf Φ.qprefix v < levelOf Φ.qprefix u)
    (hsz : (R.and ((PForm.var u).iff r)).formSize ≤ M)
    (hin : (R.and ((PForm.var u).iff r)).neg ∈ avail) :
    QEFDerives Φ (pcnfVarBound Φ) [] avail R.neg (24 * (C * M)) := by
  have hC := hB.pos
  have hu_len : levelOf Φ.qprefix u < Φ.qprefix.length :=
    levelOf_lt_length_iff_mem_vars.mpr (mem_vars_of_quantOf_eq_some hu)
  have hlt_bound : ∀ v, levelOf Φ.qprefix v < levelOf Φ.qprefix u → v < pcnfVarBound Φ :=
    fun v hv => lt_pcnfVarBound_of_mem_prefixVars
      (levelOf_lt_length_iff_mem_vars.mp (by omega))
  have hR_noocc : R.occursIn u = false := by
    cases h : R.occursIn u with
    | false => rfl
    | true => exact absurd (hR u h) (Nat.lt_irrefl _)
  have hr_noocc : r.occursIn u = false := by
    cases h : r.occursIn u with
    | false => rfl
    | true => exact absurd (hr u h) (Nat.lt_irrefl _)
  have hR_var : R.maxVarSucc ≤ pcnfVarBound Φ :=
    PForm.maxVarSucc_le_of_all_lt (fun v hv => hlt_bound v (hR v hv))
  have hr_var : r.maxVarSucc ≤ pcnfVarBound Φ :=
    PForm.maxVarSucc_le_of_all_lt (fun v hv => hlt_bound v (hr v hv))
  have hsz' := hsz
  simp only [PForm.formSize_and, PForm.formSize_iff, PForm.formSize] at hsz'
  have hM : 1 ≤ M := by omega
  have hall : pformVarsAllowed u (extDepLevel Φ (pcnfVarBound Φ) []) (levelOf Φ.qprefix u)
      ((R.and ((PForm.var u).iff r)).neg) = true := by
    rw [pformVarsAllowed_iff]
    intro v hv
    by_cases hvu : v = u
    · exact Or.inl hvu
    · right
      have hsplit : R.occursIn v = true ∨ v = u ∨ r.occursIn v = true := by
        simp only [PForm.and, PForm.iff, PForm.neg, PForm.occursIn, Bool.or_eq_true,
          Bool.or_false, decide_eq_true_eq] at hv
        tauto
      have hv_lev : levelOf Φ.qprefix v < levelOf Φ.qprefix u := by
        rcases hsplit with h | h | h
        · exact hR v h
        · exact absurd h hvu
        · exact hr v h
      rw [extDepLevel_lt_base Φ _ [] (hlt_bound v hv_lev)]
      omega
  have hred : ∀ b : Bool, QEFDerives Φ (pcnfVarBound Φ) [] avail
      ((R.and ((if b then PForm.top else PForm.bot).iff r)).neg) (M + 6) := by
    intro b
    have h := QEFDerives.univRed (Φ := Φ) (base := pcnfVarBound Φ) (defs := [])
      (avail := avail) u b hu hall (QEFDerives.of_avail hin)
    rw [pformSubstBool_guard_neg b hR_noocc hr_noocc] at h
    refine h.mono (fun _ h => h) ?_
    cases b <;>
      simp only [PForm.formSize_neg, PForm.formSize_and, PForm.formSize_iff, PForm.formSize_top,
        PForm.formSize, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hF : QEFDerives Φ (pcnfVarBound Φ) [] avail ((R.and (PForm.bot.iff r)).neg) (M + 6) :=
    hred false
  have hT : QEFDerives Φ (pcnfVarBound Φ) [] ((R.and (PForm.bot.iff r)).neg :: avail)
      ((R.and (PForm.top.iff r)).neg) (M + 6) :=
    (hred true).mono (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_refl _)
  have hsch : QEFDerives Φ (pcnfVarBound Φ) []
      ((R.and (PForm.top.iff r)).neg :: (R.and (PForm.bot.iff r)).neg :: avail) R.neg
      (4 * (C * M)) :=
    QEFDerives.guardedSchema
      (Ps := [((PForm.var 0).and (PForm.bot.iff (PForm.var 1))).neg,
        ((PForm.var 0).and (PForm.top.iff (PForm.var 1))).neg])
      (Q := (PForm.var 0).neg) guardPeelSchema hB.peel [R, r] hM
      (forall_mem_two (by omega) (by omega)) (forall_mem_two hR_var hr_var)
      (fun P hP => by
        rcases List.mem_cons.mp hP with h | h
        · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (by decide)
  refine (QEFDerives.chain hF (QEFDerives.chain hT hsch)).mono (fun _ h => h) ?_
  have h2 := Nat.le_mul_of_pos_left M hC
  omega

/-- **Peeling the whole guard:** from `¬ guard us`, where `us` lists universal variables in
strictly decreasing quantifier level, `⊥` is derivable in `Frege + ∀-red` by peeling one response
equation per round with two `∀-red` steps. -/
theorem qef_peel_guard {Φ : PCNF} (S : FormulaUnivStrategy Φ) {M C : Nat}
    (hB : ForwardSchemaBound C) :
    ∀ (us : List Nat) (avail : List PForm),
      us.Pairwise (fun a b => levelOf Φ.qprefix b < levelOf Φ.qprefix a) →
      (∀ u ∈ us, quantOf Φ.qprefix u = some .univ) →
      (strategyGuard S.resp us).formSize ≤ M →
      (strategyGuard S.resp us).neg ∈ avail →
      QEFDerives Φ (pcnfVarBound Φ) [] avail PForm.bot
        ((us.length + 1) * (24 * (C * M)))
  | [], avail, _, _, hsz, hin => by
      have hM : 1 ≤ M := Nat.le_trans (PForm.formSize_pos _) hsz
      have h := QEFDerives.guardedSchema (Φ := Φ) (avail := avail) (Ps := [PForm.top.neg])
        (Q := PForm.bot) guardTopSchema hB.top [] hM (fun _ h => by cases h)
        (fun _ h => by cases h)
        (fun P hP => by rw [List.mem_singleton.mp hP]; exact hin) (by decide)
      refine h.mono (fun _ h => h) ?_
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega
  | u :: rest, avail, hpw, huniv, hsz, hin => by
      obtain ⟨hlt_rest, hpw'⟩ := List.pairwise_cons.mp hpw
      have hu := huniv u List.mem_cons_self
      have hRocc : ∀ v, (strategyGuard S.resp rest).occursIn v = true →
          levelOf Φ.qprefix v < levelOf Φ.qprefix u := by
        intro v hv
        obtain ⟨u', hu', hor⟩ := occursIn_strategyGuard rest hv
        have hlev := hlt_rest u' hu'
        rcases hor with heq | hocc
        · rw [heq]; exact hlev
        · have := S.resp_causal u' (huniv u' (List.mem_cons_of_mem _ hu')) v hocc
          omega
      have hstep := qef_peel_step (avail := avail) (M := M) hB hu hRocc (S.resp_causal u hu)
        hsz hin
      have hsz_rest : (strategyGuard S.resp rest).formSize ≤ M := by
        have hsz' := hsz
        simp only [strategyGuard, PForm.formSize_and] at hsz'
        omega
      have ih := qef_peel_guard S hB rest ((strategyGuard S.resp rest).neg :: avail) hpw'
        (fun u' hu' => huniv u' (List.mem_cons_of_mem _ hu')) hsz_rest List.mem_cons_self
      refine (QEFDerives.chain hstep ih).mono (fun _ h => h) ?_
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Product bound used to assemble the quadratic cost:
`a ≤ ka·N` and `b ≤ kb·N` give `a·(k·(C·b)) ≤ (ka·k·kb)·(C·(N·N))`. -/
theorem mul_mul_bound {a b C N ka kb k : Nat} (ha : a ≤ ka * N) (hb : b ≤ kb * N) :
    a * (k * (C * b)) ≤ (ka * k * kb) * (C * (N * N)) :=
  calc a * (k * (C * b)) ≤ (ka * N) * (k * (C * (kb * N))) :=
        Nat.mul_le_mul ha (Nat.mul_le_mul_left k (Nat.mul_le_mul_left C hb))
    _ = (ka * k * kb) * (C * (N * N)) := by ring

/-- The last line of a classical Frege refutation is `⊥` and occurs among its derived lines. -/
theorem bot_mem_genFregeRun {hyps : List PForm}
    (π_f : GenFregeDeriv stdPFormRules hyps PForm.bot) :
    PForm.bot ∈ genFregeRun stdPFormRules [] π_f.steps := by
  have hlen : (genFregeRun stdPFormRules [] π_f.steps).length = π_f.steps.length := by
    rw [genFregeRun_length]; simp
  have hpos : 0 < π_f.steps.length := List.length_pos_of_ne_nil π_f.nonempty
  have hlast := π_f.last_eq
  obtain ⟨L, hL⟩ : ∃ L : List pformLang.Form, L = genFregeRun stdPFormRules [] π_f.steps :=
    ⟨_, rfl⟩
  rw [← hL] at hlast hlen ⊢
  have hidx : π_f.steps.length - 1 < L.length := by omega
  have hbot : PForm.bot = L[π_f.steps.length - 1]'hidx := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] at hlast
    exact hlast.symm
  rw [hbot]; exact List.getElem_mem hidx

/-- `proofSize` of a classical Frege derivation is the total formula size of its step list. -/
theorem genFregeDeriv_proofSize_eq {hyps : List PForm} {goal : PForm}
    (π_f : GenFregeDeriv stdPFormRules hyps goal) :
    π_f.proofSize =
      PForm.listFormSize (π_f.steps.map (GenFregeStep.formula stdPFormRules)) := by
  dsimp only [GenFregeDeriv.proofSize]
  rw [PNP.QBFFregeReverseTransfer.genFregeRun_nil_eq_map_local]
  rfl

/-- Forward construction for an arbitrary schema budget `C` (see
`qfrege_from_formula_strategy_and_frege`). -/
theorem qfrege_from_formula_strategy_and_frege_aux {Φ : PCNF} (S : FormulaUnivStrategy Φ)
    (π_f : GenFregeDeriv stdPFormRules (formulaSubstHyps Φ S) PForm.bot) {C : Nat}
    (hB : ForwardSchemaBound C) :
    ∃ π : QFregeProof Φ,
      π.proofSize ≤ 1000 * C * (Φ.qprefix.length + S.size + π_f.proofSize + 2) ^ 2 := by
  have hC := hB.pos
  have hus_univ : ∀ u ∈ univVarsRev Φ, quantOf Φ.qprefix u = some .univ :=
    fun u hu => mem_univVarsRev_iff.mp hu
  have hus_vars : ∀ u ∈ univVarsRev Φ,
      u < pcnfVarBound Φ ∧ (S.resp u).maxVarSucc ≤ pcnfVarBound Φ := fun u hu =>
    ⟨lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some (hus_univ u hu)),
      S.resp_maxVarSucc_le (hus_univ u hu)⟩
  have hG_var : S.guard.maxVarSucc ≤ pcnfVarBound Φ :=
    strategyGuard_maxVarSucc_le (univVarsRev Φ) hus_vars
  have hG_sz : S.guard.formSize = 3 + 14 * (univVarsRev Φ).length + 2 * S.size :=
    strategyGuard_formSize S.resp (univVarsRev Φ)
  have hGpos := S.guard.formSize_pos
  -- Step 1: `G → G`.
  have h_id : QEFDerives Φ (pcnfVarBound Φ) [] [] (S.guard.imp S.guard)
      (4 * (C * S.guard.formSize)) :=
    QEFDerives.guardedSchema (Ps := []) (Q := (PForm.var 0).imp (PForm.var 0)) guardIdSchema
      hB.id [S.guard] hGpos (forall_mem_one (Nat.le_refl _)) (forall_mem_one hG_var)
      (fun _ h => by cases h) (by decide)
  -- Step 2: all guarded response equations.
  have h_proj : QEFDerivesAll Φ (pcnfVarBound Φ) [] [S.guard.imp S.guard]
      ((univVarsRev Φ).map fun u => S.guard.imp ((PForm.var u).iff (S.resp u)))
      ((univVarsRev Φ).length * (8 * (C * S.guard.formSize))) :=
    qef_guard_projections S.resp S.guard (Nat.le_refl _) hG_var hB (univVarsRev Φ) _ hus_vars
      (Nat.le_refl _) List.mem_cons_self
  -- Step 3: guarded simulation of the classical Frege refutation.
  have h_sim := guardedFregeSteps_to_qefDerives S S.guard hG_var hB π_f.steps []
    (((univVarsRev Φ).map fun u => S.guard.imp ((PForm.var u).iff (S.resp u))) ++
      [S.guard.imp S.guard])
    π_f.valid
    (fun h hh => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hh
      exact List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
    (fun _ h => by cases h) PForm.bot (bot_mem_genFregeRun π_f)
  -- Step 4: peel all response equations by `∀-red`.
  have h_peel := qef_peel_guard S (M := S.guard.formSize) hB (univVarsRev Φ)
    (S.guard.neg :: (((univVarsRev Φ).map fun u => S.guard.imp ((PForm.var u).iff (S.resp u))) ++
      [S.guard.imp S.guard]))
    (univVarsRev_pairwise Φ) hus_univ (Nat.le_refl _) List.mem_cons_self
  have h_all := QEFDerives.chain h_id (QEFDerivesAll.chain h_proj (QEFDerives.chain h_sim h_peel))
  obtain ⟨π, hπ⟩ := exists_qFregeProof_of_qefDerives_bot h_all
  refine ⟨π, Nat.le_trans hπ ?_⟩
  -- Quadratic cost assembly.
  have hm_le := univVarsRev_length_le Φ
  have hL_le : π_f.steps.length ≤ π_f.proofSize := π_f.proofLines_le_proofSize
  have hP_eq := genFregeDeriv_proofSize_eq π_f
  have hnil : PForm.listFormSize ([] : List PForm) = 0 := rfl
  obtain ⟨N, hN⟩ : ∃ N, N = Φ.qprefix.length + S.size + π_f.proofSize + 2 := ⟨_, rfl⟩
  rw [← hN]
  have hT1 := mul_mul_bound (a := 1) (b := S.guard.formSize) (C := C) (N := N)
    (ka := 1) (kb := 14) (k := 4) (by omega) (by omega)
  have hT2 := mul_mul_bound (a := (univVarsRev Φ).length) (b := S.guard.formSize)
    (C := C) (N := N) (ka := 1) (kb := 14) (k := 8) (by omega) (by omega)
  have hT3 := mul_mul_bound (a := π_f.steps.length)
    (b := S.guard.formSize + PForm.listFormSize ([] : List PForm) +
      PForm.listFormSize (π_f.steps.map (GenFregeStep.formula stdPFormRules)))
    (C := C) (N := N) (ka := 1) (kb := 15) (k := 8) (by omega) (by omega)
  have hT4 := mul_mul_bound (a := (univVarsRev Φ).length + 1) (b := S.guard.formSize)
    (C := C) (N := N) (ka := 1) (kb := 14) (k := 24) (by omega) (by omega)
  have hX1 : 1 ≤ C * (N * N) := Nat.mul_pos hC (Nat.mul_pos (by omega) (by omega))
  have hgoal : 1000 * C * N ^ 2 = 1000 * (C * (N * N)) := by ring
  rw [hgoal]
  omega

/-- **Formula strategy + classical Frege ⇒ `Frege + ∀-red` (extension-free forward direction):**
given *any* formula strategy `S : FormulaUnivStrategy Φ` and *any* classical Frege refutation
`π_f` of `formulaSubstHyps Φ S` (a Frege proof of `¬ Matrix(Φ)[u ↦ S]`), there is a
`QFregeProof Φ` of size quadratic in `|Φ.qprefix| + S.size + π_f.proofSize`. No extension
variables are introduced: the strategy formulas are substituted directly into the guard. -/
theorem qfrege_from_formula_strategy_and_frege {Φ : PCNF} (S : FormulaUnivStrategy Φ)
    (π_f : GenFregeDeriv stdPFormRules (formulaSubstHyps Φ S) PForm.bot) :
    ∃ π : QFregeProof Φ,
      π.proofSize ≤ 1000 * forwardSchemaConst *
        (Φ.qprefix.length + S.size + π_f.proofSize + 2) ^ 2 :=
  qfrege_from_formula_strategy_and_frege_aux S π_f forwardSchemaBound_const

end PNP.FregeAndEFForallRedCore

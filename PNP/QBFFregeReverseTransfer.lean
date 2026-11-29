import PNP.QBFFregeCircuitStrategy

/-!
# Reverse Propositional Transfer for `EF + ∀-red` via Priority-MUX Simulation

This module proves **Theorem 3 (Direction 2B)** of the Beyersdorff–Bonacina–Chew–Janjic
(*ITCS 2016* / *JACM 2019*, `ECCC TR16-005` & `TR16-048`) transfer dichotomy: given *any*
`π : QEFProof Φ` refutation and its extracted linear-size pure Boolean circuit strategy
`S := extractQEFCircuitStrategy π`, the Tseitin-substituted propositional CNF
`strategySubstHyps Φ S` admits an explicit polynomial-size propositional Extended Frege
refutation `π_ef : PEFDeriv (strategySubstHyps Φ S) PForm.bot` of size
`O((|Φ.qprefix| + |π| + 2)^3)`.

## Proof Architecture
1. **`shiftVarMap` & Extension Remapping:** Shifts `π`'s extension variables above
   `S.varCount + S.gates.length` with zero formula-size overhead.
2. **`GFDerives` Combinator Library & 26 Constant-Size Transfer Schemas:** Computable
   Hilbert proof-extension combinators and a uniform bound `transferSchemaConst` over
   26 fixed propositional schemas (`≤ 3` variables each).
3. **Priority-MUX Simulation (`gf_compilePFormPure`, `gf_compileUnivRedMux_freeze`,
   `gf_compileUnivRedMux_step_at`):** Derives wire-formula equivalences for every gate of
   `S`, proves priority-MUX freeze under `¬alive`, and simulates every `∀-red` step of `π`
   by contradiction inside propositional `EF`.
4. **Main Theorem (`qef_to_strategy_pefDeriv`):** Walks `compileExtsAtLevel` +
   `compileQEFPrefix` to establish all wire equivalences and replays `π.steps` into a
   polynomial-size `PEFDeriv (strategySubstHyps Φ S) PForm.bot`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QBFFregeReverseTransfer

open PNP.OracleCircuit
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.TC0Frege
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeParitySeparation
open PNP.QBFFregeAC0Compile
open PNP.QBFFregeCircuitStrategy

/-! ## Section 1: Variable-Shifting Substitution & Extension Remapping -/

/-- Every extension axiom in `pefExtHyps base ds` has variables bounded by `base + ds.length`. -/
theorem pefExtHyps_maxVarSucc_le (base : Nat) (ds : List PForm)
    (hval : pefExtValid base ds) :
    ∀ h ∈ pefExtHyps base ds, h.maxVarSucc ≤ base + ds.length := by
  induction ds generalizing base with
  | nil => intro _ h; cases h
  | cons D rest ih =>
      obtain ⟨hD, hrest⟩ := hval
      intro h hm
      simp only [pefExtHyps, List.mem_cons] at hm
      rcases hm with rfl | htail
      · simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, Nat.max_le, List.length_cons]
        omega
      · have h1 := ih (base + 1) hrest h htail
        simp only [List.length_cons]; omega

/-- Running `genFregeRun` from an empty history equals mapping `GenFregeStep.formula`. -/
theorem genFregeRun_nil_eq_map_local {L : FormulaLang} (rules : List (GenFregeRule L))
    (ss : List (GenFregeStep L)) :
    genFregeRun rules [] ss = ss.map (GenFregeStep.formula rules) := by
  suffices haux : ∀ (acc : List L.Form) (l : List (GenFregeStep L)),
      genFregeRun rules acc l = acc ++ l.map (GenFregeStep.formula rules) by
    simpa only [List.nil_append] using haux [] ss
  intro acc l; induction l generalizing acc with
  | nil => exact (List.append_nil acc).symm
  | cons s ss ih =>
      simp only [genFregeRun, List.map_cons, ih, List.append_assoc, List.singleton_append]

/-- Variable-remapping substitution preserving `< keepBound`, clamping `[keepBound, oldBase)` to
`⊥`, and shifting `oldBase + j ↦ newBase + j` with zero `formSize` blowup. -/
def shiftVarMap (keepBound oldBase newBase : Nat) (v : Nat) : PForm :=
  if v < keepBound then PForm.var v
  else if v < oldBase then PForm.bot
  else PForm.var (newBase + (v - oldBase))

/-- Substituting `shiftVarMap` preserves `PForm.formSize` exactly. -/
theorem formSize_subst_shiftVarMap (keepBound oldBase newBase : Nat) (φ : PForm) :
    (φ.subst (shiftVarMap keepBound oldBase newBase)).formSize = φ.formSize := by
  induction φ with
  | var v =>
      dsimp only [PForm.subst, shiftVarMap]
      split
      · rfl
      · split <;> rfl
  | bot => rfl
  | imp α β ih₁ ih₂ => simp only [PForm.subst, PForm.formSize, ih₁, ih₂]

/-- `shiftVarMap` acts as the identity on formulas with `maxVarSucc ≤ keepBound`. -/
theorem subst_shiftVarMap_of_le (keepBound oldBase newBase : Nat) {φ : PForm}
    (h : φ.maxVarSucc ≤ keepBound) :
    φ.subst (shiftVarMap keepBound oldBase newBase) = φ := by
  induction φ with
  | var v =>
      simp only [PForm.maxVarSucc] at h
      simp only [PForm.subst, shiftVarMap, show v < keepBound by omega, ↓reduceIte]
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [PForm.maxVarSucc, Nat.max_le] at h
      simp only [PForm.subst, ih₁ h.1, ih₂ h.2]

/-- `shiftVarMap` maps formulas bounded by `oldBase + j` into `newBase + j`. -/
theorem maxVarSucc_subst_shiftVarMap_le {keepBound oldBase newBase j : Nat}
    (hk : keepBound ≤ newBase) {φ : PForm} (h : φ.maxVarSucc ≤ oldBase + j) :
    (φ.subst (shiftVarMap keepBound oldBase newBase)).maxVarSucc ≤ newBase + j := by
  induction φ with
  | var v =>
      simp only [PForm.maxVarSucc] at h
      dsimp only [PForm.subst, shiftVarMap]
      split
      · simp only [PForm.maxVarSucc]; omega
      · split
        · simp only [PForm.maxVarSucc]; omega
        · simp only [PForm.maxVarSucc]; omega
  | bot => simp only [PForm.subst, PForm.maxVarSucc]; omega
  | imp α β ih₁ ih₂ =>
      simp only [PForm.subst, PForm.maxVarSucc, Nat.max_le] at h ⊢
      exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- `shiftVarMap` preserves acyclic `pefExtValid` when `keepBound ≤ newBase`. -/
theorem pefExtValid_map_shiftVarMap {keepBound oldBase newBase : Nat}
    (hk : keepBound ≤ newBase) :
    ∀ (k : Nat) (ds : List PForm),
      pefExtValid (oldBase + k) ds →
      pefExtValid (newBase + k) (ds.map (PForm.subst (shiftVarMap keepBound oldBase newBase)))
  | _, [], _ => trivial
  | k, D :: rest, ⟨hD, hrest⟩ => by
      refine ⟨maxVarSucc_subst_shiftVarMap_le hk hD, ?_⟩
      have ih := pefExtValid_map_shiftVarMap hk (k + 1) rest (by simpa only [Nat.add_assoc] using hrest)
      simpa only [Nat.add_assoc] using ih

/-- `shiftVarMap` maps `pefExtHyps (oldBase + k) ds` into `pefExtHyps (newBase + k)`. -/
theorem mem_pefExtHyps_map_shiftVarMap {keepBound oldBase newBase : Nat}
    (hk : keepBound ≤ oldBase) :
    ∀ (k : Nat) (ds : List PForm) (h : PForm),
      h ∈ pefExtHyps (oldBase + k) ds →
      h.subst (shiftVarMap keepBound oldBase newBase) ∈
        pefExtHyps (newBase + k) (ds.map (PForm.subst (shiftVarMap keepBound oldBase newBase)))
  | _, [], _, hm => by cases hm
  | k, D :: rest, h, hm => by
      simp only [pefExtHyps, List.map_cons, List.mem_cons] at hm ⊢
      rcases hm with rfl | hrest
      · left
        have hge1 : ¬ (oldBase + k < keepBound) := by omega
        have hge2 : ¬ (oldBase + k < oldBase) := by omega
        have hsub : oldBase + k - oldBase = k := by omega
        change (((PForm.var (oldBase + k)).subst (shiftVarMap keepBound oldBase newBase)).iff
          (D.subst (shiftVarMap keepBound oldBase newBase))) = _
        simp only [PForm.subst, shiftVarMap, hge1, hge2, hsub, ↓reduceIte]
      · right
        have ih := mem_pefExtHyps_map_shiftVarMap (newBase := newBase) hk (k + 1) rest h
          (by simpa only [Nat.add_assoc] using hrest)
        simpa only [Nat.add_assoc] using ih

/-- `shiftVarMap` preserves `PForm.listFormSize` of `pefExtHyps`. -/
theorem pform_listFormSize_map_shiftVarMap (keepBound oldBase newBase : Nat)
    (ds : List PForm) :
    PForm.listFormSize (pefExtHyps newBase (ds.map (PForm.subst (shiftVarMap keepBound oldBase newBase)))) =
      PForm.listFormSize (pefExtHyps oldBase ds) := by
  suffices haux : ∀ (b₁ b₂ : Nat) (l : List PForm),
      PForm.listFormSize (pefExtHyps b₂ (l.map (PForm.subst (shiftVarMap keepBound oldBase newBase)))) =
        PForm.listFormSize (pefExtHyps b₁ l) from haux oldBase newBase ds
  intro b₁ b₂ l; induction l generalizing b₁ b₂ with
  | nil => rfl
  | cons D rest ih =>
      have hih := ih (b₁ + 1) (b₂ + 1)
      simp only [List.map_cons, pefExtHyps, PForm.listFormSize, List.sum_cons, PForm.formSize_iff,
        PForm.formSize, formSize_subst_shiftVarMap] at hih ⊢
      rw [hih]


/-! ### Part 2B: `GFDerives` Combinator Library & Constant-Size Transfer Schemas -/

private def GFDerives (hyps avail : List PForm) (φ : PForm) (cost : Nat) : Prop :=
  ∀ (pre : List (GenFregeStep pformLang)),
    genFregeStepsValid hyps stdPFormRules [] pre = true →
    (∀ x ∈ avail, x ∈ pre.map (GenFregeStep.formula stdPFormRules)) →
    ∃ ext : List (GenFregeStep pformLang),
      genFregeStepsValid hyps stdPFormRules [] (pre ++ ext) = true ∧
      PForm.listFormSize (ext.map (GenFregeStep.formula stdPFormRules)) ≤ cost ∧
      φ ∈ (pre ++ ext).map (GenFregeStep.formula stdPFormRules)

private theorem GFDerives.mono {hyps avail avail' : List PForm} {φ : PForm} {c c' : Nat}
    (h : GFDerives hyps avail φ c) (hsub : ∀ x ∈ avail, x ∈ avail') (hc : c ≤ c') :
    GFDerives hyps avail' φ c' := by
  intro pre hv hpre
  obtain ⟨ext, hv', hsz, hm⟩ := h pre hv (fun x hx => hpre x (hsub x hx))
  exact ⟨ext, hv', Nat.le_trans hsz hc, hm⟩

private theorem GFDerives.of_avail {hyps avail : List PForm} {φ : PForm} (h : φ ∈ avail) :
    GFDerives hyps avail φ 0 := fun pre hv hpre =>
  ⟨[], by simpa using hv, Nat.le_refl 0, by simpa using hpre φ h⟩

private theorem genFregeStepsValid_append_nil (hyps : List PForm)
    (s₁ s₂ : List (GenFregeStep pformLang)) :
    genFregeStepsValid hyps stdPFormRules ([] : List pformLang.Form) (s₁ ++ s₂) =
      (genFregeStepsValid hyps stdPFormRules ([] : List pformLang.Form) s₁ &&
        genFregeStepsValid hyps stdPFormRules (s₁.map (GenFregeStep.formula stdPFormRules)) s₂) := by
  rw [genFregeStepsValid_append hyps stdPFormRules [] s₁ s₂, genFregeRun_nil_eq_map_local]

private theorem gf_listFormSize_append (s₁ s₂ : List (GenFregeStep pformLang)) :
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

private theorem GFDerives.of_hyp {hyps avail : List PForm} {φ : PForm} (h : φ ∈ hyps) :
    GFDerives hyps avail φ φ.formSize := by
  intro pre hv _
  have hdecT : ∀ {p : Prop} {d : Decidable p}, p → @decide p d = true := fun h => decide_eq_true h
  refine ⟨[.hyp φ], ?_, ?_, ?_⟩
  · rw [genFregeStepsValid_append_nil, hv, Bool.true_and]
    dsimp only [genFregeStepsValid, GenFregeStep.isValid]
    simp only [Bool.and_eq_true]
    exact ⟨hdecT h, trivial⟩
  · change φ.formSize + 0 ≤ φ.formSize; omega
  · rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

private theorem GFDerives.axK {hyps avail : List PForm} (A B : PForm) :
    GFDerives hyps avail (A.imp (B.imp A)) (A.imp (B.imp A)).formSize := by
  intro pre hv _
  let τ : Nat → PForm := fun v => if v = 0 then A else B
  let s : GenFregeStep pformLang := .rule 0 [] τ
  have hs_f : s.formula stdPFormRules = A.imp (B.imp A) := rfl
  refine ⟨[s], ?_, ?_, ?_⟩
  · rw [genFregeStepsValid_append_nil, hv, Bool.true_and]
    dsimp only [genFregeStepsValid, s, GenFregeStep.isValid, stdPFormRules]; rfl
  · change (s.formula stdPFormRules).formSize + 0 ≤ (A.imp (B.imp A)).formSize
    rw [hs_f]; omega
  · rw [List.map_append, List.map_singleton, hs_f]
    exact List.mem_append_right _ List.mem_cons_self

private theorem GFDerives.axS {hyps avail : List PForm} (A B C : PForm) :
    GFDerives hyps avail ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
      ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).formSize := by
  intro pre hv _
  let τ : Nat → PForm := fun v => if v = 0 then A else if v = 1 then B else C
  let s : GenFregeStep pformLang := .rule 1 [] τ
  have hs_f : s.formula stdPFormRules = (A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)) := rfl
  refine ⟨[s], ?_, ?_, ?_⟩
  · rw [genFregeStepsValid_append_nil, hv, Bool.true_and]
    dsimp only [genFregeStepsValid, s, GenFregeStep.isValid, stdPFormRules]; rfl
  · change (s.formula stdPFormRules).formSize + 0 ≤
      ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).formSize
    rw [hs_f]; omega
  · rw [List.map_append, List.map_singleton, hs_f]
    exact List.mem_append_right _ List.mem_cons_self

private theorem GFDerives.axDN {hyps avail : List PForm} (A : PForm) :
    GFDerives hyps avail (((A.imp PForm.bot).imp PForm.bot).imp A)
      (((A.imp PForm.bot).imp PForm.bot).imp A).formSize := by
  intro pre hv _
  let τ : Nat → PForm := fun _ => A
  let s : GenFregeStep pformLang := .rule 2 [] τ
  have hs_f : s.formula stdPFormRules = ((A.imp PForm.bot).imp PForm.bot).imp A := rfl
  refine ⟨[s], ?_, ?_, ?_⟩
  · rw [genFregeStepsValid_append_nil, hv, Bool.true_and]
    dsimp only [genFregeStepsValid, s, GenFregeStep.isValid, stdPFormRules]; rfl
  · change (s.formula stdPFormRules).formSize + 0 ≤
      (((A.imp PForm.bot).imp PForm.bot).imp A).formSize
    rw [hs_f]; omega
  · rw [List.map_append, List.map_singleton, hs_f]
    exact List.mem_append_right _ List.mem_cons_self

private theorem GFDerives.mp {hyps avail : List PForm} {φ ψ : PForm} {c₁ c₂ : Nat}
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
  have hdecT : ∀ {p : Prop} {d : Decidable p}, p → @decide p d = true := fun h => decide_eq_true h
  have hs_val : s.isValid hyps stdPFormRules prev = true := by
    have hgd1 : prev.getD i₁ pformLang.botForm = pformLang.subst τ ((PForm.var 0).imp (PForm.var 1)) := by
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
  · rw [← List.append_assoc, ← List.append_assoc, genFregeStepsValid_append_nil, hv₂, Bool.true_and]
    dsimp only [genFregeStepsValid]
    simp only [Bool.and_eq_true]
    exact ⟨hs_val, trivial⟩
  · rw [gf_listFormSize_append, gf_listFormSize_append]
    have hss : PForm.listFormSize ([s].map (GenFregeStep.formula stdPFormRules)) = ψ.formSize := by
      change (s.formula stdPFormRules).formSize + 0 = ψ.formSize; rw [hs_f]; omega
    rw [hss]; omega
  · rw [← List.append_assoc, ← List.append_assoc, List.map_append, List.map_singleton, hs_f]
    exact List.mem_append_right _ List.mem_cons_self

private theorem GFDerives.chain {hyps avail : List PForm} {φ ψ : PForm} {c₁ c₂ : Nat}
    (h₁ : GFDerives hyps avail φ c₁) (h₂ : GFDerives hyps (φ :: avail) ψ c₂) :
    GFDerives hyps avail ψ (c₁ + c₂) := by
  intro pre hv hpre
  obtain ⟨ext₁, hv₁, hsz₁, hm₁⟩ := h₁ pre hv hpre
  have hav' : ∀ x ∈ φ :: avail, x ∈ (pre ++ ext₁).map (GenFregeStep.formula stdPFormRules) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hm₁
    · rw [List.map_append]; exact List.mem_append_left _ (hpre x hx')
  obtain ⟨ext₂, hv₂, hsz₂, hm₂⟩ := h₂ (pre ++ ext₁) hv₁ hav'
  refine ⟨ext₁ ++ ext₂, by rwa [← List.append_assoc], ?_, by rwa [← List.append_assoc]⟩
  rw [gf_listFormSize_append]; omega

private theorem GFDerives.of_fDeriv {hyps avail : List PForm} {φ : PForm}
    (d : FDeriv (avail ++ hyps) φ) :
    GFDerives hyps avail φ d.treeSize := by
  induction d with
  | hyp ψ hm =>
      rcases List.mem_append.mp hm with hav | hhy
      · exact (GFDerives.of_avail hav).mono (fun _ h => h) (Nat.zero_le _)
      · exact GFDerives.of_hyp hhy
  | axK A B => exact GFDerives.axK A B
  | axS A B C => exact GFDerives.axS A B C
  | axDN A => exact GFDerives.axDN A
  | mp d₁ d₂ ih₁ ih₂ => exact GFDerives.mp ih₁ ih₂

private theorem GFDerives.of_schema {hyps avail : List PForm} {T : PForm}
    (d : FDeriv [] T) (σ : Nat → PForm) {M : Nat} (hM : 1 ≤ M)
    (hσ_sz : ∀ v, (σ v).formSize ≤ M) :
    GFDerives hyps avail (T.subst σ) (d.treeSize * M) := by
  let hd' : FDeriv (avail ++ hyps) (T.subst σ) :=
    (d.subst σ).weaken (fun _ h => by cases h)
  have hts : hd'.treeSize ≤ d.treeSize * M := by
    have hweq : ∀ {Γ₁ Γ₂ : List PForm} {ψ : PForm} (hsub : ∀ x ∈ Γ₁, x ∈ Γ₂) (t : FDeriv Γ₁ ψ),
        (t.weaken hsub).treeSize = t.treeSize := by
      intro Γ₁ Γ₂ ψ hsub t; induction t with
      | hyp _ _ => rfl
      | axK _ _ => rfl
      | axS _ _ _ => rfl
      | axDN _ => rfl
      | mp _ _ ih₁ ih₂ => simp [FDeriv.weaken, FDeriv.treeSize, ih₁, ih₂]
    have hsub_le : ∀ {Γ : List PForm} {ψ : PForm} (t : FDeriv Γ ψ),
        (t.subst σ).treeSize ≤ t.treeSize * M := by
      intro Γ ψ t
      induction t with
      | hyp φ _ => exact PForm.formSize_subst_le σ φ M hM (fun v _ => hσ_sz v)
      | axK A B => exact PForm.formSize_subst_le σ (A.imp (B.imp A)) M hM (fun v _ => hσ_sz v)
      | axS A B C =>
          exact PForm.formSize_subst_le σ ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
            M hM (fun v _ => hσ_sz v)
      | axDN A =>
          exact PForm.formSize_subst_le σ (((A.imp PForm.bot).imp PForm.bot).imp A)
            M hM (fun v _ => hσ_sz v)
      | mp t₁ t₂ ih₁ ih₂ =>
          rename_i A B
          have hf := PForm.formSize_subst_le σ B M hM (fun v _ => hσ_sz v)
          simp only [FDeriv.subst, FDeriv.treeSize, Nat.add_mul]
          exact Nat.add_le_add (Nat.add_le_add ih₁ ih₂) hf
    have hts' : hd'.treeSize ≤ d.treeSize * M := by
      dsimp only [hd']; rw [hweq]; exact hsub_le d
    exact hts'
  exact (GFDerives.of_fDeriv hd').mono (fun _ h => h) hts

private theorem GFDerives.liftImp1 {hyps avail : List PForm} {H P Q : PForm} {c₁ c₂ : Nat}
    (hPQ : GFDerives hyps avail (P.imp Q) c₁) (hHP : GFDerives hyps avail (H.imp P) c₂) :
    GFDerives hyps avail (H.imp Q)
      (c₁ + c₂ + 10 * (H.formSize + P.formSize + Q.formSize + 3)) := by
  have hk := GFDerives.axK (hyps := hyps) (avail := avail) (P.imp Q) H
  have h1 := GFDerives.mp hk hPQ
  have hs := GFDerives.axS (hyps := hyps) (avail := avail) H P Q
  have h2 := GFDerives.mp hs h1
  have h3 := GFDerives.mp h2 hHP
  refine h3.mono (fun _ h => h) ?_
  simp only [PForm.formSize]; omega

private theorem GFDerives.liftImp2 {hyps avail : List PForm} {H P Q R : PForm} {c₁ c₂ c₃ : Nat}
    (hPQR : GFDerives hyps avail (P.imp (Q.imp R)) c₁)
    (hHP : GFDerives hyps avail (H.imp P) c₂)
    (hHQ : GFDerives hyps avail (H.imp Q) c₃) :
    GFDerives hyps avail (H.imp R)
      (c₁ + c₂ + c₃ + 20 * (H.formSize + P.formSize + Q.formSize + R.formSize + 4)) := by
  have h1 := GFDerives.liftImp1 hPQR hHP
  have hs := GFDerives.axS (hyps := hyps) (avail := avail) H Q R
  have h2 := GFDerives.mp hs h1
  have h3 := GFDerives.mp h2 hHQ
  refine h3.mono (fun _ h => h) ?_
  simp only [PForm.formSize]; omega

-- 26 constant-size (≤ 3-variable) Hilbert tautology schemas for propositional transfer
@[irreducible]
private def sIffRefl : FDeriv [] ((PForm.var 0).iff (PForm.var 0)) :=
  fDeriv_complete fun ρ _ => by simp only [PForm.eval_iff, PForm.eval, beq_self_eq_true]

@[irreducible]
private def sIffSymm : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 1).iff (PForm.var 0))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sIffTrans : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
    (((PForm.var 1).iff (PForm.var 2)).imp ((PForm.var 0).iff (PForm.var 2)))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

@[irreducible]
private def sIffToImp : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 0).imp (PForm.var 1))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sIffToImpRev : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 1).imp (PForm.var 0))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sIffContra : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
    ((PForm.var 1).neg.imp (PForm.var 0).neg)) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_neg]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sIffContraL : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
    ((PForm.var 0).neg.imp (PForm.var 1).neg)) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_neg]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sIffNeg : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
    ((PForm.var 0).neg.iff (PForm.var 1).neg)) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_neg]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sNegNegIff : FDeriv [] ((PForm.var 0).neg.neg.iff (PForm.var 0)) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval_iff, PForm.eval_neg, PForm.eval]; cases ρ 0 <;> rfl

@[irreducible]
private def sImpCongL : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
    (((PForm.var 0).imp (PForm.var 2)).iff ((PForm.var 1).imp (PForm.var 2)))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

@[irreducible]
private def sImpCongR : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
    (((PForm.var 2).imp (PForm.var 0)).iff ((PForm.var 2).imp (PForm.var 1)))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

@[irreducible]
private def sAndCongL : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
    (((PForm.var 0).and (PForm.var 2)).iff ((PForm.var 1).and (PForm.var 2)))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_and]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

@[irreducible]
private def sAndCongR : FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
    (((PForm.var 2).and (PForm.var 0)).iff ((PForm.var 2).and (PForm.var 1)))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_and]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

@[irreducible]
private def sNegAndNegToImp : FDeriv [] (((PForm.var 0).and (PForm.var 1).neg).neg.iff
    ((PForm.var 0).imp (PForm.var 1))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_and, PForm.eval_neg]
    cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sImpTrans : FDeriv [] (((PForm.var 0).imp (PForm.var 1)).imp
    (((PForm.var 1).imp (PForm.var 2)).imp ((PForm.var 0).imp (PForm.var 2)))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

@[irreducible]
private def sByContra : FDeriv [] (((PForm.var 0).neg.imp (PForm.var 0)).imp (PForm.var 0)) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_neg]; cases ρ 0 <;> rfl

@[irreducible]
private def sTrueToIffTop : FDeriv [] ((PForm.var 0).imp ((PForm.var 0).iff PForm.top)) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_top]; cases ρ 0 <;> rfl

@[irreducible]
private def sFalseToIffBot : FDeriv [] ((PForm.var 0).neg.imp ((PForm.var 0).iff PForm.bot)) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_neg]; cases ρ 0 <;> rfl

@[irreducible]
private def sIffTopTrue : FDeriv [] (((PForm.var 0).iff PForm.top).imp (PForm.var 0)) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_top]; cases ρ 0 <;> rfl

@[irreducible]
private def sIffBotFalse : FDeriv [] (((PForm.var 0).iff PForm.bot).imp (PForm.var 0).neg) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_neg]; cases ρ 0 <;> rfl

@[irreducible]
private def sAndIntro : FDeriv [] ((PForm.var 0).imp ((PForm.var 1).imp ((PForm.var 0).and (PForm.var 1)))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_and]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sNotLeftNotAnd : FDeriv [] ((PForm.var 0).neg.imp ((PForm.var 0).and (PForm.var 1)).neg) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_and, PForm.eval_neg]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sNotRightNotAnd : FDeriv [] ((PForm.var 1).neg.imp ((PForm.var 0).and (PForm.var 1)).neg) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_and, PForm.eval_neg]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sRightTrueAndIff : FDeriv [] ((PForm.var 1).imp
    (((PForm.var 0).and (PForm.var 1)).iff (PForm.var 0))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_and]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sIffNotTrue : FDeriv [] (((PForm.var 0).iff (PForm.var 1).neg).imp
    ((PForm.var 1).imp (PForm.var 0).neg)) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_neg]; cases ρ 0 <;> cases ρ 1 <;> rfl

@[irreducible]
private def sIffNotFalse : FDeriv [] (((PForm.var 0).iff (PForm.var 1).neg).imp
    ((PForm.var 1).neg.imp (PForm.var 0))) :=
  fDeriv_complete fun ρ _ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_neg]; cases ρ 0 <;> cases ρ 1 <;> rfl

private theorem le_list_sum_of_mem {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | htail
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih htail) (Nat.le_add_left _ _)

/-- Uniform symbolic upper bound on the tree sizes of all 26 fixed propositional transfer schemas. -/
@[irreducible]
def transferSchemaConst : Nat :=
  ([sIffRefl.treeSize, sIffSymm.treeSize, sIffTrans.treeSize, sIffToImp.treeSize,
    sIffToImpRev.treeSize, sIffContra.treeSize, sIffContraL.treeSize, sIffNeg.treeSize,
    sNegNegIff.treeSize, sImpCongL.treeSize, sImpCongR.treeSize, sAndCongL.treeSize,
    sAndCongR.treeSize, sNegAndNegToImp.treeSize, sImpTrans.treeSize, sByContra.treeSize,
    sTrueToIffTop.treeSize, sFalseToIffBot.treeSize, sIffTopTrue.treeSize, sIffBotFalse.treeSize,
    sAndIntro.treeSize, sNotLeftNotAnd.treeSize, sNotRightNotAnd.treeSize,
    sRightTrueAndIff.treeSize, sIffNotTrue.treeSize, sIffNotFalse.treeSize, 1] : List Nat).sum

private theorem transferSchemaConst_eq :
    transferSchemaConst =
      ([sIffRefl.treeSize, sIffSymm.treeSize, sIffTrans.treeSize, sIffToImp.treeSize,
        sIffToImpRev.treeSize, sIffContra.treeSize, sIffContraL.treeSize, sIffNeg.treeSize,
        sNegNegIff.treeSize, sImpCongL.treeSize, sImpCongR.treeSize, sAndCongL.treeSize,
        sAndCongR.treeSize, sNegAndNegToImp.treeSize, sImpTrans.treeSize, sByContra.treeSize,
        sTrueToIffTop.treeSize, sFalseToIffBot.treeSize, sIffTopTrue.treeSize, sIffBotFalse.treeSize,
        sAndIntro.treeSize, sNotLeftNotAnd.treeSize, sNotRightNotAnd.treeSize,
        sRightTrueAndIff.treeSize, sIffNotTrue.treeSize, sIffNotFalse.treeSize, 1] : List Nat).sum := by
  unfold transferSchemaConst; rfl

/-- Positivity of `transferSchemaConst`. -/
theorem transferSchemaConst_pos : 1 ≤ transferSchemaConst := by
  rw [transferSchemaConst_eq]; exact le_list_sum_of_mem (by simp)

private theorem GFDerives.of_tschema {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {T : PForm}
    (d : FDeriv [] T)
    (hd : d.treeSize ∈ [sIffRefl.treeSize, sIffSymm.treeSize, sIffTrans.treeSize, sIffToImp.treeSize,
      sIffToImpRev.treeSize, sIffContra.treeSize, sIffContraL.treeSize, sIffNeg.treeSize,
      sNegNegIff.treeSize, sImpCongL.treeSize, sImpCongR.treeSize, sAndCongL.treeSize,
      sAndCongR.treeSize, sNegAndNegToImp.treeSize, sImpTrans.treeSize, sByContra.treeSize,
      sTrueToIffTop.treeSize, sFalseToIffBot.treeSize, sIffTopTrue.treeSize, sIffBotFalse.treeSize,
      sAndIntro.treeSize, sNotLeftNotAnd.treeSize, sNotRightNotAnd.treeSize,
      sRightTrueAndIff.treeSize, sIffNotTrue.treeSize, sIffNotFalse.treeSize, 1])
    (σ : Nat → PForm) {M : Nat} (hM : 1 ≤ M) (hσ_sz : ∀ v, (σ v).formSize ≤ M) :
    GFDerives hyps avail (T.subst σ) (C * M) :=
  (GFDerives.of_schema d σ hM hσ_sz).mono (fun _ h => h)
    (Nat.mul_le_mul_right M (Nat.le_trans (by rw [transferSchemaConst_eq]; exact le_list_sum_of_mem hd) hC))

private theorem gf_iff_substBool {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} (u : Nat) (b : Bool) :
    let cB := if b then PForm.top else PForm.bot
    ∀ φ : PForm,
      GFDerives hyps avail (((PForm.var u).iff cB).imp (φ.iff (pformSubstBool u b φ)))
        (1000 * C * φ.formSize ^ 2) := by
  intro cB φ
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  have hcB_sz : cB.formSize ≤ 3 := by dsimp only [cB]; cases b <;> simp [PForm.formSize, PForm.formSize_top]
  induction φ with
  | bot =>
      have hrefl := GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffRefl
        (by simp) (fun _ => PForm.bot) (Nat.le_refl 1)
        (fun _ => Nat.le_refl 1)
      have hk := GFDerives.axK (hyps := hyps) (avail := avail) (PForm.bot.iff PForm.bot)
        ((PForm.var u).iff cB)
      have hmp := GFDerives.mp hk hrefl
      refine hmp.mono (fun _ h => h) ?_
      simp only [PForm.formSize, PForm.formSize_iff, Nat.pow_two]; omega
  | var v =>
      dsimp only [pformSubstBool, PForm.subst]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        have h := GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffToImp
          (by simp)
          (fun _ => (PForm.var v).iff cB) (show 1 ≤ ((PForm.var v).iff cB).formSize by
            simp [PForm.formSize_iff])
          (fun _ => Nat.le_refl _)
        have hrefl := GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffRefl
          (by simp)
          (fun _ => (PForm.var v).iff cB) (show 1 ≤ ((PForm.var v).iff cB).formSize by
            simp [PForm.formSize_iff])
          (fun _ => Nat.le_refl _)
        have hmp := GFDerives.mp h hrefl
        refine hmp.mono (fun _ h => h) ?_
        have hiff_sz : ((PForm.var v).iff cB).formSize ≤ 15 := by
          simp only [PForm.formSize_iff, PForm.formSize]; omega
        have hm1 : C * ((PForm.var v).iff cB).formSize ≤ 15 * C := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hiff_sz
        have h31 : (((PForm.var v).iff cB).imp ((PForm.var v).iff cB)).formSize ≤ 31 := by
          simp only [PForm.formSize]; omega
        have hgoal_sz : (PForm.var v).formSize = 1 := rfl
        dsimp only [PForm.subst]
        rw [hgoal_sz, Nat.pow_two, Nat.mul_one]
        omega
      · simp only [hvu, ↓reduceIte]
        have hrefl := GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffRefl
          (by simp) (fun _ => PForm.var v) (Nat.le_refl 1)
          (fun _ => Nat.le_refl 1)
        have hk := GFDerives.axK (hyps := hyps) (avail := avail) ((PForm.var v).iff (PForm.var v))
          ((PForm.var u).iff cB)
        have hmp := GFDerives.mp hk hrefl
        refine hmp.mono (fun _ h => h) ?_
        simp only [PForm.formSize, PForm.formSize_iff, Nat.pow_two]; omega
  | imp α β ih₁ ih₂ =>
      let H := (PForm.var u).iff cB
      let α' := pformSubstBool u b α
      let β' := pformSubstBool u b β
      have hsub_sz : ∀ ψ : PForm, (pformSubstBool u b ψ).formSize ≤ 3 * ψ.formSize := by
        intro ψ; induction ψ with
        | bot => simp [pformSubstBool, PForm.subst, PForm.formSize]
        | var w =>
            dsimp only [pformSubstBool, PForm.subst]; split
            · cases b <;> simp [PForm.formSize, PForm.formSize_top]
            · simp [PForm.formSize]
        | imp p q ihp ihq => simp only [pformSubstBool, PForm.subst, PForm.formSize] at ihp ihq ⊢; omega
      have hα'_sz : α'.formSize ≤ 3 * α.formSize := hsub_sz α
      have hβ'_sz : β'.formSize ≤ 3 * β.formSize := hsub_sz β
      have hM : 1 ≤ 3 * (α.imp β).formSize := by simp [PForm.formSize]; omega
      have hL := GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sImpCongL
        (by simp)
        (fun k => if k = 0 then α else if k = 1 then α' else β) hM (fun k => by
          split
          · simp [PForm.formSize]; omega
          · split <;> (simp [PForm.formSize]; omega))
      have hR := GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sImpCongR
        (by simp)
        (fun k => if k = 0 then β else if k = 1 then β' else α') hM (fun k => by
          split
          · simp [PForm.formSize]; omega
          · split <;> (simp [PForm.formSize]; omega))
      have hTr := GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans
        (by simp)
        (fun k => if k = 0 then α.imp β else if k = 1 then α'.imp β else α'.imp β')
        (show 1 ≤ 3 * (α.imp β).formSize by omega) (fun k => by
          split
          · omega
          · split <;> (simp [PForm.formSize]; omega))
      have hL' : GFDerives hyps avail ((α.iff α').imp ((α.imp β).iff (α'.imp β)))
          (C * (3 * (α.imp β).formSize)) := hL
      have hR' : GFDerives hyps avail ((β.iff β').imp ((α'.imp β).iff (α'.imp β')))
          (C * (3 * (α.imp β).formSize)) := hR
      have hTr' : GFDerives hyps avail (((α.imp β).iff (α'.imp β)).imp
          (((α'.imp β).iff (α'.imp β')).imp ((α.imp β).iff (α'.imp β'))))
          (C * (3 * (α.imp β).formSize)) := hTr
      have hstep1 := GFDerives.liftImp1 hL' ih₁
      have hstep2 := GFDerives.liftImp1 hR' ih₂
      have hstep3 := GFDerives.liftImp2 hTr' hstep1 hstep2
      refine hstep3.mono (fun _ h => h) ?_
      have hposα := PForm.formSize_pos α
      have hposβ := PForm.formSize_pos β
      have hSq : α.formSize ^ 2 + β.formSize ^ 2 + 2 * (α.imp β).formSize ≤ (α.imp β).formSize ^ 2 := by
        simp only [PForm.formSize, Nat.pow_two]
        have h1 : (1 + α.formSize + β.formSize) * (1 + α.formSize + β.formSize) =
            1 + α.formSize * α.formSize + β.formSize * β.formSize +
              2 * α.formSize + 2 * β.formSize + 2 * (α.formSize * β.formSize) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm β.formSize α.formSize]
          omega
        have h2 : 1 ≤ α.formSize * β.formSize := Nat.mul_pos hposα hposβ
        omega
      have hH_sz : H.formSize ≤ 15 := by dsimp only [H]; simp [PForm.formSize_iff, PForm.formSize]; omega
      have hlin : (α.iff α').formSize + ((α.imp β).iff (α'.imp β)).formSize +
          (β.iff β').formSize + ((α'.imp β).iff (α'.imp β')).formSize +
          ((α.imp β).iff (α'.imp β')).formSize ≤ 50 * (α.imp β).formSize := by
        simp only [PForm.formSize_iff, PForm.formSize]; omega
      have hsc1 : C * (3 * (α.imp β).formSize) = 3 * (C * (α.imp β).formSize) := by
        rw [← Nat.mul_assoc, Nat.mul_comm C 3, Nat.mul_assoc]
      have hrest_le : 3 * (3 * (C * (α.imp β).formSize)) +
          10 * (H.formSize + (α.iff α').formSize + ((α.imp β).iff (α'.imp β)).formSize + 3) +
          10 * (H.formSize + (β.iff β').formSize + ((α'.imp β).iff (α'.imp β')).formSize + 3) +
          20 * (H.formSize + ((α.imp β).iff (α'.imp β)).formSize +
            ((α'.imp β).iff (α'.imp β')).formSize + ((α.imp β).iff (α'.imp β')).formSize + 4) ≤
          2000 * (C * (α.imp β).formSize) := by
        have h1 : 10 * (H.formSize + (α.iff α').formSize + ((α.imp β).iff (α'.imp β)).formSize + 3) +
            10 * (H.formSize + (β.iff β').formSize + ((α'.imp β).iff (α'.imp β')).formSize + 3) +
            20 * (H.formSize + ((α.imp β).iff (α'.imp β)).formSize +
              ((α'.imp β).iff (α'.imp β')).formSize + ((α.imp β).iff (α'.imp β')).formSize + 4) ≤
            1900 * (α.imp β).formSize := by
          have hsz3 : 3 ≤ (α.imp β).formSize := by simp only [PForm.formSize]; omega
          omega
        have h2 : 1900 * (α.imp β).formSize ≤ 1900 * (C * (α.imp β).formSize) :=
          Nat.mul_le_mul_left 1900 (Nat.le_mul_of_pos_left _ htc)
        omega
      have htot := Nat.mul_le_mul_left (1000 * C) hSq
      simp only [Nat.mul_add] at htot
      have h2000 : 2000 * (C * (α.imp β).formSize) = 1000 * C * (2 * (α.imp β).formSize) := by
        rw [show (2000 : Nat) = 1000 * 2 by decide, Nat.mul_assoc 1000 2,
          Nat.mul_left_comm 2 C, ← Nat.mul_assoc 1000 C]
      rw [hsc1]
      change 3 * (C * (α.imp β).formSize) +
          (3 * (C * (α.imp β).formSize) + 1000 * C * α.formSize ^ 2 +
            10 * (H.formSize + (α.iff α').formSize + ((α.imp β).iff (α'.imp β)).formSize + 3)) +
          (3 * (C * (α.imp β).formSize) + 1000 * C * β.formSize ^ 2 +
            10 * (H.formSize + (β.iff β').formSize + ((α'.imp β).iff (α'.imp β')).formSize + 3)) +
          20 * (H.formSize + ((α.imp β).iff (α'.imp β)).formSize +
            ((α'.imp β).iff (α'.imp β')).formSize + ((α.imp β).iff (α'.imp β')).formSize + 4) ≤
          1000 * C * (α.imp β).formSize ^ 2
      omega

private theorem gf_compilePFormPure {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {vc : Nat}
    {gs_full : List OracleCircuit.Gate}
    (hgate_hyps : ∀ (i : Nat) (hi : i < gs_full.length),
      (PForm.var (vc + i)).iff (tseitinGateDef vc (gs_full[i]'hi)) ∈ hyps)
    (h0_fal : ∃ h0 : 0 < gs_full.length, gs_full[0]'h0 = .falsum)
    (wireOf : Nat → Nat) (σ : Nat → PForm) (hσ_sz : ∀ v, (σ v).formSize ≤ 1) :
    ∀ (φ : PForm) (gs ext_tail : List OracleCircuit.Gate),
      (compilePFormPure wireOf φ gs).1 ++ ext_tail = gs_full →
      (∀ v : Nat, φ.occursIn v = true → (PForm.var (vc + wireOf v)).iff (σ v) ∈ avail) →
      GFDerives hyps avail
        ((PForm.var (vc + (compilePFormPure wireOf φ gs).2)).iff (φ.subst σ))
        (200 * C * φ.formSize ^ 2) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  have hsub_sz : ∀ ψ : PForm, (ψ.subst σ).formSize ≤ ψ.formSize := fun ψ => by
    have := PForm.formSize_subst_le σ ψ 1 (Nat.le_refl 1) (fun v _ => hσ_sz v)
    simpa only [Nat.mul_one] using this
  intro φ; induction φ with
  | bot =>
      intro gs ext_tail _ _
      obtain ⟨h0_lt, h0_eq⟩ := h0_fal
      have hmem := hgate_hyps 0 h0_lt
      rw [h0_eq] at hmem
      refine (GFDerives.of_hyp hmem).mono (fun _ h => h) ?_
      simp [PForm.formSize_iff, PForm.formSize, tseitinGateDef]; omega
  | var v =>
      intro gs ext_tail _ hv
      exact (GFDerives.of_avail (hv v (decide_eq_true rfl))).mono (fun _ h => h) (Nat.zero_le _)
  | imp α β ih₁ ih₂ =>
      intro gs ext_tail hfull hv
      set gs₁ := (compilePFormPure wireOf α gs).1
      set wα := (compilePFormPure wireOf α gs).2
      set gs₂ := (compilePFormPure wireOf β gs₁).1
      set wβ := (compilePFormPure wireOf β gs₁).2
      have hcomp_ext : ∀ (ψ : PForm) (g : List OracleCircuit.Gate),
          ∃ e : List OracleCircuit.Gate, (compilePFormPure wireOf ψ g).1 = g ++ e := by
        intro ψ; induction ψ with
        | bot => intro g; exact ⟨[], (List.append_nil g).symm⟩
        | var _ => intro g; exact ⟨[], (List.append_nil g).symm⟩
        | imp a b iha ihb =>
            intro g
            obtain ⟨ea, hea⟩ := iha g
            obtain ⟨eb, heb⟩ := ihb (compilePFormPure wireOf a g).1
            let r₁ := compilePFormPure wireOf a g
            let r₂ := compilePFormPure wireOf b r₁.1
            refine ⟨ea ++ eb ++ [.neg r₂.2, .conj r₁.2 r₂.1.length, .neg (r₂.1.length + 1)], ?_⟩
            change r₂.1 ++ [.neg r₂.2, .conj r₁.2 r₂.1.length, .neg (r₂.1.length + 1)] =
              g ++ (ea ++ eb ++ [.neg r₂.2, .conj r₁.2 r₂.1.length, .neg (r₂.1.length + 1)])
            have h2 : r₂.1 = r₁.1 ++ eb := heb
            have h1 : r₁.1 = g ++ ea := hea
            rw [h2, h1]; simp only [List.append_assoc]
      obtain ⟨eβ, heβ⟩ := hcomp_ext β gs₁
      have hgs₂_full : gs₂ ++ ([.neg wβ, .conj wα gs₂.length, .neg (gs₂.length + 1)] ++ ext_tail) =
          gs_full := by
        simpa only [compilePFormPure, List.append_assoc] using hfull
      have hgs₁_full : gs₁ ++ (eβ ++ [.neg wβ, .conj wα gs₂.length, .neg (gs₂.length + 1)] ++ ext_tail) =
          gs_full := by
        rw [← hgs₂_full]; dsimp only [gs₂]; rw [heβ]; simp only [List.append_assoc]
      have hα := ih₁ gs _ hgs₁_full fun v hv' =>
        hv v (by simp only [PForm.occursIn, Bool.or_eq_true]; exact Or.inl hv')
      have hβ := ih₂ gs₁ _ hgs₂_full fun v hv' =>
        hv v (by simp only [PForm.occursIn, Bool.or_eq_true]; exact Or.inr hv')
      let nβ := gs₂.length
      have hn0 : nβ < gs_full.length := by rw [← hgs₂_full, List.length_append]; simp [nβ]
      have hn1 : nβ + 1 < gs_full.length := by rw [← hgs₂_full, List.length_append]; simp [nβ]
      have hn2 : nβ + 2 < gs_full.length := by rw [← hgs₂_full, List.length_append]; simp [nβ]
      have hg0 : gs_full[nβ]'hn0 = .neg wβ := by
        subst hgs₂_full
        rw [List.getElem_append_right (Nat.le_refl _)]; simp [nβ]
      have hg1 : gs_full[nβ + 1]'hn1 = .conj wα nβ := by
        subst hgs₂_full
        rw [List.getElem_append_right (by simp [nβ])]; simp [nβ]
      have hg2 : gs_full[nβ + 2]'hn2 = .neg (nβ + 1) := by
        subst hgs₂_full
        rw [List.getElem_append_right (by simp [nβ])]; simp [nβ]
      have hax0 : (PForm.var (vc + nβ)).iff (PForm.var (vc + wβ)).neg ∈ hyps := by
        have hm := hgate_hyps nβ hn0; rwa [hg0] at hm
      have hax1 : (PForm.var (vc + (nβ + 1))).iff
          ((PForm.var (vc + wα)).and (PForm.var (vc + nβ))) ∈ hyps := by
        have hm := hgate_hyps (nβ + 1) hn1; rwa [hg1] at hm
      have hax2 : (PForm.var (vc + (nβ + 2))).iff (PForm.var (vc + (nβ + 1))).neg ∈ hyps := by
        have hm := hgate_hyps (nβ + 2) hn2; rwa [hg2] at hm
      let A := α.subst σ
      let B := β.subst σ
      let S := (α.imp β).formSize
      have hS_pos : 3 ≤ S := by
        dsimp only [S]; simp only [PForm.formSize]
        have := PForm.formSize_pos α; have := PForm.formSize_pos β; omega
      have hA_le : A.formSize ≤ S := by dsimp only [A, S]; have := hsub_sz α; simp only [PForm.formSize]; omega
      have hB_le : B.formSize ≤ S := by dsimp only [B, S]; have := hsub_sz β; simp only [PForm.formSize]; omega
      have hM : 1 ≤ 3 * S := by omega
      -- Step 1: var (vc + nβ) ↔ ¬B
      have ht_negB : GFDerives hyps avail
          (((PForm.var (vc + wβ)).iff B).imp ((PForm.var (vc + wβ)).neg.iff B.neg))
          (C * (3 * S)) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffNeg (by simp)
          (fun k => if k = 0 then PForm.var (vc + wβ) else B) hM
          (fun k => by split <;> ((try simp only [PForm.formSize]); omega))
      have hnegB := GFDerives.mp ht_negB hβ
      have ht_tr1 : GFDerives hyps avail
          (((PForm.var (vc + nβ)).iff (PForm.var (vc + wβ)).neg).imp
            (((PForm.var (vc + wβ)).neg.iff B.neg).imp ((PForm.var (vc + nβ)).iff B.neg)))
          (C * (3 * S)) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
          (fun k => if k = 0 then PForm.var (vc + nβ) else if k = 1 then (PForm.var (vc + wβ)).neg else B.neg)
          hM (fun k => by split <;> (try split) <;> ((try simp only [PForm.formSize, PForm.formSize_neg]); omega))
      have h1 := GFDerives.mp (GFDerives.mp ht_tr1 (GFDerives.of_hyp hax0)) hnegB
      -- Step 2: (var (vc + wα) ∧ var (vc + nβ)) ↔ (A ∧ ¬B)
      have ht_cL : GFDerives hyps avail
          (((PForm.var (vc + wα)).iff A).imp
            (((PForm.var (vc + wα)).and (PForm.var (vc + nβ))).iff (A.and (PForm.var (vc + nβ)))))
          (C * (3 * S)) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sAndCongL (by simp)
          (fun k => if k = 0 then PForm.var (vc + wα) else if k = 1 then A else PForm.var (vc + nβ))
          hM (fun k => by split <;> (try split) <;> ((try simp only [PForm.formSize]); omega))
      have hcL := GFDerives.mp ht_cL hα
      have ht_cR : GFDerives hyps avail
          (((PForm.var (vc + nβ)).iff B.neg).imp
            ((A.and (PForm.var (vc + nβ))).iff (A.and B.neg)))
          (C * (3 * S)) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sAndCongR (by simp)
          (fun k => if k = 0 then PForm.var (vc + nβ) else if k = 1 then B.neg else A)
          hM (fun k => by split <;> (try split) <;> ((try simp only [PForm.formSize, PForm.formSize_neg]); omega))
      have hcR := GFDerives.mp ht_cR h1
      have ht_tr2 : GFDerives hyps avail
          (((PForm.var (vc + (nβ + 1))).iff ((PForm.var (vc + wα)).and (PForm.var (vc + nβ)))).imp
            ((((PForm.var (vc + wα)).and (PForm.var (vc + nβ))).iff (A.and (PForm.var (vc + nβ)))).imp
              ((PForm.var (vc + (nβ + 1))).iff (A.and (PForm.var (vc + nβ))))))
          (C * (5 * S)) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
          (fun k => if k = 0 then PForm.var (vc + (nβ + 1))
            else if k = 1 then (PForm.var (vc + wα)).and (PForm.var (vc + nβ))
            else A.and (PForm.var (vc + nβ)))
          (show 1 ≤ 5 * S by omega)
          (fun k => by split <;> (try split) <;> ((try simp only [PForm.formSize, PForm.formSize_and]); omega))
      have h2 := GFDerives.mp (GFDerives.mp ht_tr2 (GFDerives.of_hyp hax1)) hcL
      have ht_tr3 : GFDerives hyps avail
          (((PForm.var (vc + (nβ + 1))).iff (A.and (PForm.var (vc + nβ)))).imp
            (((A.and (PForm.var (vc + nβ))).iff (A.and B.neg)).imp
              ((PForm.var (vc + (nβ + 1))).iff (A.and B.neg))))
          (C * (5 * S)) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
          (fun k => if k = 0 then PForm.var (vc + (nβ + 1))
            else if k = 1 then A.and (PForm.var (vc + nβ))
            else A.and B.neg)
          (show 1 ≤ 5 * S by omega)
          (fun k => by
            split <;> (try split) <;>
              ((try simp only [PForm.formSize, PForm.formSize_and, PForm.formSize_neg]); omega))
      have h3 := GFDerives.mp (GFDerives.mp ht_tr3 h2) hcR
      -- Step 3: var (vc + (nβ + 2)) ↔ ¬(A ∧ ¬B) ↔ (A → B)
      have ht_n3 : GFDerives hyps avail
          (((PForm.var (vc + (nβ + 1))).iff (A.and B.neg)).imp
            ((PForm.var (vc + (nβ + 1))).neg.iff (A.and B.neg).neg))
          (C * (5 * S)) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffNeg (by simp)
          (fun k => if k = 0 then PForm.var (vc + (nβ + 1)) else A.and B.neg)
          (show 1 ≤ 5 * S by omega)
          (fun k => by
            split <;> ((try simp only [PForm.formSize, PForm.formSize_and, PForm.formSize_neg]); omega))
      have h4 := GFDerives.mp ht_n3 h3
      have ht_tr4 : GFDerives hyps avail
          (((PForm.var (vc + (nβ + 2))).iff (PForm.var (vc + (nβ + 1))).neg).imp
            (((PForm.var (vc + (nβ + 1))).neg.iff (A.and B.neg).neg).imp
              ((PForm.var (vc + (nβ + 2))).iff (A.and B.neg).neg)))
          (C * (6 * S)) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
          (fun k => if k = 0 then PForm.var (vc + (nβ + 2))
            else if k = 1 then (PForm.var (vc + (nβ + 1))).neg
            else (A.and B.neg).neg)
          (show 1 ≤ 6 * S by omega)
          (fun k => by
            split <;> (try split) <;>
              ((try simp only [PForm.formSize, PForm.formSize_and, PForm.formSize_neg]); omega))
      have h5 := GFDerives.mp (GFDerives.mp ht_tr4 (GFDerives.of_hyp hax2)) h4
      have hdm : GFDerives hyps avail ((A.and B.neg).neg.iff (A.imp B))
          (C * (3 * S)) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sNegAndNegToImp (by simp)
          (fun k => if k = 0 then A else B) hM
          (fun k => by split <;> omega)
      have ht_tr5 : GFDerives hyps avail
          (((PForm.var (vc + (nβ + 2))).iff (A.and B.neg).neg).imp
            (((A.and B.neg).neg.iff (A.imp B)).imp
              ((PForm.var (vc + (nβ + 2))).iff (A.imp B))))
          (C * (6 * S)) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
          (fun k => if k = 0 then PForm.var (vc + (nβ + 2))
            else if k = 1 then (A.and B.neg).neg
            else A.imp B)
          (show 1 ≤ 6 * S by omega)
          (fun k => by
            split <;> (try split) <;>
              ((try simp only [PForm.formSize, PForm.formSize_and, PForm.formSize_neg]); omega))
      have h6 := GFDerives.mp (GFDerives.mp ht_tr5 h5) hdm
      change GFDerives hyps avail ((PForm.var (vc + (nβ + 2))).iff (A.imp B)) (200 * C * S ^ 2)
      refine h6.mono (fun _ h => h) ?_
      have hSq : α.formSize ^ 2 + β.formSize ^ 2 + 2 * S ≤ S ^ 2 := by
        dsimp only [S]; simp only [PForm.formSize, Nat.pow_two]
        have hposα := PForm.formSize_pos α
        have hposβ := PForm.formSize_pos β
        have h1 : (1 + α.formSize + β.formSize) * (1 + α.formSize + β.formSize) =
            1 + α.formSize * α.formSize + β.formSize * β.formSize +
              2 * α.formSize + 2 * β.formSize + 2 * (α.formSize * β.formSize) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm β.formSize α.formSize]
          omega
        have h2 : 1 ≤ α.formSize * β.formSize := Nat.mul_pos hposα hposβ
        omega
      have hmul_S : ∀ c : Nat, C * (c * S) = c * (C * S) := fun c => by
        rw [← Nat.mul_assoc, Nat.mul_comm C c, Nat.mul_assoc]
      have htot := Nat.mul_le_mul_left (200 * C) hSq
      simp only [Nat.mul_add] at htot
      have h400 : 400 * (C * S) = 200 * C * (2 * S) := by
        rw [show (400 : Nat) = 200 * 2 by decide, Nat.mul_assoc 200 2,
          Nat.mul_left_comm 2 C, ← Nat.mul_assoc 200 C]
      have hlin_sz :
          ((PForm.var (vc + nβ)).iff (PForm.var (vc + wβ)).neg).formSize +
          ((PForm.var (vc + (nβ + 1))).iff ((PForm.var (vc + wα)).and (PForm.var (vc + nβ)))).formSize +
          ((PForm.var (vc + (nβ + 2))).iff (PForm.var (vc + (nβ + 1))).neg).formSize +
          ((PForm.var (vc + wβ)).neg.iff B.neg).formSize +
          (((PForm.var (vc + wβ)).neg.iff B.neg).imp ((PForm.var (vc + nβ)).iff B.neg)).formSize +
          ((PForm.var (vc + nβ)).iff B.neg).formSize +
          (((PForm.var (vc + wα)).and (PForm.var (vc + nβ))).iff (A.and (PForm.var (vc + nβ)))).formSize +
          ((A.and (PForm.var (vc + nβ))).iff (A.and B.neg)).formSize +
          ((((PForm.var (vc + wα)).and (PForm.var (vc + nβ))).iff (A.and (PForm.var (vc + nβ)))).imp
            ((PForm.var (vc + (nβ + 1))).iff (A.and (PForm.var (vc + nβ))))).formSize +
          ((PForm.var (vc + (nβ + 1))).iff (A.and (PForm.var (vc + nβ)))).formSize +
          (((A.and (PForm.var (vc + nβ))).iff (A.and B.neg)).imp
            ((PForm.var (vc + (nβ + 1))).iff (A.and B.neg))).formSize +
          ((PForm.var (vc + (nβ + 1))).iff (A.and B.neg)).formSize +
          ((PForm.var (vc + (nβ + 1))).neg.iff (A.and B.neg).neg).formSize +
          ((((PForm.var (vc + (nβ + 1))).neg.iff (A.and B.neg).neg).imp
            ((PForm.var (vc + (nβ + 2))).iff (A.and B.neg).neg))).formSize +
          ((PForm.var (vc + (nβ + 2))).iff (A.and B.neg).neg).formSize +
          ((((A.and B.neg).neg.iff (A.imp B)).imp
            ((PForm.var (vc + (nβ + 2))).iff (A.imp B)))).formSize +
          ((PForm.var (vc + (nβ + 2))).iff (A.imp B)).formSize ≤ 250 * S := by
        simp only [PForm.formSize_iff, PForm.formSize_and, PForm.formSize_neg, PForm.formSize]
        omega
      have h250 : 250 * S ≤ 250 * (C * S) := Nat.mul_le_mul_left 250 (Nat.le_mul_of_pos_left S htc)
      rw [hmul_S 3, hmul_S 5, hmul_S 6]
      omega

/-! ### Part 2C: Priority-MUX Simulation & Full `QEFProof` ⇒ `PEFDeriv` Translation -/

private theorem compilePFormPure_extends (wireOf : Nat → Nat) :
    ∀ (φ : PForm) (gs : List OracleCircuit.Gate),
      ∃ e : List OracleCircuit.Gate, (compilePFormPure wireOf φ gs).1 = gs ++ e
  | .bot, gs => ⟨[], (List.append_nil gs).symm⟩
  | .var _, gs => ⟨[], (List.append_nil gs).symm⟩
  | .imp α β, gs => by
      obtain ⟨e₁, h₁⟩ := compilePFormPure_extends wireOf α gs
      obtain ⟨e₂, h₂⟩ := compilePFormPure_extends wireOf β (compilePFormPure wireOf α gs).1
      let r₁ := compilePFormPure wireOf α gs
      let r₂ := compilePFormPure wireOf β r₁.1
      refine ⟨e₁ ++ e₂ ++ [.neg r₂.2, .conj r₁.2 r₂.1.length, .neg (r₂.1.length + 1)], ?_⟩
      change r₂.1 ++ [.neg r₂.2, .conj r₁.2 r₂.1.length, .neg (r₂.1.length + 1)] =
        gs ++ (e₁ ++ e₂ ++ [.neg r₂.2, .conj r₁.2 r₂.1.length, .neg (r₂.1.length + 1)])
      have h2' : r₂.1 = r₁.1 ++ e₂ := h₂
      have h1' : r₁.1 = gs ++ e₁ := h₁
      rw [h2', h1']; simp only [List.append_assoc]

private theorem compileUnivRedMux_extends (u : Nat) (wireOf : Nat → Nat) :
    ∀ (ss : List QEFStep) (alive out : Nat) (gs : List OracleCircuit.Gate),
      ∃ e : List OracleCircuit.Gate, (compileUnivRedMux u wireOf ss alive out gs).1 = gs ++ e
  | [], _, _, gs => ⟨[], (List.append_nil gs).symm⟩
  | .prop _ :: ss, alive, out, gs => compileUnivRedMux_extends u wireOf ss alive out gs
  | .univRed u' b _ concl :: ss, alive, out, gs => by
      dsimp only [compileUnivRedMux]
      by_cases hu : u' = u
      · subst hu
        simp only [beq_self_eq_true, ↓reduceIte]
        obtain ⟨e₁, h₁⟩ := compilePFormPure_extends wireOf concl gs
        set r₁ := compilePFormPure wireOf concl gs
        cases b with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨e₂, h₂⟩ := compileUnivRedMux_extends u' wireOf ss (r₁.1.length + 2) out
              (r₁.1 ++ [.neg r₁.2, .conj alive r₁.1.length, .conj alive r₁.2])
            refine ⟨e₁ ++ [.neg r₁.2, .conj alive r₁.1.length, .conj alive r₁.2] ++ e₂, ?_⟩
            rw [h₂, h₁]; simp only [List.append_assoc]
        | true =>
            simp only [↓reduceIte]
            obtain ⟨e₂, h₂⟩ := compileUnivRedMux_extends u' wireOf ss (r₁.1.length + 2) (r₁.1.length + 6)
              (r₁.1 ++ [.neg r₁.2, .conj alive r₁.1.length, .conj alive r₁.2,
                .neg out, .neg (r₁.1.length + 1), .conj (r₁.1.length + 3) (r₁.1.length + 4),
                .neg (r₁.1.length + 5)])
            refine ⟨e₁ ++ [.neg r₁.2, .conj alive r₁.1.length, .conj alive r₁.2,
                .neg out, .neg (r₁.1.length + 1), .conj (r₁.1.length + 3) (r₁.1.length + 4),
                .neg (r₁.1.length + 5)] ++ e₂, ?_⟩
            rw [h₂, h₁]; simp only [List.append_assoc]
      · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
        exact compileUnivRedMux_extends u wireOf ss alive out gs

private theorem compileExtsAtLevel_extends (Φ : PCNF) (base : Nat) (allDefs : List PForm) (k : Nat) :
    ∀ (j : Nat) (ds : List PForm) (wireOf : Nat → Nat) (gs : List OracleCircuit.Gate),
      ∃ e : List OracleCircuit.Gate, (compileExtsAtLevel Φ base allDefs k j ds wireOf gs).1 = gs ++ e
  | _, [], _, gs => ⟨[], (List.append_nil gs).symm⟩
  | j, D :: rest, wireOf, gs => by
      dsimp only [compileExtsAtLevel]
      split
      · obtain ⟨e₁, h₁⟩ := compilePFormPure_extends wireOf D gs
        let r₁ := compilePFormPure wireOf D gs
        obtain ⟨e₂, h₂⟩ := compileExtsAtLevel_extends Φ base allDefs k (j + 1) rest
          (fun v => if v = base + j then r₁.2 else wireOf v) r₁.1
        refine ⟨e₁ ++ e₂, ?_⟩
        rw [h₂, h₁, List.append_assoc]
      · exact compileExtsAtLevel_extends Φ base allDefs k (j + 1) rest wireOf gs

private theorem compileQEFPrefix_extends (Φ : PCNF) (base : Nat) (defs : List PForm)
    (steps : List QEFStep) :
    ∀ (P : Prefix) (lvl : Nat) (wireOf : Nat → Nat) (gs : List OracleCircuit.Gate),
      ∃ e : List OracleCircuit.Gate, (compileQEFPrefix Φ base defs steps P lvl wireOf gs).1 = gs ++ e
  | [], _, _, gs => ⟨[], (List.append_nil gs).symm⟩
  | (.exist, x) :: rest, lvl, wireOf, gs => by
      dsimp only [compileQEFPrefix]
      obtain ⟨e₁, h₁⟩ := compileExtsAtLevel_extends Φ base defs (lvl + 1) 0 defs
        (fun v => if v = x then gs.length else wireOf v) (gs ++ [.input x])
      let r₁ := compileExtsAtLevel Φ base defs (lvl + 1) 0 defs
        (fun v => if v = x then gs.length else wireOf v) (gs ++ [.input x])
      obtain ⟨e₂, h₂⟩ := compileQEFPrefix_extends Φ base defs steps rest (lvl + 1) r₁.2 r₁.1
      refine ⟨[.input x] ++ e₁ ++ e₂, ?_⟩
      rw [h₂, h₁]; simp only [List.append_assoc]
  | (.univ, u) :: rest, lvl, wireOf, gs => by
      dsimp only [compileQEFPrefix]
      obtain ⟨e₀, h₀⟩ := compileUnivRedMux_extends u wireOf steps 1 0 gs
      let r₀ := compileUnivRedMux u wireOf steps 1 0 gs
      obtain ⟨e₁, h₁⟩ := compileExtsAtLevel_extends Φ base defs (lvl + 1) 0 defs
        (fun v => if v = u then r₀.2.2 else wireOf v) r₀.1
      let r₁ := compileExtsAtLevel Φ base defs (lvl + 1) 0 defs
        (fun v => if v = u then r₀.2.2 else wireOf v) r₀.1
      obtain ⟨e₂, h₂⟩ := compileQEFPrefix_extends Φ base defs steps rest (lvl + 1) r₁.2 r₁.1
      refine ⟨e₀ ++ e₁ ++ e₂, ?_⟩
      rw [h₂, h₁, h₀]; simp only [List.append_assoc]

-- Compact 1-step `GFDerives` combinators over the 26 schemas (parameterized by free `C`)

private theorem GFDerives.impTrans {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {A B D : PForm} {c₁ c₂ : Nat}
    (h₁ : GFDerives hyps avail (A.imp B) c₁) (h₂ : GFDerives hyps avail (B.imp D) c₂) :
    GFDerives hyps avail (A.imp D)
      (c₁ + c₂ + 6 * C * (A.formSize + B.formSize + D.formSize)) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  let M := A.formSize + B.formSize + D.formSize
  have hM : 1 ≤ M := by dsimp only [M]; have := PForm.formSize_pos A; omega
  have ht : GFDerives hyps avail ((A.imp B).imp ((B.imp D).imp (A.imp D))) (C * M) :=
    GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sImpTrans (by simp)
      (fun k => if k = 0 then A else if k = 1 then B else D) hM
      (fun k => by split <;> (try split) <;> (dsimp only [M]; omega))
  have hstep := GFDerives.mp (GFDerives.mp ht h₁) h₂
  refine hstep.mono (fun _ h => h) ?_
  have hsz : ((B.imp D).imp (A.imp D)).formSize + (A.imp D).formSize ≤ 5 * M := by
    dsimp only [M]; simp only [PForm.formSize]
    have := PForm.formSize_pos A; have := PForm.formSize_pos B; have := PForm.formSize_pos D; omega
  have h5 : 5 * M ≤ 5 * (C * M) := Nat.mul_le_mul_left 5 (Nat.le_mul_of_pos_left M htc)
  have h6 : 6 * C * M = 6 * (C * M) := Nat.mul_assoc 6 C M
  change _ ≤ c₁ + c₂ + 6 * C * M; omega

private theorem GFDerives.iffSymm {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {A B : PForm} {c : Nat}
    (h : GFDerives hyps avail (A.iff B) c) :
    GFDerives hyps avail (B.iff A) (c + 20 * C * (A.formSize + B.formSize)) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  let M := A.formSize + B.formSize
  have hM : 1 ≤ M := by dsimp only [M]; have := PForm.formSize_pos A; omega
  have ht : GFDerives hyps avail ((A.iff B).imp (B.iff A)) (C * M) :=
    GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffSymm (by simp)
      (fun k => if k = 0 then A else B) hM (fun k => by split <;> (dsimp only [M]; omega))
  refine (GFDerives.mp ht h).mono (fun _ x => x) ?_
  have hsz : (B.iff A).formSize ≤ 10 * M := by
    dsimp only [M]; simp only [PForm.formSize_iff]
    have := PForm.formSize_pos A; have := PForm.formSize_pos B; omega
  have h10 : 10 * M ≤ 10 * (C * M) := Nat.mul_le_mul_left 10 (Nat.le_mul_of_pos_left M htc)
  have h20 : 20 * C * M = 20 * (C * M) := Nat.mul_assoc 20 C M
  change _ ≤ c + 20 * C * M; omega

private theorem GFDerives.iffTrans {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {A B D : PForm} {c₁ c₂ : Nat}
    (h₁ : GFDerives hyps avail (A.iff B) c₁) (h₂ : GFDerives hyps avail (B.iff D) c₂) :
    GFDerives hyps avail (A.iff D)
      (c₁ + c₂ + 20 * C * (A.formSize + B.formSize + D.formSize)) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  let M := A.formSize + B.formSize + D.formSize
  have hM : 1 ≤ M := by dsimp only [M]; have := PForm.formSize_pos A; omega
  have ht : GFDerives hyps avail ((A.iff B).imp ((B.iff D).imp (A.iff D))) (C * M) :=
    GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
      (fun k => if k = 0 then A else if k = 1 then B else D) hM
      (fun k => by split <;> (try split) <;> (dsimp only [M]; omega))
  refine (GFDerives.mp (GFDerives.mp ht h₁) h₂).mono (fun _ x => x) ?_
  have hsz : ((B.iff D).imp (A.iff D)).formSize + (A.iff D).formSize ≤ 18 * M := by
    dsimp only [M]; simp only [PForm.formSize, PForm.formSize_iff]
    have := PForm.formSize_pos A; have := PForm.formSize_pos B; have := PForm.formSize_pos D; omega
  have h18 : 18 * M ≤ 18 * (C * M) := Nat.mul_le_mul_left 18 (Nat.le_mul_of_pos_left M htc)
  have h20 : 20 * C * M = 20 * (C * M) := Nat.mul_assoc 20 C M
  change _ ≤ c₁ + c₂ + 20 * C * M; omega

private theorem GFDerives.iffToImp {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {A B : PForm} {c : Nat}
    (h : GFDerives hyps avail (A.iff B) c) :
    GFDerives hyps avail (A.imp B) (c + 5 * C * (A.formSize + B.formSize)) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  let M := A.formSize + B.formSize
  have hM : 1 ≤ M := by dsimp only [M]; have := PForm.formSize_pos A; omega
  have ht : GFDerives hyps avail ((A.iff B).imp (A.imp B)) (C * M) :=
    GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffToImp (by simp)
      (fun k => if k = 0 then A else B) hM (fun k => by split <;> (dsimp only [M]; omega))
  refine (GFDerives.mp ht h).mono (fun _ x => x) ?_
  have hsz : (A.imp B).formSize ≤ 2 * M := by
    dsimp only [M]; simp only [PForm.formSize]; have := PForm.formSize_pos A; omega
  have h2 : 2 * M ≤ 2 * (C * M) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left M htc)
  have h5 : 5 * C * M = 5 * (C * M) := Nat.mul_assoc 5 C M
  change _ ≤ c + 5 * C * M; omega

private theorem GFDerives.iffToImpRev {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {A B : PForm} {c : Nat}
    (h : GFDerives hyps avail (A.iff B) c) :
    GFDerives hyps avail (B.imp A) (c + 5 * C * (A.formSize + B.formSize)) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  let M := A.formSize + B.formSize
  have hM : 1 ≤ M := by dsimp only [M]; have := PForm.formSize_pos A; omega
  have ht : GFDerives hyps avail ((A.iff B).imp (B.imp A)) (C * M) :=
    GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffToImpRev (by simp)
      (fun k => if k = 0 then A else B) hM (fun k => by split <;> (dsimp only [M]; omega))
  refine (GFDerives.mp ht h).mono (fun _ x => x) ?_
  have hsz : (B.imp A).formSize ≤ 2 * M := by
    dsimp only [M]; simp only [PForm.formSize]; have := PForm.formSize_pos A; omega
  have h2 : 2 * M ≤ 2 * (C * M) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left M htc)
  have h5 : 5 * C * M = 5 * (C * M) := Nat.mul_assoc 5 C M
  change _ ≤ c + 5 * C * M; omega

private theorem GFDerives.iffContra {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {A B : PForm} {c : Nat}
    (h : GFDerives hyps avail (A.iff B) c) :
    GFDerives hyps avail (B.neg.imp A.neg) (c + 10 * C * (A.formSize + B.formSize)) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  let M := A.formSize + B.formSize
  have hM : 1 ≤ M := by dsimp only [M]; have := PForm.formSize_pos A; omega
  have ht : GFDerives hyps avail ((A.iff B).imp (B.neg.imp A.neg)) (C * M) :=
    GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffContra (by simp)
      (fun k => if k = 0 then A else B) hM (fun k => by split <;> (dsimp only [M]; omega))
  refine (GFDerives.mp ht h).mono (fun _ x => x) ?_
  have hsz : (B.neg.imp A.neg).formSize ≤ 5 * M := by
    dsimp only [M]; simp only [PForm.formSize, PForm.formSize_neg]
    have := PForm.formSize_pos A; have := PForm.formSize_pos B; omega
  have h5 : 5 * M ≤ 5 * (C * M) := Nat.mul_le_mul_left 5 (Nat.le_mul_of_pos_left M htc)
  have h10 : 10 * C * M = 10 * (C * M) := Nat.mul_assoc 10 C M
  change _ ≤ c + 10 * C * M; omega

private theorem GFDerives.iffNotTrue {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {A B : PForm} {c : Nat}
    (h : GFDerives hyps avail (A.iff B.neg) c) :
    GFDerives hyps avail (B.imp A.neg) (c + 10 * C * (A.formSize + B.formSize)) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  let M := A.formSize + B.formSize
  have hM : 1 ≤ M := by dsimp only [M]; have := PForm.formSize_pos A; omega
  have ht : GFDerives hyps avail ((A.iff B.neg).imp (B.imp A.neg)) (C * M) :=
    GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffNotTrue (by simp)
      (fun k => if k = 0 then A else B) hM (fun k => by split <;> (dsimp only [M]; omega))
  refine (GFDerives.mp ht h).mono (fun _ x => x) ?_
  have hsz : (B.imp A.neg).formSize ≤ 4 * M := by
    dsimp only [M]; simp only [PForm.formSize, PForm.formSize_neg]
    have := PForm.formSize_pos A; have := PForm.formSize_pos B; omega
  have h4 : 4 * M ≤ 4 * (C * M) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left M htc)
  have h10 : 10 * C * M = 10 * (C * M) := Nat.mul_assoc 10 C M
  change _ ≤ c + 10 * C * M; omega

private theorem GFDerives.iffNotFalse {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {A B : PForm} {c : Nat}
    (h : GFDerives hyps avail (A.iff B.neg) c) :
    GFDerives hyps avail (B.neg.imp A) (c + 10 * C * (A.formSize + B.formSize)) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  let M := A.formSize + B.formSize
  have hM : 1 ≤ M := by dsimp only [M]; have := PForm.formSize_pos A; omega
  have ht : GFDerives hyps avail ((A.iff B.neg).imp (B.neg.imp A)) (C * M) :=
    GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffNotFalse (by simp)
      (fun k => if k = 0 then A else B) hM (fun k => by split <;> (dsimp only [M]; omega))
  refine (GFDerives.mp ht h).mono (fun _ x => x) ?_
  have hsz : (B.neg.imp A).formSize ≤ 4 * M := by
    dsimp only [M]; simp only [PForm.formSize, PForm.formSize_neg]
    have := PForm.formSize_pos A; have := PForm.formSize_pos B; omega
  have h4 : 4 * M ≤ 4 * (C * M) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left M htc)
  have h10 : 10 * C * M = 10 * (C * M) := Nat.mul_assoc 10 C M
  change _ ≤ c + 10 * C * M; omega

private theorem gate_hyp_at {hyps : List PForm} {vc : Nat} {gs_full : List OracleCircuit.Gate}
    (hgate_hyps : ∀ (i : Nat) (hi : i < gs_full.length),
      (PForm.var (vc + i)).iff (tseitinGateDef vc (gs_full[i]'hi)) ∈ hyps)
    {gs₁ mid rest : List OracleCircuit.Gate} (hgs : gs₁ ++ (mid ++ rest) = gs_full)
    (k : Nat) (hk : k < mid.length) {g : OracleCircuit.Gate} (hg : mid[k]'hk = g) :
    (PForm.var (vc + (gs₁.length + k))).iff (tseitinGateDef vc g) ∈ hyps := by
  have hlt : gs₁.length + k < gs_full.length := by
    rw [← hgs, List.length_append, List.length_append]; omega
  have hm := hgate_hyps (gs₁.length + k) hlt
  have hge : gs_full[gs₁.length + k]'hlt = g := by
    subst hgs
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    have hk' : gs₁.length + k - gs₁.length < mid.length := by omega
    rw [List.getElem_append_left hk']
    simpa only [Nat.add_sub_cancel_left] using hg
  rwa [hge] at hm

private theorem gf_compileUnivRedMux_freeze {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps avail : List PForm} {vc : Nat} {gs_full : List OracleCircuit.Gate}
    (hgate_hyps : ∀ (i : Nat) (hi : i < gs_full.length),
      (PForm.var (vc + i)).iff (tseitinGateDef vc (gs_full[i]'hi)) ∈ hyps)
    (u : Nat) (wireOf : Nat → Nat) :
    ∀ (ss : List QEFStep) (alive out : Nat) (gs ext_tail : List OracleCircuit.Gate),
      (compileUnivRedMux u wireOf ss alive out gs).1 ++ ext_tail = gs_full →
      GFDerives hyps avail
        ((PForm.var (vc + alive)).neg.imp
          ((PForm.var (vc + out)).iff
            (PForm.var (vc + (compileUnivRedMux u wireOf ss alive out gs).2.2))))
        (ss.length * (5000 * C) + 100 * C) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  intro ss; induction ss with
  | nil =>
      intro alive out gs ext_tail _
      have hrefl : GFDerives hyps avail ((PForm.var (vc + out)).iff (PForm.var (vc + out))) (C * 1) :=
        GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffRefl (by simp)
          (fun _ => PForm.var (vc + out)) (Nat.le_refl 1) (fun _ => Nat.le_refl 1)
      have hk := GFDerives.axK (hyps := hyps) (avail := avail)
        ((PForm.var (vc + out)).iff (PForm.var (vc + out))) (PForm.var (vc + alive)).neg
      refine (GFDerives.mp hk hrefl).mono (fun _ x => x) ?_
      simp only [PForm.formSize, PForm.formSize_iff, PForm.formSize_neg, List.length_nil]
      omega
  | cons s ss ih =>
      intro alive out gs ext_tail hfull
      cases s with
      | prop _ =>
          refine (ih alive out gs ext_tail hfull).mono (fun _ x => x) ?_
          simp only [List.length_cons]; rw [Nat.succ_mul ss.length]; omega
      | univRed u' b idx concl =>
          by_cases hu : u' = u
          · subst hu
            dsimp only [compileUnivRedMux] at hfull ⊢
            simp only [beq_self_eq_true, ↓reduceIte] at hfull ⊢
            set gs₁ := (compilePFormPure wireOf concl gs).1
            set wc := (compilePFormPure wireOf concl gs).2
            let wFal := gs₁.length
            let wFire := wFal + 1
            let wAlive' := wFal + 2
            have hstep_al : ∀ (rest : List OracleCircuit.Gate),
                gs₁ ++ ([.neg wc, .conj alive wFal, .conj alive wc] ++ rest) = gs_full →
                GFDerives hyps avail ((PForm.var (vc + alive)).neg.imp (PForm.var (vc + wAlive')).neg)
                  (300 * C) := by
              intro rest hgs
              have hax : (PForm.var (vc + wAlive')).iff
                  ((PForm.var (vc + alive)).and (PForm.var (vc + wc))) ∈ hyps :=
                gate_hyp_at hgate_hyps hgs 2 (by simp) rfl
              have hnl : GFDerives hyps avail
                  ((PForm.var (vc + alive)).neg.imp ((PForm.var (vc + alive)).and (PForm.var (vc + wc))).neg)
                  (C * 1) :=
                GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sNotLeftNotAnd (by simp)
                  (fun k => if k = 0 then PForm.var (vc + alive) else PForm.var (vc + wc))
                  (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
              have hc := GFDerives.iffContra hC (GFDerives.of_hyp (avail := avail) hax)
              refine (GFDerives.impTrans hC hnl hc).mono (fun _ x => x) ?_
              simp only [PForm.formSize, PForm.formSize_iff, PForm.formSize_and, PForm.formSize_neg]
              omega
            cases b with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hfull ⊢
                let gs₂ := gs₁ ++ [.neg wc, .conj alive wFal, .conj alive wc]
                obtain ⟨e₂, he₂⟩ := compileUnivRedMux_extends u' wireOf ss wAlive' out gs₂
                have hgs_al : gs₁ ++ ([.neg wc, .conj alive wFal, .conj alive wc] ++ (e₂ ++ ext_tail)) =
                    gs_full := by
                  rw [← hfull, he₂]; dsimp only [gs₂]; simp only [List.append_assoc]
                have hal := hstep_al (e₂ ++ ext_tail) hgs_al
                have hrec := ih wAlive' out gs₂ ext_tail hfull
                refine (GFDerives.impTrans hC hal hrec).mono (fun _ x => x) ?_
                simp only [PForm.formSize, PForm.formSize_iff, PForm.formSize_neg, List.length_cons]
                rw [Nat.succ_mul ss.length]; omega
            | true =>
                simp only [↓reduceIte] at hfull ⊢
                let wNo := wFal + 3
                let wNf := wFal + 4
                let wAnd := wFal + 5
                let wOut' := wFal + 6
                let gs₂ := gs₁ ++ [.neg wc, .conj alive wFal, .conj alive wc,
                  .neg out, .neg wFire, .conj wNo wNf, .neg wAnd]
                obtain ⟨e₂, he₂⟩ := compileUnivRedMux_extends u' wireOf ss wAlive' wOut' gs₂
                have hgs_eq : gs₁ ++ ([.neg wc, .conj alive wFal, .conj alive wc,
                    .neg out, .neg wFire, .conj wNo wNf, .neg wAnd] ++ (e₂ ++ ext_tail)) = gs_full := by
                  rw [← hfull, he₂]; dsimp only [gs₂]; simp only [List.append_assoc]
                have hgs_al : gs₁ ++ ([.neg wc, .conj alive wFal, .conj alive wc] ++
                    ([.neg out, .neg wFire, .conj wNo wNf, .neg wAnd] ++ (e₂ ++ ext_tail))) = gs_full := by
                  rw [← hgs_eq]; rfl
                have hal := hstep_al _ hgs_al
                have haxFire : (PForm.var (vc + wFire)).iff
                    ((PForm.var (vc + alive)).and (PForm.var (vc + wFal))) ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 1 (by simp) rfl
                have haxNo : (PForm.var (vc + wNo)).iff (PForm.var (vc + out)).neg ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 3 (by simp) rfl
                have haxNf : (PForm.var (vc + wNf)).iff (PForm.var (vc + wFire)).neg ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 4 (by simp) rfl
                have haxAnd : (PForm.var (vc + wAnd)).iff
                    ((PForm.var (vc + wNo)).and (PForm.var (vc + wNf))) ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 5 (by simp) rfl
                have haxOut' : (PForm.var (vc + wOut')).iff (PForm.var (vc + wAnd)).neg ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 6 (by simp) rfl
                -- ¬alive → ¬wFire → wNf
                have hnl_f : GFDerives hyps avail
                    ((PForm.var (vc + alive)).neg.imp ((PForm.var (vc + alive)).and (PForm.var (vc + wFal))).neg)
                    (C * 1) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sNotLeftNotAnd (by simp)
                    (fun k => if k = 0 then PForm.var (vc + alive) else PForm.var (vc + wFal))
                    (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
                have hnf1 := GFDerives.impTrans hC hnl_f
                  (GFDerives.iffContra hC (GFDerives.of_hyp (avail := avail) haxFire))
                have hnf2 := GFDerives.impTrans hC hnf1
                  (GFDerives.iffNotFalse hC (GFDerives.of_hyp (avail := avail) haxNf))
                -- wNf → ((wNo ∧ wNf) ↔ wNo) → (wAnd ↔ wNo) → (¬wAnd ↔ ¬wNo) → (wOut' ↔ ¬wNo)
                have hrAnd : GFDerives hyps avail
                    ((PForm.var (vc + wNf)).imp
                      (((PForm.var (vc + wNo)).and (PForm.var (vc + wNf))).iff (PForm.var (vc + wNo))))
                    (C * 1) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sRightTrueAndIff (by simp)
                    (fun k => if k = 0 then PForm.var (vc + wNo) else PForm.var (vc + wNf))
                    (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
                have ht_and : GFDerives hyps avail
                    (((PForm.var (vc + wAnd)).iff ((PForm.var (vc + wNo)).and (PForm.var (vc + wNf)))).imp
                      ((((PForm.var (vc + wNo)).and (PForm.var (vc + wNf))).iff (PForm.var (vc + wNo))).imp
                        ((PForm.var (vc + wAnd)).iff (PForm.var (vc + wNo)))))
                    (C * 7) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
                    (fun k => if k = 0 then PForm.var (vc + wAnd)
                      else if k = 1 then (PForm.var (vc + wNo)).and (PForm.var (vc + wNf))
                      else PForm.var (vc + wNo))
                    (by decide) (fun k => by
                      split <;> (try split) <;> (simp [PForm.formSize, PForm.formSize_and]))
                have h_and_imp := GFDerives.mp ht_and (GFDerives.of_hyp (avail := avail) haxAnd)
                have h_nf_and := GFDerives.impTrans hC hrAnd h_and_imp
                have ht_neg : GFDerives hyps avail
                    (((PForm.var (vc + wAnd)).iff (PForm.var (vc + wNo))).imp
                      ((PForm.var (vc + wAnd)).neg.iff (PForm.var (vc + wNo)).neg))
                    (C * 1) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffNeg (by simp)
                    (fun k => if k = 0 then PForm.var (vc + wAnd) else PForm.var (vc + wNo))
                    (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
                have h_nf_nand := GFDerives.impTrans hC h_nf_and ht_neg
                -- (wOut' ↔ ¬wAnd) + (¬wAnd ↔ ¬wNo) → (wOut' ↔ ¬wNo)
                have ht_out1 : GFDerives hyps avail
                    (((PForm.var (vc + wOut')).iff (PForm.var (vc + wAnd)).neg).imp
                      (((PForm.var (vc + wAnd)).neg.iff (PForm.var (vc + wNo)).neg).imp
                        ((PForm.var (vc + wOut')).iff (PForm.var (vc + wNo)).neg)))
                    (C * 3) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
                    (fun k => if k = 0 then PForm.var (vc + wOut')
                      else if k = 1 then (PForm.var (vc + wAnd)).neg else (PForm.var (vc + wNo)).neg)
                    (by decide) (fun k => by
                      split <;> (try split) <;> (simp [PForm.formSize, PForm.formSize_neg]))
                have h_nf_out1 := GFDerives.impTrans hC h_nf_nand
                  (GFDerives.mp ht_out1 (GFDerives.of_hyp (avail := avail) haxOut'))
                -- Static equivalence: ¬wNo ↔ ¬¬out ↔ out
                have ht_no_neg : GFDerives hyps avail
                    (((PForm.var (vc + wNo)).iff (PForm.var (vc + out)).neg).imp
                      ((PForm.var (vc + wNo)).neg.iff (PForm.var (vc + out)).neg.neg))
                    (C * 3) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffNeg (by simp)
                    (fun k => if k = 0 then PForm.var (vc + wNo) else (PForm.var (vc + out)).neg)
                    (by decide) (fun k => by split <;> (simp [PForm.formSize, PForm.formSize_neg]))
                have h_nno_nnout := GFDerives.mp ht_no_neg (GFDerives.of_hyp (avail := avail) haxNo)
                have h_nnout_out : GFDerives hyps avail
                    ((PForm.var (vc + out)).neg.neg.iff (PForm.var (vc + out))) (C * 1) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sNegNegIff (by simp)
                    (fun _ => PForm.var (vc + out)) (Nat.le_refl 1) (fun _ => Nat.le_refl 1)
                have h_nno_out := GFDerives.iffTrans hC h_nno_nnout h_nnout_out
                -- Lift (wOut' ↔ ¬wNo) to (wOut' ↔ out) then symm to (out ↔ wOut')
                have ht_tr_final : GFDerives hyps avail
                    (((PForm.var (vc + wOut')).iff (PForm.var (vc + wNo)).neg).imp
                      ((((PForm.var (vc + wNo)).neg.iff (PForm.var (vc + out))).imp
                        ((PForm.var (vc + wOut')).iff (PForm.var (vc + out))))))
                    (C * 3) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
                    (fun k => if k = 0 then PForm.var (vc + wOut')
                      else if k = 1 then (PForm.var (vc + wNo)).neg else PForm.var (vc + out))
                    (by decide) (fun k => by
                      split <;> (try split) <;> (simp [PForm.formSize, PForm.formSize_neg]))
                have h_nf_out2 := GFDerives.liftImp2 ht_tr_final h_nf_out1
                  (GFDerives.mp (GFDerives.axK _ _) h_nno_out)
                have ht_sym : GFDerives hyps avail
                    (((PForm.var (vc + wOut')).iff (PForm.var (vc + out))).imp
                      ((PForm.var (vc + out)).iff (PForm.var (vc + wOut'))))
                    (C * 1) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffSymm (by simp)
                    (fun k => if k = 0 then PForm.var (vc + wOut') else PForm.var (vc + out))
                    (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
                have h_al_step := GFDerives.impTrans hC hnf2 (GFDerives.impTrans hC h_nf_out2 ht_sym)
                -- Combine with IH via hal and sIffTrans
                have hrec := ih wAlive' wOut' gs₂ ext_tail hfull
                have h_al_rec := GFDerives.impTrans hC hal hrec
                let wFin := (compileUnivRedMux u' wireOf ss wAlive' wOut' gs₂).2.2
                have ht_comb : GFDerives hyps avail
                    (((PForm.var (vc + out)).iff (PForm.var (vc + wOut'))).imp
                      (((PForm.var (vc + wOut')).iff (PForm.var (vc + wFin))).imp
                        ((PForm.var (vc + out)).iff (PForm.var (vc + wFin)))))
                    (C * 1) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
                    (fun k => if k = 0 then PForm.var (vc + out)
                      else if k = 1 then PForm.var (vc + wOut') else PForm.var (vc + wFin))
                    (Nat.le_refl 1) (fun k => by split <;> (try split) <;> exact Nat.le_refl 1)
                refine (GFDerives.liftImp2 ht_comb h_al_step h_al_rec).mono (fun _ x => x) ?_
                simp only [PForm.formSize, PForm.formSize_iff, PForm.formSize_and, PForm.formSize_neg,
                  List.length_cons]
                rw [Nat.succ_mul ss.length]; omega
          · simp only [compileUnivRedMux, beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte] at hfull ⊢
            refine (ih alive out gs ext_tail hfull).mono (fun _ x => x) ?_
            simp only [List.length_cons]; rw [Nat.succ_mul ss.length]; omega

private theorem subst_pformSubstBool_comm {keepBound oldBase newBase u : Nat}
    (hu : u < keepBound) (hk : keepBound ≤ newBase) (b : Bool) :
    ∀ φ : PForm,
      (pformSubstBool u b φ).subst (shiftVarMap keepBound oldBase newBase) =
        pformSubstBool u b (φ.subst (shiftVarMap keepBound oldBase newBase))
  | .bot => rfl
  | .var v => by
      dsimp only [pformSubstBool, PForm.subst]
      by_cases hvu : v = u
      · subst hvu
        simp only [shiftVarMap, hu, ↓reduceIte, PForm.subst]
        cases b <;> rfl
      · by_cases h1 : v < keepBound
        · simp only [hvu, ↓reduceIte, shiftVarMap, h1, PForm.subst]
        · by_cases h2 : v < oldBase
          · simp only [hvu, ↓reduceIte, shiftVarMap, h1, h2, PForm.subst]
          · have hne : newBase + (v - oldBase) ≠ u := by omega
            simp only [hvu, ↓reduceIte, shiftVarMap, h1, h2, PForm.subst, hne]
  | .imp α β => by
      simp only [pformSubstBool, PForm.subst]
      exact congrArg₂ PForm.imp (subst_pformSubstBool_comm hu hk b α) (subst_pformSubstBool_comm hu hk b β)

private theorem gf_compileUnivRedMux_step_at {C : Nat} (hC : transferSchemaConst ≤ C)
    {hyps : List PForm} {vc : Nat} {gs_full : List OracleCircuit.Gate}
    (hgate_hyps : ∀ (i : Nat) (hi : i < gs_full.length),
      (PForm.var (vc + i)).iff (tseitinGateDef vc (gs_full[i]'hi)) ∈ hyps)
    (h0_fal : ∃ h0 : 0 < gs_full.length, gs_full[0]'h0 = .falsum)
    (u : Nat) (wireOf : Nat → Nat) (σ : Nat → PForm) (hσ_sz : ∀ v, (σ v).formSize ≤ 1)
    (b : Bool) (idx : Nat) (concl φ₀ : PForm) (tail : List QEFStep)
    (hconcl_sub : concl.subst σ = pformSubstBool u b (φ₀.subst σ)) :
    ∀ (P : List QEFStep) (avail : List PForm) (alive out : Nat)
      (gs ext_tail : List OracleCircuit.Gate),
      (compileUnivRedMux u wireOf (P ++ .univRed u b idx concl :: tail) alive out gs).1 ++ ext_tail =
        gs_full →
      PForm.var (vc + alive) ∈ avail →
      (PForm.var (vc + out)).neg ∈ avail →
      (PForm.var u).iff
        (PForm.var (vc + (compileUnivRedMux u wireOf (P ++ .univRed u b idx concl :: tail)
          alive out gs).2.2)) ∈ hyps →
      φ₀.subst σ ∈ avail →
      (∀ s ∈ P, ∀ b' idx' c', s = .univRed u b' idx' c' →
        c'.subst σ ∈ avail ∧
        (∀ v : Nat, c'.occursIn v = true → (PForm.var (vc + wireOf v)).iff (σ v) ∈ avail)) →
      (∀ v : Nat, concl.occursIn v = true → (PForm.var (vc + wireOf v)).iff (σ v) ∈ avail) →
      GFDerives hyps avail (concl.subst σ)
        (400 * C * (PForm.listFormSize (P.map QEFStep.formula) ^ 2 + concl.formSize ^ 2) +
          1500 * C * φ₀.formSize ^ 2 +
          (P.length + tail.length + 2) * (6000 * C)) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  have hsub_sz : ∀ ψ : PForm, (ψ.subst σ).formSize ≤ ψ.formSize := fun ψ => by
    have := PForm.formSize_subst_le σ ψ 1 (Nat.le_refl 1) (fun v _ => hσ_sz v)
    simpa only [Nat.mul_one] using this
  intro P; induction P with
  | nil =>
      intro avail alive out gs ext_tail hfull hal_av hout_av hu_eq hφ₀_av _ hconcl_v
      dsimp only [List.nil_append, compileUnivRedMux] at hfull hu_eq
      simp only [beq_self_eq_true, ↓reduceIte] at hfull hu_eq
      set gs₁ := (compilePFormPure wireOf concl gs).1
      set wc := (compilePFormPure wireOf concl gs).2
      let wFal := gs₁.length
      let wFire := wFal + 1
      let wAlive' := wFal + 2
      let A := concl.subst σ
      let H := A.neg
      let cB := if b then PForm.top else PForm.bot
      have hA_le : A.formSize ≤ concl.formSize := hsub_sz concl
      have hA_pos : 1 ≤ A.formSize := PForm.formSize_pos A
      have hφ₀_le : (φ₀.subst σ).formSize ≤ φ₀.formSize := hsub_sz φ₀
      have hφ₀_pos : 1 ≤ φ₀.formSize := PForm.formSize_pos φ₀
      have hcB_sz : cB.formSize ≤ 3 := by dsimp only [cB]; cases b <;> simp [PForm.formSize, PForm.formSize_top]
      -- Finish given `hH_out : H → (var u ↔ cB)` of cost `cOut`
      have hfinish : ∀ cOut : Nat,
          GFDerives hyps avail (H.imp ((PForm.var u).iff cB)) cOut →
          GFDerives hyps avail A
            (cOut + 1000 * C * φ₀.formSize ^ 2 + 120 * C * (A.formSize + φ₀.formSize + 10)) := by
        intro cOut hH_u
        have hsub := gf_iff_substBool hC (hyps := hyps) (avail := avail) u b (φ₀.subst σ)
        rw [← hconcl_sub] at hsub
        have hH_iff := GFDerives.impTrans hC hH_u hsub
        have ht_imp : GFDerives hyps avail (((φ₀.subst σ).iff A).imp ((φ₀.subst σ).imp A))
            (C * (A.formSize + φ₀.formSize)) :=
          GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffToImp (by simp)
            (fun k => if k = 0 then φ₀.subst σ else A) (by omega)
            (fun k => by split <;> omega)
        have hH_imp := GFDerives.impTrans hC hH_iff ht_imp
        have hH_A := GFDerives.mp
          (GFDerives.mp (GFDerives.axS (hyps := hyps) (avail := avail) H (φ₀.subst σ) A) hH_imp)
          (GFDerives.mp (GFDerives.axK (hyps := hyps) (avail := avail) (φ₀.subst σ) H)
            (GFDerives.of_avail hφ₀_av))
        have hbc : GFDerives hyps avail ((A.neg.imp A).imp A) (C * A.formSize) :=
          GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sByContra (by simp)
            (fun _ => A) hA_pos (fun _ => Nat.le_refl _)
        refine (GFDerives.mp hbc hH_A).mono (fun _ x => x) ?_
        have hsq_le : (φ₀.subst σ).formSize ^ 2 ≤ φ₀.formSize ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hφ₀_le hφ₀_le
        have h1000 := Nat.mul_le_mul_left (1000 * C) hsq_le
        have hsz_lin : ((H.imp (φ₀.subst σ)).imp (H.imp A)).formSize + (H.imp A).formSize +
            (H.imp (φ₀.subst σ)).formSize + A.formSize +
            ((H.imp ((φ₀.subst σ).imp A)).imp ((H.imp (φ₀.subst σ)).imp (H.imp A))).formSize +
            ((φ₀.subst σ).imp (H.imp (φ₀.subst σ))).formSize +
            ((φ₀.subst σ).imp A).formSize + ((φ₀.subst σ).iff A).formSize +
            H.formSize + ((PForm.var u).iff cB).formSize ≤
            30 * (A.formSize + φ₀.formSize + 10) := by
          dsimp only [H]; simp only [PForm.formSize, PForm.formSize_iff, PForm.formSize_neg]; omega
        have hC_lin : 30 * (A.formSize + φ₀.formSize + 10) ≤
            30 * (C * (A.formSize + φ₀.formSize + 10)) :=
          Nat.mul_le_mul_left 30 (Nat.le_mul_of_pos_left _ htc)
        have hM1 : C * (A.formSize + φ₀.formSize) ≤ C * (A.formSize + φ₀.formSize + 10) :=
          Nat.mul_le_mul_left C (by omega)
        have hM2 : C * A.formSize ≤ C * (A.formSize + φ₀.formSize + 10) :=
          Nat.mul_le_mul_left C (by omega)
        have h67 : ∀ x : Nat, 6 * C * (7 * x) = 42 * (C * x) := fun x => by
          rw [← Nat.mul_assoc, Nat.mul_right_comm 6 C 7, show (6 : Nat) * 7 = 42 from rfl,
            Nat.mul_assoc 42 C x]
        have h6a : 6 * C * (H.formSize + ((PForm.var u).iff cB).formSize + ((φ₀.subst σ).iff A).formSize) ≤
            42 * (C * (A.formSize + φ₀.formSize + 10)) := by
          have ha : H.formSize + ((PForm.var u).iff cB).formSize + ((φ₀.subst σ).iff A).formSize ≤
              7 * (A.formSize + φ₀.formSize + 10) := by
            dsimp only [H]; simp only [PForm.formSize, PForm.formSize_iff, PForm.formSize_neg]; omega
          exact Nat.le_trans (Nat.mul_le_mul_left (6 * C) ha) (Nat.le_of_eq (h67 _))
        have h6b : 6 * C * (H.formSize + ((φ₀.subst σ).iff A).formSize + ((φ₀.subst σ).imp A).formSize) ≤
            42 * (C * (A.formSize + φ₀.formSize + 10)) := by
          have hb : H.formSize + ((φ₀.subst σ).iff A).formSize + ((φ₀.subst σ).imp A).formSize ≤
              7 * (A.formSize + φ₀.formSize + 10) := by
            dsimp only [H]; simp only [PForm.formSize, PForm.formSize_iff, PForm.formSize_neg]; omega
          exact Nat.le_trans (Nat.mul_le_mul_left (6 * C) hb) (Nat.le_of_eq (h67 _))
        have h120 : 120 * C * (A.formSize + φ₀.formSize + 10) =
            120 * (C * (A.formSize + φ₀.formSize + 10)) := Nat.mul_assoc 120 C _
        dsimp only [A] at *
        omega
      have hA_sq : A.formSize ≤ concl.formSize ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_trans hA_le (Nat.le_mul_of_pos_left _ (PForm.formSize_pos concl))
      have hφ_sq : φ₀.formSize ≤ φ₀.formSize ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ hφ₀_pos
      have h120_le : 120 * C * (A.formSize + φ₀.formSize + 10) ≤
          120 * C * concl.formSize ^ 2 + 120 * C * φ₀.formSize ^ 2 + 1200 * C := by
        simp only [Nat.mul_add]
        have ha := Nat.mul_le_mul_left (120 * C) hA_sq
        have hb := Nat.mul_le_mul_left (120 * C) hφ_sq
        have hc : 120 * C * 10 = 1200 * C := by rw [Nat.mul_right_comm]
        omega
      have hH_sz : H.formSize = A.formSize + 2 := by dsimp only [H]; simp [PForm.formSize_neg]
      have hA_c : ∀ k : Nat, k * C * A.formSize ≤ k * C * concl.formSize ^ 2 := fun k =>
        Nat.mul_le_mul_left (k * C) hA_sq
      have h400_eq : 400 * C * (0 ^ 2 + concl.formSize ^ 2) =
          200 * C * concl.formSize ^ 2 + 120 * C * concl.formSize ^ 2 + 80 * C * concl.formSize ^ 2 := by
        simp only [Nat.pow_two, Nat.mul_zero, Nat.zero_add, ← Nat.add_mul]
      have h1500_eq : 1500 * C * φ₀.formSize ^ 2 =
          1000 * C * φ₀.formSize ^ 2 + 120 * C * φ₀.formSize ^ 2 + 380 * C * φ₀.formSize ^ 2 := by
        simp only [← Nat.add_mul]
      have htail_le : tail.length * (5000 * C) + 6000 * C ≤ (0 + tail.length + 2) * (6000 * C) := by
        have h1 : tail.length * (5000 * C) ≤ tail.length * (6000 * C) :=
          Nat.mul_le_mul_left tail.length (Nat.mul_le_mul_right C (by decide : 5000 ≤ 6000))
        rw [Nat.zero_add, Nat.add_mul]
        have h2 : 2 * (6000 * C) = 12000 * C := by rw [← Nat.mul_assoc]
        omega
      have h20A : 20 * A.formSize ≤ 20 * C * concl.formSize ^ 2 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 20 htc)) (hA_c 20)
      have hmul_k : ∀ a k : Nat, a * C * k = (a * k) * C := fun a k => by rw [Nat.mul_right_comm]
      have h10c := hA_c 10; have h6c := hA_c 6
      have h80s : 80 * C * concl.formSize ^ 2 =
          10 * C * concl.formSize ^ 2 + 6 * C * concl.formSize ^ 2 + 6 * C * concl.formSize ^ 2 +
          6 * C * concl.formSize ^ 2 + 6 * C * concl.formSize ^ 2 + 6 * C * concl.formSize ^ 2 +
          6 * C * concl.formSize ^ 2 + 20 * C * concl.formSize ^ 2 + 6 * C * concl.formSize ^ 2 +
          8 * C * concl.formSize ^ 2 := by simp only [← Nat.add_mul]
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hfull hu_eq
          let gs₂ := gs₁ ++ [.neg wc, .conj alive wFal, .conj alive wc]
          obtain ⟨e₂, he₂⟩ := compileUnivRedMux_extends u wireOf tail wAlive' out gs₂
          have hgs_eq : gs₁ ++ ([.neg wc, .conj alive wFal, .conj alive wc] ++ (e₂ ++ ext_tail)) = gs_full := by
            rw [← hfull, he₂]; dsimp only [gs₂]; simp only [List.append_assoc]
          have hcomp := gf_compilePFormPure hC hgate_hyps h0_fal wireOf σ hσ_sz concl gs _ hgs_eq hconcl_v
          have hltAl : wAlive' < gs_full.length := by rw [← hgs_eq, List.length_append]; simp [wAlive', wFal]
          have haxAl : (PForm.var (vc + wAlive')).iff
              ((PForm.var (vc + alive)).and (PForm.var (vc + wc))) ∈ hyps := by
            have hm := hgate_hyps wAlive' hltAl
            have hg : gs_full[wAlive']'hltAl = .conj alive wc := by
              subst hgs_eq; rw [List.getElem_append_right (by simp [wAlive', wFal])]; simp [wAlive', wFal]
            rwa [hg] at hm
          -- H → ¬wc → ¬(alive ∧ wc) → ¬wAlive' → (out ↔ wFin)
          have hH_nwc := GFDerives.iffContra hC hcomp
          have hnr : GFDerives hyps avail
              ((PForm.var (vc + wc)).neg.imp ((PForm.var (vc + alive)).and (PForm.var (vc + wc))).neg)
              (C * 1) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sNotRightNotAnd (by simp)
              (fun k => if k = 0 then PForm.var (vc + alive) else PForm.var (vc + wc))
              (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
          have hH_nal := GFDerives.impTrans hC (GFDerives.impTrans hC hH_nwc hnr)
            (GFDerives.iffContra hC (GFDerives.of_hyp (avail := avail) haxAl))
          have hfrz := gf_compileUnivRedMux_freeze hC hgate_hyps (avail := avail)
            u wireOf tail wAlive' out gs₂ ext_tail hfull
          have hH_of := GFDerives.impTrans hC hH_nal hfrz
          -- Static: ¬out ⇒ out ↔ ⊥
          have hftb : GFDerives hyps avail
              ((PForm.var (vc + out)).neg.imp ((PForm.var (vc + out)).iff PForm.bot)) (C * 1) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sFalseToIffBot (by simp)
              (fun _ => PForm.var (vc + out)) (Nat.le_refl 1) (fun _ => Nat.le_refl 1)
          have hout_bot := GFDerives.mp hftb (GFDerives.of_avail hout_av)
          let wFin := (compileUnivRedMux u wireOf tail wAlive' out gs₂).2.2
          have ht_sym : GFDerives hyps avail
              (((PForm.var (vc + out)).iff (PForm.var (vc + wFin))).imp
                ((PForm.var (vc + wFin)).iff (PForm.var (vc + out)))) (C * 1) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffSymm (by simp)
              (fun k => if k = 0 then PForm.var (vc + out) else PForm.var (vc + wFin))
              (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
          have hH_fo := GFDerives.impTrans hC hH_of ht_sym
          have ht_tr1 : GFDerives hyps avail
              (((PForm.var (vc + wFin)).iff (PForm.var (vc + out))).imp
                (((PForm.var (vc + out)).iff PForm.bot).imp ((PForm.var (vc + wFin)).iff PForm.bot))) (C * 1) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
              (fun k => if k = 0 then PForm.var (vc + wFin) else if k = 1 then PForm.var (vc + out) else PForm.bot)
              (Nat.le_refl 1) (fun k => by split <;> (try split) <;> exact Nat.le_refl 1)
          have hH_fb := GFDerives.liftImp2 ht_tr1 hH_fo (GFDerives.mp (GFDerives.axK _ _) hout_bot)
          have ht_tr2 : GFDerives hyps avail
              (((PForm.var u).iff (PForm.var (vc + wFin))).imp
                (((PForm.var (vc + wFin)).iff PForm.bot).imp ((PForm.var u).iff PForm.bot))) (C * 1) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sIffTrans (by simp)
              (fun k => if k = 0 then PForm.var u else if k = 1 then PForm.var (vc + wFin) else PForm.bot)
              (Nat.le_refl 1) (fun k => by split <;> (try split) <;> exact Nat.le_refl 1)
          have hH_ub := GFDerives.impTrans hC hH_fb
            (GFDerives.mp ht_tr2 (GFDerives.of_hyp (avail := avail) hu_eq))
          refine (hfinish _ hH_ub).mono (fun _ x => x) ?_
          simp only [List.map_nil, PForm.listFormSize, List.sum_nil, List.length_nil,
            PForm.formSize, PForm.formSize_iff, PForm.formSize_and, PForm.formSize_neg, hH_sz,
            Nat.mul_add] at *
          have h2A : 2 * (PForm.subst σ concl).formSize ≤ 8 * C * concl.formSize ^ 2 :=
            Nat.le_trans (Nat.mul_le_mul_left 2 hA_sq) (Nat.mul_le_mul_right _ (by omega : 2 ≤ 8 * C))
          rw [h400_eq, h1500_eq, h80s]
          try rw [hmul_k 10 1]
          try rw [hmul_k 10 5]
          try rw [hmul_k 6 1]
          try rw [hmul_k 6 2]
          try rw [hmul_k 6 3]
          try rw [hmul_k 6 5]
          try rw [hmul_k 6 7]
          try rw [hmul_k 6 9]
          try rw [hmul_k 6 11]
          dsimp only [A] at *
          omega
      | true =>
          simp only [↓reduceIte] at hfull hu_eq
          let wNo := wFal + 3
          let wNf := wFal + 4
          let wAnd := wFal + 5
          let wOut' := wFal + 6
          let gs₂ := gs₁ ++ [.neg wc, .conj alive wFal, .conj alive wc,
            .neg out, .neg wFire, .conj wNo wNf, .neg wAnd]
          obtain ⟨e₂, he₂⟩ := compileUnivRedMux_extends u wireOf tail wAlive' wOut' gs₂
          have hgs_eq : gs₁ ++ ([.neg wc, .conj alive wFal, .conj alive wc,
              .neg out, .neg wFire, .conj wNo wNf, .neg wAnd] ++ (e₂ ++ ext_tail)) = gs_full := by
            rw [← hfull, he₂]; dsimp only [gs₂]; simp only [List.append_assoc]
          have hcomp := gf_compilePFormPure hC hgate_hyps h0_fal wireOf σ hσ_sz concl gs _ hgs_eq hconcl_v
          have haxFal : (PForm.var (vc + wFal)).iff (PForm.var (vc + wc)).neg ∈ hyps := by
            simpa only [Nat.add_zero, tseitinGateDef] using gate_hyp_at (g := .neg wc) hgate_hyps hgs_eq 0 (by simp) rfl
          have haxFire : (PForm.var (vc + wFire)).iff
              ((PForm.var (vc + alive)).and (PForm.var (vc + wFal))) ∈ hyps :=
            gate_hyp_at hgate_hyps hgs_eq 1 (by simp) rfl
          have haxAl : (PForm.var (vc + wAlive')).iff
              ((PForm.var (vc + alive)).and (PForm.var (vc + wc))) ∈ hyps :=
            gate_hyp_at hgate_hyps hgs_eq 2 (by simp) rfl
          have haxNf : (PForm.var (vc + wNf)).iff (PForm.var (vc + wFire)).neg ∈ hyps :=
            gate_hyp_at hgate_hyps hgs_eq 4 (by simp) rfl
          have haxAnd : (PForm.var (vc + wAnd)).iff
              ((PForm.var (vc + wNo)).and (PForm.var (vc + wNf))) ∈ hyps :=
            gate_hyp_at hgate_hyps hgs_eq 5 (by simp) rfl
          have haxOut' : (PForm.var (vc + wOut')).iff (PForm.var (vc + wAnd)).neg ∈ hyps :=
            gate_hyp_at hgate_hyps hgs_eq 6 (by simp) rfl
          -- Chain `H → ¬wc` once so Branch 1 & Branch 2 share it without paying `200 * C * concl^2` twice
          have hH_nwc := GFDerives.iffContra hC hcomp
          let av1 := (H.imp (PForm.var (vc + wc)).neg) :: avail
          have hH_nwc_av : GFDerives hyps av1 (H.imp (PForm.var (vc + wc)).neg) 0 :=
            GFDerives.of_avail List.mem_cons_self
          have hnr1 : GFDerives hyps av1
              ((PForm.var (vc + wc)).neg.imp ((PForm.var (vc + alive)).and (PForm.var (vc + wc))).neg) (C * 1) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := av1) sNotRightNotAnd (by simp)
              (fun k => if k = 0 then PForm.var (vc + alive) else PForm.var (vc + wc))
              (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
          have hH_nal := GFDerives.impTrans hC (GFDerives.impTrans hC hH_nwc_av hnr1)
            (GFDerives.iffContra hC (GFDerives.of_hyp (avail := av1) haxAl))
          have hfrz := gf_compileUnivRedMux_freeze hC hgate_hyps (avail := av1) u wireOf tail wAlive' wOut'
            gs₂ ext_tail hfull
          let wFin := (compileUnivRedMux u wireOf tail wAlive' wOut' gs₂).2.2
          have ht_sym : GFDerives hyps av1
              (((PForm.var (vc + wOut')).iff (PForm.var (vc + wFin))).imp
                ((PForm.var (vc + wFin)).iff (PForm.var (vc + wOut')))) (C * 1) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := av1) sIffSymm (by simp)
              (fun k => if k = 0 then PForm.var (vc + wOut') else PForm.var (vc + wFin))
              (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
          have hH_fo := GFDerives.impTrans hC (GFDerives.impTrans hC hH_nal hfrz) ht_sym
          have hH_wFal := GFDerives.impTrans hC hH_nwc_av
            (GFDerives.iffNotFalse hC (GFDerives.of_hyp (avail := av1) haxFal))
          have ht_ai : GFDerives hyps av1
              ((PForm.var (vc + alive)).imp ((PForm.var (vc + wFal)).imp
                ((PForm.var (vc + alive)).and (PForm.var (vc + wFal))))) (C * 1) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := av1) sAndIntro (by simp)
              (fun k => if k = 0 then PForm.var (vc + alive) else PForm.var (vc + wFal))
              (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
          have h_fal_and := GFDerives.mp ht_ai (GFDerives.of_avail (List.mem_cons_of_mem _ hal_av))
          have h_fal_fire := GFDerives.impTrans hC h_fal_and
            (GFDerives.iffToImpRev hC (GFDerives.of_hyp (avail := av1) haxFire))
          have h_fire_nnf := GFDerives.iffNotTrue hC (GFDerives.of_hyp (avail := av1) haxNf)
          have hnr2 : GFDerives hyps av1
              ((PForm.var (vc + wNf)).neg.imp ((PForm.var (vc + wNo)).and (PForm.var (vc + wNf))).neg) (C * 1) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := av1) sNotRightNotAnd (by simp)
              (fun k => if k = 0 then PForm.var (vc + wNo) else PForm.var (vc + wNf))
              (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
          have h_nnf_nand := GFDerives.impTrans hC hnr2
            (GFDerives.iffContra hC (GFDerives.of_hyp (avail := av1) haxAnd))
          have h_nand_out := GFDerives.iffNotFalse hC (GFDerives.of_hyp (avail := av1) haxOut')
          have ht_top : GFDerives hyps av1
              ((PForm.var (vc + wOut')).imp ((PForm.var (vc + wOut')).iff PForm.top)) (C * 1) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := av1) sTrueToIffTop (by simp)
              (fun _ => PForm.var (vc + wOut')) (Nat.le_refl 1) (fun _ => Nat.le_refl 1)
          have h_fal_top := GFDerives.impTrans hC
            (GFDerives.impTrans hC
              (GFDerives.impTrans hC (GFDerives.impTrans hC h_fal_fire h_fire_nnf) h_nnf_nand)
              h_nand_out) ht_top
          have hH_ot := GFDerives.impTrans hC hH_wFal h_fal_top
          have ht_tr1 : GFDerives hyps av1
              (((PForm.var (vc + wFin)).iff (PForm.var (vc + wOut'))).imp
                (((PForm.var (vc + wOut')).iff PForm.top).imp ((PForm.var (vc + wFin)).iff PForm.top))) (C * 3) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := av1) sIffTrans (by simp)
              (fun k => if k = 0 then PForm.var (vc + wFin) else if k = 1 then PForm.var (vc + wOut') else PForm.top)
              (by decide) (fun k => by split <;> (try split) <;> (simp [PForm.formSize, PForm.formSize_top]))
          have hH_ft := GFDerives.liftImp2 ht_tr1 hH_fo hH_ot
          have ht_tr2 : GFDerives hyps av1
              (((PForm.var u).iff (PForm.var (vc + wFin))).imp
                (((PForm.var (vc + wFin)).iff PForm.top).imp ((PForm.var u).iff PForm.top))) (C * 3) :=
            GFDerives.of_tschema hC (hyps := hyps) (avail := av1) sIffTrans (by simp)
              (fun k => if k = 0 then PForm.var u else if k = 1 then PForm.var (vc + wFin) else PForm.top)
              (by decide) (fun k => by split <;> (try split) <;> (simp [PForm.formSize, PForm.formSize_top]))
          have hH_ut := GFDerives.chain hH_nwc (GFDerives.impTrans hC hH_ft
            (GFDerives.mp ht_tr2 (GFDerives.of_hyp (avail := av1) hu_eq)))
          refine (hfinish _ hH_ut).mono (fun _ x => x) ?_
          simp only [List.map_nil, PForm.listFormSize, List.sum_nil, List.length_nil,
            PForm.formSize, PForm.formSize_iff, PForm.formSize_and, PForm.formSize_neg, PForm.formSize_top,
            hH_sz, Nat.mul_add] at *
          rw [h400_eq, h1500_eq, h80s]
          try rw [hmul_k 10 1]
          try rw [hmul_k 6 1]
          try rw [hmul_k 6 2]
          try rw [hmul_k 6 3]
          try rw [hmul_k 6 9]
          try rw [hmul_k 6 11]
          try rw [hmul_k 6 13]
          try rw [hmul_k 6 15]
          dsimp only [A] at *
          omega
  | cons s ps ih =>
      intro avail alive out gs ext_tail hfull hal_av hout_av hu_eq hφ₀_av hP_ok hconcl_v
      cases s with
      | prop gs_p =>
          refine (ih avail alive out gs ext_tail hfull hal_av hout_av hu_eq hφ₀_av
            (fun t ht => hP_ok t (List.mem_cons_of_mem _ ht)) hconcl_v).mono (fun _ x => x) ?_
          have hle : PForm.listFormSize (ps.map QEFStep.formula) ≤
              PForm.listFormSize ((QEFStep.prop gs_p :: ps).map QEFStep.formula) := by
            simp only [List.map_cons, PForm.listFormSize, List.sum_cons]; omega
          have hsq := Nat.mul_le_mul hle hle
          simp only [Nat.pow_two, List.length_cons] at hsq ⊢
          have hm := Nat.mul_le_mul_left (400 * C) (Nat.add_le_add_right hsq (concl.formSize * concl.formSize))
          have hlen : ps.length + tail.length + 2 ≤ ps.length + 1 + tail.length + 2 := by omega
          have hm2 := Nat.mul_le_mul_right (6000 * C) hlen
          omega
      | univRed u' b' idx' c' =>
          by_cases hu : u' = u
          · subst hu
            dsimp only [List.cons_append, compileUnivRedMux] at hfull hu_eq
            simp only [beq_self_eq_true, ↓reduceIte] at hfull hu_eq
            obtain ⟨hc'_av, hc'_v⟩ := hP_ok _ List.mem_cons_self b' idx' c' rfl
            set gs₁ := (compilePFormPure wireOf c' gs).1
            set wc' := (compilePFormPure wireOf c' gs).2
            let wFal := gs₁.length
            let wFire := wFal + 1
            let wAlive' := wFal + 2
            have hsq_split : c'.formSize ^ 2 + PForm.listFormSize (ps.map QEFStep.formula) ^ 2 ≤
                PForm.listFormSize ((QEFStep.univRed u' b' idx' c' :: ps).map QEFStep.formula) ^ 2 := by
              simp only [List.map_cons, QEFStep.formula, PForm.listFormSize, List.sum_cons, Nat.pow_two]
              have h1 : (c'.formSize + (List.map PForm.formSize (List.map QEFStep.formula ps)).sum) *
                  (c'.formSize + (List.map PForm.formSize (List.map QEFStep.formula ps)).sum) =
                  c'.formSize * c'.formSize +
                    (List.map PForm.formSize (List.map QEFStep.formula ps)).sum *
                      (List.map PForm.formSize (List.map QEFStep.formula ps)).sum +
                    2 * (c'.formSize * (List.map PForm.formSize (List.map QEFStep.formula ps)).sum) := by
                simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm _ c'.formSize]; omega
              omega
            have hc'_le : (c'.subst σ).formSize ≤ c'.formSize := hsub_sz c'
            have hc'_sq : c'.formSize ≤ c'.formSize ^ 2 := by
              rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (PForm.formSize_pos c')
            have h5c : 5 * C * (c'.subst σ).formSize ≤ 5 * C * c'.formSize ^ 2 :=
              Nat.mul_le_mul_left (5 * C) (Nat.le_trans hc'_le hc'_sq)
            have h400_c : 400 * C * c'.formSize ^ 2 =
                200 * C * c'.formSize ^ 2 + 5 * C * c'.formSize ^ 2 + 195 * C * c'.formSize ^ 2 := by
              simp only [← Nat.add_mul]
            have hlen_step : (ps.length + tail.length + 2) * (6000 * C) + 6000 * C =
                (ps.length + 1 + tail.length + 2) * (6000 * C) := by
              rw [show ps.length + 1 + tail.length + 2 = (ps.length + tail.length + 2) + 1 by omega,
                Nat.add_mul (ps.length + tail.length + 2) 1, Nat.one_mul]
            cases b' with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hfull hu_eq
                let gs₂ := gs₁ ++ [.neg wc', .conj alive wFal, .conj alive wc']
                obtain ⟨e₂, he₂⟩ := compileUnivRedMux_extends u' wireOf
                  (ps ++ .univRed u' b idx concl :: tail) wAlive' out gs₂
                have hgs : gs₁ ++ ([.neg wc', .conj alive wFal, .conj alive wc'] ++ (e₂ ++ ext_tail)) =
                    gs_full := by
                  rw [← hfull, he₂]; dsimp only [gs₂]; simp only [List.append_assoc]
                have hcomp := gf_compilePFormPure hC hgate_hyps h0_fal wireOf σ hσ_sz c' gs _ hgs hc'_v
                have hwc'_der := GFDerives.mp (GFDerives.iffToImpRev hC hcomp) (GFDerives.of_avail hc'_av)
                have haxAl : (PForm.var (vc + wAlive')).iff
                    ((PForm.var (vc + alive)).and (PForm.var (vc + wc'))) ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs 2 (by simp) rfl
                have ht_ai : GFDerives hyps avail
                    ((PForm.var (vc + alive)).imp ((PForm.var (vc + wc')).imp
                      ((PForm.var (vc + alive)).and (PForm.var (vc + wc'))))) (C * 1) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := avail) sAndIntro (by simp)
                    (fun k => if k = 0 then PForm.var (vc + alive) else PForm.var (vc + wc'))
                    (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
                have h_al' := GFDerives.mp (GFDerives.iffToImpRev hC (GFDerives.of_hyp (avail := avail) haxAl))
                  (GFDerives.mp (GFDerives.mp ht_ai (GFDerives.of_avail hal_av)) hwc'_der)
                have hrec := ih (PForm.var (vc + wAlive') :: avail) wAlive' out gs₂ ext_tail hfull
                  List.mem_cons_self (List.mem_cons_of_mem _ hout_av) hu_eq
                  (List.mem_cons_of_mem _ hφ₀_av)
                  (fun t ht b₁ i₁ c₁ hteq => by
                    obtain ⟨h1, h2⟩ := hP_ok t (List.mem_cons_of_mem _ ht) b₁ i₁ c₁ hteq
                    exact ⟨List.mem_cons_of_mem _ h1, fun v hv => List.mem_cons_of_mem _ (h2 v hv)⟩)
                  (fun v hv => List.mem_cons_of_mem _ (hconcl_v v hv))
                refine (GFDerives.chain h_al' hrec).mono (fun _ x => x) ?_
                have h400 := Nat.mul_le_mul_left (400 * C) hsq_split
                simp only [Nat.mul_add, List.length_cons, PForm.formSize, PForm.formSize_iff,
                  PForm.formSize_and, PForm.formSize_neg] at h400 ⊢
                omega
            | true =>
                simp only [↓reduceIte] at hfull hu_eq
                let wNo := wFal + 3
                let wNf := wFal + 4
                let wAnd := wFal + 5
                let wOut' := wFal + 6
                let gs₂ := gs₁ ++ [.neg wc', .conj alive wFal, .conj alive wc',
                  .neg out, .neg wFire, .conj wNo wNf, .neg wAnd]
                obtain ⟨e₂, he₂⟩ := compileUnivRedMux_extends u' wireOf
                  (ps ++ .univRed u' b idx concl :: tail) wAlive' wOut' gs₂
                have hgs_eq : gs₁ ++ ([.neg wc', .conj alive wFal, .conj alive wc',
                    .neg out, .neg wFire, .conj wNo wNf, .neg wAnd] ++ (e₂ ++ ext_tail)) = gs_full := by
                  rw [← hfull, he₂]; dsimp only [gs₂]; simp only [List.append_assoc]
                have hcomp := gf_compilePFormPure hC hgate_hyps h0_fal wireOf σ hσ_sz c' gs _ hgs_eq hc'_v
                have hwc'_der := GFDerives.mp (GFDerives.iffToImpRev hC hcomp) (GFDerives.of_avail hc'_av)
                have haxFal : (PForm.var (vc + wFal)).iff (PForm.var (vc + wc')).neg ∈ hyps := by
                  simpa only [Nat.add_zero, tseitinGateDef] using
                    gate_hyp_at (g := .neg wc') hgate_hyps hgs_eq 0 (by simp) rfl
                have haxFire : (PForm.var (vc + wFire)).iff
                    ((PForm.var (vc + alive)).and (PForm.var (vc + wFal))) ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 1 (by simp) rfl
                have haxAl : (PForm.var (vc + wAlive')).iff
                    ((PForm.var (vc + alive)).and (PForm.var (vc + wc'))) ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 2 (by simp) rfl
                have haxNo : (PForm.var (vc + wNo)).iff (PForm.var (vc + out)).neg ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 3 (by simp) rfl
                have haxNf : (PForm.var (vc + wNf)).iff (PForm.var (vc + wFire)).neg ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 4 (by simp) rfl
                have haxAnd : (PForm.var (vc + wAnd)).iff
                    ((PForm.var (vc + wNo)).and (PForm.var (vc + wNf))) ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 5 (by simp) rfl
                have haxOut' : (PForm.var (vc + wOut')).iff (PForm.var (vc + wAnd)).neg ∈ hyps :=
                  gate_hyp_at hgate_hyps hgs_eq 6 (by simp) rfl
                let av1 := PForm.var (vc + wc') :: avail
                have ht_ai1 : GFDerives hyps av1
                    ((PForm.var (vc + alive)).imp ((PForm.var (vc + wc')).imp
                      ((PForm.var (vc + alive)).and (PForm.var (vc + wc'))))) (C * 1) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := av1) sAndIntro (by simp)
                    (fun k => if k = 0 then PForm.var (vc + alive) else PForm.var (vc + wc'))
                    (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
                have h_al' := GFDerives.mp (GFDerives.iffToImpRev hC (GFDerives.of_hyp (avail := av1) haxAl))
                  (GFDerives.mp (GFDerives.mp ht_ai1 (GFDerives.of_avail (List.mem_cons_of_mem _ hal_av)))
                    (GFDerives.of_avail List.mem_cons_self))
                let av2 := PForm.var (vc + wAlive') :: av1
                have h_nfal := GFDerives.mp (GFDerives.iffNotTrue hC (GFDerives.of_hyp (avail := av2) haxFal))
                  (GFDerives.of_avail (List.mem_cons_of_mem _ List.mem_cons_self))
                have hnr : GFDerives hyps av2
                    ((PForm.var (vc + wFal)).neg.imp ((PForm.var (vc + alive)).and (PForm.var (vc + wFal))).neg)
                    (C * 1) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := av2) sNotRightNotAnd (by simp)
                    (fun k => if k = 0 then PForm.var (vc + alive) else PForm.var (vc + wFal))
                    (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
                have h_nfire := GFDerives.mp (GFDerives.iffContra hC (GFDerives.of_hyp (avail := av2) haxFire))
                  (GFDerives.mp hnr h_nfal)
                have h_nf := GFDerives.mp (GFDerives.iffNotFalse hC (GFDerives.of_hyp (avail := av2) haxNf)) h_nfire
                have h_no := GFDerives.mp (GFDerives.iffNotFalse hC (GFDerives.of_hyp (avail := av2) haxNo))
                  (GFDerives.of_avail (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hout_av)))
                have ht_ai2 : GFDerives hyps av2
                    ((PForm.var (vc + wNo)).imp ((PForm.var (vc + wNf)).imp
                      ((PForm.var (vc + wNo)).and (PForm.var (vc + wNf))))) (C * 1) :=
                  GFDerives.of_tschema hC (hyps := hyps) (avail := av2) sAndIntro (by simp)
                    (fun k => if k = 0 then PForm.var (vc + wNo) else PForm.var (vc + wNf))
                    (Nat.le_refl 1) (fun k => by split <;> exact Nat.le_refl 1)
                have h_wand := GFDerives.mp (GFDerives.iffToImpRev hC (GFDerives.of_hyp (avail := av2) haxAnd))
                  (GFDerives.mp (GFDerives.mp ht_ai2 h_no) h_nf)
                have h_nout' := GFDerives.mp (GFDerives.iffNotTrue hC (GFDerives.of_hyp (avail := av2) haxOut'))
                  h_wand
                let av3 := (PForm.var (vc + wOut')).neg :: av2
                have hrec := ih av3 wAlive' wOut' gs₂ ext_tail hfull
                  (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hu_eq
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ₀_av)))
                  (fun t ht b₁ i₁ c₁ hteq => by
                    obtain ⟨h1, h2⟩ := hP_ok t (List.mem_cons_of_mem _ ht) b₁ i₁ c₁ hteq
                    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)),
                      fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h2 v hv)))⟩)
                  (fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hconcl_v v hv))))
                refine (GFDerives.chain hwc'_der (GFDerives.chain h_al' (GFDerives.chain h_nout' hrec))).mono
                  (fun _ x => x) ?_
                have h400 := Nat.mul_le_mul_left (400 * C) hsq_split
                simp only [Nat.mul_add, List.length_cons, PForm.formSize, PForm.formSize_iff,
                  PForm.formSize_and, PForm.formSize_neg] at h400 ⊢
                omega
          · simp only [List.cons_append, compileUnivRedMux, beq_false_of_ne hu, Bool.false_eq_true,
              ↓reduceIte] at hfull hu_eq
            refine (ih avail alive out gs ext_tail hfull hal_av hout_av hu_eq hφ₀_av
              (fun t ht => hP_ok t (List.mem_cons_of_mem _ ht)) hconcl_v).mono (fun _ x => x) ?_
            have hle : PForm.listFormSize (ps.map QEFStep.formula) ≤
                PForm.listFormSize ((QEFStep.univRed u' b' idx' c' :: ps).map QEFStep.formula) := by
              simp only [List.map_cons, PForm.listFormSize, List.sum_cons]; omega
            have hsq := Nat.mul_le_mul hle hle
            simp only [Nat.pow_two, List.length_cons] at hsq ⊢
            have hm := Nat.mul_le_mul_left (400 * C) (Nat.add_le_add_right hsq (concl.formSize * concl.formSize))
            have hlen : ps.length + tail.length + 2 ≤ ps.length + 1 + tail.length + 2 := by omega
            have hm2 := Nat.mul_le_mul_right (6000 * C) hlen
            omega

private theorem compileExtsAtLevel_pres_lt (Φ : PCNF) (base : Nat) (allDefs : List PForm) (k : Nat) :
    ∀ (j : Nat) (ds : List PForm) (wireOf : Nat → Nat) (gs : List OracleCircuit.Gate) (v : Nat),
      v < base + j → (compileExtsAtLevel Φ base allDefs k j ds wireOf gs).2 v = wireOf v
  | _, [], _, _, _, _ => rfl
  | j, D :: rest, wireOf, gs, v, hv => by
      dsimp only [compileExtsAtLevel]; split
      · rw [compileExtsAtLevel_pres_lt Φ base allDefs k (j + 1) rest _ _ v (by omega)]
        simp only [show v ≠ base + j by omega, ↓reduceIte]
      · exact compileExtsAtLevel_pres_lt Φ base allDefs k (j + 1) rest wireOf gs v (by omega)

private theorem compileQEFPrefix_pres_notin (Φ : PCNF) (base : Nat) (defs : List PForm)
    (steps : List QEFStep) :
    ∀ (P : Prefix) (lvl : Nat) (wireOf : Nat → Nat) (gs : List OracleCircuit.Gate) (v : Nat),
      v < base → v ∉ prefixVars P →
      (compileQEFPrefix Φ base defs steps P lvl wireOf gs).2 v = wireOf v
  | [], _, _, _, _, _, _ => rfl
  | (.exist, x) :: rest, lvl, wireOf, gs, v, hvb, hnot => by
      have hne : v ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot' : v ∉ prefixVars rest := fun h => hnot (List.mem_cons_of_mem _ h)
      dsimp only [compileQEFPrefix]
      rw [compileQEFPrefix_pres_notin Φ base defs steps rest (lvl + 1) _ _ v hvb hnot',
        compileExtsAtLevel_pres_lt Φ base defs (lvl + 1) 0 defs _ _ v (by omega)]
      simp only [hne, ↓reduceIte]
  | (.univ, u) :: rest, lvl, wireOf, gs, v, hvb, hnot => by
      have hne : v ≠ u := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot' : v ∉ prefixVars rest := fun h => hnot (List.mem_cons_of_mem _ h)
      dsimp only [compileQEFPrefix]
      rw [compileQEFPrefix_pres_notin Φ base defs steps rest (lvl + 1) _ _ v hvb hnot',
        compileExtsAtLevel_pres_lt Φ base defs (lvl + 1) 0 defs _ _ v (by omega)]
      simp only [hne, ↓reduceIte]

private def extLevelSqBudget (Φ : PCNF) (base : Nat) (allDefs : List PForm) (k : Nat) :
    Nat → List PForm → Nat
  | _, [] => 0
  | j, D :: rest =>
      (if extDepLevel Φ base allDefs (base + j) == k then D.formSize ^ 2 + 1 else 0) +
        extLevelSqBudget Φ base allDefs k (j + 1) rest

private theorem sum_extLevelSqBudget_le {Φ : PCNF} {base : Nat} (allDefs : List PForm) :
    ∀ (j : Nat) (ds : List PForm) (ks : List Nat), ks.Nodup →
      (ks.map fun k => extLevelSqBudget Φ base allDefs k j ds).sum ≤
        (PForm.listFormSize ds + ds.length) ^ 2 := by
  have hsingle : ∀ (val c : Nat) (l : List Nat), l.Nodup →
      (l.map fun k => if val == k then c else 0).sum ≤ c := by
    intro val c l; induction l with
    | nil => intro _; exact Nat.zero_le c
    | cons x xs ihs =>
        intro hl; obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
        simp only [List.map_cons, List.sum_cons]
        by_cases hvx : val = x
        · subst hvx
          have hz : (xs.map fun k => if val == k then c else 0).sum = 0 := by
            clear ihs hxs hl; induction xs with
            | nil => rfl
            | cons y ys ihy =>
                have hne : val ≠ y := fun h => hx (by rw [h]; exact List.mem_cons_self)
                simp only [List.map_cons, List.sum_cons, beq_false_of_ne hne,
                  Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
                  ihy (fun h => hx (List.mem_cons_of_mem _ h))]
          simp only [beq_self_eq_true, ↓reduceIte, hz, Nat.add_zero]; exact Nat.le_refl c
        · simp only [beq_false_of_ne hvx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ihs hxs
  have hsplit : ∀ (f g : Nat → Nat) (l : List Nat),
      (l.map fun k => f k + g k).sum = (l.map f).sum + (l.map g).sum := by
    intro f g l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  intro j ds; induction ds generalizing j with
  | nil =>
      intro ks _
      have hz : (ks.map fun _ => (0 : Nat)).sum = 0 := by
        induction ks with | nil => rfl | cons _ _ ih => simp [ih]
      simp only [extLevelSqBudget, hz]; exact Nat.zero_le _
  | cons D rest ih =>
      intro ks hnd
      simp only [extLevelSqBudget, hsplit]
      have hs := hsingle (extDepLevel Φ base allDefs (base + j)) (D.formSize ^ 2 + 1) ks hnd
      have hr := ih (j + 1) ks hnd
      have hDpos := PForm.formSize_pos D
      have hsq : (D.formSize ^ 2 + 1) + (PForm.listFormSize rest + rest.length) ^ 2 ≤
          (D.formSize + PForm.listFormSize rest + (rest.length + 1)) ^ 2 := by
        set a := D.formSize; set b := PForm.listFormSize rest + rest.length
        simp only [Nat.pow_two]
        have h1 : (a + b + 1) * (a + b + 1) = a * a + b * b + 1 + 2 * (a * b) + 2 * a + 2 * b := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm b a]; omega
        have heq_ab : a + PForm.listFormSize rest + (rest.length + 1) = a + b + 1 := by dsimp only [b]; omega
        rw [heq_ab, h1]; omega
      simp only [PForm.listFormSize, List.map_cons, List.sum_cons, List.length_cons] at hsq hr ⊢
      omega

private theorem compileExtsAtLevel_gf {C : Nat} (hC : transferSchemaConst ≤ C)
    {Φ : PCNF} {base base_ef vc : Nat} (hge : pcnfVarBound Φ ≤ base) (_hge_ef : pcnfVarBound Φ ≤ base_ef)
    {allDefs : List PForm} (hvalid : pefExtValid base allDefs)
    {hyps : List PForm} {gs_full : List OracleCircuit.Gate}
    (hgate_hyps : ∀ (i : Nat) (hi : i < gs_full.length),
      (PForm.var (vc + i)).iff (tseitinGateDef vc (gs_full[i]'hi)) ∈ hyps)
    (h0_fal : ∃ h0 : 0 < gs_full.length, gs_full[0]'h0 = .falsum)
    (hext_hyps : ∀ h ∈ pefExtHyps base_ef (allDefs.map (PForm.subst (shiftVarMap (pcnfVarBound Φ) base base_ef))),
      h ∈ hyps)
    (k : Nat) :
    let σ := shiftVarMap (pcnfVarBound Φ) base base_ef
    ∀ (j : Nat) (ds : List PForm) (wireOf : Nat → Nat) (gs ext_tail : List OracleCircuit.Gate)
      (pre : List (GenFregeStep pformLang)),
      (∀ t : Nat, ∀ ht : t < ds.length,
        ∃ ht' : j + t < allDefs.length, ds[t]'ht = allDefs[j + t]'ht') →
      (compileExtsAtLevel Φ base allDefs k j ds wireOf gs).1 ++ ext_tail = gs_full →
      genFregeStepsValid hyps stdPFormRules [] pre = true →
      (∀ v : Nat, v < base + allDefs.length →
        (extDepLevel Φ base allDefs v < k ∨ (extDepLevel Φ base allDefs v = k ∧ v < base + j)) →
        (PForm.var (vc + wireOf v)).iff (σ v) ∈ pre.map (GenFregeStep.formula stdPFormRules)) →
      ∃ ext : List (GenFregeStep pformLang),
        genFregeStepsValid hyps stdPFormRules [] (pre ++ ext) = true ∧
        PForm.listFormSize (ext.map (GenFregeStep.formula stdPFormRules)) ≤
          300 * C * extLevelSqBudget Φ base allDefs k j ds ∧
        (∀ v : Nat, v < base + allDefs.length →
          (extDepLevel Φ base allDefs v < k ∨
            (extDepLevel Φ base allDefs v = k ∧ v < base + (j + ds.length))) →
          (PForm.var (vc + (compileExtsAtLevel Φ base allDefs k j ds wireOf gs).2 v)).iff (σ v) ∈
            (pre ++ ext).map (GenFregeStep.formula stdPFormRules)) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  intro σ
  have hσ_sz : ∀ v : Nat, (σ v).formSize ≤ 1 := fun v => by
    dsimp only [σ, shiftVarMap]; split <;> (try split) <;> exact Nat.le_refl 1
  have hmax_get : ∀ (b : Nat) (l : List PForm), pefExtValid b l →
      ∀ (t : Nat) (ht : t < l.length), (l[t]'ht).maxVarSucc ≤ b + t := by
    intro b l; induction l generalizing b with
    | nil => intro _ _ ht; cases ht
    | cons D r ih =>
        intro ⟨hD, hr⟩ t ht; cases t with
        | zero => simpa using hD
        | succ t' =>
            have h := ih (b + 1) hr t' (Nat.lt_of_succ_lt_succ ht)
            simpa only [List.getElem_cons_succ, show b + 1 + t' = b + (t' + 1) by omega] using h
  intro j ds; induction ds generalizing j with
  | nil =>
      intro wireOf gs ext_tail pre _ _ hv hinv
      exact ⟨[], by simpa using hv, Nat.zero_le _, fun v h1 h2 => by
        simpa only [compileExtsAtLevel, List.append_nil, List.length_nil, Nat.add_zero] using hinv v h1 h2⟩
  | cons D rest ih =>
      intro wireOf gs ext_tail pre hsub hfull hv hinv
      obtain ⟨hj_lt, hDj⟩ := hsub 0 (Nat.zero_lt_succ _)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hj_lt hDj
      have hsub_r : ∀ t : Nat, ∀ ht : t < rest.length,
          ∃ ht' : j + 1 + t < allDefs.length, rest[t]'ht = allDefs[j + 1 + t]'ht' := fun t ht => by
        obtain ⟨ht', heq⟩ := hsub (t + 1) (Nat.succ_lt_succ ht)
        exact ⟨by omega, by simpa only [List.getElem_cons_succ, show j + (t + 1) = j + 1 + t by omega] using heq⟩
      by_cases hlev : extDepLevel Φ base allDefs (base + j) = k
      · dsimp only [compileExtsAtLevel] at hfull ⊢
        simp only [hlev, beq_self_eq_true, ↓reduceIte] at hfull ⊢
        set gs₁ := (compilePFormPure wireOf D gs).1
        set w := (compilePFormPure wireOf D gs).2
        let wireOf₁ : Nat → Nat := fun v => if v = base + j then w else wireOf v
        obtain ⟨e₂, he₂⟩ := compileExtsAtLevel_extends Φ base allDefs k (j + 1) rest wireOf₁ gs₁
        have hgs₁ : gs₁ ++ (e₂ ++ ext_tail) = gs_full := by rw [← hfull, he₂, List.append_assoc]
        have hD_max : D.maxVarSucc ≤ base + j := by rw [hDj]; exact hmax_get base allDefs hvalid j hj_lt
        have hD_dep : pformDepLevel (extDepLevel Φ base allDefs) D = k := by
          rw [hDj, ← extDepLevel_ext_eq Φ base allDefs hvalid j hj_lt, hlev]
        have hcp := gf_compilePFormPure hC hgate_hyps h0_fal wireOf σ hσ_sz D gs _ hgs₁
          (avail := pre.map (GenFregeStep.formula stdPFormRules)) fun v hv_occ => by
            have hv_lt : v < base + j := Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv_occ) hD_max
            have hv_dep : extDepLevel Φ base allDefs v ≤ k :=
              (pformDepLevel_le_iff _ k D).mp (Nat.le_of_eq hD_dep) v hv_occ
            exact hinv v (by omega) (by
              rcases Nat.lt_or_eq_of_le hv_dep with h1 | h2
              · exact Or.inl h1
              · exact Or.inr ⟨h2, hv_lt⟩)
        have haxD : (PForm.var (base_ef + j)).iff (D.subst σ) ∈ hyps := by
          let defs' := allDefs.map (PForm.subst σ)
          have hj' : j < defs'.length := by dsimp only [defs']; rw [List.length_map]; exact hj_lt
          have hm := mem_pefExtHyps_getElem base_ef defs' j hj'
          have hgm : defs'[j]'hj' = D.subst σ := by
            dsimp only [defs']; rw [List.getElem_map, ← hDj]
          rw [hgm] at hm; exact hext_hyps _ hm
        have hder := GFDerives.iffTrans hC hcp (GFDerives.iffSymm hC (GFDerives.of_hyp haxD))
        obtain ⟨ext₁, hv₁, hsz₁, hm₁⟩ := hder pre hv (fun _ h => h)
        have hinv₁ : ∀ v : Nat, v < base + allDefs.length →
            (extDepLevel Φ base allDefs v < k ∨ (extDepLevel Φ base allDefs v = k ∧ v < base + (j + 1))) →
            (PForm.var (vc + wireOf₁ v)).iff (σ v) ∈ (pre ++ ext₁).map (GenFregeStep.formula stdPFormRules) := by
          intro v hv_lt hdep
          by_cases hvj : v = base + j
          · subst hvj
            have hσj : σ (base + j) = PForm.var (base_ef + j) := by
              dsimp only [σ, shiftVarMap]
              simp only [show ¬(base + j < pcnfVarBound Φ) by omega,
                show ¬(base + j < base) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            simpa only [wireOf₁, ↓reduceIte, hσj] using hm₁
          · simp only [wireOf₁, hvj, ↓reduceIte, List.map_append]
            exact List.mem_append_left _ (hinv v hv_lt (by
              rcases hdep with h1 | ⟨h2, h3⟩; exact Or.inl h1; exact Or.inr ⟨h2, by omega⟩))
        obtain ⟨ext₂, hv₂, hsz₂, hinv₂⟩ := ih (j + 1) wireOf₁ gs₁ ext_tail (pre ++ ext₁) hsub_r hfull hv₁ hinv₁
        refine ⟨ext₁ ++ ext₂, by rwa [← List.append_assoc], ?_, fun v hv_lt hdep => ?_⟩
        · rw [gf_listFormSize_append]
          simp only [extLevelSqBudget, hlev, beq_self_eq_true, ↓reduceIte, Nat.mul_add]
          have hDs : (D.subst σ).formSize = D.formSize := formSize_subst_shiftVarMap _ _ _ D
          have hDpos := PForm.formSize_pos D
          have hDsq : D.formSize ≤ D.formSize ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ hDpos
          have hC1 : 40 * C * D.formSize ≤ 40 * C * D.formSize ^ 2 := Nat.mul_le_mul_left (40 * C) hDsq
          have hC2 : 20 * C * D.formSize ≤ 20 * C * D.formSize ^ 2 := Nat.mul_le_mul_left (20 * C) hDsq
          have hax_sz : ((PForm.var (base_ef + j)).iff (D.subst σ)).formSize ≤ 15 * D.formSize := by
            simp only [PForm.formSize_iff, PForm.formSize, hDs]; omega
          have hax_c : 15 * D.formSize ≤ 15 * C * D.formSize ^ 2 :=
            Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 15 htc))
              (Nat.mul_le_mul_left (15 * C) hDsq)
          have h300 : 300 * C * D.formSize ^ 2 =
              200 * C * D.formSize ^ 2 + 20 * C * D.formSize ^ 2 + 20 * C * D.formSize ^ 2 +
              15 * C * D.formSize ^ 2 + 45 * C * D.formSize ^ 2 := by simp only [← Nat.add_mul]
          simp only [PForm.formSize, hDs, Nat.mul_add] at hsz₁
          have hmul_k : ∀ a b : Nat, a * C * b = (a * b) * C := fun a b => by rw [Nat.mul_right_comm]
          try rw [hmul_k 20 1] at hsz₁
          try rw [hmul_k 300 1]
          rw [h300]; omega
        · rw [← List.append_assoc]
          exact hinv₂ v hv_lt (by
            rcases hdep with h1 | ⟨h2, h3⟩; exact Or.inl h1
            exact Or.inr ⟨h2, by simp only [List.length_cons] at h3; omega⟩)
      · have hbeq : (extDepLevel Φ base allDefs (base + j) == k) = false := beq_false_of_ne hlev
        dsimp only [compileExtsAtLevel] at hfull ⊢
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hfull ⊢
        obtain ⟨ext₂, hv₂, hsz₂, hinv₂⟩ := ih (j + 1) wireOf gs ext_tail pre hsub_r hfull hv
          (fun v hv_lt hdep => hinv v hv_lt (by
            rcases hdep with h1 | ⟨h2, h3⟩; exact Or.inl h1
            have hne : v ≠ base + j := fun h => by subst h; exact hlev h2
            exact Or.inr ⟨h2, by omega⟩))
        refine ⟨ext₂, hv₂, ?_, fun v hv_lt hdep => hinv₂ v hv_lt (by
          rcases hdep with h1 | ⟨h2, h3⟩; exact Or.inl h1
          exact Or.inr ⟨h2, by simp only [List.length_cons] at h3; omega⟩)⟩
        simpa only [extLevelSqBudget, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using hsz₂

private theorem compileQEFPrefix_gf {C : Nat} (hC : transferSchemaConst ≤ C)
    {Φ : PCNF} {base base_ef vc : Nat} (hge : pcnfVarBound Φ ≤ base) (hge_ef : pcnfVarBound Φ ≤ base_ef)
    {defs : List PForm} (hvalid : pefExtValid base defs) (steps : List QEFStep)
    {hyps : List PForm} {gs_full : List OracleCircuit.Gate} {univW : Nat → Nat}
    (hgate_hyps : ∀ (i : Nat) (hi : i < gs_full.length),
      (PForm.var (vc + i)).iff (tseitinGateDef vc (gs_full[i]'hi)) ∈ hyps)
    (h0_fal : ∃ h0 : 0 < gs_full.length, gs_full[0]'h0 = .falsum)
    (hext_hyps : ∀ h ∈ pefExtHyps base_ef (defs.map (PForm.subst (shiftVarMap (pcnfVarBound Φ) base base_ef))),
      h ∈ hyps)
    (heq_hyps : ∀ u : Nat, quantOf Φ.qprefix u = some .univ →
      (PForm.var u).iff (PForm.var (vc + univW u)) ∈ hyps) :
    let σ := shiftVarMap (pcnfVarBound Φ) base base_ef
    ∀ (P₁ P₂ : Prefix), Φ.qprefix = P₁ ++ P₂ →
      ∀ (wireOf : Nat → Nat) (gs : List OracleCircuit.Gate) (pre : List (GenFregeStep pformLang)),
        (compileQEFPrefix Φ base defs steps P₂ P₁.length wireOf gs).1 = gs_full →
        (∀ u ∈ prefixVars P₂, quantOf Φ.qprefix u = some .univ →
          (compileQEFPrefix Φ base defs steps P₂ P₁.length wireOf gs).2 u = univW u) →
        genFregeStepsValid hyps stdPFormRules [] pre = true →
        (∀ v : Nat, v < base + defs.length → extDepLevel Φ base defs v ≤ P₁.length →
          (PForm.var (vc + wireOf v)).iff (σ v) ∈ pre.map (GenFregeStep.formula stdPFormRules)) →
        ∃ ext : List (GenFregeStep pformLang),
          genFregeStepsValid hyps stdPFormRules [] (pre ++ ext) = true ∧
          PForm.listFormSize (ext.map (GenFregeStep.formula stdPFormRules)) ≤
            P₂.length * (100 * C) +
              300 * C * ((List.range P₂.length).map fun i =>
                extLevelSqBudget Φ base defs (P₁.length + 1 + i) 0 defs).sum ∧
          (∀ u ∈ prefixVars P₂, quantOf Φ.qprefix u = some .univ →
            ∃ (wireOf_u : Nat → Nat) (gs_u ext_u : List OracleCircuit.Gate),
              (compileUnivRedMux u wireOf_u steps 1 0 gs_u).1 ++ ext_u = gs_full ∧
              (compileUnivRedMux u wireOf_u steps 1 0 gs_u).2.2 = univW u ∧
              (∀ v : Nat, v < base + defs.length → extDepLevel Φ base defs v ≤ levelOf Φ.qprefix u →
                (PForm.var (vc + wireOf_u v)).iff (σ v) ∈
                  (pre ++ ext).map (GenFregeStep.formula stdPFormRules))) := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  intro σ P₁ P₂; induction P₂ generalizing P₁ with
  | nil =>
      intro _ wireOf gs pre _ _ hv _
      exact ⟨[], by simpa using hv, Nat.zero_le _, fun _ h => by cases h⟩
  | cons hd tl ih =>
      intro heqP wireOf gs pre hfull huniv hv hinv
      have hnd : (prefixVars P₁ ++ prefixVars (hd :: tl)).Nodup := by
        have h1 := Φ.wf_prefix; rw [heqP] at h1; simpa only [prefixVars, List.map_append] using h1
      have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
      have hw_not_tl : hd.2 ∉ prefixVars tl := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have hlev_w : levelOf Φ.qprefix hd.2 = P₁.length := by
        rw [heqP, levelOf_append_right hw_not_P₁]; simp [levelOf]
      have hw_lt : hd.2 < pcnfVarBound Φ := lt_pcnfVarBound_of_mem_prefixVars (by
        rw [heqP]; simp only [prefixVars, List.map_append, List.mem_append]; exact Or.inr List.mem_cons_self)
      have hσ_w : σ hd.2 = PForm.var hd.2 := by dsimp only [σ, shiftVarMap]; simp only [hw_lt, ↓reduceIte]
      have heqP' : Φ.qprefix = (P₁ ++ [hd]) ++ tl := by rw [heqP, List.append_assoc, List.singleton_append]
      have hsub_all : ∀ t : Nat, ∀ ht : t < defs.length,
          ∃ ht' : 0 + t < defs.length, defs[t]'ht = defs[0 + t]'ht' := fun t ht => ⟨by omega, by simp⟩
      have hrange : ((List.range (tl.length + 1)).map fun i =>
            extLevelSqBudget Φ base defs (P₁.length + 1 + i) 0 defs).sum =
          extLevelSqBudget Φ base defs (P₁.length + 1) 0 defs +
            ((List.range tl.length).map fun i =>
              extLevelSqBudget Φ base defs ((P₁ ++ [hd]).length + 1 + i) 0 defs).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
        congr 1; congr 1
        exact List.map_congr_left fun i _ => by
          dsimp only [Function.comp_apply]; simp only [List.length_append, List.length_singleton]
          rw [show P₁.length + 1 + (i + 1) = P₁.length + 1 + 1 + i by omega]
      rcases hd with ⟨q, w⟩
      cases q with
      | exist =>
          dsimp only [compileQEFPrefix] at hfull huniv
          let wX := gs.length
          let gs₁ := gs ++ [.input w]
          let wireOf₁ : Nat → Nat := fun v => if v = w then wX else wireOf v
          set gs₂ := (compileExtsAtLevel Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁).1
          set wireOf₂ := (compileExtsAtLevel Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁).2
          obtain ⟨e₁, he₁⟩ := compileExtsAtLevel_extends Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁
          obtain ⟨e₂, he₂⟩ := compileQEFPrefix_extends Φ base defs steps tl (P₁.length + 1) wireOf₂ gs₂
          have hgs_eq : gs ++ ([.input w] ++ (e₁ ++ e₂)) = gs_full := by
            rw [← hfull, he₂]; dsimp only [gs₂]; rw [he₁]; dsimp only [gs₁]; simp only [List.append_assoc]
          have haxX : (PForm.var (vc + wX)).iff (PForm.var w) ∈ hyps := by
            simpa only [Nat.add_zero, tseitinGateDef] using
              gate_hyp_at (g := .input w) hgate_hyps hgs_eq 0 (by simp) rfl
          obtain ⟨ext_x, hv_x, hsz_x, hm_x⟩ := (GFDerives.of_hyp (avail := []) haxX) pre hv (fun _ h => by cases h)
          have hinv₁ : ∀ v : Nat, v < base + defs.length →
              (extDepLevel Φ base defs v < P₁.length + 1 ∨
                (extDepLevel Φ base defs v = P₁.length + 1 ∧ v < base + 0)) →
              (PForm.var (vc + wireOf₁ v)).iff (σ v) ∈ (pre ++ ext_x).map (GenFregeStep.formula stdPFormRules) := by
            intro v hv_lt hdep
            rcases hdep with hlt | ⟨heq, hvb⟩
            · by_cases hvw : v = w
              · subst hvw; simp only [wireOf₁, ↓reduceIte, hσ_w]; exact hm_x
              · simp only [wireOf₁, hvw, ↓reduceIte, List.map_append]
                exact List.mem_append_left _ (hinv v hv_lt (Nat.lt_succ_iff.mp hlt))
            · have hvw : v = w := by
                rw [extDepLevel_lt_base Φ base defs (by omega)] at heq
                have hlv : levelOf Φ.qprefix v = P₁.length := by omega
                have hlt_len : levelOf Φ.qprefix v < Φ.qprefix.length := by
                  rw [hlv, heqP, List.length_append, List.length_cons]; omega
                have hv_in : v ∈ prefixVars Φ.qprefix := levelOf_lt_length_iff_mem_vars.mp hlt_len
                have hw_in : w ∈ prefixVars Φ.qprefix := by
                  rw [heqP]; simp only [prefixVars, List.map_append, List.mem_append]; exact Or.inr List.mem_cons_self
                exact levelOf_inj_of_nodup Φ.wf_prefix hv_in hw_in (by rw [hlv]; exact hlev_w.symm)
              subst hvw; simp only [wireOf₁, ↓reduceIte, hσ_w]; exact hm_x
          obtain ⟨ext_e, hv_e, hsz_e, hinv_e⟩ := compileExtsAtLevel_gf hC hge hge_ef hvalid hgate_hyps h0_fal
            hext_hyps (P₁.length + 1) 0 defs wireOf₁ gs₁ e₂ (pre ++ ext_x) hsub_all
            (by rw [← hfull, he₂]) hv_x hinv₁
          have hlen1 : (P₁ ++ [(Quant.exist, w)]).length = P₁.length + 1 := by simp
          obtain ⟨ext_t, hv_t, hsz_t, hres_t⟩ := ih (P₁ ++ [(Quant.exist, w)]) heqP' wireOf₂ gs₂
            (pre ++ ext_x ++ ext_e) (by rwa [hlen1])
            (fun u hu hqu => by rw [hlen1]; exact huniv u (List.mem_cons_of_mem _ hu) hqu)
            hv_e
            (fun v hv_lt hdep => by
              rw [hlen1] at hdep
              rcases Nat.lt_or_eq_of_le hdep with h1 | h2
              · exact hinv_e v hv_lt (Or.inl h1)
              · exact hinv_e v hv_lt (Or.inr ⟨h2, by omega⟩))
          refine ⟨ext_x ++ ext_e ++ ext_t, by rwa [← List.append_assoc, ← List.append_assoc], ?_, fun u hu hqu => ?_⟩
          · rw [gf_listFormSize_append, gf_listFormSize_append, List.length_cons, hrange, Nat.mul_add]
            have h100 : (tl.length + 1) * (100 * C) = tl.length * (100 * C) + 100 * C := by
              rw [Nat.add_mul, Nat.one_mul]
            simp only [PForm.formSize_iff, PForm.formSize] at hsz_x; omega
          · rcases List.mem_cons.mp hu with rfl | hu'
            · have hqx : quantOf Φ.qprefix u = some .exist := by
                rw [heqP, quantOf_append_right hw_not_P₁]; simp [quantOf]
              rw [hqx] at hqu; cases hqu
            · obtain ⟨wu, gsu, eu, hg1, hg2, hgv⟩ := hres_t u hu' hqu
              exact ⟨wu, gsu, eu, hg1, hg2, fun v h1 h2 => by
                simpa only [List.append_assoc] using hgv v h1 h2⟩
      | univ =>
          dsimp only [compileQEFPrefix] at hfull huniv
          set gs₁ := (compileUnivRedMux w wireOf steps 1 0 gs).1
          set wU := (compileUnivRedMux w wireOf steps 1 0 gs).2.2
          let wireOf₁ : Nat → Nat := fun v => if v = w then wU else wireOf v
          set gs₂ := (compileExtsAtLevel Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁).1
          set wireOf₂ := (compileExtsAtLevel Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁).2
          obtain ⟨e₁, he₁⟩ := compileExtsAtLevel_extends Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁
          obtain ⟨e₂, he₂⟩ := compileQEFPrefix_extends Φ base defs steps tl (P₁.length + 1) wireOf₂ gs₂
          have hqw : quantOf Φ.qprefix w = some .univ := by
            rw [heqP, quantOf_append_right hw_not_P₁]; simp [quantOf]
          have hwU_eq : wU = univW w := by
            have h1 := huniv w List.mem_cons_self hqw
            rw [compileQEFPrefix_pres_notin Φ base defs steps tl (P₁.length + 1) wireOf₂ gs₂ w
              (Nat.lt_of_lt_of_le hw_lt hge) hw_not_tl] at h1
            dsimp only [wireOf₂] at h1
            rw [compileExtsAtLevel_pres_lt Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁ w (by omega)] at h1
            simpa only [wireOf₁, ↓reduceIte] using h1
          have haxU : (PForm.var w).iff (PForm.var (vc + wU)) ∈ hyps := by
            rw [hwU_eq]; exact heq_hyps w hqw
          obtain ⟨ext_u, hv_u, hsz_u, hm_u⟩ :=
            (GFDerives.iffSymm hC (GFDerives.of_hyp (avail := []) haxU)) pre hv (fun _ h => by cases h)
          have hinv₁ : ∀ v : Nat, v < base + defs.length →
              (extDepLevel Φ base defs v < P₁.length + 1 ∨
                (extDepLevel Φ base defs v = P₁.length + 1 ∧ v < base + 0)) →
              (PForm.var (vc + wireOf₁ v)).iff (σ v) ∈ (pre ++ ext_u).map (GenFregeStep.formula stdPFormRules) := by
            intro v hv_lt hdep
            rcases hdep with hlt | ⟨heq, hvb⟩
            · by_cases hvw : v = w
              · subst hvw; simp only [wireOf₁, ↓reduceIte, hσ_w]; exact hm_u
              · simp only [wireOf₁, hvw, ↓reduceIte, List.map_append]
                exact List.mem_append_left _ (hinv v hv_lt (Nat.lt_succ_iff.mp hlt))
            · have hvw : v = w := by
                rw [extDepLevel_lt_base Φ base defs (by omega)] at heq
                have hlv : levelOf Φ.qprefix v = P₁.length := by omega
                have hlt_len : levelOf Φ.qprefix v < Φ.qprefix.length := by
                  rw [hlv, heqP, List.length_append, List.length_cons]; omega
                have hv_in : v ∈ prefixVars Φ.qprefix := levelOf_lt_length_iff_mem_vars.mp hlt_len
                have hw_in : w ∈ prefixVars Φ.qprefix := by
                  rw [heqP]; simp only [prefixVars, List.map_append, List.mem_append]; exact Or.inr List.mem_cons_self
                exact levelOf_inj_of_nodup Φ.wf_prefix hv_in hw_in (by rw [hlv]; exact hlev_w.symm)
              subst hvw; simp only [wireOf₁, ↓reduceIte, hσ_w]; exact hm_u
          obtain ⟨ext_e, hv_e, hsz_e, hinv_e⟩ := compileExtsAtLevel_gf hC hge hge_ef hvalid hgate_hyps h0_fal
            hext_hyps (P₁.length + 1) 0 defs wireOf₁ gs₁ e₂ (pre ++ ext_u) hsub_all
            (by rw [← hfull, he₂]) hv_u hinv₁
          have hlen1 : (P₁ ++ [(Quant.univ, w)]).length = P₁.length + 1 := by simp
          obtain ⟨ext_t, hv_t, hsz_t, hres_t⟩ := ih (P₁ ++ [(Quant.univ, w)]) heqP' wireOf₂ gs₂
            (pre ++ ext_u ++ ext_e) (by rwa [hlen1])
            (fun u hu hqu => by rw [hlen1]; exact huniv u (List.mem_cons_of_mem _ hu) hqu)
            hv_e
            (fun v hv_lt hdep => by
              rw [hlen1] at hdep
              rcases Nat.lt_or_eq_of_le hdep with h1 | h2
              · exact hinv_e v hv_lt (Or.inl h1)
              · exact hinv_e v hv_lt (Or.inr ⟨h2, by omega⟩))
          refine ⟨ext_u ++ ext_e ++ ext_t, by rwa [← List.append_assoc, ← List.append_assoc], ?_, fun u hu hqu => ?_⟩
          · rw [gf_listFormSize_append, gf_listFormSize_append, List.length_cons, hrange, Nat.mul_add]
            have h100 : (tl.length + 1) * (100 * C) = tl.length * (100 * C) + 100 * C := by
              rw [Nat.add_mul, Nat.one_mul]
            simp only [PForm.formSize_iff, PForm.formSize] at hsz_u
            have h40 : 20 * C * (1 + 1) = 40 * C := by rw [Nat.mul_right_comm]
            omega
          · rcases List.mem_cons.mp hu with rfl | hu'
            · refine ⟨wireOf, gs, e₁ ++ e₂, by
                rw [← hfull, he₂]; dsimp only [gs₂]; rw [he₁]; dsimp only [gs₁]; rw [List.append_assoc],
                hwU_eq, fun v hv_lt hdep => ?_⟩
              rw [List.map_append]; exact List.mem_append_left _ (hinv v hv_lt (by rwa [← hlev_w]))
            · obtain ⟨wu, gsu, eu, hg1, hg2, hgv⟩ := hres_t u hu' hqu
              exact ⟨wu, gsu, eu, hg1, hg2, fun v h1 h2 => by
                simpa only [List.append_assoc] using hgv v h1 h2⟩

private theorem gf_replay_prop_step {hyps avail : List PForm} (σ : Nat → PForm)
    (hσ_sz : ∀ φ : PForm, (φ.subst σ).formSize = φ.formSize)
    {hyps₀ prev : List PForm} (hmap : ∀ h ∈ hyps₀, h.subst σ ∈ hyps)
    (hprev : ∀ p ∈ prev, p.subst σ ∈ avail) (gs : GenFregeStep pformLang)
    (hv : gs.isValid hyps₀ stdPFormRules prev = true) :
    GFDerives hyps avail ((gs.formula stdPFormRules).subst σ) (gs.formula stdPFormRules).formSize := by
  have hdec : ∀ {p : Prop} {d : Decidable p}, @decide p d = true → p := fun h => of_decide_eq_true h
  cases gs with
  | hyp ψ =>
      exact (GFDerives.of_hyp (hmap ψ (hdec hv))).mono (fun _ h => h) (Nat.le_of_eq (hσ_sz ψ))
  | rule idx prems τ =>
      dsimp only [GenFregeStep.isValid] at hv
      split at hv
      next hlt =>
        let A := PForm.subst σ (τ 0); let B := PForm.subst σ (τ 1); let D := PForm.subst σ (τ 2)
        match idx with
        | 0 =>
            have hfeq : (GenFregeStep.formula stdPFormRules (.rule 0 prems τ)).subst σ = A.imp (B.imp A) := by
              simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, A, B]; rfl
            rw [hfeq]
            refine (GFDerives.axK A B).mono (fun _ h => h) ?_
            exact Nat.le_of_eq (by rw [← hfeq]; exact hσ_sz _)
        | 1 =>
            have hfeq : (GenFregeStep.formula stdPFormRules (.rule 1 prems τ)).subst σ =
                (A.imp (B.imp D)).imp ((A.imp B).imp (A.imp D)) := by
              simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, A, B, D]; rfl
            rw [hfeq]
            refine (GFDerives.axS A B D).mono (fun _ h => h) ?_
            exact Nat.le_of_eq (by rw [← hfeq]; exact hσ_sz _)
        | 2 =>
            have hfeq : (GenFregeStep.formula stdPFormRules (.rule 2 prems τ)).subst σ =
                ((A.imp PForm.bot).imp PForm.bot).imp A := by
              simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, A]; rfl
            rw [hfeq]
            refine (GFDerives.axDN A).mono (fun _ h => h) ?_
            exact Nat.le_of_eq (by rw [← hfeq]; exact hσ_sz _)
        | 3 =>
            match prems, hv with
            | [i₁, i₂], hv =>
                simp only [List.length_cons, List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero,
                  List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, stdPFormRules] at hv
                have hi₁ : i₁ < prev.length := hv.2.1.1
                have hi₂ : i₂ < prev.length := hv.2.2.1
                have h1 : prev[i₁]'hi₁ = (τ 0).imp (τ 1) := by
                  have h := hv.2.1.2
                  simp only [pformLang, PForm.subst, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem hi₁, Option.getD_some] at h
                  exact h
                have h2 : prev[i₂]'hi₂ = τ 0 := by
                  have h := hv.2.2.2
                  simp only [pformLang, PForm.subst, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem hi₂, Option.getD_some] at h
                  exact h
                have hm₁ : A.imp B ∈ avail := by
                  have := hprev _ (List.getElem_mem hi₁); rwa [h1] at this
                have hm₂ : A ∈ avail := by
                  have := hprev _ (List.getElem_mem hi₂); rwa [h2] at this
                have hfeq : (GenFregeStep.formula stdPFormRules (.rule 3 [i₁, i₂] τ)).subst σ = B := by
                  simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, B]; rfl
                rw [hfeq]
                refine (GFDerives.mp (GFDerives.of_avail hm₁) (GFDerives.of_avail hm₂)).mono (fun _ h => h) ?_
                have hB : B.formSize = (GenFregeStep.formula stdPFormRules (.rule 3 [i₁, i₂] τ)).formSize := by
                  rw [← hfeq]; exact hσ_sz _
                omega
            | [], hv | [_], hv | _ :: _ :: _ :: _, hv =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                have hlen3 : (stdPFormRules[3]'hlt).premises.length = 2 := rfl
                have hl := hv.1; rw [hlen3] at hl; simp at hl
        | idx + 4 => have : stdPFormRules.length = 4 := rfl; omega
      next => cases hv

private theorem qefStep_univRed_info_rt {Φ : PCNF} {base : Nat} {defs : List PForm}
    {steps : List QEFStep} (hval : qefStepsValid Φ base defs [] steps = true) :
    ∀ s ∈ steps, ∀ u b idx concl, s = .univRed u b idx concl →
      (∀ v : Nat, concl.occursIn v = true →
        v < base + defs.length ∧ extDepLevel Φ base defs v < levelOf Φ.qprefix u + 1) := by
  have hmax : ∀ (ss : List QEFStep) (prev : List PForm),
      qefStepsValid Φ base defs prev ss = true →
      (∀ φ ∈ prev, φ.maxVarSucc ≤ base + defs.length) →
      ∀ φ ∈ qefRun prev ss, φ.maxVarSucc ≤ base + defs.length := by
    intro ss; induction ss with
    | nil => intro prev _ hprev φ hφ; exact hprev φ hφ
    | cons st stail ih =>
        intro prev hv hprev φ hφ
        simp only [qefStepsValid, Bool.and_eq_true] at hv
        have hst : st.formula.maxVarSucc ≤ base + defs.length := by
          cases st with
          | prop gs =>
              simp only [QEFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
              exact hv.1.2
          | univRed u' b' idx' c' =>
              dsimp only [QEFStep.isValid, QEFStep.formula] at hv ⊢
              cases hget : prev[idx']? with
              | none => rw [hget] at hv; cases hv.1
              | some φ₀ =>
                  rw [hget] at hv
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                  rw [hv.1.2]
                  have hm0 := hprev φ₀ (List.mem_of_getElem? hget)
                  have hsub : ∀ ψ : PForm, ψ.maxVarSucc ≤ base + defs.length →
                      (pformSubstBool u' b' ψ).maxVarSucc ≤ base + defs.length := by
                    intro ψ; induction ψ with
                    | var w =>
                        intro hw
                        dsimp only [pformSubstBool, PForm.subst]
                        by_cases hwu : w = u'
                        · subst hwu; cases b' <;> simp [PForm.top, PForm.maxVarSucc]
                        · simp only [hwu, ↓reduceIte]; exact hw
                    | bot => intro _; simp [pformSubstBool, PForm.subst, PForm.maxVarSucc]
                    | imp α β ih₁ ih₂ =>
                        intro hαβ
                        simp only [PForm.maxVarSucc, Nat.max_le] at hαβ
                        exact Nat.max_le.mpr ⟨ih₁ hαβ.1, ih₂ hαβ.2⟩
                  exact hsub φ₀ hm0
        refine ih (prev ++ [st.formula]) hv.2 (fun ψ hψ => ?_) φ hφ
        rcases List.mem_append.mp hψ with h1 | h2
        · exact hprev ψ h1
        · rw [List.mem_singleton.mp h2]; exact hst
  have hall_max := hmax steps [] hval (fun _ h => by cases h)
  rw [qefRun_nil_eq_map] at hall_max
  intro s hs u b idx concl hseq v hv_occ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have hvi := qefStepsValid_getElem steps [] hval i hi
  rw [hseq, List.nil_append] at hvi
  dsimp only [QEFStep.isValid] at hvi
  let prevI := (steps.take i).map QEFStep.formula
  cases hget : prevI[idx]? with
  | none => dsimp only [prevI] at hget; rw [hget] at hvi; cases hvi
  | some φ₀ =>
      dsimp only [prevI] at hget
      rw [hget] at hvi
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvi
      obtain ⟨⟨_, hall⟩, hceq⟩ := hvi
      have hmv := hall_max concl (List.mem_map.mpr ⟨steps[i]'hi, List.getElem_mem hi, by rw [hseq]; rfl⟩)
      refine ⟨Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv_occ) hmv, ?_⟩
      have hv_ne : v ≠ u := fun heq => by
        subst heq; rw [hceq, occursIn_pformSubstBool_self] at hv_occ; cases hv_occ
      have hv_occ0 : φ₀.occursIn v = true := by
        rw [hceq, occursIn_pformSubstBool_of_ne hv_ne] at hv_occ; exact hv_occ
      rcases (pformVarsAllowed_iff u (extDepLevel Φ base defs) (levelOf Φ.qprefix u) φ₀).mp
          hall v hv_occ0 with heq | hlt
      · exact False.elim (hv_ne heq)
      · exact hlt

private theorem qef_to_strategy_pefDeriv_aux {C : Nat} (hC : transferSchemaConst ≤ C)
    {Φ : PCNF} (π : QEFProof Φ) :
    let S := extractQEFCircuitStrategy π
    ∃ π_ef : PEFDeriv (strategySubstHyps Φ S) PForm.bot,
      π_ef.proofSize ≤ 20000 * C * (Φ.qprefix.length + π.proofSize + 2) ^ 3 := by
  have htc : 1 ≤ C := Nat.le_trans transferSchemaConst_pos hC
  intro S
  let vc := S.varCount
  let base_ef := max π.base (vc + S.gates.length)
  let σ := shiftVarMap (pcnfVarBound Φ) π.base base_ef
  let defs_ef := π.defs.map (PForm.subst σ)
  let hyps_all := pefExtHyps base_ef defs_ef ++ strategySubstHyps Φ S
  have hvc_eq : vc = pcnfVarBound Φ := rfl
  have hbase_ge : pcnfVarBound Φ ≤ base_ef := by dsimp only [base_ef, vc]; omega
  have hdefs_val : pefExtValid base_ef defs_ef := pefExtValid_map_shiftVarMap hbase_ge 0 π.defs π.extValid
  have hσ_sz : ∀ v : Nat, (σ v).formSize ≤ 1 := fun v => by
    dsimp only [σ, shiftVarMap]; split <;> (try split) <;> exact Nat.le_refl 1
  have hgate_hyps : ∀ (i : Nat) (hi : i < S.gates.length),
      (PForm.var (vc + i)).iff (tseitinGateDef vc (S.gates[i]'hi)) ∈ hyps_all := fun i hi => by
    let td := tseitinGateDefs vc S.gates
    have hi' : i < td.length := by dsimp only [td, tseitinGateDefs]; rw [List.length_map]; exact hi
    have hm := mem_pefExtHyps_getElem vc td i hi'
    have hgm : td[i]'hi' = tseitinGateDef vc (S.gates[i]'hi) := by
      dsimp only [td, tseitinGateDefs]; exact List.getElem_map _
    rw [hgm] at hm
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hm))
  have heq_hyps : ∀ u : Nat, quantOf Φ.qprefix u = some .univ →
      (PForm.var u).iff (PForm.var (vc + S.univWire u)) ∈ hyps_all := fun u hu =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (mem_univVarsRev_iff.mpr hu))))
  have hmap_base : ∀ h ∈ pefExtHyps π.base π.defs ++ pcnfMatrixPForms Φ, h.subst σ ∈ hyps_all := fun h hm => by
    rcases List.mem_append.mp hm with hext | hmat
    · exact List.mem_append_left _ (mem_pefExtHyps_map_shiftVarMap π.base_ge 0 π.defs h hext)
    · rw [subst_shiftVarMap_of_le _ _ _ (pcnfMatrixPForms_maxVarSucc_le Φ h hmat)]
      exact List.mem_append_right _ (List.mem_append_right _ hmat)
  -- Gates 0 (.falsum) and 1 (.verum) live at the start of S.gates
  obtain ⟨e₀, he₀⟩ := compileExtsAtLevel_extends Φ π.base π.defs 0 0 π.defs (fun _ => 0) [.falsum, .verum]
  set gs₀ := (compileExtsAtLevel Φ π.base π.defs 0 0 π.defs (fun _ => 0) [.falsum, .verum]).1
  set wireOf₀ := (compileExtsAtLevel Φ π.base π.defs 0 0 π.defs (fun _ => 0) [.falsum, .verum]).2
  obtain ⟨e_pref, he_pref⟩ := compileQEFPrefix_extends Φ π.base π.defs π.steps Φ.qprefix 0 wireOf₀ gs₀
  have hS_gates : [.falsum, .verum] ++ (e₀ ++ e_pref) = S.gates := by
    change [.falsum, .verum] ++ (e₀ ++ e_pref) = (compileQEFToPureDAG π).1
    dsimp only [compileQEFToPureDAG]; rw [he_pref, he₀, List.append_assoc]
  have h0_fal : ∃ h0 : 0 < S.gates.length, S.gates[0]'h0 = .falsum :=
    ⟨by rw [← hS_gates]; simp, by simp only [← hS_gates, List.cons_append, List.getElem_cons_zero]⟩
  have h1_ver : ∃ h1 : 1 < S.gates.length, S.gates[1]'h1 = .verum :=
    ⟨by rw [← hS_gates]; simp,
     by simp only [← hS_gates, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]⟩
  have hax0 : (PForm.var (vc + 0)).iff PForm.bot ∈ hyps_all := by
    obtain ⟨h0, heq0⟩ := h0_fal; have hm := hgate_hyps 0 h0; rwa [heq0] at hm
  have hax1 : (PForm.var (vc + 1)).iff PForm.top ∈ hyps_all := by
    obtain ⟨h1, heq1⟩ := h1_ver; have hm := hgate_hyps 1 h1; rwa [heq1] at hm
  -- Derive ¬var(vc+0) and var(vc+1) into pre_init
  have hd0 : GFDerives hyps_all [] (PForm.var (vc + 0)).neg (C * 1 + 15 + 3) := by
    have ht : GFDerives hyps_all [] (((PForm.var (vc + 0)).iff PForm.bot).imp (PForm.var (vc + 0)).neg) (C * 1) :=
      GFDerives.of_tschema hC (hyps := hyps_all) (avail := []) sIffBotFalse (by simp)
        (fun _ => PForm.var (vc + 0)) (Nat.le_refl 1) (fun _ => Nat.le_refl 1)
    refine (GFDerives.mp ht (GFDerives.of_hyp hax0)).mono (fun _ h => h) ?_
    simp [PForm.formSize_iff, PForm.formSize, PForm.formSize_neg]
  have hd1 : GFDerives hyps_all [] (PForm.var (vc + 1)) (C * 1 + 20 + 1) := by
    have ht : GFDerives hyps_all [] (((PForm.var (vc + 1)).iff PForm.top).imp (PForm.var (vc + 1))) (C * 1) :=
      GFDerives.of_tschema hC (hyps := hyps_all) (avail := []) sIffTopTrue (by simp)
        (fun _ => PForm.var (vc + 1)) (Nat.le_refl 1) (fun _ => Nat.le_refl 1)
    refine (GFDerives.mp ht (GFDerives.of_hyp hax1)).mono (fun _ h => h) ?_
    simp [PForm.formSize_iff, PForm.formSize, PForm.formSize_top]
  obtain ⟨pre_a, hva, hsza, hma⟩ := hd0 [] rfl (fun _ h => by cases h)
  obtain ⟨pre_b, hvb, hszb, hmb⟩ := hd1 pre_a hva (fun _ h => by cases h)
  let pre_init := pre_a ++ pre_b
  -- Build level-0 and prefix wire equivalences + MUX witnesses for every universal variable
  have hsub_all : ∀ t : Nat, ∀ ht : t < π.defs.length,
      ∃ ht' : 0 + t < π.defs.length, π.defs[t]'ht = π.defs[0 + t]'ht' := fun t ht => ⟨by omega, by simp⟩
  obtain ⟨ext0, hv0, hsz0, hinv0⟩ := compileExtsAtLevel_gf hC π.base_ge hbase_ge π.extValid
    hgate_hyps h0_fal (fun _ h => List.mem_append_left _ h) 0 0 π.defs (fun _ => 0) [.falsum, .verum]
    e_pref pre_init hsub_all
    (by change gs₀ ++ e_pref = (compileQEFToPureDAG π).1; dsimp [compileQEFToPureDAG]; exact he_pref.symm)
    hvb (fun v _ hcond => by
      rcases hcond with h1 | ⟨h2, h3⟩
      · exact False.elim (Nat.not_lt_zero _ h1)
      · rw [extDepLevel_lt_base Φ π.base π.defs (by omega)] at h2; omega)
  obtain ⟨extP, hvP, hszP, hresP⟩ := compileQEFPrefix_gf hC π.base_ge hbase_ge π.extValid π.steps
    hgate_hyps h0_fal (fun _ h => List.mem_append_left _ h) heq_hyps [] Φ.qprefix
    (List.nil_append _).symm wireOf₀ gs₀ (pre_init ++ ext0) rfl (fun _ _ _ => rfl) hv0
    (fun v hv_lt hdep => hinv0 v hv_lt (Or.inr ⟨Nat.eq_zero_of_le_zero hdep, by omega⟩))
  let pre₀ := pre_init ++ ext0 ++ extP
  -- Walk π.steps one by one, appending propositional replays and MUX ∀-red simulations
  have hstep_info := qefStep_univRed_info_rt π.valid
  have hwalk : ∀ (done todo : List QEFStep), π.steps = done ++ todo →
      ∀ (pre : List (GenFregeStep pformLang)),
        genFregeStepsValid hyps_all stdPFormRules [] pre = true →
        (∀ x ∈ pre₀.map (GenFregeStep.formula stdPFormRules), x ∈ pre.map (GenFregeStep.formula stdPFormRules)) →
        (∀ φ ∈ done.map QEFStep.formula, φ.subst σ ∈ pre.map (GenFregeStep.formula stdPFormRules)) →
        ∃ ext : List (GenFregeStep pformLang),
          genFregeStepsValid hyps_all stdPFormRules [] (pre ++ ext) = true ∧
          PForm.listFormSize (ext.map (GenFregeStep.formula stdPFormRules)) ≤
            todo.length * (10000 * C * (π.proofSize + 2) ^ 2) ∧
          (∀ φ ∈ π.steps.map QEFStep.formula, φ.subst σ ∈ (pre ++ ext).map (GenFregeStep.formula stdPFormRules)) := by
    intro done todo; induction todo generalizing done with
    | nil =>
        intro hsp pre hv _ hdone
        refine ⟨[], by simpa using hv, Nat.zero_le _, fun φ hφ => ?_⟩
        rw [hsp, List.append_nil] at hφ; simpa using hdone φ hφ
    | cons st stail ih =>
        intro hsp pre hv hpre₀ hdone
        have hidx_lt : done.length < π.steps.length := by rw [hsp, List.length_append]; simp
        have hget_st : π.steps[done.length]'hidx_lt = st := by
          simp only [hsp, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        have hst_val := qefStepsValid_getElem π.steps [] π.valid done.length hidx_lt
        have htake_eq : π.steps.take done.length = done := by
          rw [hsp, List.take_left]
        rw [hget_st, List.nil_append, htake_eq] at hst_val
        have hsp' : π.steps = (done ++ [st]) ++ stail := by rw [hsp, List.append_assoc, List.singleton_append]
        have hfold_eq : ∀ (fs : List PForm) (acc : Nat),
            fs.foldl (fun a φ => a + φ.formSize) acc = acc + PForm.listFormSize fs := by
          intro fs; induction fs with
          | nil => intro acc; simp [PForm.listFormSize]
          | cons f fs ihf =>
              intro acc
              simp only [List.foldl_cons, ihf, PForm.listFormSize, List.map_cons, List.sum_cons]
              omega
        have hsz_steps : PForm.listFormSize (π.steps.map QEFStep.formula) ≤ π.proofSize := by
          dsimp only [QEFProof.proofSize]; rw [hfold_eq, Nat.zero_add]; omega
        have hstep_der : GFDerives hyps_all (pre.map (GenFregeStep.formula stdPFormRules))
            (st.formula.subst σ) (10000 * C * (π.proofSize + 2) ^ 2) := by
          cases st with
          | prop gs =>
              simp only [QEFStep.isValid, Bool.and_eq_true] at hst_val
              have hr := gf_replay_prop_step σ (formSize_subst_shiftVarMap _ _ _) hmap_base hdone gs hst_val.1
              refine hr.mono (fun _ h => h) ?_
              have hle : (gs.formula stdPFormRules).formSize ≤ π.proofSize := by
                have hm : gs.formula stdPFormRules ∈ π.steps.map QEFStep.formula := by
                  rw [hsp]; exact List.mem_map.mpr ⟨.prop gs, List.mem_append_right _ List.mem_cons_self, rfl⟩
                have hmem_le : ∀ {x : PForm} {xs : List PForm}, x ∈ xs → x.formSize ≤ PForm.listFormSize xs := by
                  intro x xs hx; induction xs with
                  | nil => cases hx
                  | cons y ys ihy =>
                      simp only [PForm.listFormSize, List.map_cons, List.sum_cons]
                      rcases List.mem_cons.mp hx with rfl | ht
                      · omega
                      · have := ihy ht; dsimp only [PForm.listFormSize] at this; omega
                exact Nat.le_trans (hmem_le hm) hsz_steps
              have hsq : π.proofSize ≤ (π.proofSize + 2) ^ 2 := by
                rw [Nat.pow_two]
                exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ π.proofSize + 2))
              have h1 := Nat.mul_le_mul_left (10000 * C) hsq
              have h2 : π.proofSize ≤ 10000 * C * π.proofSize := Nat.le_mul_of_pos_left _ (by omega)
              omega
          | univRed u b idx concl =>
              dsimp only [QEFStep.isValid] at hst_val
              let prevF := done.map QEFStep.formula
              cases hget : prevF[idx]? with
              | none => dsimp only [prevF] at hget; rw [hget] at hst_val; cases hst_val
              | some φ₀ =>
                  dsimp only [prevF] at hget
                  rw [hget] at hst_val
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hst_val
                  obtain ⟨⟨hu, _⟩, hceq⟩ := hst_val
                  obtain ⟨wu, gsu, eu, hg1, hg2, hgv⟩ := hresP u (mem_vars_of_quantOf_eq_some hu) hu
                  have hu_lt : u < pcnfVarBound Φ := lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu)
                  have hconcl_sub : concl.subst σ = pformSubstBool u b (φ₀.subst σ) := by
                    rw [hceq]; exact subst_pformSubstBool_comm hu_lt hbase_ge b φ₀
                  have hal_av : PForm.var (vc + 1) ∈ pre.map (GenFregeStep.formula stdPFormRules) :=
                    hpre₀ _ (by
                      dsimp only [pre₀, pre_init]; rw [List.map_append, List.map_append]
                      exact List.mem_append_left _ (List.mem_append_left _ hmb))
                  have hout_av : (PForm.var (vc + 0)).neg ∈ pre.map (GenFregeStep.formula stdPFormRules) :=
                    hpre₀ _ (by
                      dsimp only [pre₀, pre_init]; rw [List.map_append, List.map_append, List.map_append]
                      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hma)))
                  have hu_eq : (PForm.var u).iff (PForm.var (vc + (compileUnivRedMux u wu
                      (done ++ .univRed u b idx concl :: stail) 1 0 gsu).2.2)) ∈ hyps_all := by
                    rw [← hsp, hg2]; exact heq_hyps u hu
                  have hφ₀_av : φ₀.subst σ ∈ pre.map (GenFregeStep.formula stdPFormRules) :=
                    hdone φ₀ (List.mem_of_getElem? hget)
                  have hder := gf_compileUnivRedMux_step_at hC hgate_hyps h0_fal u wu σ hσ_sz b idx concl φ₀ stail
                    hconcl_sub done (pre.map (GenFregeStep.formula stdPFormRules)) 1 0 gsu eu (by rwa [← hsp])
                    hal_av hout_av hu_eq hφ₀_av
                    (fun s hs b' i' c' hseq => by
                      refine ⟨hdone c' (List.mem_map.mpr ⟨s, hs, by rw [hseq]; rfl⟩), fun v hv_occ => ?_⟩
                      have hsm : s ∈ π.steps := by rw [hsp]; exact List.mem_append_left _ hs
                      obtain ⟨hv1, hv2⟩ := hstep_info s hsm u b' i' c' hseq v hv_occ
                      exact hpre₀ _ (hgv v hv1 (Nat.lt_succ_iff.mp hv2)))
                    (fun v hv_occ => by
                      have hsm : .univRed u b idx concl ∈ π.steps := by
                        rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
                      obtain ⟨hv1, hv2⟩ := hstep_info _ hsm u b idx concl rfl v hv_occ
                      exact hpre₀ _ (hgv v hv1 (Nat.lt_succ_iff.mp hv2)))
                  refine hder.mono (fun _ h => h) ?_
                  have hmem_le : ∀ {x : PForm} {xs : List PForm}, x ∈ xs → x.formSize ≤ PForm.listFormSize xs := by
                    intro x xs hx; induction xs with
                    | nil => cases hx
                    | cons y ys ihy =>
                        simp only [PForm.listFormSize, List.map_cons, List.sum_cons]
                        rcases List.mem_cons.mp hx with rfl | ht
                        · omega
                        · have := ihy ht; dsimp only [PForm.listFormSize] at this; omega
                  have hdone_le : PForm.listFormSize (done.map QEFStep.formula) ≤ π.proofSize := by
                    have h1 : PForm.listFormSize (done.map QEFStep.formula) ≤
                        PForm.listFormSize (π.steps.map QEFStep.formula) := by
                      rw [hsp, List.map_append, PForm.listFormSize_append]; omega
                    exact Nat.le_trans h1 hsz_steps
                  have hconcl_le : concl.formSize ≤ π.proofSize :=
                    Nat.le_trans (hmem_le (List.mem_map.mpr ⟨.univRed u b idx concl,
                      by rw [hsp]; exact List.mem_append_right _ List.mem_cons_self, rfl⟩)) hsz_steps
                  have hφ₀_le : φ₀.formSize ≤ π.proofSize :=
                    Nat.le_trans (hmem_le (List.mem_of_getElem? hget)) hdone_le
                  have hlen_le : done.length + stail.length + 2 ≤ π.proofSize + 2 := by
                    have hlen_s : π.steps.length ≤ PForm.listFormSize (π.steps.map QEFStep.formula) := by
                      clear hder; induction π.steps with
                      | nil => exact Nat.le_refl 0
                      | cons q qs ihq =>
                          simp only [List.length_cons, List.map_cons, PForm.listFormSize, List.sum_cons] at ihq ⊢
                          have := PForm.formSize_pos q.formula; omega
                    have hlen_eq : π.steps.length = done.length + (stail.length + 1) := by
                      rw [hsp, List.length_append, List.length_cons]
                    omega
                  have hsq1 : PForm.listFormSize (done.map QEFStep.formula) ^ 2 ≤ (π.proofSize + 2) ^ 2 := by
                    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
                  have hsq2 : concl.formSize ^ 2 ≤ (π.proofSize + 2) ^ 2 := by
                    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
                  have hsq3 : φ₀.formSize ^ 2 ≤ (π.proofSize + 2) ^ 2 := by
                    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
                  have hsq4 : done.length + stail.length + 2 ≤ (π.proofSize + 2) ^ 2 := by
                    rw [Nat.pow_two]; exact Nat.le_trans hlen_le (Nat.le_mul_of_pos_left _ (by omega))
                  have h1 := Nat.mul_le_mul_left (400 * C) (Nat.add_le_add hsq1 hsq2)
                  have h2 := Nat.mul_le_mul_left (1500 * C) hsq3
                  have h3 := Nat.mul_le_mul_right (6000 * C) hsq4
                  rw [Nat.mul_comm ((π.proofSize + 2) ^ 2) (6000 * C)] at h3
                  have hsum : 400 * C * ((π.proofSize + 2) ^ 2 + (π.proofSize + 2) ^ 2) +
                      1500 * C * (π.proofSize + 2) ^ 2 + 6000 * C * (π.proofSize + 2) ^ 2 ≤
                      10000 * C * (π.proofSize + 2) ^ 2 := by
                    rw [Nat.mul_add]; simp only [← Nat.add_mul]
                    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C (by decide : 400 + 400 + 1500 + 6000 ≤ 10000))
                  omega
        obtain ⟨ext₁, hv₁, hsz₁, hm₁⟩ := hstep_der pre hv (fun _ h => h)
        obtain ⟨ext₂, hv₂, hsz₂, hfin⟩ := ih (done ++ [st]) hsp' (pre ++ ext₁) hv₁
          (fun x hx => by rw [List.map_append]; exact List.mem_append_left _ (hpre₀ x hx))
          (fun φ hφ => by
            rw [List.map_append, List.map_singleton] at hφ
            rcases List.mem_append.mp hφ with h1 | h2
            · rw [List.map_append]; exact List.mem_append_left _ (hdone φ h1)
            · rw [List.mem_singleton.mp h2]; exact hm₁)
        refine ⟨ext₁ ++ ext₂, by rwa [← List.append_assoc], ?_, by rwa [← List.append_assoc]⟩
        rw [gf_listFormSize_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨ext_all, hv_all, hsz_all, hmem_all⟩ := hwalk [] π.steps (List.nil_append _).symm pre₀ hvP
    (fun _ h => h) (fun _ h => by cases h)
  let steps_full := pre₀ ++ ext_all
  have hbot_mem : PForm.bot ∈ steps_full.map (GenFregeStep.formula stdPFormRules) := by
    have hlast_in : (π.steps.getLast π.nonempty).formula ∈ π.steps.map QEFStep.formula :=
      List.mem_map_of_mem (List.getLast_mem π.nonempty)
    have hm := hmem_all _ hlast_in
    rwa [π.last_bot] at hm
  obtain ⟨k, hk, hget_k⟩ := List.mem_iff_getElem.mp hbot_mem
  have hk_len : k < steps_full.length :=
    (List.length_map (f := GenFregeStep.formula stdPFormRules) (as := steps_full)) ▸ hk
  let steps_ef := steps_full.take (k + 1)
  have hlen_ef : steps_ef.length = k + 1 := List.length_take_of_le (Nat.succ_le_of_lt hk_len)
  have hne_ef : steps_ef ≠ [] := by intro h; rw [h] at hlen_ef; cases hlen_ef
  have hval_ef : genFregeStepsValid hyps_all stdPFormRules [] steps_ef = true := by
    have hsp : steps_full = steps_ef ++ steps_full.drop (k + 1) := (List.take_append_drop (k + 1) steps_full).symm
    have hv_full : genFregeStepsValid hyps_all stdPFormRules [] steps_full = true := hv_all
    rw [hsp, genFregeStepsValid_append_nil, Bool.and_eq_true] at hv_full
    exact hv_full.1
  have hlast_ef : (genFregeRun stdPFormRules [] steps_ef).getD (steps_ef.length - 1) pformLang.botForm = PForm.bot := by
    rw [genFregeRun_nil_eq_map_local]
    rw [hlen_ef]; simp only [Nat.add_sub_cancel]
    let fm_ef := steps_ef.map (GenFregeStep.formula stdPFormRules)
    have hk' : k < fm_ef.length := by dsimp only [fm_ef]; rw [List.length_map, hlen_ef]; omega
    change fm_ef[k]?.getD pformLang.botForm = PForm.bot
    rw [List.getElem?_eq_getElem hk', Option.getD_some]
    dsimp only [fm_ef]; rw [List.getElem_map]
    have htk : steps_ef[k]'(by rw [hlen_ef]; omega) = steps_full[k]'hk_len := List.getElem_take
    rw [htk]
    have hm := @List.getElem_map _ _ (GenFregeStep.formula stdPFormRules) steps_full k hk
    exact hm.symm.trans hget_k
  have hhyps_lt : ∀ h ∈ strategySubstHyps Φ S, h.maxVarSucc ≤ base_ef := fun h hm => by
    rcases List.mem_append.mp hm with h12 | hmat
    · rcases List.mem_append.mp h12 with hext | heq
      · have h1 := pefExtHyps_maxVarSucc_le vc (tseitinGateDefs vc S.gates)
          (pefExtValid_tseitinGateDefs vc S.gates S.gates_valid) h hext
        simp only [tseitinGateDefs, List.length_map] at h1; dsimp only [base_ef]; omega
      · obtain ⟨u, hu_m, rfl⟩ := List.mem_map.mp heq
        have hu := mem_univVarsRev_iff.mp hu_m
        have hu_lt := lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu)
        have hw_lt := S.univWire_lt u hu
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, Nat.max_le]
        dsimp only [base_ef, vc]; omega
    · have h1 := pcnfMatrixPForms_maxVarSucc_le Φ h hmat; dsimp only [base_ef, vc]; omega
  refine ⟨{
    base := base_ef
    defs := defs_ef
    hyps_lt := hhyps_lt
    goal_lt := Nat.zero_le _
    extValid := hdefs_val
    proof := { steps := steps_ef, valid := hval_ef, nonempty := hne_ef, last_eq := hlast_ef }
  }, ?_⟩
  -- Size bound assembly
  have htake_sz : PForm.listFormSize (steps_ef.map (GenFregeStep.formula stdPFormRules)) ≤
      PForm.listFormSize (steps_full.map (GenFregeStep.formula stdPFormRules)) := by
    have hsp : steps_full = steps_ef ++ steps_full.drop (k + 1) := (List.take_append_drop (k + 1) steps_full).symm
    conv_rhs => rw [hsp, gf_listFormSize_append]
    exact Nat.le_add_right _ _
  have hdefs_sz : PForm.listFormSize (pefExtHyps base_ef defs_ef) ≤ π.proofSize := by
    rw [pform_listFormSize_map_shiftVarMap]
    dsimp only [QEFProof.proofSize]; omega
  have hdefs_len : PForm.listFormSize π.defs + π.defs.length ≤ π.proofSize := by
    have haux : ∀ (b : Nat) (l : List PForm),
        PForm.listFormSize l + l.length ≤ PForm.listFormSize (pefExtHyps b l) := by
      intro b l; induction l generalizing b with
      | nil => exact Nat.le_refl 0
      | cons D r ihr =>
          have h := ihr (b + 1)
          simp only [pefExtHyps, PForm.listFormSize, List.map_cons, List.sum_cons, List.length_cons,
            PForm.formSize_iff, PForm.formSize] at h ⊢; omega
    have h1 := haux π.base π.defs
    dsimp only [QEFProof.proofSize]; omega
  have hext_sq_tot : extLevelSqBudget Φ π.base π.defs 0 0 π.defs +
      ((List.range Φ.qprefix.length).map fun i =>
        extLevelSqBudget Φ π.base π.defs (0 + 1 + i) 0 π.defs).sum ≤
      π.proofSize ^ 2 := by
    have heq : extLevelSqBudget Φ π.base π.defs 0 0 π.defs +
        ((List.range Φ.qprefix.length).map fun i =>
          extLevelSqBudget Φ π.base π.defs (0 + 1 + i) 0 π.defs).sum =
        ((List.range (Φ.qprefix.length + 1)).map fun k =>
          extLevelSqBudget Φ π.base π.defs k 0 π.defs).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      congr 1; congr 1
      exact List.map_congr_left fun i _ => by dsimp only [Function.comp_apply]; rw [show 0 + 1 + i = i + 1 by omega]
    rw [heq]
    exact Nat.le_trans (sum_extLevelSqBudget_le π.defs 0 π.defs _ List.nodup_range)
      (by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hdefs_len hdefs_len)
  have hsteps_len : π.steps.length ≤ π.proofSize := by
    have hfold_eq : ∀ (fs : List PForm) (acc : Nat),
        fs.foldl (fun a φ => a + φ.formSize) acc = acc + PForm.listFormSize fs := by
      intro fs; induction fs with
      | nil => intro acc; simp [PForm.listFormSize]
      | cons f fs ihf =>
          intro acc
          simp only [List.foldl_cons, ihf, PForm.listFormSize, List.map_cons, List.sum_cons]
          omega
    have hlen : π.steps.length ≤ PForm.listFormSize (π.steps.map QEFStep.formula) := by
      induction π.steps with
      | nil => exact Nat.le_refl 0
      | cons q qs ihq =>
          simp only [List.length_cons, List.map_cons, PForm.listFormSize, List.sum_cons] at ihq ⊢
          have := PForm.formSize_pos q.formula; omega
    dsimp only [QEFProof.proofSize]; rw [hfold_eq, Nat.zero_add]; omega
  dsimp only [PEFDeriv.proofSize, GenFregeDeriv.proofSize, langListFormSize]
  rw [genFregeRun_nil_eq_map_local]
  change PForm.listFormSize (pefExtHyps base_ef defs_ef) +
    PForm.listFormSize (steps_ef.map (GenFregeStep.formula stdPFormRules)) ≤ _
  set N := Φ.qprefix.length + π.proofSize + 2
  have hN2 : 2 ≤ N := by dsimp only [N]; omega
  have hNsq : N ^ 2 ≤ N ^ 3 := by
    rw [show N ^ 3 = N * N ^ 2 by rw [Nat.pow_succ, Nat.mul_comm]]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hN1 : N ≤ N ^ 3 := Nat.le_trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)) hNsq
  have hfull_sz : PForm.listFormSize (steps_full.map (GenFregeStep.formula stdPFormRules)) =
      PForm.listFormSize (pre_a.map (GenFregeStep.formula stdPFormRules)) +
      PForm.listFormSize (pre_b.map (GenFregeStep.formula stdPFormRules)) +
      PForm.listFormSize (ext0.map (GenFregeStep.formula stdPFormRules)) +
      PForm.listFormSize (extP.map (GenFregeStep.formula stdPFormRules)) +
      PForm.listFormSize (ext_all.map (GenFregeStep.formula stdPFormRules)) := by
    dsimp only [steps_full, pre₀, pre_init]
    repeat rw [gf_listFormSize_append]
  have hstep_cub : π.steps.length * (10000 * C * (π.proofSize + 2) ^ 2) ≤ 10000 * C * N ^ 3 := by
    have h1 : π.steps.length ≤ N := by dsimp only [N]; omega
    have h2 : (π.proofSize + 2) ^ 2 ≤ N ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    have h3 : π.steps.length * (π.proofSize + 2) ^ 2 ≤ N ^ 3 := by
      rw [show N ^ 3 = N * N ^ 2 by rw [Nat.pow_succ, Nat.mul_comm]]
      exact Nat.mul_le_mul h1 h2
    calc π.steps.length * (10000 * C * (π.proofSize + 2) ^ 2)
        = (10000 * C) * (π.steps.length * (π.proofSize + 2) ^ 2) := by
            rw [← Nat.mul_assoc, Nat.mul_comm π.steps.length (10000 * C), Nat.mul_assoc]
      _ ≤ (10000 * C) * N ^ 3 := Nat.mul_le_mul_left (10000 * C) h3
  have hsq_N : π.proofSize ^ 2 ≤ N ^ 3 :=
    Nat.le_trans
      (by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega))
      hNsq
  have h300_le : 300 * C * extLevelSqBudget Φ π.base π.defs 0 0 π.defs +
      300 * C * ((List.range Φ.qprefix.length).map fun i =>
        extLevelSqBudget Φ π.base π.defs (0 + 1 + i) 0 π.defs).sum ≤ 300 * C * N ^ 3 := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (300 * C) (Nat.le_trans hext_sq_tot hsq_N)
  have h100_le : Φ.qprefix.length * (100 * C) ≤ 100 * C * N ^ 3 := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left (100 * C) (Nat.le_trans (by dsimp only [N]; omega) hN1)
  have hC_N3 : 100 * C ≤ 100 * C * N ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
  have hN_C : N ≤ 1 * C * N ^ 3 := by
    rw [Nat.one_mul]; exact Nat.le_trans hN1 (Nat.le_mul_of_pos_left _ htc)
  have h20k : 20000 * C * N ^ 3 =
      10000 * C * N ^ 3 + 300 * C * N ^ 3 + 100 * C * N ^ 3 + 100 * C * N ^ 3 +
      1 * C * N ^ 3 + 9499 * C * N ^ 3 := by simp only [← Nat.add_mul]
  simp only [List.length_nil] at hszP
  rw [hfull_sz] at htake_sz; rw [h20k]
  have hpre_ab : PForm.listFormSize (pre_a.map (GenFregeStep.formula stdPFormRules)) +
      PForm.listFormSize (pre_b.map (GenFregeStep.formula stdPFormRules)) ≤ 100 * C := by omega
  omega

/-- **Theorem 3 (Direction 2B — `QEFProof` ⇒ Circuit Strategy + Propositional `EF`):**
Every `QEFProof Φ` refutation yields an explicit propositional Extended Frege refutation
`π_ef : PEFDeriv (strategySubstHyps Φ (extractQEFCircuitStrategy π)) PForm.bot` of polynomial size
`O((|Φ.qprefix| + |π| + 2)^3)` by compiling all wire equivalences and simulating every `∀-red` step
through the priority-MUX gates of `extractQEFCircuitStrategy π`. -/
theorem qef_to_strategy_pefDeriv {Φ : PCNF} (π : QEFProof Φ) :
    let S := extractQEFCircuitStrategy π
    ∃ π_ef : PEFDeriv (strategySubstHyps Φ S) PForm.bot,
      π_ef.proofSize ≤ 20000 * transferSchemaConst * (Φ.qprefix.length + π.proofSize + 2) ^ 3 :=
  qef_to_strategy_pefDeriv_aux (Nat.le_refl transferSchemaConst) π


end PNP.QBFFregeReverseTransfer

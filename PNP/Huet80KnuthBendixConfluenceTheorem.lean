/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Huet80TermUnificationCriticalPairCore

/-!
# Huet (1980) Critical Pair Lemma, Terminating Confluence Decidability, and Orthogonal Confluence

This module establishes the three flagship term-rewriting confluence theorems of Gérard Huet,
*"Confluent Reductions: Abstract Properties and Applications to Term Rewriting Systems"*,
*Journal of the ACM* **27**(4):797–821 (October 1980), `doi:10.1145/322217.322230`, together
with Knuth & Bendix (1970) and Tait–Martin-Löf parallel reduction:

## Contents

1. **Flagship Theorem 1 — Knuth–Bendix / Huet Critical Pair Lemma (Huet 1980, Lemma 3.1):**
   - `huet80_critical_pair_lemma`: For EVERY finite TRS `R`, `WCR (TRSStep R)` holds if and only
     if every critical pair of `R` is joinable — handling all three peak configurations:
     (1) disjoint positions, (2) variable-position overlaps via substitution rewriting (even for
     non-linear left-hand sides), and (3) non-variable overlaps via MGU specialization.
   - `huet80_critical_pair_lemma_computable`: Finite-list form over `computeCriticalPairs R`.
2. **Flagship Theorem 2 — Confluence Decidability for Finite Terminating TRSs (Knuth–Bendix–Huet):**
   - `huet80_terminating_trs_confluence_iff_critical_pairs`: Combining the Critical Pair Lemma
     with Newman's Lemma (`huet80_newman_lemma`), any finite terminating TRS `R` is confluent
     if and only if every pair in `computeCriticalPairs R` normalizes to identical terms.
   - Computable Boolean decision procedure `decideConfluentOfTerminating` and constructive
     `decidableConfluentOfTerminating`.
3. **Flagship Theorem 3 — Orthogonal (Left-Linear Non-Overlapping) Confluence Without Termination:**
   - Tait–Martin-Löf parallel reduction `ParStep R`, sandwich inclusion
     `TRSStep R ⊆ ParStep R ⊆ RedStar (TRSStep R)`, left-linear non-overlapping decomposition
     (`parStep_subst_linear_no_overlap`), and the Diamond property (`orthogonal_parStep_diamond`).
   - `huet80_orthogonal_confluent`: Every orthogonal TRS is confluent **without requiring
     termination**, contrasted by a concrete non-terminating orthogonal witness
     `nonTermOrthogonalTRS` (`f(x) → g(f(x))`).
4. **Kernel-Verified Concrete Witnesses:**
   - Monoid associativity `(x · y) · z → x · (y · z)`: termination via strictly monotone left
     weight, critical-pair computation, and convergence (`assocTRS_convergent`).
   - Non-confluent terminating TRS `f(g(x)) → a, g(b) → c` caught by unjoinable critical pair
     `(f(c), a)` (`nonConfTRS_not_confluent`).
   - Concrete `rfl`/`decide` unification MGU, occurs-check failure, and symbol-clash witnesses.
-/

namespace PNP.Huet80KnuthBendixConfluenceTheorem

open PNP.Huet80AbstractRewritingCore
open PNP.Huet80TermUnificationCriticalPairCore

/-! ## Section 1: Flagship Theorem 1 — Knuth–Bendix / Huet Critical Pair Lemma -/

/-- Variable-overlap helper: replacing one variable occurrence `l|_q = var v` in `applySubst σ l`
by a one-step reduct `u'` of `σ v` reduces in `RedStar (TRSStep R)` to `applySubst σ' l`, where
`σ'` updates `v ↦ u'` across all occurrences of `v` (handling non-linear patterns `l`). -/
theorem redStar_trsStep_replaceAt_var_to_subst {F V : Type} [DecidableEq V] {R : TRS F V}
    {σ : Subst F V} {v : V} {u' : Term F V} (hstep : TRSStep R (σ v) u') :
    ∀ (l : Term F V) (q : Pos), l.atPos q = some (.var v) →
      RedStar (TRSStep R)
        ((applySubst σ l).replaceAt q u')
        (applySubst (fun w => if w = v then u' else σ w) l) := by
  intro l
  induction l using Term.ind with
  | hvar w =>
    intro q hq
    cases q with
    | nil =>
      simp only [Term.atPos, Option.some.injEq, Term.var.injEq] at hq
      subst hq
      simp only [applySubst_var, Term.replaceAt_nil, ↓reduceIte]
      exact RedStar.refl u'
    | cons _ _ =>
      simp [Term.atPos] at hq
  | happ f args ih =>
    intro q hq
    cases q with
    | nil =>
      simp [Term.atPos] at hq
    | cons i q' =>
      simp only [Term.atPos] at hq
      cases hget : args[i]? with
      | none => simp [hget] at hq
      | some a =>
        simp only [hget] at hq
        simp only [applySubst_app, Term.replaceAt_app_cons]
        apply redStar_trsStep_app_args f _ _ (by simp)
        intro j h1 h2
        simp only [Term.replaceAtList_length, List.length_map] at h1
        simp only [List.length_map] at h2
        simp only [List.getElem_map]
        by_cases hji : j = i
        · subst hji
          have hget_rep : (Term.replaceAtList (args.map (applySubst σ)) j q' u')[j]? =
              some ((applySubst σ a).replaceAt q' u') := by
            rw [Term.getElem?_replaceAtList_eq, List.getElem?_map, hget]
            rfl
          have hLHS : (Term.replaceAtList (args.map (applySubst σ)) j q' u')[j]'(by
              simpa using h1) = (applySubst σ a).replaceAt q' u' := by
            have hget_eq := List.getElem?_eq_getElem (by simpa using h1 :
              j < (Term.replaceAtList (args.map (applySubst σ)) j q' u').length)
            rw [hget_rep] at hget_eq
            exact Option.some.inj hget_eq.symm
          have ha_eq : args[j] = a := by
            have hget_eq := List.getElem?_eq_getElem h2
            rw [hget] at hget_eq
            exact Option.some.inj hget_eq.symm
          rw [hLHS, ha_eq]
          exact ih a (List.mem_of_getElem? hget) q' hq
        · have hget_rep : (Term.replaceAtList (args.map (applySubst σ)) i q' u')[j]? =
              some (applySubst σ args[j]) := by
            rw [Term.getElem?_replaceAtList_ne _ (Ne.symm hji), List.getElem?_map,
              List.getElem?_eq_getElem h1]
            rfl
          have hLHS : (Term.replaceAtList (args.map (applySubst σ)) i q' u')[j]'(by
              simpa using h1) = applySubst σ args[j] := by
            have := List.getElem?_eq_getElem (by simpa using h1 :
              j < (Term.replaceAtList (args.map (applySubst σ)) i q' u').length)
            rw [hget_rep] at this
            exact Option.some.inj this.symm
          rw [hLHS]
          apply redStar_trsStep_subst_pointwise
          intro w _
          by_cases hwv : w = v
          · subst hwv; simp only [↓reduceIte]; exact RedStar.single hstep
          · simp only [hwv, ↓reduceIte]; exact RedStar.refl (σ w)

/-- Nested-overlap case (`p₂ = p₁ ++ q`) of the Critical Pair Lemma, covering both
non-variable overlaps (via MGU specialization) and variable-position overlaps (via
substitution rewriting). -/
theorem critical_pair_nested_case {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    {R : TRS F V}
    (hCP : ∀ cp₁ cp₂, IsCriticalPair R cp₁ cp₂ → Joinable (TRSStep R) cp₁ cp₂)
    {s : Term F V} {ρ₁ ρ₂ : Rule F V} (hρ₁ : ρ₁ ∈ R) (hρ₂ : ρ₂ ∈ R)
    {p₁ q : Pos} {σ₁ σ₂ : Subst F V}
    (hat₁ : s.atPos p₁ = some (applySubst σ₁ ρ₁.lhs))
    (hat₂ : s.atPos (p₁ ++ q) = some (applySubst σ₂ ρ₂.lhs)) :
    Joinable (TRSStep R)
      (s.replaceAt p₁ (applySubst σ₁ ρ₁.rhs))
      (s.replaceAt (p₁ ++ q) (applySubst σ₂ ρ₂.rhs)) := by
  have hsub : (applySubst σ₁ ρ₁.lhs).atPos q = some (applySubst σ₂ ρ₂.lhs) := by
    rw [Term.atPos_append, hat₁] at hat₂
    exact hat₂
  have hrep₂ : s.replaceAt (p₁ ++ q) (applySubst σ₂ ρ₂.rhs) =
      s.replaceAt p₁ ((applySubst σ₁ ρ₁.lhs).replaceAt q (applySubst σ₂ ρ₂.rhs)) :=
    Term.replaceAt_append hat₁
  rw [hrep₂]
  have hs_some : (s.atPos p₁).isSome := by simp [hat₁]
  rcases Term.atPos_applySubst_cases hsub with
    ⟨f, args, hq_app, heq_sub⟩ | ⟨q₁, q₂, v, rfl, hq₁_var, hq₂_sub⟩
  · -- Non-variable overlap at position `q` of `ρ₁.lhs`
    rcases List.mem_iff_getElem.mp hρ₁ with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hρ₂ with ⟨j, hj, rfl⟩
    by_cases htriv : i = j ∧ q = []
    · rcases htriv with ⟨rfl, rfl⟩
      simp only [Term.atPos, Option.some.injEq] at hq_app
      rw [← hq_app] at heq_sub
      have hvars : ∀ v ∈ R[i].lhs.vars, σ₁ v = σ₂ v :=
        eq_on_vars_of_applySubst_eq heq_sub.symm
      have hrhs : applySubst σ₁ R[i].rhs = applySubst σ₂ R[i].rhs :=
        applySubst_eq_of_eq_on_vars (fun v hv => hvars v (R[i].vars_subset hv))
      simp only [Term.replaceAt_nil, hrhs]
      exact Joinable.refl _
    · have hnt : i ≠ j ∨ q ≠ [] := by
        by_cases hij : i = j
        · exact Or.inr (fun hq0 => htriv ⟨hij, hq0⟩)
        · exact Or.inl hij
      have hq_nv : q ∈ R[i].lhs.nonVarPositions :=
        Term.mem_nonVarPositions_iff.mpr ⟨f, args, hq_app⟩
      let τ : Subst F V := VarSplit.combine σ₁ σ₂
      have hunif : applySubst τ (mapVars VarSplit.toLeft (.app f args)) =
          applySubst τ (mapVars VarSplit.toRight R[j].lhs) := by
        dsimp only [τ]
        rw [applySubst_combine_left, applySubst_combine_right, heq_sub]
      rcases (huet80_mgu_theorem
          (mapVars VarSplit.toLeft (.app f args))
          (mapVars VarSplit.toRight R[j].lhs)).1.mpr ⟨τ, hunif⟩ with ⟨μ, hμ⟩
      have hfix : compSubst τ μ = τ :=
        ((huet80_mgu_theorem _ _).2 μ hμ).2.2 τ hunif
      let cp₁ := applySubst μ ((mapVars VarSplit.toLeft R[i].lhs).replaceAt q
        (mapVars VarSplit.toRight R[j].rhs))
      let cp₂ := applySubst μ (mapVars VarSplit.toLeft R[i].rhs)
      have hiscp : IsCriticalPair R cp₁ cp₂ :=
        ⟨i, j, hi, hj, q, .app f args, μ, hnt, hq_nv, hq_app, hμ, rfl, rfl⟩
      have hjoin_cp : Joinable (TRSStep R) cp₁ cp₂ := hCP cp₁ cp₂ hiscp
      have hjoin_inst : Joinable (TRSStep R) (applySubst τ cp₁) (applySubst τ cp₂) :=
        joinable_trsStep_subst τ hjoin_cp
      have hcp₁_eq : applySubst τ cp₁ =
          (applySubst σ₁ R[i].lhs).replaceAt q (applySubst σ₂ R[j].rhs) := by
        dsimp only [cp₁]
        rw [applySubst_comp, hfix]
        have hat_l : (mapVars VarSplit.toLeft R[i].lhs).atPos q =
            some (mapVars VarSplit.toLeft (.app f args)) := by
          rw [Term.atPos_mapVars, hq_app]; rfl
        rw [← Term.replaceAt_applySubst_of_atPos hat_l]
        dsimp only [τ]
        rw [applySubst_combine_left, applySubst_combine_right]
      have hcp₂_eq : applySubst τ cp₂ = applySubst σ₁ R[i].rhs := by
        dsimp only [cp₂]
        rw [applySubst_comp, hfix]
        dsimp only [τ]
        rw [applySubst_combine_left]
      rw [hcp₁_eq, hcp₂_eq] at hjoin_inst
      exact (joinable_trsStep_context hs_some hjoin_inst).symm
  · -- Variable-position overlap: `q = q₁ ++ q₂`, `ρ₁.lhs|_q₁ = var v`, `(σ₁ v)|_q₂ = σ₂(ρ₂.lhs)`
    let u' : Term F V := (σ₁ v).replaceAt q₂ (applySubst σ₂ ρ₂.rhs)
    have hstep_v : TRSStep R (σ₁ v) u' :=
      TRSStep.mk ρ₂ hρ₂ q₂ σ₂ (σ₁ v) hq₂_sub
    let σ₁' : Subst F V := fun w => if w = v then u' else σ₁ w
    have hred_rhs : RedStar (TRSStep R) (applySubst σ₁ ρ₁.rhs) (applySubst σ₁' ρ₁.rhs) := by
      apply redStar_trsStep_subst_pointwise
      intro w _
      dsimp only [σ₁']
      by_cases hwv : w = v
      · subst hwv; simp only [↓reduceIte]; exact RedStar.single hstep_v
      · simp only [hwv, ↓reduceIte]; exact RedStar.refl (σ₁ w)
    have hat_q₁ : (applySubst σ₁ ρ₁.lhs).atPos q₁ = some (σ₁ v) := by
      have := Term.atPos_applySubst_of_atPos (σ := σ₁) hq₁_var
      simpa using this
    have hrep_inner : (applySubst σ₁ ρ₁.lhs).replaceAt (q₁ ++ q₂) (applySubst σ₂ ρ₂.rhs) =
        (applySubst σ₁ ρ₁.lhs).replaceAt q₁ u' :=
      Term.replaceAt_append hat_q₁
    have hred_lhs : RedStar (TRSStep R)
        ((applySubst σ₁ ρ₁.lhs).replaceAt (q₁ ++ q₂) (applySubst σ₂ ρ₂.rhs))
        (applySubst σ₁' ρ₁.rhs) := by
      rw [hrep_inner]
      exact RedStar.tail
        (redStar_trsStep_replaceAt_var_to_subst hstep_v ρ₁.lhs q₁ hq₁_var)
        (TRSStep.root hρ₁ σ₁')
    exact joinable_trsStep_context hs_some ⟨applySubst σ₁' ρ₁.rhs, hred_rhs, hred_lhs⟩

/-- **Flagship Theorem 1 — Knuth–Bendix / Huet Critical Pair Lemma (Huet 1980, Lemma 3.1):**
A Term Rewriting System `R` is locally confluent (`WCR (TRSStep R)`) if and only if every
critical pair of `R` is joinable. -/
theorem huet80_critical_pair_lemma {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    (R : TRS F V) :
    WCR (TRSStep R) ↔ ∀ cp₁ cp₂, IsCriticalPair R cp₁ cp₂ → Joinable (TRSStep R) cp₁ cp₂ := by
  constructor
  · intro hWCR cp₁ cp₂ hcp
    rcases trsStep_of_criticalPair hcp with ⟨s, hs1, hs2⟩
    exact hWCR s cp₁ cp₂ hs1 hs2
  · intro hCP s t₁ t₂ h₁ h₂
    cases h₁ with
    | mk ρ₁ hρ₁ p₁ σ₁ _ hat₁ =>
      cases h₂ with
      | mk ρ₂ hρ₂ p₂ σ₂ _ hat₂ =>
        rcases pos_trichotomy p₁ p₂ with ⟨q, rfl⟩ | ⟨q, rfl⟩ | hdisj
        · exact critical_pair_nested_case hCP hρ₁ hρ₂ hat₁ hat₂
        · exact (critical_pair_nested_case hCP hρ₂ hρ₁ hat₂ hat₁).symm
        · -- Disjoint positions: steps commute in one step each
          let t₁' := s.replaceAt p₁ (applySubst σ₁ ρ₁.rhs)
          let t₂' := s.replaceAt p₂ (applySubst σ₂ ρ₂.rhs)
          let w := t₁'.replaceAt p₂ (applySubst σ₂ ρ₂.rhs)
          have h1w : TRSStep R t₁' w := by
            have hat₂' : t₁'.atPos p₂ = some (applySubst σ₂ ρ₂.lhs) := by
              dsimp only [t₁']
              rw [Term.atPos_replaceAt_of_disjoint _ _ hdisj, hat₂]
            exact TRSStep.mk ρ₂ hρ₂ p₂ σ₂ t₁' hat₂'
          have h2w : TRSStep R t₂' w := by
            have hat₁' : t₂'.atPos p₁ = some (applySubst σ₁ ρ₁.lhs) := by
              dsimp only [t₂']
              rw [Term.atPos_replaceAt_of_disjoint _ _ hdisj.symm, hat₁]
            have hcomm : w = t₂'.replaceAt p₁ (applySubst σ₁ ρ₁.rhs) :=
              Term.replaceAt_comm_of_disjoint s _ _ hdisj
            rw [hcomm]
            exact TRSStep.mk ρ₁ hρ₁ p₁ σ₁ t₂' hat₁'
          exact ⟨w, RedStar.single h1w, RedStar.single h2w⟩

/-- Finite-list form of the Critical Pair Lemma over `computeCriticalPairs R`. -/
theorem huet80_critical_pair_lemma_computable
    {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V] (R : TRS F V) :
    WCR (TRSStep R) ↔ ∀ cp ∈ computeCriticalPairs R, Joinable (TRSStep R) cp.1 cp.2 := by
  rw [huet80_critical_pair_lemma]
  constructor
  · intro h cp hmem
    exact h cp.1 cp.2 (mem_computeCriticalPairs_iff.mp hmem)
  · intro h cp₁ cp₂ hcp
    exact h (cp₁, cp₂) (mem_computeCriticalPairs_iff.mpr hcp)

/-! ## Section 2: Flagship Theorem 2 — Confluence Decidability for Finite Terminating TRSs -/

/-- **Flagship Theorem 2 — Knuth–Bendix–Huet Terminating Confluence Characterization
(Huet 1980, §3.1):**
A finite terminating (`Noetherian`) TRS `R` is confluent if and only if every pair in its
finite critical-pair list `computeCriticalPairs R` reduces to identical normal forms under
`normalize hNoeth (trsStepFinder R)`. -/
theorem huet80_terminating_trs_confluence_iff_critical_pairs
    {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    (R : TRS F V) (hNoeth : Noetherian (TRSStep R)) :
    Confluent (TRSStep R) ↔
    ∀ cp ∈ computeCriticalPairs R,
      normalize hNoeth (trsStepFinder R) cp.1 = normalize hNoeth (trsStepFinder R) cp.2 := by
  constructor
  · intro hConf cp hmem
    have hWCR : WCR (TRSStep R) := confluent_implies_wcr hConf
    have hJoin : Joinable (TRSStep R) cp.1 cp.2 :=
      (huet80_critical_pair_lemma_computable R).mp hWCR cp hmem
    have hConv : Conv (TRSStep R) cp.1 cp.2 := hJoin.to_conv
    exact (convergent_conv_iff_normalize_eq ⟨hNoeth, hConf⟩ (trsStepFinder R) cp.1 cp.2).mp hConv
  · intro hAll
    apply huet80_newman_lemma hNoeth
    rw [huet80_critical_pair_lemma_computable]
    intro cp hmem
    have hnf1 := normalize_hasNormalForm hNoeth (trsStepFinder R) cp.1
    have hnf2 := normalize_hasNormalForm hNoeth (trsStepFinder R) cp.2
    have heq := hAll cp hmem
    rw [← heq] at hnf2
    exact ⟨normalize hNoeth (trsStepFinder R) cp.1, hnf1.1, hnf2.1⟩

/-- Computable Boolean decision procedure for confluence of any finite terminating TRS `R`. -/
def decideConfluentOfTerminating {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    (R : TRS F V) (hNoeth : Noetherian (TRSStep R)) : Bool :=
  (computeCriticalPairs R).all fun cp =>
    decide (normalize hNoeth (trsStepFinder R) cp.1 = normalize hNoeth (trsStepFinder R) cp.2)

/-- Soundness and completeness of `decideConfluentOfTerminating`. -/
theorem decideConfluentOfTerminating_eq_true_iff
    {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    (R : TRS F V) (hNoeth : Noetherian (TRSStep R)) :
    decideConfluentOfTerminating R hNoeth = true ↔ Confluent (TRSStep R) := by
  unfold decideConfluentOfTerminating
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq]
  exact (huet80_terminating_trs_confluence_iff_critical_pairs R hNoeth).symm

/-- Constructive `Decidable (Confluent (TRSStep R))` instance for any finite terminating TRS. -/
def decidableConfluentOfTerminating {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    (R : TRS F V) (hNoeth : Noetherian (TRSStep R)) : Decidable (Confluent (TRSStep R)) :=
  decidable_of_iff (decideConfluentOfTerminating R hNoeth = true)
    (decideConfluentOfTerminating_eq_true_iff R hNoeth)

/-! ## Section 3: Flagship Theorem 3 — Orthogonal TRS Confluence via Parallel Reduction -/

/-- A TRS `R` is left-linear if the left-hand side of every rule is a linear term. -/
def IsLeftLinear {F V : Type} [DecidableEq V] (R : TRS F V) : Prop :=
  ∀ ρ ∈ R, ρ.lhs.IsLinear

/-- A TRS `R` is non-overlapping if no non-variable subterm of any rule's LHS unifies with
another rule's LHS (or at a non-root position with the same rule's LHS). -/
def IsNonOverlapping {F V : Type} [DecidableEq V] (R : TRS F V) : Prop :=
  ∀ ρ₁ ∈ R, ∀ ρ₂ ∈ R, ∀ q ∈ ρ₁.lhs.nonVarPositions, ∀ sub,
    ρ₁.lhs.atPos q = some sub →
    (ρ₁ ≠ ρ₂ ∨ q ≠ []) →
    ¬ ∃ σ₁ σ₂ : Subst F V, applySubst σ₁ sub = applySubst σ₂ ρ₂.lhs

/-- A TRS `R` is orthogonal if it is both left-linear and non-overlapping. -/
def IsOrthogonal {F V : Type} [DecidableEq V] (R : TRS F V) : Prop :=
  IsLeftLinear R ∧ IsNonOverlapping R

/-- If `computeCriticalPairs R = []`, then `R` is non-overlapping. -/
theorem isNonOverlapping_of_computeCriticalPairs_nil
    {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    {R : TRS F V} (hempty : computeCriticalPairs R = []) :
    IsNonOverlapping R := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ q hq sub hat hnt ⟨σ₁, σ₂, heq⟩
  rcases List.mem_iff_getElem.mp hρ₁ with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hρ₂ with ⟨j, hj, rfl⟩
  have hnt' : i ≠ j ∨ q ≠ [] := by
    rcases hnt with hne | hqne
    · exact Or.inl (fun hij => hne (by subst hij; rfl))
    · exact Or.inr hqne
  let τ := VarSplit.combine σ₁ σ₂
  have hunif : applySubst τ (mapVars VarSplit.toLeft sub) =
      applySubst τ (mapVars VarSplit.toRight R[j].lhs) := by
    dsimp only [τ]
    rw [applySubst_combine_left, applySubst_combine_right, heq]
  rcases (huet80_mgu_theorem _ _).1.mpr ⟨τ, hunif⟩ with ⟨μ, hμ⟩
  have hcp : IsCriticalPair R
      (applySubst μ ((mapVars VarSplit.toLeft R[i].lhs).replaceAt q
        (mapVars VarSplit.toRight R[j].rhs)))
      (applySubst μ (mapVars VarSplit.toLeft R[i].rhs)) :=
    ⟨i, j, hi, hj, q, sub, μ, hnt', hq, hat, hμ, rfl, rfl⟩
  have hmem := mem_computeCriticalPairs_iff.mpr hcp
  rw [hempty] at hmem
  cases hmem

/-- Tait–Martin-Löf parallel reduction `s ⇒_R t`: contracts any set of pairwise-disjoint
redexes simultaneously (and allows recursive parallel reduction inside matched arguments). -/
inductive ParStep {F V : Type} [DecidableEq V] (R : TRS F V) : ARS (Term F V) where
  | var (v : V) : ParStep R (.var v) (.var v)
  | app (f : F) (ss ts : List (Term F V)) (hlen : ss.length = ts.length)
      (hargs : ∀ i (h1 : i < ss.length) (h2 : i < ts.length), ParStep R ss[i] ts[i]) :
      ParStep R (.app f ss) (.app f ts)
  | rule (ρ : Rule F V) (hρ : ρ ∈ R) (σ τ : Subst F V)
      (hsub : ∀ v, ParStep R (σ v) (τ v)) :
      ParStep R (applySubst σ ρ.lhs) (applySubst τ ρ.rhs)

/-- Parallel reduction is reflexive. -/
theorem ParStep.refl {F V : Type} [DecidableEq V] {R : TRS F V} (t : Term F V) :
    ParStep R t t := by
  induction t using Term.ind with
  | hvar v => exact ParStep.var v
  | happ f args ih =>
    exact ParStep.app f args args rfl (fun i h1 _ => ih args[i] (List.getElem_mem h1))

/-- Parallel reduction is closed under parallel substitution. -/
theorem ParStep.subst {F V : Type} [DecidableEq V] {R : TRS F V}
    {s t : Term F V} {σ τ : Subst F V}
    (hst : ParStep R s t) (hsub : ∀ v, ParStep R (σ v) (τ v)) :
    ParStep R (applySubst σ s) (applySubst τ t) := by
  induction hst with
  | var v => exact hsub v
  | app f ss ts hlen _ ih =>
    simp only [applySubst_app]
    apply ParStep.app f _ _ (by simp [hlen])
    intro i h1 h2
    simp only [List.length_map] at h1 h2
    simp only [List.getElem_map]
    exact ih i h1 h2
  | rule ρ hρ σ₀ τ₀ _ ih =>
    rw [applySubst_comp, applySubst_comp]
    exact ParStep.rule ρ hρ (compSubst σ σ₀) (compSubst τ τ₀) (fun v => ih v)

/-- Parallel reduction is closed under one-position replacement. -/
theorem ParStep.replaceAt {F V : Type} [DecidableEq V] {R : TRS F V}
    {s u v : Term F V} {p : Pos}
    (hat : s.atPos p = some u) (huv : ParStep R u v) :
    ParStep R s (s.replaceAt p v) := by
  induction p generalizing s with
  | nil =>
    simp only [Term.atPos, Option.some.injEq] at hat
    subst hat
    simpa using huv
  | cons i p' ih =>
    cases s with
    | var x => simp [Term.atPos] at hat
    | app f args =>
      simp only [Term.atPos] at hat
      cases hget : args[i]? with
      | none => simp [hget] at hat
      | some a =>
        simp only [hget] at hat
        simp only [Term.replaceAt_app_cons]
        apply ParStep.app f args _ (by simp)
        intro j h1 h2
        by_cases hji : j = i
        · subst hji
          have hrep : (Term.replaceAtList args j p' v)[j]? = some (a.replaceAt p' v) := by
            rw [Term.getElem?_replaceAtList_eq, hget]; rfl
          have hRHS : (Term.replaceAtList args j p' v)[j]'h2 = a.replaceAt p' v := by
            have := List.getElem?_eq_getElem h2
            rw [hrep] at this
            exact Option.some.inj this.symm
          have hLHS : args[j]'h1 = a := by
            have := List.getElem?_eq_getElem h1
            rw [hget] at this
            exact Option.some.inj this.symm
          rw [hLHS, hRHS]
          exact ih hat
        · have hrep : (Term.replaceAtList args i p' v)[j]? = some args[j] := by
            rw [Term.getElem?_replaceAtList_ne _ (Ne.symm hji), List.getElem?_eq_getElem h1]
          have hRHS : (Term.replaceAtList args i p' v)[j]'h2 = args[j] := by
            have := List.getElem?_eq_getElem h2
            rw [hrep] at this
            exact Option.some.inj this.symm
          rw [hRHS]
          exact ParStep.refl _

/-- Every single TRS step is a parallel step (`TRSStep R ⊆ ParStep R`). -/
theorem trsStep_implies_parStep {F V : Type} [DecidableEq V] {R : TRS F V}
    {s t : Term F V} (h : TRSStep R s t) : ParStep R s t := by
  cases h with
  | mk ρ hρ p σ s hat =>
    exact ParStep.replaceAt hat (ParStep.rule ρ hρ σ σ (fun v => ParStep.refl (σ v)))

/-- Every parallel step is a multi-step TRS reduction (`ParStep R ⊆ RedStar (TRSStep R)`). -/
theorem parStep_implies_redStar_trsStep {F V : Type} [DecidableEq V] {R : TRS F V}
    {s t : Term F V} (h : ParStep R s t) : RedStar (TRSStep R) s t := by
  induction h with
  | var v => exact RedStar.refl _
  | app f ss ts hlen _ ih =>
    exact redStar_trsStep_app_args f ss ts hlen ih
  | rule ρ hρ σ τ _ ih =>
    exact RedStar.trans
      (redStar_trsStep_subst_pointwise (fun v _ => ih v))
      (RedStar.single (TRSStep.root hρ τ))

/-- Helper predicate: term `u` has no non-variable overlap with any rule of `R` at any
position (including its root). -/
def NoOverlapWith {F V : Type} [DecidableEq V] (R : TRS F V) (u : Term F V) : Prop :=
  ∀ ρ ∈ R, ∀ q ∈ u.nonVarPositions, ∀ sub, u.atPos q = some sub →
    ¬ ∃ σ₁ σ₂ : Subst F V, applySubst σ₁ sub = applySubst σ₂ ρ.lhs

/-- Every proper child of a rule's LHS in a non-overlapping TRS satisfies `NoOverlapWith R`. -/
theorem noOverlapWith_child_of_nonOverlapping {F V : Type} [DecidableEq V] {R : TRS F V}
    (hno : IsNonOverlapping R) {ρ : Rule F V} (hρ : ρ ∈ R)
    {f : F} {args : List (Term F V)} (hlhs : ρ.lhs = .app f args)
    {i : Nat} (hi : i < args.length) :
    NoOverlapWith R args[i] := by
  intro ρ₂ hρ₂ q hq sub hat hmatch
  have hpos : i :: q ∈ ρ.lhs.nonVarPositions := by
    rw [hlhs]
    simp only [Term.nonVarPositions, List.mem_cons]
    refine Or.inr (Term.mem_nonVarPositionsList_iff.mpr ?_)
    exact ⟨i, q, args[i], by simp, List.getElem?_eq_getElem hi, hq⟩
  have hat' : ρ.lhs.atPos (i :: q) = some sub := by
    rw [hlhs]
    simp only [Term.atPos, List.getElem?_eq_getElem hi]
    exact hat
  exact hno ρ hρ ρ₂ hρ₂ (i :: q) hpos sub hat' (Or.inr (by intro h; cases h)) hmatch

/-- `NoOverlapWith R` is hereditary to every immediate child of an application term. -/
theorem noOverlapWith_app_child {F V : Type} [DecidableEq V] {R : TRS F V}
    {f : F} {args : List (Term F V)} (hno : NoOverlapWith R (.app f args))
    {i : Nat} (hi : i < args.length) :
    NoOverlapWith R args[i] := by
  intro ρ hρ q hq sub hat hmatch
  have hpos : i :: q ∈ (Term.app f args).nonVarPositions := by
    simp only [Term.nonVarPositions, List.mem_cons]
    refine Or.inr (Term.mem_nonVarPositionsList_iff.mpr ?_)
    exact ⟨i, q, args[i], by simp, List.getElem?_eq_getElem hi, hq⟩
  have hat' : (Term.app f args).atPos (i :: q) = some sub := by
    simp only [Term.atPos, List.getElem?_eq_getElem hi]
    exact hat
  exact hno ρ hρ (i :: q) hpos sub hat' hmatch

/-- Helper for gluing substitutions across pairwise-disjoint variable sets of children in a
linear application term. -/
theorem glue_disjoint_substs {F V : Type} [DecidableEq V] {R : TRS F V}
    {σ : Subst F V} :
    ∀ (us : List (Term F V)) (ts : List (Term F V)),
      (Term.varListList us).Nodup →
      us.length = ts.length →
      (∀ i (h1 : i < us.length) (h2 : i < ts.length),
        ∃ τ : Subst F V, ts[i] = applySubst τ us[i] ∧
          ∀ v ∈ us[i].vars, ParStep R (σ v) (τ v)) →
      ∃ τ : Subst F V,
        ts = us.map (applySubst τ) ∧
        ∀ v, ParStep R (σ v) (τ v) := by
  intro us
  induction us with
  | nil =>
    intro ts _ hlen _
    cases ts with
    | nil => exact ⟨σ, rfl, fun v => ParStep.refl (σ v)⟩
    | cons _ _ => simp at hlen
  | cons u us ih =>
    intro ts hnodup hlen hstep
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [Term.varListList, List.nodup_append] at hnodup
      rcases hstep 0 (by simp) (by simp) with ⟨τ₀, ht_eq, hτ₀_par⟩
      simp only [List.getElem_cons_zero] at ht_eq hτ₀_par
      have ih_res := ih ts hnodup.2.1 hlen (fun i h1 h2 => by
        have h := hstep (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        simpa only [List.getElem_cons_succ] using h)
      rcases ih_res with ⟨τ₁, hts_eq, hτ₁_par⟩
      let τ : Subst F V := fun v => if v ∈ u.vars then τ₀ v else τ₁ v
      refine ⟨τ, ?_, ?_⟩
      · simp only [List.map_cons, List.cons.injEq]
        refine ⟨?_, ?_⟩
        · rw [ht_eq]
          apply applySubst_eq_of_eq_on_vars
          intro v hv
          simp [τ, hv]
        · rw [hts_eq]
          apply List.map_congr_left
          intro a ha
          apply applySubst_eq_of_eq_on_vars
          intro v hv
          have hnotin : v ∉ u.vars := by
            intro hvu
            have hv1 : v ∈ u.varList := Term.mem_vars_iff.mp hvu
            have hv2 : v ∈ Term.varListList us :=
              Term.mem_varListList_iff.mpr ⟨a, ha, Term.mem_vars_iff.mp hv⟩
            exact hnodup.2.2 v hv1 v hv2 rfl
          simp [τ, hnotin]
      · intro v
        dsimp only [τ]
        by_cases hv : v ∈ u.vars
        · simp only [hv, ↓reduceIte]; exact hτ₀_par v hv
        · simp only [hv, ↓reduceIte]; exact hτ₁_par v

/-- **Left-Linear Non-Overlapping Parallel Decomposition Lemma:**
If a linear term `u` has no non-variable overlap with `R` at any position, then any parallel
reduction `applySubst σ u ⇒_R t` factors as `t = applySubst τ u` with `σ v ⇒_R τ v` for all
`v ∈ u.vars`. -/
theorem parStep_subst_linear_no_overlap {F V : Type} [DecidableEq V] {R : TRS F V}
    {u : Term F V} (hlin : u.IsLinear) (hno : NoOverlapWith R u)
    {σ : Subst F V} {t : Term F V} (hpar : ParStep R (applySubst σ u) t) :
    ∃ τ : Subst F V, t = applySubst τ u ∧ ∀ v ∈ u.vars, ParStep R (σ v) (τ v) := by
  induction u using Term.ind generalizing t with
  | hvar v =>
    refine ⟨fun w => if w = v then t else σ w, ?_, ?_⟩
    · simp
    · intro w hw
      simp only [Term.vars_var, Finset.mem_singleton] at hw
      subst hw
      simpa using hpar
  | happ f args ih =>
    generalize hs_eq : applySubst σ (.app f args) = s at hpar
    cases hpar with
    | var v =>
      rw [applySubst_app] at hs_eq; cases hs_eq
    | app f' ss ts hlen hargs =>
      rw [applySubst_app] at hs_eq
      injection hs_eq with hf' hss
      subst hf'; subst hss
      simp only [List.length_map] at hlen
      have hchildren : ∀ i (h1 : i < args.length) (h2 : i < ts.length),
          ∃ τ : Subst F V, ts[i] = applySubst τ args[i] ∧
            ∀ v ∈ args[i].vars, ParStep R (σ v) (τ v) := by
        intro i h1 h2
        have hlin_i : args[i].IsLinear :=
          Term.isLinear_app_child hlin (List.getElem_mem h1)
        have hno_i : NoOverlapWith R args[i] := noOverlapWith_app_child hno h1
        have hpar_i : ParStep R (applySubst σ args[i]) ts[i] := by
          have h := hargs i (by simpa using h1) h2
          simpa only [List.getElem_map] using h
        exact ih args[i] (List.getElem_mem h1) hlin_i hno_i hpar_i
      rcases glue_disjoint_substs args ts hlin hlen hchildren with ⟨τ, hts_eq, hτ_par⟩
      exact ⟨τ, by simp [applySubst_app, hts_eq], fun v _ => hτ_par v⟩
    | rule ρ hρ σ' τ' _ =>
      exfalso
      have hpos : [] ∈ (Term.app f args).nonVarPositions := by simp [Term.nonVarPositions]
      exact hno ρ hρ [] hpos (.app f args) rfl ⟨σ, σ', hs_eq⟩

/-- **Tait–Martin-Löf Diamond Property for Orthogonal TRSs:**
If `R` is orthogonal (left-linear and non-overlapping), then parallel reduction `ParStep R`
satisfies the Diamond property. Proved by strong induction on `s.size`. -/
theorem orthogonal_parStep_diamond {F V : Type} [DecidableEq V] {R : TRS F V}
    (horth : IsOrthogonal R) : Diamond (ParStep R) := by
  intro s
  suffices ∀ n, ∀ s : Term F V, s.size ≤ n →
      ∀ t₁ t₂, ParStep R s t₁ → ParStep R s t₂ → ∃ w, ParStep R t₁ w ∧ ParStep R t₂ w by
    exact this s.size s (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro s hs
    have := Term.size_pos s
    omega
  | succ n ih =>
    intro s hs t₁ t₂ h₁ h₂
    -- Helper: close parallel steps on strict subterms of `s`
    have close_strict : ∀ u t₁' t₂', u.size < s.size →
        ParStep R u t₁' → ParStep R u t₂' → ∃ w, ParStep R t₁' w ∧ ParStep R t₂' w :=
      fun u t₁' t₂' hlt => ih u (by omega) t₁' t₂'
    -- Helper: close two substitutions on a non-variable pattern `l` when `applySubst σ l = s`
    have close_substs : ∀ (l : Term F V) (σ τ₁ τ₂ : Subst F V),
        l.isVar = false → applySubst σ l = s →
        (∀ v ∈ l.vars, ParStep R (σ v) (τ₁ v)) →
        (∀ v ∈ l.vars, ParStep R (σ v) (τ₂ v)) →
        ∃ θ : Subst F V,
          (∀ v ∈ l.vars, ParStep R (τ₁ v) (θ v)) ∧
          (∀ v ∈ l.vars, ParStep R (τ₂ v) (θ v)) := by
      intro l σ τ₁ τ₂ hnv heq hτ₁ hτ₂
      have hne : ∀ v, l ≠ .var v := by
        intro v hlv; rw [hlv] at hnv; simp [Term.isVar] at hnv
      have hex : ∀ v, ∃ w, (v ∈ l.vars → ParStep R (τ₁ v) w ∧ ParStep R (τ₂ v) w) := by
        intro v
        by_cases hv : v ∈ l.vars
        · have hlt : (σ v).size < s.size := by
            rw [← heq]
            exact size_lt_size_applySubst_of_ne_var hv (hne v)
          rcases close_strict (σ v) (τ₁ v) (τ₂ v) hlt (hτ₁ v hv) (hτ₂ v hv) with ⟨w, hw1, hw2⟩
          exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
        · exact ⟨τ₁ v, fun h => False.elim (hv h)⟩
      choose θ hθ using hex
      exact ⟨θ, fun v hv => (hθ v hv).1, fun v hv => (hθ v hv).2⟩
    -- Helper: `rule ρ` vs `app f ss ts₂`
    have rule_vs_app : ∀ (ρ : Rule F V) (hρ : ρ ∈ R) (σ τ₁ : Subst F V)
        (f : F) (ss ts₂ : List (Term F V)),
        applySubst σ ρ.lhs = .app f ss →
        .app f ss = s →
        (∀ v, ParStep R (σ v) (τ₁ v)) →
        ss.length = ts₂.length →
        (∀ i (h1 : i < ss.length) (h2 : i < ts₂.length), ParStep R ss[i] ts₂[i]) →
        ∃ w, ParStep R (applySubst τ₁ ρ.rhs) w ∧ ParStep R (.app f ts₂) w := by
      intro ρ hρ σ τ₁ f ss ts₂ heq hs_eq hτ₁ hlen hargs
      cases hlhs : ρ.lhs with
      | var v =>
        have hnv := ρ.lhs_not_var
        rw [hlhs] at hnv
        simp [Term.isVar] at hnv
      | app f' args =>
        rw [hlhs, applySubst_app] at heq
        injection heq with hf' hss_eq
        subst f'
        have hlin : (Term.app f args).IsLinear := by
          have := horth.1 ρ hρ; rwa [hlhs] at this
        have hlen' : args.length = ts₂.length := by
          rw [← hss_eq, List.length_map] at hlen; exact hlen
        have hchildren : ∀ i (h1 : i < args.length) (h2 : i < ts₂.length),
            ∃ τ : Subst F V, ts₂[i] = applySubst τ args[i] ∧
              ∀ v ∈ args[i].vars, ParStep R (σ v) (τ v) := by
          intro i h1 h2
          have hlin_i : args[i].IsLinear := Term.isLinear_app_child hlin (List.getElem_mem h1)
          have hno_i : NoOverlapWith R args[i] :=
            noOverlapWith_child_of_nonOverlapping horth.2 hρ hlhs h1
          have hpar_i : ParStep R (applySubst σ args[i]) ts₂[i] := by
            have h1' : i < ss.length := by rw [← hss_eq, List.length_map]; exact h1
            have hstep_i := hargs i h1' h2
            have hss_i : ss[i]'h1' = applySubst σ args[i] := by
              have hget := congrArg (fun l => l[i]?) hss_eq
              simp only [List.getElem?_map, List.getElem?_eq_getElem h1,
                List.getElem?_eq_getElem h1', Option.map_some, Option.some.injEq] at hget
              exact hget.symm
            rwa [hss_i] at hstep_i
          exact parStep_subst_linear_no_overlap hlin_i hno_i hpar_i
        rcases glue_disjoint_substs args ts₂ hlin hlen' hchildren with ⟨σ₂, hts₂_eq, hσ₂_par⟩
        have hs_eq' : applySubst σ ρ.lhs = s := by
          rw [hlhs, applySubst_app, hss_eq, hs_eq]
        rcases close_substs ρ.lhs σ τ₁ σ₂ ρ.lhs_not_var hs_eq'
            (fun v _ => hτ₁ v) (fun v _ => hσ₂_par v) with ⟨θ, hθ₁, hθ₂⟩
        let θ' : Subst F V := fun v => if v ∈ ρ.lhs.vars then θ v else σ₂ v
        refine ⟨applySubst θ' ρ.rhs, ?_, ?_⟩
        · have hsub1 : ∀ v ∈ ρ.rhs.vars, ParStep R (τ₁ v) (θ' v) := fun v hv => by
            have hvl := ρ.vars_subset hv
            simp only [θ', hvl, ↓reduceIte]
            exact hθ₁ v hvl
          have heq_rhs : applySubst θ' ρ.rhs =
              applySubst (fun v => if v ∈ ρ.rhs.vars then θ' v else τ₁ v) ρ.rhs :=
            applySubst_eq_of_eq_on_vars (fun v hv => by simp [hv])
          rw [heq_rhs]
          apply ParStep.subst (ParStep.refl ρ.rhs)
          intro v
          by_cases hv : v ∈ ρ.rhs.vars
          · simp only [hv, ↓reduceIte]; exact hsub1 v hv
          · simp only [hv, ↓reduceIte]; exact ParStep.refl (τ₁ v)
        · have ht₂_eq : Term.app f ts₂ = applySubst σ₂ ρ.lhs := by
            rw [hlhs, applySubst_app, hts₂_eq]
          rw [ht₂_eq]
          apply ParStep.rule ρ hρ σ₂ θ'
          intro v
          dsimp only [θ']
          by_cases hv : v ∈ ρ.lhs.vars
          · simp only [hv, ↓reduceIte]; exact hθ₂ v hv
          · simp only [hv, ↓reduceIte]; exact ParStep.refl (σ₂ v)
    generalize hs2 : s = s₂ at h₂
    cases h₁ with
    | var v =>
      cases h₂ with
      | var v' =>
        injection hs2 with hv; subst hv
        exact ⟨.var v, ParStep.var v, ParStep.var v⟩
      | app _ _ _ _ _ => cases hs2
      | rule ρ₂ hρ₂ σ₂ τ₂ _ =>
        cases hlhs : ρ₂.lhs with
        | var w =>
          have hnv := ρ₂.lhs_not_var; rw [hlhs] at hnv; simp [Term.isVar] at hnv
        | app _ _ =>
          rw [hlhs, applySubst_app] at hs2; cases hs2
    | app f ss ts₁ hlen₁ hargs₁ =>
      cases h₂ with
      | var _ => cases hs2
      | app f' ss' ts₂ hlen₂ hargs₂ =>
        injection hs2 with hf' hss'
        subst f'; subst ss'
        have hex_child : ∀ i : Fin ss.length,
            ∃ w, ParStep R (ts₁[i.1]'(hlen₁ ▸ i.2)) w ∧
                 ParStep R (ts₂[i.1]'(hlen₂ ▸ i.2)) w := by
          intro i
          have hlt : ss[i.1].size < (Term.app f ss).size :=
            Term.size_lt_app_of_mem (List.getElem_mem i.2)
          exact close_strict ss[i.1] _ _ hlt (hargs₁ i.1 i.2 _) (hargs₂ i.1 i.2 _)
        choose ws hws using hex_child
        let wlist : List (Term F V) := (List.finRange ss.length).map ws
        refine ⟨.app f wlist, ?_, ?_⟩
        · apply ParStep.app f ts₁ wlist (by simp [wlist, hlen₁])
          intro i h1 h2
          simp only [wlist, List.getElem_map, List.getElem_finRange]
          exact (hws ⟨i, hlen₁ ▸ h1⟩).1
        · apply ParStep.app f ts₂ wlist (by simp [wlist, hlen₂])
          intro i h1 h2
          simp only [wlist, List.getElem_map, List.getElem_finRange]
          exact (hws ⟨i, hlen₂ ▸ h1⟩).2
      | rule ρ₂ hρ₂ σ₂ τ₂ hsub₂ =>
        rcases rule_vs_app ρ₂ hρ₂ σ₂ τ₂ f ss ts₁ hs2.symm rfl hsub₂ hlen₁ hargs₁ with
          ⟨w, hw2, hw1⟩
        exact ⟨w, hw1, hw2⟩
    | rule ρ₁ hρ₁ σ₁ τ₁ hsub₁ =>
      cases h₂ with
      | var v =>
        cases hlhs : ρ₁.lhs with
        | var w =>
          have hnv := ρ₁.lhs_not_var; rw [hlhs] at hnv; simp [Term.isVar] at hnv
        | app _ _ =>
          rw [hlhs, applySubst_app] at hs2; cases hs2
      | app f ss ts₂ hlen₂ hargs₂ =>
        exact rule_vs_app ρ₁ hρ₁ σ₁ τ₁ f ss ts₂ hs2 hs2.symm hsub₁ hlen₂ hargs₂
      | rule ρ₂ hρ₂ σ₂ τ₂ hsub₂ =>
        have hρ_eq : ρ₁ = ρ₂ := by
          by_contra hne
          cases hlhs : ρ₁.lhs with
          | var w =>
            have hnv := ρ₁.lhs_not_var; rw [hlhs] at hnv; simp [Term.isVar] at hnv
          | app f args =>
            have hpos : [] ∈ ρ₁.lhs.nonVarPositions := by
              rw [hlhs]; simp [Term.nonVarPositions]
            exact horth.2 ρ₁ hρ₁ ρ₂ hρ₂ [] hpos ρ₁.lhs rfl (Or.inl hne) ⟨σ₁, σ₂, hs2⟩
        subst hρ_eq
        have hvars : ∀ v ∈ ρ₁.lhs.vars, σ₁ v = σ₂ v :=
          eq_on_vars_of_applySubst_eq hs2
        have hsub₂' : ∀ v ∈ ρ₁.lhs.vars, ParStep R (σ₁ v) (τ₂ v) := fun v hv => by
          rw [hvars v hv]; exact hsub₂ v
        rcases close_substs ρ₁.lhs σ₁ τ₁ τ₂ ρ₁.lhs_not_var rfl
            (fun v _ => hsub₁ v) hsub₂' with ⟨θ, hθ₁, hθ₂⟩
        refine ⟨applySubst θ ρ₁.rhs, ?_, ?_⟩
        · have heq1 : applySubst θ ρ₁.rhs =
              applySubst (fun v => if v ∈ ρ₁.rhs.vars then θ v else τ₁ v) ρ₁.rhs :=
            applySubst_eq_of_eq_on_vars (fun v hv => by simp [hv])
          rw [heq1]
          apply ParStep.subst (ParStep.refl ρ₁.rhs)
          intro v
          by_cases hv : v ∈ ρ₁.rhs.vars
          · simp only [hv, ↓reduceIte]; exact hθ₁ v (ρ₁.vars_subset hv)
          · simp only [hv, ↓reduceIte]; exact ParStep.refl (τ₁ v)
        · have heq2 : applySubst θ ρ₁.rhs =
              applySubst (fun v => if v ∈ ρ₁.rhs.vars then θ v else τ₂ v) ρ₁.rhs :=
            applySubst_eq_of_eq_on_vars (fun v hv => by simp [hv])
          rw [heq2]
          apply ParStep.subst (ParStep.refl ρ₁.rhs)
          intro v
          by_cases hv : v ∈ ρ₁.rhs.vars
          · simp only [hv, ↓reduceIte]; exact hθ₂ v (ρ₁.vars_subset hv)
          · simp only [hv, ↓reduceIte]; exact ParStep.refl (τ₂ v)

/-- **Flagship Theorem 3 — Orthogonal (Left-Linear Non-Overlapping) TRS Confluence
(Rosen 1973; Huet 1980, §3.3):**
Every orthogonal TRS is confluent, with **no termination (`Noetherian`) assumption**. -/
theorem huet80_orthogonal_confluent {F V : Type} [DecidableEq V] {R : TRS F V}
    (horth : IsOrthogonal R) : Confluent (TRSStep R) :=
  diamond_of_sandwich
    (fun _ _ h => trsStep_implies_parStep h)
    (fun _ _ h => parStep_implies_redStar_trsStep h)
    (orthogonal_parStep_diamond horth)

/-! ### Non-Terminating Orthogonal Witness (Contrasting Newman's Lemma vs. Orthogonal Confluence) -/

/-- Function symbols for the non-terminating orthogonal TRS `f(x) → g(f(x))`. -/
inductive LoopFn : Type where
  | f : LoopFn
  | g : LoopFn
  deriving DecidableEq

/-- Rewrite rule `f(x₀) → g(f(x₀))`. -/
def loopRule : Rule LoopFn Nat where
  lhs := .app .f [.var 0]
  rhs := .app .g [.app .f [.var 0]]
  lhs_not_var := rfl
  vars_subset := by intro v hv; exact hv

/-- One-rule orthogonal non-terminating TRS `{ f(x₀) → g(f(x₀)) }`. -/
def nonTermOrthogonalTRS : TRS LoopFn Nat := [loopRule]

/-- `nonTermOrthogonalTRS` is orthogonal, confluent, and NOT Noetherian — directly demonstrating
that orthogonal confluence applies strictly beyond Newman's Lemma's terminating regime. -/
theorem nonTermOrthogonalTRS_witness :
    IsOrthogonal nonTermOrthogonalTRS ∧
    Confluent (TRSStep nonTermOrthogonalTRS) ∧
    ¬ Noetherian (TRSStep nonTermOrthogonalTRS) := by
  have horth : IsOrthogonal nonTermOrthogonalTRS := by
    refine ⟨?_, ?_⟩
    · intro ρ hρ
      simp only [nonTermOrthogonalTRS, List.mem_singleton] at hρ
      subst hρ
      unfold Term.IsLinear
      decide
    · intro ρ₁ hρ₁ ρ₂ hρ₂ q hq sub hat hnt
      simp only [nonTermOrthogonalTRS, List.mem_singleton] at hρ₁ hρ₂
      subst hρ₁; subst hρ₂
      have hq_nil : q = [] := by
        simpa [loopRule, Term.nonVarPositions, Term.nonVarPositionsList] using hq
      rcases hnt with hne | hqne
      · exact False.elim (hne rfl)
      · exact False.elim (hqne hq_nil)
  refine ⟨horth, huet80_orthogonal_confluent horth, ?_⟩
  intro hNoeth
  apply noetherian_no_infinite_seq hNoeth
  let chain : Nat → Term LoopFn Nat :=
    Nat.rec (.app .f [.var 0]) (fun _ t => .app .g [t])
  refine ⟨chain, ?_⟩
  intro n
  induction n with
  | zero =>
    have h := TRSStep.root (R := nonTermOrthogonalTRS) (ρ := loopRule)
      (List.mem_cons_self ..) idSubst
    simpa [chain, loopRule, idSubst] using h
  | succ k ih =>
    have hat : (Term.app LoopFn.g [chain k]).atPos [0] = some (chain k) := rfl
    have hctx := trsStep_context hat ih
    simpa [chain, Term.replaceAt_app_cons, Term.replaceAtList, Term.replaceAt_nil] using hctx

/-! ## Section 4: Kernel-Verified Concrete Witnesses -/

/-! ### Witness 1: Monoid Associativity `(x · y) · z → x · (y · z)` -/

/-- Binary multiplication symbol for the monoid associativity TRS. -/
inductive AssocFn : Type where
  | mul : AssocFn
  deriving DecidableEq

/-- Helper constructor for binary multiplication `s · t`. -/
abbrev mkMul (s t : Term AssocFn Nat) : Term AssocFn Nat :=
  .app .mul [s, t]

/-- Associativity rewrite rule `(x₀ · x₁) · x₂ → x₀ · (x₁ · x₂)`. -/
def assocRule : Rule AssocFn Nat where
  lhs := mkMul (mkMul (.var 0) (.var 1)) (.var 2)
  rhs := mkMul (.var 0) (mkMul (.var 1) (.var 2))
  lhs_not_var := rfl
  vars_subset := by
    intro v hv
    simp [Term.vars, Term.varList, Term.varListList] at hv ⊢
    tauto

/-- Single-rule monoid associativity TRS `{ (x₀ · x₁) · x₂ → x₀ · (x₁ · x₂) }`. -/
def assocTRS : TRS AssocFn Nat := [assocRule]

mutual
/-- Left-weighted polynomial measure certifying termination of associativity:
`leftWeight (a · b) = 2 * leftWeight a + leftWeight b`, strictly decreasing under
`(a · b) · c → a · (b · c)`. -/
def leftWeight : Term AssocFn Nat → Nat
  | .var _ => 1
  | .app _ [] => 1
  | .app _ (a :: as) => 2 * leftWeight a + leftWeightRest as

/-- Unweighted sum of remaining arguments after the first argument. -/
def leftWeightRest : List (Term AssocFn Nat) → Nat
  | [] => 0
  | b :: bs => leftWeight b + leftWeightRest bs
end

/-- `leftWeight` is always positive (`≥ 1`). -/
theorem leftWeight_pos (t : Term AssocFn Nat) : 1 ≤ leftWeight t := by
  induction t using Term.ind with
  | hvar _ => simp [leftWeight]
  | happ _ args ih =>
    cases args with
    | nil => simp [leftWeight]
    | cons a as =>
      have ha := ih a (List.mem_cons_self ..)
      simp only [leftWeight]
      omega

/-- `leftWeight` is strictly monotone in every subterm position. -/
theorem leftWeight_replaceAt_lt :
    ∀ (p : Pos) (s u v : Term AssocFn Nat),
      s.atPos p = some u → leftWeight v < leftWeight u →
      leftWeight (s.replaceAt p v) < leftWeight s := by
  intro p
  induction p with
  | nil =>
    intro s u v hat hlt
    simp only [Term.atPos, Option.some.injEq] at hat
    subst hat
    simpa using hlt
  | cons i p' ih =>
    intro s u v hat hlt
    cases s with
    | var _ => simp [Term.atPos] at hat
    | app f args =>
      simp only [Term.atPos] at hat
      simp only [Term.replaceAt_app_cons]
      cases args with
      | nil => simp at hat
      | cons a as =>
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero] at hat
          simp only [Term.replaceAtList, leftWeight]
          have := ih a u v hat hlt
          omega
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hat
          simp only [Term.replaceAtList, leftWeight]
          have hrest : ∀ (l : List (Term AssocFn Nat)) (k : Nat),
              (l[k]?.bind fun x => x.atPos p') = some u →
              leftWeightRest (Term.replaceAtList l k p' v) < leftWeightRest l := by
            intro l
            induction l with
            | nil => intro k hk; simp at hk
            | cons x xs ihl =>
              intro k hk
              cases k with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.bind_some] at hk
                simp only [Term.replaceAtList, leftWeightRest]
                have := ih x u v hk hlt
                omega
              | succ k' =>
                simp only [List.getElem?_cons_succ] at hk
                simp only [Term.replaceAtList, leftWeightRest]
                have := ihl k' hk
                omega
          have hbind : (as[i']?.bind fun x => x.atPos p') = some u := by
            cases h : as[i']? <;> simp_all
          have := hrest as i' hbind
          omega

/-- Termination (`Noetherian`) of the monoid associativity TRS. -/
theorem assocTRS_noetherian : Noetherian (TRSStep assocTRS) := by
  apply noetherian_of_measure leftWeight
  intro s t hstep
  cases hstep with
  | mk ρ hρ p σ s hat =>
    simp only [assocTRS, List.mem_singleton] at hρ
    subst hρ
    apply leftWeight_replaceAt_lt p s _ _ hat
    have hpos := leftWeight_pos (σ 0)
    simp only [assocRule, applySubst_app, applySubst_var, List.map_cons, List.map_nil,
      leftWeight, leftWeightRest]
    omega

/-- Exact critical-pair joinability witness for `assocTRS`: every critical pair reduces in
`RedStar (TRSStep assocTRS)` to a common right-associated normal form. -/
theorem assocTRS_critical_pairs_joinable :
    ∀ cp₁ cp₂, IsCriticalPair assocTRS cp₁ cp₂ → Joinable (TRSStep assocTRS) cp₁ cp₂ := by
  rintro cp₁ cp₂ ⟨i, j, hi, hj, q, sub, μ, hnt, hq, hat, hu, rfl, rfl⟩
  have hi0 : i = 0 := by simp [assocTRS] at hi; omega
  have hj0 : j = 0 := by simp [assocTRS] at hj; omega
  subst hi0; subst hj0
  have hq_mem : q = [] ∨ q = [0] := by
    simpa [assocTRS, assocRule, Term.nonVarPositions, Term.nonVarPositionsList] using hq
  have hq0 : q = [0] := by
    rcases hq_mem with rfl | hq0
    · exfalso; rcases hnt with h | h <;> exact h rfl
    · exact hq0
  subst hq0
  have hsub : sub = mkMul (.var 0) (.var 1) := by
    simpa [assocTRS, assocRule, Term.atPos] using hat.symm
  subst hsub
  have hmgu : applySubst μ (mapVars VarSplit.toLeft (mkMul (.var 0) (.var 1))) =
      applySubst μ (mapVars VarSplit.toRight assocRule.lhs) :=
    ((huet80_mgu_theorem _ _).2 μ hu).1.1
  simp only [assocRule, mapVars_app, mapVars_var, List.map_cons, List.map_nil,
    applySubst_app, applySubst_var, VarSplit.toLeft, VarSplit.toRight] at hmgu
  injection hmgu with _ hargs
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨hμ0, hμ2⟩
  -- Left critical branch: `(μ 1 · (μ 3 · μ 5)) · μ 4` → `μ 1 · ((μ 3 · μ 5) · μ 4)`
  --   → `μ 1 · (μ 3 · (μ 5 · μ 4))`
  -- Right critical branch: `(μ 1 · μ 3) · (μ 5 · μ 4)` → `μ 1 · (μ 3 · (μ 5 · μ 4))`
  have hcp1 : applySubst μ
      ((mapVars VarSplit.toLeft assocTRS[0].lhs).replaceAt [0]
        (mapVars VarSplit.toRight assocTRS[0].rhs)) =
      mkMul (mkMul (μ 1) (mkMul (μ 3) (μ 5))) (μ 4) := by
    simp [assocTRS, assocRule, mapVars_app, mapVars_var, Term.replaceAt_app_cons,
      Term.replaceAtList, Term.replaceAt_nil, VarSplit.toLeft, VarSplit.toRight]
  have hcp2 : applySubst μ (mapVars VarSplit.toLeft assocTRS[0].rhs) =
      mkMul (mkMul (μ 1) (μ 3)) (mkMul (μ 5) (μ 4)) := by
    simp only [assocTRS, assocRule, List.getElem_cons_zero, mapVars_app, mapVars_var,
      List.map_cons, List.map_nil, applySubst_app, applySubst_var,
      VarSplit.toLeft, hμ0, hμ2]
  rw [hcp1, hcp2]
  let w := mkMul (μ 1) (mkMul (μ 3) (mkMul (μ 5) (μ 4)))
  refine ⟨w, ?_, ?_⟩
  · let σa : Subst AssocFn Nat := fun n =>
      match n with | 0 => μ 1 | 1 => mkMul (μ 3) (μ 5) | _ => μ 4
    have step1 : TRSStep assocTRS
        (mkMul (mkMul (μ 1) (mkMul (μ 3) (μ 5))) (μ 4))
        (mkMul (μ 1) (mkMul (mkMul (μ 3) (μ 5)) (μ 4))) :=
      TRSStep.root (R := assocTRS) (ρ := assocRule) (List.mem_cons_self ..) σa
    let σb : Subst AssocFn Nat := fun n =>
      match n with | 0 => μ 3 | 1 => μ 5 | _ => μ 4
    have step2_inner : TRSStep assocTRS
        (mkMul (mkMul (μ 3) (μ 5)) (μ 4))
        (mkMul (μ 3) (mkMul (μ 5) (μ 4))) :=
      TRSStep.root (R := assocTRS) (ρ := assocRule) (List.mem_cons_self ..) σb
    have hat1 : (mkMul (μ 1) (mkMul (mkMul (μ 3) (μ 5)) (μ 4))).atPos [1] =
        some (mkMul (mkMul (μ 3) (μ 5)) (μ 4)) := rfl
    have step2 : TRSStep assocTRS
        (mkMul (μ 1) (mkMul (mkMul (μ 3) (μ 5)) (μ 4))) w := by
      simpa [w, Term.replaceAt_app_cons, Term.replaceAtList, Term.replaceAt_nil] using
        trsStep_context hat1 step2_inner
    exact RedStar.tail (RedStar.single step1) step2
  · let σc : Subst AssocFn Nat := fun n =>
      match n with | 0 => μ 1 | 1 => μ 3 | _ => mkMul (μ 5) (μ 4)
    have stepR : TRSStep assocTRS (mkMul (mkMul (μ 1) (μ 3)) (mkMul (μ 5) (μ 4))) w :=
      TRSStep.root (R := assocTRS) (ρ := assocRule) (List.mem_cons_self ..) σc
    exact RedStar.single stepR

/-- **Monoid Associativity Convergence Witness (`assocTRS_convergent`):**
Combining `assocTRS_noetherian`, the Critical Pair Lemma, and Newman's Lemma certifies that
`assocTRS` is convergent (`Noetherian ∧ Confluent`) with a decidable word problem. -/
theorem assocTRS_convergent : Convergent (TRSStep assocTRS) :=
  ⟨assocTRS_noetherian,
   huet80_newman_lemma assocTRS_noetherian
     ((huet80_critical_pair_lemma assocTRS).mpr assocTRS_critical_pairs_joinable)⟩

/-! ### Witness 2: Non-Confluent Terminating TRS Caught by Unjoinable Critical Pair -/

/-- Function symbols for the non-confluent terminating witness `f(g(x)) → a`, `g(b) → c`. -/
inductive NonConfFn : Type where
  | f : NonConfFn
  | g : NonConfFn
  | a : NonConfFn
  | b : NonConfFn
  | c : NonConfFn
  deriving DecidableEq

/-- Rule 1: `f(g(x₀)) → a`. -/
def nonConfRule1 : Rule NonConfFn Nat where
  lhs := .app .f [.app .g [.var 0]]
  rhs := .app .a []
  lhs_not_var := rfl
  vars_subset := by intro v hv; simp [Term.vars, Term.varList, Term.varListList] at hv

/-- Rule 2: `g(b) → c`. -/
def nonConfRule2 : Rule NonConfFn Nat where
  lhs := .app .g [.app .b []]
  rhs := .app .c []
  lhs_not_var := rfl
  vars_subset := by intro v hv; simp [Term.vars, Term.varList, Term.varListList] at hv

/-- Two-rule terminating non-confluent TRS `{ f(g(x₀)) → a, g(b) → c }`. -/
def nonConfTRS : TRS NonConfFn Nat := [nonConfRule1, nonConfRule2]

/-- `Term.size` is strictly monotone in subterm replacement. -/
theorem Term.size_replaceAt_lt {F V : Type} :
    ∀ (p : Pos) (s u v : Term F V),
      s.atPos p = some u → v.size < u.size → (s.replaceAt p v).size < s.size := by
  intro p
  induction p with
  | nil =>
    intro s u v hat hlt
    simp only [Term.atPos, Option.some.injEq] at hat
    subst hat
    simpa using hlt
  | cons i p' ih =>
    intro s u v hat hlt
    cases s with
    | var _ => simp [Term.atPos] at hat
    | app f args =>
      simp only [Term.atPos] at hat
      simp only [Term.replaceAt_app_cons, Term.size]
      have hlist : ∀ (l : List (Term F V)) (k : Nat),
          (match l[k]? with | none => none | some x => x.atPos p') = some u →
          Term.sizeList (Term.replaceAtList l k p' v) < Term.sizeList l := by
        intro l
        induction l with
        | nil => intro k hk; simp at hk
        | cons x xs ihl =>
          intro k hk
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero] at hk
            simp only [Term.replaceAtList, Term.sizeList]
            have := ih x u v hk hlt; omega
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            simp only [Term.replaceAtList, Term.sizeList]
            have := ihl k' hk; omega
      have := hlist args i hat
      omega

/-- `nonConfTRS` is terminating (every rule strictly shrinks `Term.size`). -/
theorem nonConfTRS_noetherian : Noetherian (TRSStep nonConfTRS) := by
  apply noetherian_of_measure Term.size
  intro s t hstep
  cases hstep with
  | mk ρ hρ p σ s hat =>
    apply Term.size_replaceAt_lt p s _ _ hat
    simp only [nonConfTRS, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · have hpos := Term.size_pos (σ 0)
      simp [nonConfRule1, Term.size, Term.sizeList]; omega
    · simp [nonConfRule2, Term.size, Term.sizeList]

/-- `f(c)` is a normal form in `nonConfTRS`. -/
theorem nonConfTRS_fc_nf : IsNormalForm (TRSStep nonConfTRS) (.app .f [.app .c []]) := by
  intro t hstep
  cases hstep with
  | mk ρ hρ p σ _ hat =>
    simp only [nonConfTRS, List.mem_cons, List.not_mem_nil, or_false] at hρ
    cases p with
    | nil =>
      simp only [Term.atPos, Option.some.injEq] at hat
      rcases hρ with rfl | rfl
      · simp [nonConfRule1] at hat
      · simp [nonConfRule2] at hat
    | cons i p' =>
      cases i with
      | zero =>
        cases p' with
        | nil =>
          simp only [Term.atPos, List.getElem?_cons_zero, Option.some.injEq] at hat
          rcases hρ with rfl | rfl
          · simp [nonConfRule1] at hat
          · simp [nonConfRule2] at hat
        | cons _ _ => simp [Term.atPos] at hat
      | succ _ => simp [Term.atPos] at hat

/-- `a` is a normal form in `nonConfTRS`. -/
theorem nonConfTRS_a_nf : IsNormalForm (TRSStep nonConfTRS) (.app .a []) := by
  intro t hstep
  cases hstep with
  | mk ρ hρ p σ _ hat =>
    simp only [nonConfTRS, List.mem_cons, List.not_mem_nil, or_false] at hρ
    cases p with
    | nil =>
      simp only [Term.atPos, Option.some.injEq] at hat
      rcases hρ with rfl | rfl
      · simp [nonConfRule1] at hat
      · simp [nonConfRule2] at hat
    | cons _ _ => simp [Term.atPos] at hat

/-- Kernel-verified witness that `nonConfTRS` has the unjoinable critical pair `(f(c), a)`. -/
theorem nonConfTRS_critical_pair_unjoinable_witness :
    IsCriticalPair nonConfTRS (.app .f [.app .c []]) (.app .a []) ∧
    IsNormalForm (TRSStep nonConfTRS) (.app .f [.app .c []]) ∧
    IsNormalForm (TRSStep nonConfTRS) (.app .a []) := by
  refine ⟨?_, nonConfTRS_fc_nf, nonConfTRS_a_nf⟩
  let sub : Term NonConfFn Nat := .app .g [.var 0]
  have hunif : ∃ μ, unify (mapVars VarSplit.toLeft sub)
      (mapVars VarSplit.toRight nonConfRule2.lhs) = some μ := by
    apply (huet80_mgu_theorem _ _).1.mpr
    refine ⟨fun _ => .app .b [], ?_⟩
    simp [sub, nonConfRule2]
  rcases hunif with ⟨μ, hμ⟩
  have hcp : IsCriticalPair nonConfTRS
      (applySubst μ ((mapVars VarSplit.toLeft nonConfRule1.lhs).replaceAt [0]
        (mapVars VarSplit.toRight nonConfRule2.rhs)))
      (applySubst μ (mapVars VarSplit.toLeft nonConfRule1.rhs)) :=
    ⟨0, 1, by simp [nonConfTRS], by simp [nonConfTRS], [0], sub, μ,
      Or.inl (by omega), by simp [nonConfTRS, nonConfRule1, Term.nonVarPositions,
        Term.nonVarPositionsList], rfl, hμ, rfl, rfl⟩
  simpa [nonConfRule1, nonConfRule2, Term.replaceAt_app_cons, Term.replaceAtList,
    Term.replaceAt_nil] using hcp

/-- `nonConfTRS` is terminating yet NOT confluent, as witnessed by its unjoinable critical pair. -/
theorem nonConfTRS_not_confluent :
    Noetherian (TRSStep nonConfTRS) ∧ ¬ Confluent (TRSStep nonConfTRS) := by
  refine ⟨nonConfTRS_noetherian, ?_⟩
  intro hConf
  have hWCR := confluent_implies_wcr hConf
  have hJoin := (huet80_critical_pair_lemma nonConfTRS).mp hWCR _ _
    nonConfTRS_critical_pair_unjoinable_witness.1
  have heq := (IsNormalForm.joinable_iff_eq
    nonConfTRS_critical_pair_unjoinable_witness.2.1
    nonConfTRS_critical_pair_unjoinable_witness.2.2).mp hJoin
  cases heq

/-! ### Witness 3: Kernel-Verified Unification MGU and Occurs-Check Failure Traces -/

/-- Function symbols for concrete unification traces. -/
inductive UnifFn : Type where
  | f : UnifFn
  | g : UnifFn
  | c : UnifFn
  deriving DecidableEq

/-- Kernel-verified concrete unification traces:
1. Successful MGU of `f(x₀, g(x₁))` with `f(g(c), x₀)` yields `σ 0 = g(c)`, `σ 1 = c`, and
   equalizes both terms;
2. Occurs-check rejects `x₀ = f(x₀)`;
3. Symbol clash rejects `f(x₀) = g(x₀)`. -/
theorem huet80_unification_concrete_witnesses :
    (∃ σ, unify
        (Term.app UnifFn.f [.var 0, .app .g [.var 1]])
        (Term.app UnifFn.f [.app .g [.app .c []], .var 0]) = some σ ∧
      σ 0 = Term.app UnifFn.g [.app .c []] ∧
      σ 1 = Term.app UnifFn.c [] ∧
      applySubst σ (Term.app UnifFn.f [.var 0, .app .g [.var 1]]) =
        applySubst σ (Term.app UnifFn.f [.app .g [.app .c []], .var 0])) ∧
    unify (Term.var (F := UnifFn) 0) (Term.app UnifFn.f [.var 0]) = none ∧
    unify (Term.app UnifFn.f [.var 0]) (Term.app UnifFn.g [.var 0]) = none := by
  refine ⟨?_, ?_, ?_⟩
  · let t₁ : Term UnifFn Nat := .app .f [.var 0, .app .g [.var 1]]
    let t₂ : Term UnifFn Nat := .app .f [.app .g [.app .c []], .var 0]
    let τ : Subst UnifFn Nat := fun n =>
      match n with | 0 => .app .g [.app .c []] | 1 => .app .c [] | k => .var k
    have hτ : applySubst τ t₁ = applySubst τ t₂ := rfl
    rcases (huet80_mgu_theorem t₁ t₂).1.mpr ⟨τ, hτ⟩ with ⟨σ, hσ⟩
    have hsound : applySubst σ t₁ = applySubst σ t₂ :=
      ((huet80_mgu_theorem t₁ t₂).2 σ hσ).1.1
    have hEq := hsound
    simp only [t₁, t₂, applySubst_app, applySubst_var, List.map_cons, List.map_nil] at hEq
    injection hEq with _ hargs
    simp only [List.cons.injEq, and_true] at hargs
    rcases hargs with ⟨h0, h1⟩
    rw [h0] at h1
    injection h1 with _ h1'
    simp only [List.cons.injEq, and_true] at h1'
    exact ⟨σ, hσ, h0, h1', hsound⟩
  · rw [unify, unifyEqs]
    have hocc : (0 : Nat) ∈ (Term.app UnifFn.f [.var 0]).vars := by
      simp [Term.vars, Term.varList, Term.varListList]
    simp [hocc]
  · rw [unify, unifyEqs]
    simp

end PNP.Huet80KnuthBendixConfluenceTheorem

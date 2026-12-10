/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GalesiKolodziejczykThapenPCRSpace

/-!
# Papamakarios (MFCS 2023): Cut-Free Sequent Calculus Width, Dynamic Satisfiability, & Clause Space

Formalizes Sections 2–6 and Theorem 9.1 of Theodoros Papamakarios,
*"A Super-Polynomial Separation Between Resolution and Cut-Free Sequent Calculus"*
(MFCS 2023, https://doi.org/10.4230/LIPIcs.MFCS.2023.74):

1. **Smullyan Signed Formulas, Analytic/Synthetic `LK` Trees & DAGs, & Theorem 4.1:**
   - `PMForm`, `SignedForm`, Smullyan `α`/`β` decomposition (`alphaComponents`, `betaComponents`),
     tree-like `LKTree` and DAG-like `LKDAGProof` with width-preserving tree unfolding
     (`lkDAGProof_exists_lkTree_width_le`, `LKTree.toLKDAGProof`), and soundness
     (`lkTree_sound`, `lkDAG_sound`).
   - `AnalyticallyKConsistent` and `SyntheticallyKConsistent` (Definition 4.1) and exact width
     characterization (`pm23_thm4_1_synthetically_k_consistent_iff`,
     `pm23_thm4_1_analytically_k_consistent_iff`), including the missing `α_i ∈ S` split at
     `|S| = k` (`pm23_e1_alpha_in_S_witness`).

2. **CNF `LK⁻` Calculus, Non-Redundancy, & Dynamic Satisfiability (Theorem 6.1):**
   - `LKMinusCNFStep`, `LKMinusCNFProof`, `LKMinusCNFProof.size`, `LKMinusCNFProof.width`,
     `lkMinusCNF_sound`, tree/DAG conversions (`LKMinusTree.toLKMinusCNF`,
     `lkMinusCNF_exists_tree_width_le`), and step-index-preserving non-redundant normalization
     (`LKMinusCNFProof.toNonRedundant`).
   - `DynSatisfiable` (Esteban–Galesi–Messner / Definition 6.1) and Theorem 6.1
     (`pm23_thm6_1_dyn_sat_iff` under `1 ≤ k ∨ [] ∉ cnf`), together with the concrete `k = 0`
     empty-clause counterexample (`pm23_e2_k0_empty_clause_counterexample`).

3. **Width Sandwich & Guarded Clause-Space Simulation (Theorem 6.2 & Theorem 9.1):**
   - Lower width sandwich (`res_width_sub_cnfWidth_add_one_le_lk_width` via
     `ad_or_dagRes_of_cnfWidth_le`), showing `W_R(F ⊢ ⊥) ≤ W_{LK⁻}(F ⊢ ⊥) + W(F) - 1`.
   - Constructive guarded `ResSpaceProof → LKMinusCNFProof` translation
     (`pm23_thm9_1_cspace_ge_lk_width`: `W_{LK⁻}(F ⊢ ⊥) ≤ CSpace(F ⊢ ⊥)`), Corollary 6.2
     (`pm23_thm6_2_dyn_sat_cspace_lb`), and a concrete counterexample witnessing why
     redownloading an already-cached clause without the `C ∈ M_{i-1}` guard overflows
     width (`pm23_e5_redownload_counterexample`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PM23CutFreeSequentWidthAndDynSatCore

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.GalesiKolodziejczykThapenPCRSpace

/-! ## Section 1: Smullyan Signed Formulas, `LK` Trees & DAGs, & Theorem 4.1 -/

/-- General propositional formulas with atomic variables, negation, conjunction, and disjunction. -/
inductive PMForm (n : Nat) where
  | var (v : Fin n)
  | neg (A : PMForm n)
  | conj (A B : PMForm n)
  | disj (A B : PMForm n)
  deriving DecidableEq, Repr

/-- Boolean evaluation of a propositional formula under a total truth assignment. -/
def PMForm.eval {n : Nat} : PMForm n → Assignment n → Bool
  | .var v, a => a v
  | .neg A, a => !(A.eval a)
  | .conj A B, a => A.eval a && B.eval a
  | .disj A B, a => A.eval a || B.eval a

/-- Smullyan signed formula: `sign = true` denotes `T A`, `sign = false` denotes `F A`. -/
structure SignedForm (n : Nat) where
  sign : Bool
  form : PMForm n
  deriving DecidableEq, Repr

/-- Evaluation of a signed formula under a total assignment (`A.eval a == sf.sign`). -/
def SignedForm.eval {n : Nat} (sf : SignedForm n) (a : Assignment n) : Bool :=
  sf.form.eval a == sf.sign

/-- Conjugate signed formula flipping `T` and `F`. -/
def SignedForm.flip {n : Nat} (sf : SignedForm n) : SignedForm n :=
  ⟨!sf.sign, sf.form⟩

/-- Evaluating `sf.flip` returns the Boolean negation of `sf.eval`. -/
@[simp] theorem SignedForm.eval_flip {n : Nat} (sf : SignedForm n) (a : Assignment n) :
    sf.flip.eval a = !(sf.eval a) := by
  dsimp only [SignedForm.eval, SignedForm.flip]
  cases sf.form.eval a <;> cases sf.sign <;> rfl

/-- Conjunctive (`α`) Smullyan decomposition returning the required component list. -/
def alphaComponents {n : Nat} : SignedForm n → Option (List (SignedForm n))
  | ⟨true, .conj A B⟩ => some [⟨true, A⟩, ⟨true, B⟩]
  | ⟨false, .disj A B⟩ => some [⟨false, A⟩, ⟨false, B⟩]
  | ⟨true, .neg A⟩ => some [⟨false, A⟩]
  | ⟨false, .neg A⟩ => some [⟨true, A⟩]
  | _ => none

/-- Disjunctive (`β`) Smullyan decomposition returning the pair of branch components. -/
def betaComponents {n : Nat} : SignedForm n → Option (SignedForm n × SignedForm n)
  | ⟨false, .conj A B⟩ => some (⟨false, A⟩, ⟨false, B⟩)
  | ⟨true, .disj A B⟩ => some (⟨true, A⟩, ⟨true, B⟩)
  | _ => none

/-- Soundness of `alphaComponents`: if `sf` holds under `a`, all its `α`-components hold. -/
theorem alphaComponents_sound {n : Nat} {sf : SignedForm n} {cs : List (SignedForm n)}
    (hα : alphaComponents sf = some cs) {a : Assignment n} (he : sf.eval a = true) :
    ∀ c ∈ cs, c.eval a = true := by
  rcases sf with ⟨s, f⟩
  cases f with
  | var _ => simp [alphaComponents] at hα
  | neg A =>
      cases s
      · simp only [alphaComponents, Option.some.injEq] at hα; subst hα
        intro c hc; simp only [List.mem_singleton] at hc; subst hc
        simp only [SignedForm.eval, PMForm.eval] at he ⊢
        cases hA : A.eval a <;> simp_all
      · simp only [alphaComponents, Option.some.injEq] at hα; subst hα
        intro c hc; simp only [List.mem_singleton] at hc; subst hc
        simp only [SignedForm.eval, PMForm.eval] at he ⊢
        cases hA : A.eval a <;> simp_all
  | conj A B =>
      cases s
      · simp [alphaComponents] at hα
      · simp only [alphaComponents, Option.some.injEq] at hα
        subst hα
        simp only [SignedForm.eval, PMForm.eval] at he
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · cases hA : A.eval a <;> cases hB : B.eval a <;> simp_all [SignedForm.eval]
        · rcases List.mem_singleton.mp hc' with rfl
          cases hA : A.eval a <;> cases hB : B.eval a <;> simp_all [SignedForm.eval]
  | disj A B =>
      cases s
      · simp only [alphaComponents, Option.some.injEq] at hα
        subst hα
        simp only [SignedForm.eval, PMForm.eval] at he
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · cases hA : A.eval a <;> cases hB : B.eval a <;> simp_all [SignedForm.eval]
        · rcases List.mem_singleton.mp hc' with rfl
          cases hA : A.eval a <;> cases hB : B.eval a <;> simp_all [SignedForm.eval]
      · simp [alphaComponents] at hα

/-- Soundness of `betaComponents`: if `sf` holds under `a`, at least one `β`-component holds. -/
theorem betaComponents_sound {n : Nat} {sf b₁ b₂ : SignedForm n}
    (hβ : betaComponents sf = some (b₁, b₂)) {a : Assignment n} (he : sf.eval a = true) :
    b₁.eval a = true ∨ b₂.eval a = true := by
  rcases sf with ⟨s, f⟩
  cases f with
  | var _ => simp [betaComponents] at hβ
  | neg _ => simp [betaComponents] at hβ
  | conj A B =>
      cases s
      · simp only [betaComponents, Option.some.injEq, Prod.mk.injEq] at hβ
        obtain ⟨rfl, rfl⟩ := hβ
        simp only [SignedForm.eval, PMForm.eval] at he ⊢
        cases hA : A.eval a <;> cases hB : B.eval a <;> simp_all
      · simp [betaComponents] at hβ
  | disj A B =>
      cases s
      · simp [betaComponents] at hβ
      · simp only [betaComponents, Option.some.injEq, Prod.mk.injEq] at hβ
        obtain ⟨rfl, rfl⟩ := hβ
        simp only [SignedForm.eval, PMForm.eval] at he ⊢
        cases hA : A.eval a <;> cases hB : B.eval a <;> simp_all

/-- A sequent represented as a finite list of Smullyan signed formulas. -/
abbrev Seq (n : Nat) := List (SignedForm n)

/-- Cardinality of the deduplicated set of signed formulas in sequent `S`. -/
def seqWidth {n : Nat} (S : Seq n) : Nat :=
  (dedupLits S).length

private theorem nodup_length_le_of_subset' {α : Type} [DecidableEq α]
    (l₁ l₂ : List α) (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  have h1 : l₁.toFinset.card ≤ l₂.toFinset.card := Finset.card_le_card fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup hnd] at h1
  exact le_trans h1 (List.toFinset_card_le l₂)

/-- `seqWidth` is monotone under sequent subset inclusion. -/
theorem seqWidth_subset_le {n : Nat} {S₁ S₂ : Seq n}
    (hsub : ∀ x ∈ S₁, x ∈ S₂) : seqWidth S₁ ≤ seqWidth S₂ :=
  nodup_length_le_of_subset' (dedupLits S₁) (dedupLits S₂) (nodup_dedupLits S₁)
    fun x hx => mem_dedupLits.mpr (hsub x (mem_dedupLits.mp hx))

/-- `seqWidth` depends only on set membership of signed formulas. -/
theorem seqWidth_eq_of_mem_iff {n : Nat} {S₁ S₂ : Seq n}
    (hiff : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : seqWidth S₁ = seqWidth S₂ :=
  Nat.le_antisymm
    (seqWidth_subset_le fun x hx => (hiff x).mp hx)
    (seqWidth_subset_le fun x hx => (hiff x).mpr hx)

/-- `seqWidth (x :: S) ≤ seqWidth S + 1`. -/
theorem seqWidth_cons_le {n : Nat} (x : SignedForm n) (S : Seq n) :
    seqWidth (x :: S) ≤ seqWidth S + 1 := by
  dsimp only [seqWidth, dedupLits]
  split_ifs
  · exact Nat.le_succ _
  · exact Nat.le_refl _

/-- When `x ∉ S`, inserting `x` increases `seqWidth` by exactly `1`. -/
theorem seqWidth_cons_of_not_mem {n : Nat} {x : SignedForm n} {S : Seq n}
    (hx : x ∉ S) : seqWidth (x :: S) = seqWidth S + 1 := by
  dsimp only [seqWidth, dedupLits]
  split_ifs with h
  · exfalso
    have hm : memBool x S = true := h
    dsimp only [memBool] at hm
    obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp hm
    exact hx ((of_decide_eq_true hyx) ▸ hy)
  · rfl

/-- When `x ∈ S`, `seqWidth (x :: S) = seqWidth S`. -/
theorem seqWidth_cons_of_mem {n : Nat} {x : SignedForm n} {S : Seq n}
    (hx : x ∈ S) : seqWidth (x :: S) = seqWidth S := by
  dsimp only [seqWidth, dedupLits]
  split_ifs with h
  · rfl
  · exfalso
    apply h
    dsimp only [memBool]
    exact List.any_eq_true.mpr ⟨x, hx, decide_eq_true rfl⟩

/-- Tree-like propositional `LK` proof with cut formulas restricted to predicate `C`. -/
inductive LKTree (n : Nat) (C : PMForm n → Prop) : Seq n → Type where
  | axiomContradiction (A : PMForm n) (S : Seq n)
      (hT : ⟨true, A⟩ ∈ S) (hF : ⟨false, A⟩ ∈ S) : LKTree n C S
  | weaken (S₁ S : Seq n) (hsub : ∀ x ∈ S₁, x ∈ S)
      (t : LKTree n C S₁) : LKTree n C S
  | alpha (S : Seq n) (sf αi : SignedForm n) (cs : List (SignedForm n))
      (hsf : sf ∈ S) (hα : alphaComponents sf = some cs) (hmem : αi ∈ cs)
      (t : LKTree n C (αi :: S)) : LKTree n C S
  | beta (S : Seq n) (sf b₁ b₂ : SignedForm n)
      (hsf : sf ∈ S) (hβ : betaComponents sf = some (b₁, b₂))
      (t₁ : LKTree n C (b₁ :: S)) (t₂ : LKTree n C (b₂ :: S)) : LKTree n C S
  | cut (S : Seq n) (A : PMForm n) (hC : C A)
      (t₁ : LKTree n C (⟨true, A⟩ :: S)) (t₂ : LKTree n C (⟨false, A⟩ :: S)) : LKTree n C S

/-- Width of a tree-like `LKTree` derivation (maximum sequent size in the tree). -/
def LKTree.width {n : Nat} {C : PMForm n → Prop} : {S : Seq n} → LKTree n C S → Nat
  | S, .axiomContradiction _ _ _ _ => seqWidth S
  | S, .weaken _ _ _ t => max (seqWidth S) t.width
  | S, .alpha _ _ _ _ _ _ _ t => max (seqWidth S) t.width
  | S, .beta _ _ _ _ _ _ t₁ t₂ => max (seqWidth S) (max t₁.width t₂.width)
  | S, .cut _ _ _ t₁ t₂ => max (seqWidth S) (max t₁.width t₂.width)

/-- Root sequent width is always at most `t.width`. -/
theorem LKTree.seqWidth_le_width {n : Nat} {C : PMForm n → Prop} {S : Seq n}
    (t : LKTree n C S) : seqWidth S ≤ t.width := by
  cases t <;> simp [LKTree.width]

private def lkTreeCast {n : Nat} {C : PMForm n → Prop} {S₁ S₂ : Seq n}
    (h : S₁ = S₂) (t : LKTree n C S₁) : LKTree n C S₂ :=
  h ▸ t

private theorem lkTreeCast_width {n : Nat} {C : PMForm n → Prop} {S₁ S₂ : Seq n}
    (h : S₁ = S₂) (t : LKTree n C S₁) : (lkTreeCast h t).width = t.width := by
  subst h; rfl

/-- Soundness of tree-like `LK` proofs: no total assignment satisfies all formulas in root `S`. -/
theorem lkTree_sound {n : Nat} {C : PMForm n → Prop} {S : Seq n} (t : LKTree n C S)
    (a : Assignment n) : ¬ ∀ sf ∈ S, sf.eval a = true := by
  induction t with
  | axiomContradiction A S hT hF =>
      intro ha
      have h1 := ha ⟨true, A⟩ hT
      have h2 := ha ⟨false, A⟩ hF
      simp only [SignedForm.eval] at h1 h2
      cases A.eval a <;> simp_all
  | weaken S₁ S hsub _ ih =>
      intro ha
      exact ih fun sf hsf => ha sf (hsub sf hsf)
  | alpha S sf _ cs hsf hα hmem _ ih =>
      intro ha
      apply ih
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyS
      · exact alphaComponents_sound hα (ha sf hsf) y hmem
      · exact ha y hyS
  | beta S sf b₁ b₂ hsf hβ _ _ ih₁ ih₂ =>
      intro ha
      rcases betaComponents_sound hβ (ha sf hsf) with h1 | h2
      · apply ih₁
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxS
        · exact h1
        · exact ha x hxS
      · apply ih₂
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxS
        · exact h2
        · exact ha x hxS
  | cut S A _ _ _ ih₁ ih₂ =>
      intro ha
      cases hA : A.eval a with
      | true =>
          apply ih₁
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxS
          · simp [SignedForm.eval, hA]
          · exact ha x hxS
      | false =>
          apply ih₂
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxS
          · simp [SignedForm.eval, hA]
          · exact ha x hxS

/-- A single step in a DAG-like `LK` derivation over signed sequents. -/
inductive LKDAGStep (n : Nat) where
  | axiomContradiction (A : PMForm n) (S : Seq n)
  | weaken (idx : Nat) (S : Seq n)
  | alpha (idx : Nat) (sf αi : SignedForm n) (S : Seq n)
  | beta (i₁ i₂ : Nat) (sf : SignedForm n) (S : Seq n)
  | cut (i₁ i₂ : Nat) (A : PMForm n) (S : Seq n)
  deriving DecidableEq, Repr

/-- Sequent derived by a single `LKDAGStep`. -/
def LKDAGStep.seq {n : Nat} : LKDAGStep n → Seq n
  | .axiomContradiction _ S => S
  | .weaken _ S => S
  | .alpha _ _ _ S => S
  | .beta _ _ _ S => S
  | .cut _ _ _ S => S

/-- Validity of a single `LKDAGStep` relative to cut predicate `C` and prior sequents `prev`. -/
def LKDAGStep.isValid {n : Nat} (C : PMForm n → Prop) (prev : List (Seq n)) : LKDAGStep n → Prop
  | .axiomContradiction A S => ⟨true, A⟩ ∈ S ∧ ⟨false, A⟩ ∈ S
  | .weaken idx S => ∃ S₁, prev[idx]? = some S₁ ∧ ∀ x ∈ S₁, x ∈ S
  | .alpha idx sf αi S => ∃ S₁ cs, prev[idx]? = some S₁ ∧ sf ∈ S ∧
      alphaComponents sf = some cs ∧ αi ∈ cs ∧ (∀ x, x ∈ S₁ ↔ x = αi ∨ x ∈ S)
  | .beta i₁ i₂ sf S => ∃ S₁ S₂ b₁ b₂, prev[i₁]? = some S₁ ∧ prev[i₂]? = some S₂ ∧
      sf ∈ S ∧ betaComponents sf = some (b₁, b₂) ∧
      (∀ x, x ∈ S₁ ↔ x = b₁ ∨ x ∈ S) ∧ (∀ x, x ∈ S₂ ↔ x = b₂ ∨ x ∈ S)
  | .cut i₁ i₂ A S => ∃ S₁ S₂, prev[i₁]? = some S₁ ∧ prev[i₂]? = some S₂ ∧ C A ∧
      (∀ x, x ∈ S₁ ↔ x = ⟨true, A⟩ ∨ x ∈ S) ∧ (∀ x, x ∈ S₂ ↔ x = ⟨false, A⟩ ∨ x ∈ S)

/-- Inductive validity predicate for a sequence of `LKDAGStep`s. -/
def lkDAGValid {n : Nat} (C : PMForm n → Prop) : List (Seq n) → List (LKDAGStep n) → Prop
  | _, [] => True
  | prev, s :: ss => s.isValid C prev ∧ lkDAGValid C (prev ++ [s.seq]) ss

/-- A DAG-like `LK` proof of sequent `S₀` with cut formulas restricted to `C`. -/
structure LKDAGProof (n : Nat) (C : PMForm n → Prop) (S₀ : Seq n) where
  steps : List (LKDAGStep n)
  valid : lkDAGValid C [] steps
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).seq = S₀

/-- Width of a list of `LKDAGStep`s (maximum sequent cardinality). -/
def lkStepsWidth {n : Nat} (steps : List (LKDAGStep n)) : Nat :=
  steps.foldl (fun m s => max m (seqWidth s.seq)) 0

/-- Width of an `LKDAGProof` (maximum sequent cardinality across all steps). -/
def LKDAGProof.width {n : Nat} {C : PMForm n → Prop} {S₀ : Seq n}
    (π : LKDAGProof n C S₀) : Nat :=
  lkStepsWidth π.steps

private theorem foldl_max_le_iff {α : Type} (f : α → Nat) (xs : List α) (init B : Nat) :
    xs.foldl (fun m x => max m (f x)) init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, f x ≤ B := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
      simp only [List.foldl_cons, ih, max_le_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxm
        · exact h2
        · exact h3 x hxm
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 a List.mem_cons_self⟩, fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩

/-- Every step in `π.steps` has `seqWidth s.seq ≤ π.width`. -/
theorem LKDAGProof.step_width_le {n : Nat} {C : PMForm n → Prop} {S₀ : Seq n}
    (π : LKDAGProof n C S₀) {s : LKDAGStep n} (hs : s ∈ π.steps) :
    seqWidth s.seq ≤ π.width :=
  ((foldl_max_le_iff (fun st : LKDAGStep n => seqWidth st.seq) π.steps 0 π.width).mp
    (le_refl π.width)).2 s hs

/-- Root sequent width is at most `π.width`. -/
theorem LKDAGProof.seqWidth_le_width {n : Nat} {C : PMForm n → Prop} {S₀ : Seq n}
    (π : LKDAGProof n C S₀) : seqWidth S₀ ≤ π.width := by
  simpa [π.last_eq] using π.step_width_le (List.getLast_mem π.nonempty)

private theorem lkDAGValid_append_iff {n : Nat} {C : PMForm n → Prop}
    (prev : List (Seq n)) (s₁ s₂ : List (LKDAGStep n)) :
    lkDAGValid C prev (s₁ ++ s₂) ↔
      lkDAGValid C prev s₁ ∧ lkDAGValid C (prev ++ s₁.map LKDAGStep.seq) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp [lkDAGValid]
  | cons s ss ih =>
      simp only [List.cons_append, lkDAGValid, List.map_cons, ih, List.append_assoc,
        and_assoc]
      rfl

private theorem lkDAGValid_idx_lt {n : Nat} {C : PMForm n → Prop}
    {steps : List (LKDAGStep n)} (hv : lkDAGValid C [] steps)
    {k : Nat} (hk : k < steps.length) :
    (steps[k]'hk).isValid C ((steps.take k).map LKDAGStep.seq) := by
  have hsplit : steps = steps.take k ++ steps.drop k := (List.take_append_drop k steps).symm
  rw [hsplit] at hv
  obtain ⟨_, h2⟩ := (lkDAGValid_append_iff [] (steps.take k) (steps.drop k)).mp hv
  have hdrop : steps.drop k = (steps[k]'hk) :: steps.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  rw [hdrop] at h2
  simpa using h2.1

private theorem getElem?_map_take_lt {α β : Type} (f : α → β) (steps : List α)
    {k idx : Nat} (_hk : k < steps.length) {y : β} :
    let l := (steps.take k).map f
    l[idx]? = some y →
    ∃ _hidx : idx < k, ∃ hlen : idx < steps.length, f (steps[idx]'hlen) = y := by
  intro l hget
  have hlt : idx < l.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  have hlt' : idx < min k steps.length := by
    simpa [l, List.length_map, List.length_take] using hlt
  have hik : idx < k := lt_of_lt_of_le hlt' (Nat.min_le_left _ _)
  have his : idx < steps.length := lt_of_lt_of_le hlt' (Nat.min_le_right _ _)
  have helem : l[idx]'hlt = f (steps[idx]'his) := by
    dsimp only [l]
    simp [List.getElem_map, List.getElem_take]
  have hsome : some (l[idx]'hlt) = some y := (List.getElem?_eq_getElem hlt).symm.trans hget
  exact ⟨hik, his, helem.symm.trans (Option.some.inj hsome)⟩

private theorem lkDAGStep_exists_tree {n : Nat} {C : PMForm n → Prop}
    (steps : List (LKDAGStep n)) (hv : lkDAGValid C [] steps) (W : Nat)
    (hW : ∀ s ∈ steps, seqWidth s.seq ≤ W) :
    ∀ (k : Nat) (hk : k < steps.length),
      ∃ t : LKTree n C (steps[k]'hk).seq, t.width ≤ W := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hkW : seqWidth (steps[k]'hk).seq ≤ W := hW _ (List.getElem_mem hk)
      have hval := lkDAGValid_idx_lt hv hk
      cases hs : steps[k]'hk with
      | axiomContradiction A S =>
          rw [hs] at hval hkW
          exact ⟨.axiomContradiction A S hval.1 hval.2, hkW⟩
      | weaken idx S =>
          rw [hs] at hval hkW
          obtain ⟨S₁, hget, hsub⟩ := hval
          obtain ⟨hik, his, heq⟩ := getElem?_map_take_lt LKDAGStep.seq steps hk hget
          obtain ⟨t₀, ht₀⟩ := ih idx hik his
          let t₁ : LKTree n C S₁ := lkTreeCast heq t₀
          have ht₁ : t₁.width ≤ W := by
            dsimp only [t₁]; rw [lkTreeCast_width heq t₀]; exact ht₀
          exact ⟨.weaken S₁ S hsub t₁, Nat.max_le.mpr ⟨hkW, ht₁⟩⟩
      | alpha idx sf αi S =>
          rw [hs] at hval hkW
          obtain ⟨S₁, cs, hget, hsf, hα, hmem, heqv⟩ := hval
          obtain ⟨hik, his, heq⟩ := getElem?_map_take_lt LKDAGStep.seq steps hk hget
          obtain ⟨t₀, ht₀⟩ := ih idx hik his
          let t₁ : LKTree n C S₁ := lkTreeCast heq t₀
          have ht₁ : t₁.width ≤ W := by
            dsimp only [t₁]; rw [lkTreeCast_width heq t₀]; exact ht₀
          have hsub : ∀ x ∈ S₁, x ∈ αi :: S := fun x hx =>
            ((heqv x).mp hx).elim (fun he => he ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
          have hαW : seqWidth (αi :: S) ≤ W := by
            have heqW : seqWidth (αi :: S) = seqWidth S₁ :=
              seqWidth_eq_of_mem_iff fun x => List.mem_cons.trans (heqv x).symm
            rw [heqW]
            exact le_trans t₁.seqWidth_le_width ht₁
          let tW : LKTree n C (αi :: S) := .weaken S₁ (αi :: S) hsub t₁
          exact ⟨.alpha S sf αi cs hsf hα hmem tW,
            Nat.max_le.mpr ⟨hkW, Nat.max_le.mpr ⟨hαW, ht₁⟩⟩⟩
      | beta i₁ i₂ sf S =>
          rw [hs] at hval hkW
          obtain ⟨S₁, S₂, b₁, b₂, hg1, hg2, hsf, hβ, he1, he2⟩ := hval
          obtain ⟨hi₁, hs₁, hq1⟩ := getElem?_map_take_lt LKDAGStep.seq steps hk hg1
          obtain ⟨hi₂, hs₂, hq2⟩ := getElem?_map_take_lt LKDAGStep.seq steps hk hg2
          obtain ⟨t₀₁, ht₀₁⟩ := ih i₁ hi₁ hs₁
          obtain ⟨t₀₂, ht₀₂⟩ := ih i₂ hi₂ hs₂
          let t₁ : LKTree n C S₁ := lkTreeCast hq1 t₀₁
          let t₂ : LKTree n C S₂ := lkTreeCast hq2 t₀₂
          have ht₁ : t₁.width ≤ W := by
            dsimp only [t₁]; rw [lkTreeCast_width hq1 t₀₁]; exact ht₀₁
          have ht₂ : t₂.width ≤ W := by
            dsimp only [t₂]; rw [lkTreeCast_width hq2 t₀₂]; exact ht₀₂
          have hsub₁ : ∀ x ∈ S₁, x ∈ b₁ :: S := fun x hx =>
            ((he1 x).mp hx).elim (fun he => he ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
          have hsub₂ : ∀ x ∈ S₂, x ∈ b₂ :: S := fun x hx =>
            ((he2 x).mp hx).elim (fun he => he ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
          have hb₁W : seqWidth (b₁ :: S) ≤ W := by
            have heqW : seqWidth (b₁ :: S) = seqWidth S₁ :=
              seqWidth_eq_of_mem_iff fun x => List.mem_cons.trans (he1 x).symm
            rw [heqW]
            exact le_trans t₁.seqWidth_le_width ht₁
          have hb₂W : seqWidth (b₂ :: S) ≤ W := by
            have heqW : seqWidth (b₂ :: S) = seqWidth S₂ :=
              seqWidth_eq_of_mem_iff fun x => List.mem_cons.trans (he2 x).symm
            rw [heqW]
            exact le_trans t₂.seqWidth_le_width ht₂
          exact ⟨.beta S sf b₁ b₂ hsf hβ (.weaken S₁ _ hsub₁ t₁) (.weaken S₂ _ hsub₂ t₂),
            Nat.max_le.mpr ⟨hkW, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hb₁W, ht₁⟩,
              Nat.max_le.mpr ⟨hb₂W, ht₂⟩⟩⟩⟩
      | cut i₁ i₂ A S =>
          rw [hs] at hval hkW
          obtain ⟨S₁, S₂, hg1, hg2, hCA, he1, he2⟩ := hval
          obtain ⟨hi₁, hs₁, hq1⟩ := getElem?_map_take_lt LKDAGStep.seq steps hk hg1
          obtain ⟨hi₂, hs₂, hq2⟩ := getElem?_map_take_lt LKDAGStep.seq steps hk hg2
          obtain ⟨t₀₁, ht₀₁⟩ := ih i₁ hi₁ hs₁
          obtain ⟨t₀₂, ht₀₂⟩ := ih i₂ hi₂ hs₂
          let t₁ : LKTree n C S₁ := lkTreeCast hq1 t₀₁
          let t₂ : LKTree n C S₂ := lkTreeCast hq2 t₀₂
          have ht₁ : t₁.width ≤ W := by
            dsimp only [t₁]; rw [lkTreeCast_width hq1 t₀₁]; exact ht₀₁
          have ht₂ : t₂.width ≤ W := by
            dsimp only [t₂]; rw [lkTreeCast_width hq2 t₀₂]; exact ht₀₂
          have hsub₁ : ∀ x ∈ S₁, x ∈ ⟨true, A⟩ :: S := fun x hx =>
            ((he1 x).mp hx).elim (fun he => he ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
          have hsub₂ : ∀ x ∈ S₂, x ∈ ⟨false, A⟩ :: S := fun x hx =>
            ((he2 x).mp hx).elim (fun he => he ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
          have hTW : seqWidth (⟨true, A⟩ :: S) ≤ W := by
            have heqW : seqWidth (⟨true, A⟩ :: S) = seqWidth S₁ :=
              seqWidth_eq_of_mem_iff fun x => List.mem_cons.trans (he1 x).symm
            rw [heqW]
            exact le_trans t₁.seqWidth_le_width ht₁
          have hFW : seqWidth (⟨false, A⟩ :: S) ≤ W := by
            have heqW : seqWidth (⟨false, A⟩ :: S) = seqWidth S₂ :=
              seqWidth_eq_of_mem_iff fun x => List.mem_cons.trans (he2 x).symm
            rw [heqW]
            exact le_trans t₂.seqWidth_le_width ht₂
          exact ⟨.cut S A hCA (.weaken S₁ _ hsub₁ t₁) (.weaken S₂ _ hsub₂ t₂),
            Nat.max_le.mpr ⟨hkW, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hTW, ht₁⟩,
              Nat.max_le.mpr ⟨hFW, ht₂⟩⟩⟩⟩

/-- Every `LKDAGProof` unfolds into a tree-like `LKTree` of width at most `π.width`. -/
theorem lkDAGProof_exists_lkTree_width_le {n : Nat} {C : PMForm n → Prop} {S₀ : Seq n}
    (π : LKDAGProof n C S₀) : ∃ t : LKTree n C S₀, t.width ≤ π.width := by
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos (Nat.succ_pos 0)
  have hlast : (π.steps[π.steps.length - 1]'hlt).seq = S₀ := by
    simpa [List.getLast_eq_getElem] using π.last_eq
  obtain ⟨t₀, ht₀⟩ := lkDAGStep_exists_tree π.steps π.valid π.width
    (fun _ hs => π.step_width_le hs) (π.steps.length - 1) hlt
  exact ⟨lkTreeCast hlast t₀, by simpa [lkTreeCast_width] using ht₀⟩

/-- Soundness of DAG-like `LK` proofs via width-preserving tree unfolding. -/
theorem lkDAG_sound {n : Nat} {C : PMForm n → Prop} {S₀ : Seq n}
    (π : LKDAGProof n C S₀) (a : Assignment n) : ¬ ∀ sf ∈ S₀, sf.eval a = true := by
  obtain ⟨t, _⟩ := lkDAGProof_exists_lkTree_width_le π
  exact lkTree_sound t a

private def shiftLKDAGStep {n : Nat} (off : Nat) : LKDAGStep n → LKDAGStep n
  | .axiomContradiction A S => .axiomContradiction A S
  | .weaken idx S => .weaken (idx + off) S
  | .alpha idx sf αi S => .alpha (idx + off) sf αi S
  | .beta i₁ i₂ sf S => .beta (i₁ + off) (i₂ + off) sf S
  | .cut i₁ i₂ A S => .cut (i₁ + off) (i₂ + off) A S

@[simp] private theorem shiftLKDAGStep_seq {n : Nat} (off : Nat) (s : LKDAGStep n) :
    (shiftLKDAGStep off s).seq = s.seq := by
  cases s <;> rfl

private theorem getElem?_append_shift {α : Type} (xs ys : List α) (i : Nat) :
    let l := xs ++ ys
    l[i + xs.length]? = ys[i]? := by
  intro l
  dsimp only [l]
  rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]

private theorem lkDAGStep_shift_isValid {n : Nat} {C : PMForm n → Prop}
    (xs ys : List (Seq n)) (s : LKDAGStep n) (hs : s.isValid C ys) :
    (shiftLKDAGStep xs.length s).isValid C (xs ++ ys) := by
  cases s with
  | axiomContradiction A S => exact hs
  | weaken idx S =>
      obtain ⟨S₁, hg, hsub⟩ := hs
      exact ⟨S₁, (getElem?_append_shift xs ys idx).trans hg, hsub⟩
  | alpha idx sf αi S =>
      obtain ⟨S₁, cs, hg, hsf, hα, hmem, heq⟩ := hs
      exact ⟨S₁, cs, (getElem?_append_shift xs ys idx).trans hg, hsf, hα, hmem, heq⟩
  | beta i₁ i₂ sf S =>
      obtain ⟨S₁, S₂, b₁, b₂, hg1, hg2, hsf, hβ, he1, he2⟩ := hs
      exact ⟨S₁, S₂, b₁, b₂, (getElem?_append_shift xs ys i₁).trans hg1,
        (getElem?_append_shift xs ys i₂).trans hg2, hsf, hβ, he1, he2⟩
  | cut i₁ i₂ A S =>
      obtain ⟨S₁, S₂, hg1, hg2, hCA, he1, he2⟩ := hs
      exact ⟨S₁, S₂, (getElem?_append_shift xs ys i₁).trans hg1,
        (getElem?_append_shift xs ys i₂).trans hg2, hCA, he1, he2⟩

private theorem lkDAGValid_shift_append {n : Nat} {C : PMForm n → Prop}
    (xs : List (Seq n)) : ∀ (ys : List (Seq n)) (ss : List (LKDAGStep n)),
      lkDAGValid C ys ss →
      lkDAGValid C (xs ++ ys) (ss.map (shiftLKDAGStep xs.length))
  | _, [], _ => trivial
  | ys, s :: ss, hv => by
      refine ⟨lkDAGStep_shift_isValid xs ys s hv.1, ?_⟩
      simpa [List.append_assoc] using lkDAGValid_shift_append xs (ys ++ [s.seq]) ss hv.2

private theorem lkStepsWidth_append {n : Nat} (s₁ s₂ : List (LKDAGStep n)) :
    lkStepsWidth (s₁ ++ s₂) = max (lkStepsWidth s₁) (lkStepsWidth s₂) := by
  apply Nat.le_antisymm
  · rw [lkStepsWidth, foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact le_trans ((foldl_max_le_iff (fun st : LKDAGStep n => seqWidth st.seq)
        s₁ 0 (lkStepsWidth s₁)).mp (le_refl _) |>.2 x h1) (Nat.le_max_left _ _)
    · exact le_trans ((foldl_max_le_iff (fun st : LKDAGStep n => seqWidth st.seq)
        s₂ 0 (lkStepsWidth s₂)).mp (le_refl _) |>.2 x h2) (Nat.le_max_right _ _)
  · refine Nat.max_le.mpr ⟨?_, ?_⟩
    · rw [lkStepsWidth, foldl_max_le_iff]
      refine ⟨Nat.zero_le _, fun x hx => ?_⟩
      exact (foldl_max_le_iff (fun st : LKDAGStep n => seqWidth st.seq)
        (s₁ ++ s₂) 0 (lkStepsWidth (s₁ ++ s₂))).mp (le_refl _) |>.2 x
        (List.mem_append_left _ hx)
    · rw [lkStepsWidth, foldl_max_le_iff]
      refine ⟨Nat.zero_le _, fun x hx => ?_⟩
      exact (foldl_max_le_iff (fun st : LKDAGStep n => seqWidth st.seq)
        (s₁ ++ s₂) 0 (lkStepsWidth (s₁ ++ s₂))).mp (le_refl _) |>.2 x
        (List.mem_append_right _ hx)

private theorem lkStepsWidth_map_shift {n : Nat} (off : Nat) (ss : List (LKDAGStep n)) :
    lkStepsWidth (ss.map (shiftLKDAGStep off)) = lkStepsWidth ss := by
  dsimp only [lkStepsWidth]
  suffices h : ∀ init, (ss.map (shiftLKDAGStep off)).foldl (fun m s => max m (seqWidth s.seq)) init =
      ss.foldl (fun m s => max m (seqWidth s.seq)) init from h 0
  induction ss with
  | nil => intro _; rfl
  | cons s ts ih => intro init; simp only [List.map_cons, List.foldl_cons, shiftLKDAGStep_seq, ih]

private theorem lkDAGProof_last_getElem {n : Nat} {C : PMForm n → Prop} {S : Seq n}
    (π : LKDAGProof n C S) :
    let l := π.steps.map LKDAGStep.seq
    l[π.steps.length - 1]? = some S := by
  intro l
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < l.length := by
    dsimp only [l]; rw [List.length_map]; exact Nat.sub_lt hpos (Nat.succ_pos 0)
  rw [List.getElem?_eq_getElem hlt]
  have helem : l[π.steps.length - 1]'hlt = (π.steps[π.steps.length - 1]'
      (Nat.sub_lt hpos (Nat.succ_pos 0))).seq := by
    dsimp only [l]; simp [List.getElem_map]
  rw [helem]
  simpa [List.getLast_eq_getElem] using congrArg some π.last_eq

private theorem lkDAGProof_append_single {n : Nat} {C : PMForm n → Prop} {S₁ S₂ : Seq n}
    (π : LKDAGProof n C S₁) (s : LKDAGStep n) (hseq : s.seq = S₂)
    (hs : s.isValid C (π.steps.map LKDAGStep.seq)) :
    ∃ π' : LKDAGProof n C S₂, π'.width = max π.width (seqWidth S₂) := by
  have hv : lkDAGValid C [] (π.steps ++ [s]) := by
    rw [lkDAGValid_append_iff]
    exact ⟨π.valid, by simpa [lkDAGValid] using hs⟩
  have hne : π.steps ++ [s] ≠ [] := by simp
  have hlast : ((π.steps ++ [s]).getLast hne).seq = S₂ := by
    rw [List.getLast_append_singleton]; exact hseq
  refine ⟨⟨π.steps ++ [s], hv, hne, hlast⟩, ?_⟩
  dsimp only [LKDAGProof.width]
  rw [lkStepsWidth_append]
  have h1 : lkStepsWidth [s] = seqWidth S₂ := by
    dsimp only [lkStepsWidth]; simp [hseq]
  rw [h1]

private theorem lkDAGProof_getElem_pair_shift {n : Nat} {C : PMForm n → Prop} {S₁ S₂ : Seq n}
    (pf₁ : LKDAGProof n C S₁) (pf₂ : LKDAGProof n C S₂) :
    let l := (pf₁.steps ++ pf₂.steps.map (shiftLKDAGStep pf₁.steps.length)).map LKDAGStep.seq
    l[pf₁.steps.length - 1]? = some S₁ ∧
    l[pf₁.steps.length + (pf₂.steps.length - 1)]? = some S₂ := by
  intro l
  refine ⟨?_, ?_⟩
  · have hpos : 0 < pf₁.steps.length := List.length_pos_of_ne_nil pf₁.nonempty
    have hlt : pf₁.steps.length - 1 < (pf₁.steps.map LKDAGStep.seq).length := by
      rw [List.length_map]; exact Nat.sub_lt hpos (Nat.succ_pos 0)
    dsimp only [l]
    rw [List.map_append, List.getElem?_append_left hlt]
    exact lkDAGProof_last_getElem pf₁
  · dsimp only [l]
    rw [List.map_append, Nat.add_comm]
    have hlen : (pf₁.steps.map LKDAGStep.seq).length = pf₁.steps.length := List.length_map _
    have hget := getElem?_append_shift (pf₁.steps.map LKDAGStep.seq)
      ((pf₂.steps.map (shiftLKDAGStep pf₁.steps.length)).map LKDAGStep.seq) (pf₂.steps.length - 1)
    rw [hlen] at hget
    rw [hget, List.map_map]
    have hmap' : List.map (LKDAGStep.seq ∘ shiftLKDAGStep pf₁.steps.length) pf₂.steps =
        pf₂.steps.map LKDAGStep.seq :=
      List.map_congr_left fun s _ => shiftLKDAGStep_seq _ _
    rw [hmap']
    exact lkDAGProof_last_getElem pf₂

private theorem lkDAGProof_combine_pair {n : Nat} {C : PMForm n → Prop} {S₁ S₂ S : Seq n}
    (pf₁ : LKDAGProof n C S₁) (pf₂ : LKDAGProof n C S₂)
    (mkStep : Nat → Nat → LKDAGStep n)
    (hseq : (mkStep (pf₁.steps.length - 1) (pf₁.steps.length + (pf₂.steps.length - 1))).seq = S)
    (hval : (mkStep (pf₁.steps.length - 1) (pf₁.steps.length + (pf₂.steps.length - 1))).isValid C
      ((pf₁.steps ++ pf₂.steps.map (shiftLKDAGStep pf₁.steps.length)).map LKDAGStep.seq)) :
    ∃ π' : LKDAGProof n C S, π'.width = max (max pf₁.width pf₂.width) (seqWidth S) := by
  let off := pf₁.steps.length
  let ss₂ := pf₂.steps.map (shiftLKDAGStep off)
  let s := mkStep (off - 1) (off + (pf₂.steps.length - 1))
  have hv₁₂ : lkDAGValid C [] (pf₁.steps ++ ss₂) := by
    rw [lkDAGValid_append_iff]
    refine ⟨pf₁.valid, ?_⟩
    simpa [off, ss₂] using lkDAGValid_shift_append (pf₁.steps.map LKDAGStep.seq) [] pf₂.steps pf₂.valid
  have hv : lkDAGValid C [] ((pf₁.steps ++ ss₂) ++ [s]) := by
    rw [lkDAGValid_append_iff]
    exact ⟨hv₁₂, by simpa [lkDAGValid, ss₂, off] using hval⟩
  have hne : (pf₁.steps ++ ss₂) ++ [s] ≠ [] := by simp
  have hlast : (((pf₁.steps ++ ss₂) ++ [s]).getLast hne).seq = S := by
    rw [List.getLast_append_singleton]; exact hseq
  refine ⟨⟨(pf₁.steps ++ ss₂) ++ [s], hv, hne, hlast⟩, ?_⟩
  dsimp only [LKDAGProof.width]
  rw [lkStepsWidth_append, lkStepsWidth_append, lkStepsWidth_map_shift]
  have h1 : lkStepsWidth [s] = seqWidth S := by
    dsimp only [lkStepsWidth]; simp [s, off, hseq]
  rw [h1]

/-- Linearize a tree-like `LKTree` derivation into a DAG-like `LKDAGProof` of no greater width. -/
def LKTree.toLKDAGProof {n : Nat} {C : PMForm n → Prop} :
    {S : Seq n} → (t : LKTree n C S) → LKDAGProof n C S
  | S, .axiomContradiction A _ hT hF =>
      { steps := [.axiomContradiction A S]
        valid := ⟨⟨hT, hF⟩, trivial⟩
        nonempty := by simp
        last_eq := rfl }
  | S, .weaken S₁ _ hsub t =>
      let pf₁ := t.toLKDAGProof
      let st : LKDAGStep n := .weaken (pf₁.steps.length - 1) S
      { steps := pf₁.steps ++ [st]
        valid := (lkDAGValid_append_iff [] pf₁.steps [st]).mpr
          ⟨pf₁.valid, ⟨⟨S₁, lkDAGProof_last_getElem pf₁, hsub⟩, trivial⟩⟩
        nonempty := by simp
        last_eq := by simp [st, LKDAGStep.seq] }
  | S, .alpha _ sf αi cs hsf hα hmem t =>
      let pf₁ := t.toLKDAGProof
      let st : LKDAGStep n := .alpha (pf₁.steps.length - 1) sf αi S
      { steps := pf₁.steps ++ [st]
        valid := (lkDAGValid_append_iff [] pf₁.steps [st]).mpr
          ⟨pf₁.valid, ⟨⟨αi :: S, cs, lkDAGProof_last_getElem pf₁, hsf, hα, hmem,
            fun _ => List.mem_cons⟩, trivial⟩⟩
        nonempty := by simp
        last_eq := by simp [st, LKDAGStep.seq] }
  | S, .beta _ sf b₁ b₂ hsf hβ t₁ t₂ =>
      let pf₁ := t₁.toLKDAGProof
      let pf₂ := t₂.toLKDAGProof
      let off := pf₁.steps.length
      let ss₂ := pf₂.steps.map (shiftLKDAGStep off)
      let st : LKDAGStep n := .beta (off - 1) (off + (pf₂.steps.length - 1)) sf S
      { steps := (pf₁.steps ++ ss₂) ++ [st]
        valid := by
          rw [lkDAGValid_append_iff, lkDAGValid_append_iff]
          refine ⟨⟨pf₁.valid, by
            simpa [off, ss₂] using
              lkDAGValid_shift_append (pf₁.steps.map LKDAGStep.seq) [] pf₂.steps pf₂.valid⟩, ?_⟩
          refine ⟨⟨b₁ :: S, b₂ :: S, b₁, b₂,
            (lkDAGProof_getElem_pair_shift pf₁ pf₂).1,
            (lkDAGProof_getElem_pair_shift pf₁ pf₂).2,
            hsf, hβ, fun _ => List.mem_cons, fun _ => List.mem_cons⟩, trivial⟩
        nonempty := by simp
        last_eq := by simp [st, LKDAGStep.seq] }
  | S, .cut _ A hCA t₁ t₂ =>
      let pf₁ := t₁.toLKDAGProof
      let pf₂ := t₂.toLKDAGProof
      let off := pf₁.steps.length
      let ss₂ := pf₂.steps.map (shiftLKDAGStep off)
      let st : LKDAGStep n := .cut (off - 1) (off + (pf₂.steps.length - 1)) A S
      { steps := (pf₁.steps ++ ss₂) ++ [st]
        valid := by
          rw [lkDAGValid_append_iff, lkDAGValid_append_iff]
          refine ⟨⟨pf₁.valid, by
            simpa [off, ss₂] using
              lkDAGValid_shift_append (pf₁.steps.map LKDAGStep.seq) [] pf₂.steps pf₂.valid⟩, ?_⟩
          refine ⟨⟨⟨true, A⟩ :: S, ⟨false, A⟩ :: S,
            (lkDAGProof_getElem_pair_shift pf₁ pf₂).1,
            (lkDAGProof_getElem_pair_shift pf₁ pf₂).2,
            hCA, fun _ => List.mem_cons, fun _ => List.mem_cons⟩, trivial⟩
        nonempty := by simp
        last_eq := by simp [st, LKDAGStep.seq] }

/-- Tree-to-DAG linearization preserves the tree width bound. -/
theorem LKTree.toLKDAGProof_width_le {n : Nat} {C : PMForm n → Prop} :
    {S : Seq n} → (t : LKTree n C S) → t.toLKDAGProof.width ≤ t.width
  | S, .axiomContradiction A _ hT hF => by
      dsimp only [LKTree.toLKDAGProof, LKDAGProof.width, lkStepsWidth, LKTree.width]
      simp [LKDAGStep.seq]
  | S, .weaken S₁ _ hsub t => by
      have ih := t.toLKDAGProof_width_le
      dsimp only [LKTree.toLKDAGProof, LKDAGProof.width, LKTree.width] at ih ⊢
      rw [lkStepsWidth_append]
      have h1 : lkStepsWidth [.weaken (t.toLKDAGProof.steps.length - 1) S] = seqWidth S := by
        dsimp only [lkStepsWidth]; simp [LKDAGStep.seq]
      rw [h1, Nat.max_comm]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, le_trans ih (Nat.le_max_right _ _)⟩
  | S, .alpha _ sf αi cs hsf hα hmem t => by
      have ih := t.toLKDAGProof_width_le
      dsimp only [LKTree.toLKDAGProof, LKDAGProof.width, LKTree.width] at ih ⊢
      rw [lkStepsWidth_append]
      have h1 : lkStepsWidth [.alpha (t.toLKDAGProof.steps.length - 1) sf αi S] = seqWidth S := by
        dsimp only [lkStepsWidth]; simp [LKDAGStep.seq]
      rw [h1, Nat.max_comm]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, le_trans ih (Nat.le_max_right _ _)⟩
  | S, .beta _ sf b₁ b₂ hsf hβ t₁ t₂ => by
      have ih₁ := t₁.toLKDAGProof_width_le
      have ih₂ := t₂.toLKDAGProof_width_le
      dsimp only [LKTree.toLKDAGProof, LKDAGProof.width, LKTree.width] at ih₁ ih₂ ⊢
      rw [lkStepsWidth_append, lkStepsWidth_append, lkStepsWidth_map_shift]
      have h1 : lkStepsWidth [.beta (t₁.toLKDAGProof.steps.length - 1)
          (t₁.toLKDAGProof.steps.length + (t₂.toLKDAGProof.steps.length - 1)) sf S] = seqWidth S := by
        dsimp only [lkStepsWidth]; simp [LKDAGStep.seq]
      rw [h1]
      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨le_trans ih₁ (le_trans (Nat.le_max_left _ _)
        (Nat.le_max_right _ _)), le_trans ih₂ (le_trans (Nat.le_max_right _ _)
        (Nat.le_max_right _ _))⟩, Nat.le_max_left _ _⟩
  | S, .cut _ A hCA t₁ t₂ => by
      have ih₁ := t₁.toLKDAGProof_width_le
      have ih₂ := t₂.toLKDAGProof_width_le
      dsimp only [LKTree.toLKDAGProof, LKDAGProof.width, LKTree.width] at ih₁ ih₂ ⊢
      rw [lkStepsWidth_append, lkStepsWidth_append, lkStepsWidth_map_shift]
      have h1 : lkStepsWidth [.cut (t₁.toLKDAGProof.steps.length - 1)
          (t₁.toLKDAGProof.steps.length + (t₂.toLKDAGProof.steps.length - 1)) A S] = seqWidth S := by
        dsimp only [lkStepsWidth]; simp [LKDAGStep.seq]
      rw [h1]
      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨le_trans ih₁ (le_trans (Nat.le_max_left _ _)
        (Nat.le_max_right _ _)), le_trans ih₂ (le_trans (Nat.le_max_right _ _)
        (Nat.le_max_right _ _))⟩, Nat.le_max_left _ _⟩

/-- Smullyan analytic `k`-consistency (Definition 4.1(1)–(4)) for root sequent `S₀`. -/
structure AnalyticallyKConsistent (n : Nat) (S₀ : Seq n) (k : Nat) where
  mem : Seq n → Prop
  mem_root : mem S₀
  no_contra : ∀ {S}, mem S → ∀ A, ¬ (⟨true, A⟩ ∈ S ∧ ⟨false, A⟩ ∈ S)
  sub_closed : ∀ {S S'}, mem S → (∀ x ∈ S', x ∈ S) → mem S'
  alpha_closed : ∀ {S}, mem S → seqWidth S < k → ∀ {sf cs}, sf ∈ S →
    alphaComponents sf = some cs → ∀ αi ∈ cs, mem (αi :: S)
  beta_closed : ∀ {S}, mem S → seqWidth S < k → ∀ {sf b₁ b₂}, sf ∈ S →
    betaComponents sf = some (b₁, b₂) → mem (b₁ :: S) ∨ mem (b₂ :: S)

/-- Smullyan synthetic `k`-consistency with respect to cut formulas `C` (Definition 4.1(1)–(5)). -/
structure SyntheticallyKConsistent (n : Nat) (C : PMForm n → Prop) (S₀ : Seq n) (k : Nat)
    extends AnalyticallyKConsistent n S₀ k where
  cut_closed : ∀ {S}, mem S → seqWidth S < k → ∀ A, C A →
    mem (⟨true, A⟩ :: S) ∨ mem (⟨false, A⟩ :: S)

/-- Convert `AnalyticallyKConsistent` to `SyntheticallyKConsistent` with empty cut set. -/
def AnalyticallyKConsistent.toSynthetic {n : Nat} {S₀ : Seq n} {k : Nat}
    (ℋ : AnalyticallyKConsistent n S₀ k) :
    SyntheticallyKConsistent n (fun _ => False) S₀ k where
  toAnalyticallyKConsistent := ℋ
  cut_closed _ _ _ hF := False.elim hF

private theorem lkTree_not_mem_synthetic {n : Nat} {C : PMForm n → Prop} {S₀ : Seq n} {k : Nat}
    (ℋ : SyntheticallyKConsistent n C S₀ k) :
    ∀ {S : Seq n} (t : LKTree n C S), t.width ≤ k → ¬ ℋ.mem S
  | S, .axiomContradiction A _ hT hF, _, hS => ℋ.no_contra hS A ⟨hT, hF⟩
  | S, .weaken S₁ _ hsub t, hw, hS => by
      dsimp only [LKTree.width] at hw
      rw [max_le_iff] at hw
      exact lkTree_not_mem_synthetic ℋ t hw.2 (ℋ.sub_closed hS hsub)
  | S, .alpha _ sf αi cs hsf hα hmem t, hw, hS => by
      dsimp only [LKTree.width] at hw
      rw [max_le_iff] at hw
      have ih := lkTree_not_mem_synthetic ℋ t hw.2
      by_cases hin : αi ∈ S
      · exact ih (ℋ.sub_closed hS fun x hx =>
          (List.mem_cons.mp hx).elim (fun he => he ▸ hin) id)
      · have hw1 : seqWidth S + 1 ≤ k := by
          rw [← seqWidth_cons_of_not_mem hin]
          exact le_trans t.seqWidth_le_width hw.2
        exact ih (ℋ.alpha_closed hS (by omega) hsf hα αi hmem)
  | S, .beta _ sf b₁ b₂ hsf hβ t₁ t₂, hw, hS => by
      dsimp only [LKTree.width] at hw
      rw [max_le_iff, max_le_iff] at hw
      have ih₁ := lkTree_not_mem_synthetic ℋ t₁ hw.2.1
      have ih₂ := lkTree_not_mem_synthetic ℋ t₂ hw.2.2
      by_cases h1 : b₁ ∈ S
      · exact ih₁ (ℋ.sub_closed hS fun x hx =>
          (List.mem_cons.mp hx).elim (fun he => he ▸ h1) id)
      · by_cases h2 : b₂ ∈ S
        · exact ih₂ (ℋ.sub_closed hS fun x hx =>
            (List.mem_cons.mp hx).elim (fun he => he ▸ h2) id)
        · have hw1 : seqWidth S + 1 ≤ k := by
            rw [← seqWidth_cons_of_not_mem h1]
            exact le_trans t₁.seqWidth_le_width hw.2.1
          rcases ℋ.beta_closed hS (by omega) hsf hβ with hL | hR
          · exact ih₁ hL
          · exact ih₂ hR
  | S, .cut _ A hCA t₁ t₂, hw, hS => by
      dsimp only [LKTree.width] at hw
      rw [max_le_iff, max_le_iff] at hw
      have ih₁ := lkTree_not_mem_synthetic ℋ t₁ hw.2.1
      have ih₂ := lkTree_not_mem_synthetic ℋ t₂ hw.2.2
      by_cases h1 : ⟨true, A⟩ ∈ S
      · exact ih₁ (ℋ.sub_closed hS fun x hx =>
          (List.mem_cons.mp hx).elim (fun he => he ▸ h1) id)
      · by_cases h2 : ⟨false, A⟩ ∈ S
        · exact ih₂ (ℋ.sub_closed hS fun x hx =>
            (List.mem_cons.mp hx).elim (fun he => he ▸ h2) id)
        · have hw1 : seqWidth S + 1 ≤ k := by
            rw [← seqWidth_cons_of_not_mem h1]
            exact le_trans t₁.seqWidth_le_width hw.2.1
          rcases ℋ.cut_closed hS (by omega) A hCA with hL | hR
          · exact ih₁ hL
          · exact ih₂ hR

/-- **Theorem 4.1 (Synthetic Part):** If `|S₀| ≤ k`, `S₀` is synthetically `k`-consistent
with respect to `C` iff every `LK` proof of `S₀` using cuts from `C` has width strictly
greater than `k`. -/
theorem pm23_thm4_1_synthetically_k_consistent_iff {n : Nat} {C : PMForm n → Prop}
    {S₀ : Seq n} {k : Nat} (hS₀ : seqWidth S₀ ≤ k) :
    Nonempty (SyntheticallyKConsistent n C S₀ k) ↔
      ∀ π : LKDAGProof n C S₀, k < π.width := by
  constructor
  · rintro ⟨ℋ⟩ π
    by_contra hle
    obtain ⟨t, ht⟩ := lkDAGProof_exists_lkTree_width_le π
    exact lkTree_not_mem_synthetic ℋ t (le_trans ht (Nat.le_of_not_lt hle)) ℋ.mem_root
  · intro hwide
    refine ⟨{
      toAnalyticallyKConsistent :=
        { mem := fun S => seqWidth S ≤ k ∧ ∀ π : LKDAGProof n C S, k < π.width
          mem_root := ⟨hS₀, hwide⟩
          no_contra := by
            intro S ⟨hSW, hS⟩ A ⟨hT, hF⟩
            let π₀ : LKDAGProof n C S :=
              { steps := [.axiomContradiction A S]
                valid := ⟨⟨hT, hF⟩, trivial⟩
                nonempty := by simp
                last_eq := rfl }
            have hlt := hS π₀
            have hw : π₀.width ≤ k := by
              simpa [π₀, LKDAGProof.width, lkStepsWidth, LKDAGStep.seq] using hSW
            omega
          sub_closed := by
            intro S S' ⟨hSW, hS⟩ hsub
            refine ⟨le_trans (seqWidth_subset_le hsub) hSW, fun π' => ?_⟩
            by_contra hle
            have hπ' : π'.width ≤ k := Nat.le_of_not_lt hle
            obtain ⟨π, hpw⟩ := lkDAGProof_append_single π' (.weaken (π'.steps.length - 1) S) rfl
              ⟨S', lkDAGProof_last_getElem π', hsub⟩
            have hlt := hS π
            have hle' : π.width ≤ k := by rw [hpw]; exact Nat.max_le.mpr ⟨hπ', hSW⟩
            exact False.elim (Nat.not_lt_of_ge hle' hlt)
          alpha_closed := by
            intro S ⟨hSW, hS⟩ hlt sf cs hsf hα αi hmem
            refine ⟨le_trans (seqWidth_cons_le αi S) (Nat.succ_le_of_lt hlt), fun π' => ?_⟩
            by_contra hle
            have hπ' : π'.width ≤ k := Nat.le_of_not_lt hle
            obtain ⟨π, hpw⟩ := lkDAGProof_append_single π' (.alpha (π'.steps.length - 1) sf αi S)
              rfl ⟨αi :: S, cs, lkDAGProof_last_getElem π', hsf, hα, hmem, fun _ => List.mem_cons⟩
            have hgt := hS π
            have hle' : π.width ≤ k := by
              rw [hpw]
              exact Nat.max_le.mpr ⟨hπ', hSW⟩
            exact False.elim (Nat.not_lt_of_ge hle' hgt)
          beta_closed := by
            intro S ⟨hSW, hS⟩ hlt sf b₁ b₂ hsf hβ
            by_contra hno
            rw [not_or] at hno
            have hw₁ : seqWidth (b₁ :: S) ≤ k :=
              le_trans (seqWidth_cons_le b₁ S) (Nat.succ_le_of_lt hlt)
            have hw₂ : seqWidth (b₂ :: S) ≤ k :=
              le_trans (seqWidth_cons_le b₂ S) (Nat.succ_le_of_lt hlt)
            have hnp₁ : ∃ pf₁ : LKDAGProof n C (b₁ :: S), pf₁.width ≤ k := by
              by_contra hno₁
              exact hno.1 ⟨hw₁, fun pf₁ => Nat.lt_of_not_le fun hle => hno₁ ⟨pf₁, hle⟩⟩
            have hnp₂ : ∃ pf₂ : LKDAGProof n C (b₂ :: S), pf₂.width ≤ k := by
              by_contra hno₂
              exact hno.2 ⟨hw₂, fun pf₂ => Nat.lt_of_not_le fun hle => hno₂ ⟨pf₂, hle⟩⟩
            obtain ⟨pf₁, hle₁⟩ := hnp₁
            obtain ⟨pf₂, hle₂⟩ := hnp₂
            obtain ⟨π, hpw⟩ := lkDAGProof_combine_pair pf₁ pf₂ (fun i₁ i₂ => .beta i₁ i₂ sf S) rfl
              ⟨b₁ :: S, b₂ :: S, b₁, b₂,
                (lkDAGProof_getElem_pair_shift pf₁ pf₂).1,
                (lkDAGProof_getElem_pair_shift pf₁ pf₂).2,
                hsf, hβ, fun _ => List.mem_cons, fun _ => List.mem_cons⟩
            have hgt := hS π
            have hle' : π.width ≤ k := by
              rw [hpw]; exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hle₁, hle₂⟩, hSW⟩
            exact False.elim (Nat.not_lt_of_ge hle' hgt) }
      cut_closed := by
        intro S ⟨hSW, hS⟩ hlt A hCA
        by_contra hno
        rw [not_or] at hno
        have hw₁ : seqWidth (⟨true, A⟩ :: S) ≤ k :=
          le_trans (seqWidth_cons_le ⟨true, A⟩ S) (Nat.succ_le_of_lt hlt)
        have hw₂ : seqWidth (⟨false, A⟩ :: S) ≤ k :=
          le_trans (seqWidth_cons_le ⟨false, A⟩ S) (Nat.succ_le_of_lt hlt)
        have hnp₁ : ∃ pf₁ : LKDAGProof n C (⟨true, A⟩ :: S), pf₁.width ≤ k := by
          by_contra hno₁
          exact hno.1 ⟨hw₁, fun pf₁ => Nat.lt_of_not_le fun hle => hno₁ ⟨pf₁, hle⟩⟩
        have hnp₂ : ∃ pf₂ : LKDAGProof n C (⟨false, A⟩ :: S), pf₂.width ≤ k := by
          by_contra hno₂
          exact hno.2 ⟨hw₂, fun pf₂ => Nat.lt_of_not_le fun hle => hno₂ ⟨pf₂, hle⟩⟩
        obtain ⟨pf₁, hle₁⟩ := hnp₁
        obtain ⟨pf₂, hle₂⟩ := hnp₂
        obtain ⟨π, hpw⟩ := lkDAGProof_combine_pair pf₁ pf₂ (fun i₁ i₂ => .cut i₁ i₂ A S) rfl
          ⟨⟨true, A⟩ :: S, ⟨false, A⟩ :: S,
            (lkDAGProof_getElem_pair_shift pf₁ pf₂).1,
            (lkDAGProof_getElem_pair_shift pf₁ pf₂).2,
            hCA, fun _ => List.mem_cons, fun _ => List.mem_cons⟩
        have hgt := hS π
        have hle' : π.width ≤ k := by
          rw [hpw]; exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hle₁, hle₂⟩, hSW⟩
        exact False.elim (Nat.not_lt_of_ge hle' hgt) }⟩

/-- **Theorem 4.1 (Analytic Cut-Free Part):** If `|S₀| ≤ k`, `S₀` is analytically
`k`-consistent iff every cut-free `LK` proof of `S₀` has width strictly greater than `k`. -/
theorem pm23_thm4_1_analytically_k_consistent_iff {n : Nat} {S₀ : Seq n} {k : Nat}
    (hS₀ : seqWidth S₀ ≤ k) :
    Nonempty (AnalyticallyKConsistent n S₀ k) ↔
      ∀ π : LKDAGProof n (fun _ => False) S₀, k < π.width := by
  rw [← pm23_thm4_1_synthetically_k_consistent_iff hS₀]
  exact ⟨fun ⟨ℋ⟩ => ⟨ℋ.toSynthetic⟩, fun ⟨ℋ⟩ => ⟨ℋ.toAnalyticallyKConsistent⟩⟩

/-- Concrete witness for the Theorem 4.1 `α_i ∈ S` boundary case: at `k = 2` and
`S = [T (x₀ ∧ x₁), T x₀]`, `|S| = 2 = k`, `α₁ = T x₀ ∈ S`, and `|S ∪ {α₁}| = 2 ≤ k`, so
requiring `α_i :: S` to have width `≤ k` does not force `|S| < k` when `α_i ∈ S`. -/
theorem pm23_e1_alpha_in_S_witness :
    let sf : SignedForm 2 := ⟨true, .conj (.var 0) (.var 1)⟩
    let α₁ : SignedForm 2 := ⟨true, .var 0⟩
    let S : Seq 2 := [sf, α₁]
    sf ∈ S ∧ α₁ ∈ S ∧ alphaComponents sf = some [α₁, ⟨true, .var 1⟩] ∧
      seqWidth S = 2 ∧ seqWidth (α₁ :: S) = 2 := by
  decide

/-! ## Section 2: CNF `LK⁻`, Non-Redundancy, & Dynamic Satisfiability (Theorem 6.1) -/

/-- Inference step of the CNF cut-free sequent calculus `LK⁻` (Papamakarios §5, Eq. (5.1)).
Clauses `c : Clause n` represent left-hand sequents `ℓ₁, ..., ℓ_r →`. -/
inductive LKMinusCNFStep (n : Nat) where
  | axiomTaut (v : Fin n)
  | weaken (idx : Nat) (c : Clause n)
  | clauseDisj (cOrig : Clause n) (prems : List Nat) (c : Clause n)
  deriving DecidableEq, Repr

/-- Sequent-clause produced by an `LKMinusCNFStep`. -/
def LKMinusCNFStep.clause {n : Nat} : LKMinusCNFStep n → Clause n
  | .axiomTaut v => [⟨v, true⟩, ⟨v, false⟩]
  | .weaken _ c => c
  | .clauseDisj _ _ c => c

/-- Computable validity check for one `LKMinusCNFStep` relative to `cnf` and `prev`. -/
def LKMinusCNFStep.isValid {n : Nat} (cnf : CNF n) (prev : List (Clause n)) :
    LKMinusCNFStep n → Bool
  | .axiomTaut _ => true
  | .weaken idx c =>
      match prev[idx]? with
      | none => false
      | some c₀ => c₀.all fun x => decide (x ∈ c)
  | .clauseDisj cOrig prems c =>
      decide (cOrig ∈ cnf) &&
      cOrig.all fun l =>
        prems.any fun idx =>
          match prev[idx]? with
          | none => false
          | some p =>
              p.all (fun x => decide (x = l || x ∈ c)) &&
              decide (l ∈ p) &&
              c.all (fun x => decide (x ∈ p))

/-- Computable validity checker for an `LKMinusCNFStep` list. -/
def lkMinusStepsValid {n : Nat} (cnf : CNF n) :
    List (Clause n) → List (LKMinusCNFStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid cnf prev && lkMinusStepsValid cnf (prev ++ [s.clause]) ss

/-- Valid cut-free `LK⁻` refutation of CNF formula `cnf`, deriving `[]`. -/
structure LKMinusCNFProof {n : Nat} (cnf : CNF n) where
  steps : List (LKMinusCNFStep n)
  valid : lkMinusStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size (number of steps/sequents) of an `LKMinusCNFProof`. -/
def LKMinusCNFProof.size {n : Nat} {cnf : CNF n} (π : LKMinusCNFProof cnf) : Nat :=
  π.steps.length

/-- Maximum clause width across a list of `LKMinusCNFStep`s. -/
def lkMinusStepsWidth {n : Nat} (steps : List (LKMinusCNFStep n)) : Nat :=
  steps.foldl (fun m s => max m (clauseWidth s.clause)) 0

/-- Width of an `LKMinusCNFProof` (`max` sequent width across all steps). -/
def LKMinusCNFProof.width {n : Nat} {cnf : CNF n} (π : LKMinusCNFProof cnf) : Nat :=
  lkMinusStepsWidth π.steps

/-- Every `LKMinusCNFProof` has size at least `1`. -/
theorem LKMinusCNFProof.one_le_size {n : Nat} {cnf : CNF n} (π : LKMinusCNFProof cnf) :
    1 ≤ π.size :=
  List.length_pos_of_ne_nil π.nonempty

/-- Every step in `steps` has `clauseWidth s.clause ≤ lkMinusStepsWidth steps`. -/
theorem clauseWidth_le_lkMinusStepsWidth {n : Nat} {steps : List (LKMinusCNFStep n)}
    {s : LKMinusCNFStep n} (hs : s ∈ steps) :
    clauseWidth s.clause ≤ lkMinusStepsWidth steps :=
  ((foldl_max_le_iff (fun st : LKMinusCNFStep n => clauseWidth st.clause)
    steps 0 (lkMinusStepsWidth steps)).mp (le_refl _)).2 s hs

/-- `lkMinusStepsWidth steps ≤ w` whenever every step has `clauseWidth s.clause ≤ w`. -/
theorem lkMinusStepsWidth_le_of_all {n : Nat} {steps : List (LKMinusCNFStep n)} {w : Nat}
    (h : ∀ s ∈ steps, clauseWidth s.clause ≤ w) :
    lkMinusStepsWidth steps ≤ w :=
  (foldl_max_le_iff (fun st : LKMinusCNFStep n => clauseWidth st.clause)
    steps 0 w).mpr ⟨Nat.zero_le w, h⟩

/-- Every step in `π.steps` has `clauseWidth s.clause ≤ π.width`. -/
theorem LKMinusCNFProof.step_width_le {n : Nat} {cnf : CNF n} (π : LKMinusCNFProof cnf)
    {s : LKMinusCNFStep n} (hs : s ∈ π.steps) :
    clauseWidth s.clause ≤ π.width :=
  clauseWidth_le_lkMinusStepsWidth hs

/-- Every `LKMinusCNFProof` over `n` variables has width at most `2 * n`. -/
theorem LKMinusCNFProof.width_le_two_mul {n : Nat} {cnf : CNF n} (π : LKMinusCNFProof cnf) :
    π.width ≤ 2 * n :=
  lkMinusStepsWidth_le_of_all fun s _ => clauseWidth_le_two_mul s.clause

/-- `lkMinusStepsValid` splits across step list concatenation. -/
theorem lkMinusStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (s₁ s₂ : List (LKMinusCNFStep n)) :
    lkMinusStepsValid cnf prev (s₁ ++ s₂) =
      (lkMinusStepsValid cnf prev s₁ &&
        lkMinusStepsValid cnf (prev ++ s₁.map LKMinusCNFStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [lkMinusStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, lkMinusStepsValid, List.map_cons, ih, List.append_assoc,
        List.nil_append, Bool.and_assoc]

/-- `lkMinusStepsWidth` distributes over step list concatenation via `max`. -/
theorem lkMinusStepsWidth_append {n : Nat} (s₁ s₂ : List (LKMinusCNFStep n)) :
    lkMinusStepsWidth (s₁ ++ s₂) = max (lkMinusStepsWidth s₁) (lkMinusStepsWidth s₂) := by
  apply Nat.le_antisymm
  · rw [lkMinusStepsWidth, foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact le_trans (clauseWidth_le_lkMinusStepsWidth h1) (Nat.le_max_left _ _)
    · exact le_trans (clauseWidth_le_lkMinusStepsWidth h2) (Nat.le_max_right _ _)
  · refine Nat.max_le.mpr ⟨?_, ?_⟩
    · exact lkMinusStepsWidth_le_of_all fun x hx =>
        clauseWidth_le_lkMinusStepsWidth (List.mem_append_left _ hx)
    · exact lkMinusStepsWidth_le_of_all fun x hx =>
        clauseWidth_le_lkMinusStepsWidth (List.mem_append_right _ hx)

private theorem lkMinusStep_sound {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s : LKMinusCNFStep n} (a : Assignment n) (ha : cnf.eval a = true)
    (hprev : ∀ c ∈ prev, ∃ l ∈ c, l.eval a = false)
    (hv : s.isValid cnf prev = true) :
    ∃ l ∈ s.clause, l.eval a = false := by
  cases s with
  | axiomTaut v =>
      cases hav : a v with
      | true => exact ⟨⟨v, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Lit.eval, hav]⟩
      | false => exact ⟨⟨v, true⟩, List.mem_cons_self, by simp [Lit.eval, hav]⟩
  | weaken idx c =>
      dsimp only [LKMinusCNFStep.isValid, LKMinusCNFStep.clause] at hv ⊢
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hv; cases hv
      · rw [hget] at hv
        obtain ⟨l, hl₀, hlf⟩ := hprev c₀ (List.mem_of_getElem? hget)
        have hlc : l ∈ c := of_decide_eq_true (List.all_eq_true.mp hv l hl₀)
        exact ⟨l, hlc, hlf⟩
  | clauseDisj cOrig prems c =>
      dsimp only [LKMinusCNFStep.isValid, LKMinusCNFStep.clause] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hv
      have hcOrig : cOrig ∈ cnf := hv.1
      have hsat : cOrig.eval a = true := (CNF.eval_eq_true_iff cnf a).mp ha cOrig hcOrig
      obtain ⟨l, hlOrig, hlt⟩ := (Clause.eval_eq_true_iff cOrig a).mp hsat
      obtain ⟨idx, _, hprem⟩ := hv.2 l hlOrig
      rcases hget : prev[idx]? with _ | p
      · rw [hget] at hprem; cases hprem
      · rw [hget] at hprem
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hprem
        obtain ⟨x, hx, hxf⟩ := hprev p (List.mem_of_getElem? hget)
        rcases hprem.1.1 x hx with rfl | hxc
        · rw [hlt] at hxf; cases hxf
        · exact ⟨x, hxc, hxf⟩

/-- Soundness of `LKMinusCNFProof`: every refutable CNF is unsatisfiable. -/
theorem lkMinusCNF_sound {n : Nat} {cnf : CNF n} (π : LKMinusCNFProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hgen : ∀ (ss : List (LKMinusCNFStep n)) (prev : List (Clause n)),
          lkMinusStepsValid cnf prev ss = true →
          (∀ c ∈ prev, ∃ l ∈ c, l.eval a = false) →
          ∀ s ∈ ss, ∃ l ∈ s.clause, l.eval a = false := by
        intro ss
        induction ss with
        | nil => intro _ _ _ s hs; cases hs
        | cons s ts ih =>
            intro prev hv hprev x hx
            simp only [lkMinusStepsValid, Bool.and_eq_true] at hv
            have hcur := lkMinusStep_sound a ha hprev hv.1
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact hcur
            · refine ih (prev ++ [s.clause]) hv.2 (fun c hc => ?_) x hmem
              rcases List.mem_append.mp hc with h1 | h2
              · exact hprev c h1
              · rw [List.mem_singleton] at h2; subst h2; exact hcur
      obtain ⟨l, hl, _⟩ := hgen π.steps [] π.valid (fun _ h => by cases h)
        (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
      rw [π.last_nil] at hl
      cases hl

/-- If `[] ∈ cnf`, there is a 1-step `LKMinusCNFProof cnf` of width `0`. -/
theorem LKMinusCNFProof.trivial_of_nil_mem {n : Nat} {cnf : CNF n} (hnil : [] ∈ cnf) :
    ∃ π : LKMinusCNFProof cnf, π.width = 0 ∧ π.size = 1 := by
  let π : LKMinusCNFProof cnf :=
    { steps := [.clauseDisj [] [] []]
      valid := by simp [lkMinusStepsValid, LKMinusCNFStep.isValid, hnil]
      nonempty := by simp
      last_nil := rfl }
  exact ⟨π, rfl, rfl⟩

/-- If `[] ∉ cnf`, every `LKMinusCNFProof cnf` must start with a tautology axiom and hence has
width at least `2`. -/
theorem LKMinusCNFProof.two_le_width_of_nil_not_mem {n : Nat} {cnf : CNF n}
    (hnil : [] ∉ cnf) (π : LKMinusCNFProof cnf) : 2 ≤ π.width := by
  cases h : π.steps with
  | nil => exact False.elim (π.nonempty h)
  | cons s0 ts =>
      have hv0 : s0.isValid cnf [] = true := by
        have hv := π.valid
        rw [h, lkMinusStepsValid, Bool.and_eq_true] at hv
        exact hv.1
      have hw0 : clauseWidth s0.clause ≤ π.width :=
        π.step_width_le (h ▸ List.mem_cons_self)
      cases hs0 : s0 with
      | axiomTaut v =>
          rw [hs0, LKMinusCNFStep.clause] at hw0
          have hcw : clauseWidth [⟨v, true⟩, ⟨v, false⟩] = 2 := by
            dsimp only [clauseWidth, dedupLits, memBool]
            have hne : (⟨v, true⟩ : Lit n) ≠ ⟨v, false⟩ := by simp
            simp [hne]
          omega
      | weaken idx c =>
          rw [hs0, LKMinusCNFStep.isValid] at hv0
          simp at hv0
      | clauseDisj cOrig prems c =>
          rw [hs0, LKMinusCNFStep.isValid] at hv0
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv0
          have hc0 : cOrig = [] := by
            cases hco : cOrig with
            | nil => rfl
            | cons l ls =>
                exfalso
                have hl := hv0.2 l (hco ▸ List.mem_cons_self)
                simp at hl
          rw [hc0] at hv0
          exact False.elim (hnil hv0.1)

/-- Predicate stating that no `.clauseDisj` step in `steps` is redundant (`∃ l ∈ cOrig, l ∈ c`). -/
def LKMinusStepsNonRedundant {n : Nat} (steps : List (LKMinusCNFStep n)) : Prop :=
  ∀ s ∈ steps, match s with
    | .clauseDisj cOrig _ c => ∀ l ∈ cOrig, l ∉ c
    | _ => True

private def LKMinusCNFStep.makeNonRedundant {n : Nat} (prev : List (Clause n)) :
    LKMinusCNFStep n → LKMinusCNFStep n
  | .clauseDisj cOrig prems c =>
      match cOrig.findSome? fun l =>
        if decide (l ∈ c) then
          prems.find? fun idx =>
            match prev[idx]? with
            | none => false
            | some p =>
                p.all (fun x => decide (x = l || x ∈ c)) &&
                decide (l ∈ p) &&
                c.all (fun x => decide (x ∈ p))
        else none with
      | some idx => .weaken idx c
      | none => .clauseDisj cOrig prems c
  | s => s

private theorem makeNonRedundant_clause {n : Nat} (prev : List (Clause n))
    (s : LKMinusCNFStep n) :
    (s.makeNonRedundant prev).clause = s.clause := by
  cases s with
  | axiomTaut _ => rfl
  | weaken _ _ => rfl
  | clauseDisj cOrig prems c =>
      dsimp only [LKMinusCNFStep.makeNonRedundant]
      cases _ : cOrig.findSome? _ <;> rfl

private theorem makeNonRedundant_isValid {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s : LKMinusCNFStep n} (hv : s.isValid cnf prev = true) :
    (s.makeNonRedundant prev).isValid cnf prev = true := by
  cases s with
  | axiomTaut _ => exact hv
  | weaken _ _ => exact hv
  | clauseDisj cOrig prems c =>
      dsimp only [LKMinusCNFStep.makeNonRedundant]
      cases hf : cOrig.findSome? (fun l =>
          if decide (l ∈ c) then
            prems.find? fun idx =>
              match prev[idx]? with
              | none => false
              | some p =>
                  p.all (fun x => decide (x = l || x ∈ c)) &&
                  decide (l ∈ p) &&
                  c.all (fun x => decide (x ∈ p))
          else none) with
      | none => exact hv
      | some idx =>
          dsimp only [LKMinusCNFStep.isValid]
          obtain ⟨l, _, hif⟩ := List.exists_of_findSome?_eq_some hf
          split_ifs at hif with hlc
          have hfd := List.find?_some hif
          rcases hget : prev[idx]? with _ | p
          · rw [hget] at hfd; cases hfd
          · rw [hget] at hfd
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
              at hfd ⊢
            intro x hx
            rcases hfd.1.1 x hx with rfl | hxc
            · exact of_decide_eq_true hlc
            · exact hxc

private theorem makeNonRedundant_nonRedundant {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s : LKMinusCNFStep n} (hv : s.isValid cnf prev = true) :
    match s.makeNonRedundant prev with
    | .clauseDisj cOrig _ c => ∀ l ∈ cOrig, l ∉ c
    | _ => True := by
  cases s with
  | axiomTaut _ => trivial
  | weaken _ _ => trivial
  | clauseDisj cOrig prems c =>
      dsimp only [LKMinusCNFStep.makeNonRedundant]
      cases hf : cOrig.findSome? (fun l =>
          if decide (l ∈ c) then
            prems.find? fun idx =>
              match prev[idx]? with
              | none => false
              | some p =>
                  p.all (fun x => decide (x = l || x ∈ c)) &&
                  decide (l ∈ p) &&
                  c.all (fun x => decide (x ∈ p))
          else none) with
      | some _ => trivial
      | none =>
          intro l hl hlc
          dsimp only [LKMinusCNFStep.isValid] at hv
          simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hv
          obtain ⟨idx, hidx, hprem⟩ := hv.2 l hl
          have hfind : (prems.find? fun idx =>
              match prev[idx]? with
              | none => false
              | some p =>
                  p.all (fun x => decide (x = l || x ∈ c)) &&
                  decide (l ∈ p) &&
                  c.all (fun x => decide (x ∈ p))).isSome = true :=
            List.find?_isSome.mpr ⟨idx, hidx, hprem⟩
          obtain ⟨idx', hidx'⟩ := Option.isSome_iff_exists.mp hfind
          have hres := List.findSome?_eq_none_iff.mp hf l hl
          simp only [decide_eq_true hlc, ↓reduceIte, hidx'] at hres
          cases hres

private def lkMinusNormalizeAux {n : Nat} :
    List (Clause n) → List (LKMinusCNFStep n) → List (LKMinusCNFStep n)
  | _, [] => []
  | prev, s :: ss =>
      let s' := s.makeNonRedundant prev
      s' :: lkMinusNormalizeAux (prev ++ [s.clause]) ss

private theorem lkMinusNormalizeAux_length {n : Nat} (prev : List (Clause n))
    (ss : List (LKMinusCNFStep n)) :
    (lkMinusNormalizeAux prev ss).length = ss.length := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ts ih => simp [lkMinusNormalizeAux, ih]

private theorem lkMinusNormalizeAux_clauses {n : Nat} (prev : List (Clause n))
    (ss : List (LKMinusCNFStep n)) :
    (lkMinusNormalizeAux prev ss).map LKMinusCNFStep.clause =
      ss.map LKMinusCNFStep.clause := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ts ih =>
      simp [lkMinusNormalizeAux, makeNonRedundant_clause, ih]

private theorem lkMinusNormalizeAux_valid {n : Nat} {cnf : CNF n}
    (prev : List (Clause n)) (ss : List (LKMinusCNFStep n))
    (hv : lkMinusStepsValid cnf prev ss = true) :
    lkMinusStepsValid cnf prev (lkMinusNormalizeAux prev ss) = true ∧
    LKMinusStepsNonRedundant (lkMinusNormalizeAux prev ss) := by
  induction ss generalizing prev with
  | nil => exact ⟨rfl, fun _ h => by cases h⟩
  | cons s ts ih =>
      simp only [lkMinusStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hv_rest, hnr_rest⟩ := ih (prev ++ [s.clause]) hv.2
      dsimp only [lkMinusNormalizeAux]
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [lkMinusStepsValid, Bool.and_eq_true, makeNonRedundant_clause]
        exact ⟨makeNonRedundant_isValid hv.1, hv_rest⟩
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact makeNonRedundant_nonRedundant hv.1
        · exact hnr_rest x hmem

/-- Step-index-preserving normalization converting any `LKMinusCNFProof` to a
non-redundant `LKMinusCNFProof` of the exact same size and width. -/
def LKMinusCNFProof.toNonRedundant {n : Nat} {cnf : CNF n} (π : LKMinusCNFProof cnf) :
    { π' : LKMinusCNFProof cnf // LKMinusStepsNonRedundant π'.steps ∧
        π'.size = π.size ∧ π'.width = π.width } := by
  let ss' := lkMinusNormalizeAux [] π.steps
  have hlen : ss'.length = π.steps.length := lkMinusNormalizeAux_length [] π.steps
  have hne : ss' ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    exact π.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
  have hval := lkMinusNormalizeAux_valid [] π.steps π.valid
  have hcl : ss'.map LKMinusCNFStep.clause = π.steps.map LKMinusCNFStep.clause :=
    lkMinusNormalizeAux_clauses [] π.steps
  have hlast : (ss'.getLast hne).clause = [] := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    let l₁ := ss'.map LKMinusCNFStep.clause
    let l₂ := π.steps.map LKMinusCNFStep.clause
    have hlt1 : ss'.length - 1 < l₁.length := by
      dsimp only [l₁]; rw [List.length_map]; omega
    have hlt2 : π.steps.length - 1 < l₂.length := by
      dsimp only [l₂]; rw [List.length_map]; exact Nat.sub_lt hpos (Nat.succ_pos 0)
    have hm : l₁[ss'.length - 1]? = l₂[π.steps.length - 1]? := by
      dsimp only [l₁, l₂]; rw [hcl, hlen]
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hm
    have heq : (ss'[ss'.length - 1]'(by omega)).clause =
        (π.steps[π.steps.length - 1]'(Nat.sub_lt hpos (Nat.succ_pos 0))).clause := by
      have hm' := Option.some.inj hm
      simpa [l₁, l₂, List.getElem_map] using hm'
    have hlastπ : (π.steps[π.steps.length - 1]'(Nat.sub_lt hpos (Nat.succ_pos 0))).clause = [] := by
      simpa [List.getLast_eq_getElem] using π.last_nil
    simpa [List.getLast_eq_getElem] using heq.trans hlastπ
  have hwid : lkMinusStepsWidth ss' = π.width := by
    dsimp only [LKMinusCNFProof.width, lkMinusStepsWidth]
    have hfold : ∀ (xs : List (LKMinusCNFStep n)) (init : Nat),
        xs.foldl (fun m s => max m (clauseWidth s.clause)) init =
        (xs.map LKMinusCNFStep.clause).foldl (fun m c => max m (clauseWidth c)) init := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons x xs ih => intro init; simp [ih]
    rw [hfold ss' 0, hfold π.steps 0, hcl]
  exact ⟨⟨ss', hval.1, hne, hlast⟩, hval.2, hlen, hwid⟩

/-- Tree-like `LK⁻` derivation of clause `c` from CNF `cnf`. -/
inductive LKMinusTree {n : Nat} (cnf : CNF n) : Clause n → Type where
  | axiomTaut (v : Fin n) : LKMinusTree cnf [⟨v, true⟩, ⟨v, false⟩]
  | weaken (c₀ c : Clause n) (hsub : ∀ l ∈ c₀, l ∈ c)
      (t : LKMinusTree cnf c₀) : LKMinusTree cnf c
  | clauseDisj (cOrig c : Clause n) (hcOrig : cOrig ∈ cnf)
      (prems : ∀ l ∈ cOrig, LKMinusTree cnf (l :: c)) : LKMinusTree cnf c

/-- Maximum clause width in an `LKMinusTree`. -/
def LKMinusTree.width {n : Nat} {cnf : CNF n} : {c : Clause n} → LKMinusTree cnf c → Nat
  | _, .axiomTaut v => clauseWidth [⟨v, true⟩, ⟨v, false⟩]
  | c, .weaken _ _ _ t => max (clauseWidth c) t.width
  | c, .clauseDisj cOrig _ _ prems =>
      cOrig.attach.foldl (fun m ⟨l, hl⟩ => max m (prems l hl).width) (clauseWidth c)

private theorem foldl_attach_max_le {α : Type} (xs : List α)
    (f : ∀ x ∈ xs, Nat) (init B : Nat) :
    xs.attach.foldl (fun m ⟨x, hx⟩ => max m (f x hx)) init ≤ B ↔
      init ≤ B ∧ ∀ x (hx : x ∈ xs), f x hx ≤ B := by
  have hgen : ∀ (ys : List { x : α // x ∈ xs }),
      ys.foldl (fun m p => max m (f p.1 p.2)) init ≤ B ↔
        init ≤ B ∧ ∀ p ∈ ys, f p.1 p.2 ≤ B :=
    fun ys => foldl_max_le_iff (fun p : { x : α // x ∈ xs } => f p.1 p.2) ys init B
  rw [hgen xs.attach]
  constructor
  · rintro ⟨hi, hall⟩
    exact ⟨hi, fun x hx => hall ⟨x, hx⟩ (List.mem_attach xs ⟨x, hx⟩)⟩
  · rintro ⟨hi, hall⟩
    exact ⟨hi, fun ⟨x, hx⟩ _ => hall x hx⟩

/-- Root clause width is at most `t.width`. -/
theorem LKMinusTree.clauseWidth_le_width {n : Nat} {cnf : CNF n} {c : Clause n}
    (t : LKMinusTree cnf c) : clauseWidth c ≤ t.width := by
  cases t with
  | axiomTaut v =>
      dsimp only [LKMinusTree.width]; exact Nat.le_refl _
  | weaken c₀ _ hsub t =>
      dsimp only [LKMinusTree.width]; exact Nat.le_max_left _ _
  | clauseDisj cOrig _ hcOrig prems =>
      dsimp only [LKMinusTree.width]
      exact ((foldl_attach_max_le cOrig (fun l hl => (prems l hl).width)
        (clauseWidth c) _).mp (le_refl _)).1

private def lkMinusTreeCast {n : Nat} {cnf : CNF n} {c₁ c₂ : Clause n}
    (h : c₁ = c₂) (t : LKMinusTree cnf c₁) : LKMinusTree cnf c₂ :=
  h ▸ t

private theorem lkMinusTreeCast_width {n : Nat} {cnf : CNF n} {c₁ c₂ : Clause n}
    (h : c₁ = c₂) (t : LKMinusTree cnf c₁) : (lkMinusTreeCast h t).width = t.width := by
  subst h; rfl

private def shiftLKMinusStep {n : Nat} (off : Nat) : LKMinusCNFStep n → LKMinusCNFStep n
  | .axiomTaut v => .axiomTaut v
  | .weaken idx c => .weaken (idx + off) c
  | .clauseDisj cOrig prems c => .clauseDisj cOrig (prems.map (· + off)) c

@[simp] private theorem shiftLKMinusStep_clause {n : Nat} (off : Nat) (s : LKMinusCNFStep n) :
    (shiftLKMinusStep off s).clause = s.clause := by
  cases s <;> rfl

private theorem lkMinusStep_shift_isValid {n : Nat} {cnf : CNF n}
    (xs ys : List (Clause n)) (s : LKMinusCNFStep n) (hv : s.isValid cnf ys = true) :
    (shiftLKMinusStep xs.length s).isValid cnf (xs ++ ys) = true := by
  cases s with
  | axiomTaut v => exact hv
  | weaken idx c =>
      dsimp only [shiftLKMinusStep, LKMinusCNFStep.isValid] at hv ⊢
      rw [getElem?_append_shift]
      exact hv
  | clauseDisj cOrig prems c =>
      dsimp only [shiftLKMinusStep, LKMinusCNFStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
        List.mem_map] at hv ⊢
      refine ⟨hv.1, fun l hl => ?_⟩
      obtain ⟨idx, hidx, hprem⟩ := hv.2 l hl
      refine ⟨idx + xs.length, ⟨idx, hidx, rfl⟩, ?_⟩
      rw [getElem?_append_shift]
      exact hprem

private theorem lkMinusStepsValid_shift_append {n : Nat} {cnf : CNF n}
    (xs : List (Clause n)) : ∀ (ys : List (Clause n)) (ss : List (LKMinusCNFStep n)),
      lkMinusStepsValid cnf ys ss = true →
      lkMinusStepsValid cnf (xs ++ ys) (ss.map (shiftLKMinusStep xs.length)) = true
  | _, [], _ => rfl
  | ys, s :: ss, hv => by
      simp only [lkMinusStepsValid, List.map_cons, Bool.and_eq_true] at hv ⊢
      refine ⟨lkMinusStep_shift_isValid xs ys s hv.1, ?_⟩
      simpa [List.append_assoc] using
        lkMinusStepsValid_shift_append xs (ys ++ [s.clause]) ss hv.2

private theorem lkMinusStepsWidth_map_shift {n : Nat} (off : Nat) (ss : List (LKMinusCNFStep n)) :
    lkMinusStepsWidth (ss.map (shiftLKMinusStep off)) = lkMinusStepsWidth ss := by
  dsimp only [lkMinusStepsWidth]
  suffices h : ∀ init,
      (ss.map (shiftLKMinusStep off)).foldl (fun m s => max m (clauseWidth s.clause)) init =
      ss.foldl (fun m s => max m (clauseWidth s.clause)) init from h 0
  induction ss with
  | nil => intro _; rfl
  | cons s ts ih => intro init; simp [shiftLKMinusStep_clause, ih]

private theorem lkMinusSteps_map_shift_clauses {n : Nat} (off : Nat)
    (ss : List (LKMinusCNFStep n)) :
    (ss.map (shiftLKMinusStep off)).map LKMinusCNFStep.clause = ss.map LKMinusCNFStep.clause := by
  induction ss with
  | nil => rfl
  | cons s ts ih => simp [shiftLKMinusStep_clause, ih]

private structure LKMinusDeriv {n : Nat} (cnf : CNF n) (c : Clause n) where
  steps : List (LKMinusCNFStep n)
  valid : lkMinusStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).clause = c

private def LKMinusDeriv.width {n : Nat} {cnf : CNF n} {c : Clause n}
    (d : LKMinusDeriv cnf c) : Nat :=
  lkMinusStepsWidth d.steps

private theorem LKMinusDeriv.last_getElem {n : Nat} {cnf : CNF n} {c : Clause n}
    (d : LKMinusDeriv cnf c) :
    let l := d.steps.map LKMinusCNFStep.clause
    l[d.steps.length - 1]? = some c := by
  intro l
  have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
  have hlt : d.steps.length - 1 < l.length := by
    dsimp only [l]; rw [List.length_map]; exact Nat.sub_lt hpos (Nat.succ_pos 0)
  rw [List.getElem?_eq_getElem hlt]
  have helem : l[d.steps.length - 1]'hlt =
      (d.steps[d.steps.length - 1]'(Nat.sub_lt hpos (Nat.succ_pos 0))).clause := by
    dsimp only [l]; simp [List.getElem_map]
  rw [helem]
  simpa [List.getLast_eq_getElem] using congrArg some d.last_eq

private def lkMinusCompilePrems {n : Nat} {cnf : CNF n} (W : Nat) (c : Clause n) :
    (xs : List (Lit n)) →
    (∀ l ∈ xs, { d : LKMinusDeriv cnf (l :: c) // d.width ≤ W }) →
    { acc : List (LKMinusCNFStep n) × List Nat //
      lkMinusStepsValid cnf [] acc.1 = true ∧
      lkMinusStepsWidth acc.1 ≤ W ∧
      ∀ l ∈ xs, ∃ idx ∈ acc.2,
        let cs := acc.1.map LKMinusCNFStep.clause
        cs[idx]? = some (l :: c) }
  | [], _ => ⟨([], []), rfl, Nat.zero_le _, fun _ h => by cases h⟩
  | l :: ls, f => by
      let d := (f l List.mem_cons_self).1
      have hdW := (f l List.mem_cons_self).2
      have tailRec := lkMinusCompilePrems W c ls (fun x hx => f x (List.mem_cons_of_mem _ hx))
      let acc := tailRec.1.1
      let idxs := tailRec.1.2
      have haccV := tailRec.2.1
      have haccW := tailRec.2.2.1
      have haccCov := tailRec.2.2.2
      let off := acc.length
      let shifted := d.steps.map (shiftLKMinusStep off)
      let newIdx := off + (d.steps.length - 1)
      refine ⟨(acc ++ shifted, newIdx :: idxs), ?_, ?_, fun x hx => ?_⟩
      · rw [lkMinusStepsValid_append]
        refine (Bool.and_eq_true _ _).mpr ⟨haccV, ?_⟩
        have hlen : (acc.map LKMinusCNFStep.clause).length = off := List.length_map _
        simpa [off, shifted, hlen] using
          lkMinusStepsValid_shift_append (acc.map LKMinusCNFStep.clause) [] d.steps d.valid
      · rw [lkMinusStepsWidth_append, lkMinusStepsWidth_map_shift]
        exact Nat.max_le.mpr ⟨haccW, hdW⟩
      · rcases List.mem_cons.mp hx with rfl | hxm
        · refine ⟨newIdx, List.mem_cons_self, ?_⟩
          rw [List.map_append, lkMinusSteps_map_shift_clauses]
          have hlen : (acc.map LKMinusCNFStep.clause).length = off := List.length_map _
          dsimp only [newIdx]
          rw [Nat.add_comm, ← hlen, getElem?_append_shift]
          exact d.last_getElem
        · obtain ⟨j, hj, hget⟩ := haccCov x hxm
          refine ⟨j, List.mem_cons_of_mem _ hj, ?_⟩
          let cs0 := tailRec.1.1.map LKMinusCNFStep.clause
          have hget' : cs0[j]? = some (x :: c) := hget
          have hjlt : j < cs0.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget'
            cases hget'
          let csAll := (acc ++ shifted).map LKMinusCNFStep.clause
          show csAll[j]? = some (x :: c)
          dsimp only [csAll]
          rw [List.map_append]
          have hjlt' : j < (acc.map LKMinusCNFStep.clause).length := hjlt
          rw [List.getElem?_append_left hjlt']
          exact hget'

private def lkMinusTreeToDeriv {n : Nat} {cnf : CNF n} :
    {c : Clause n} → (t : LKMinusTree cnf c) →
    { d : LKMinusDeriv cnf c // d.width ≤ t.width }
  | _, .axiomTaut v =>
      ⟨{ steps := [.axiomTaut v]
         valid := rfl
         nonempty := by simp
         last_eq := rfl },
       by simp [LKMinusDeriv.width, lkMinusStepsWidth, LKMinusTree.width, LKMinusCNFStep.clause]⟩
  | c, .weaken c₀ _ hsub t => by
      have r := lkMinusTreeToDeriv t
      let d := r.1
      let st : LKMinusCNFStep n := .weaken (d.steps.length - 1) c
      have hv : lkMinusStepsValid cnf [] (d.steps ++ [st]) = true := by
        rw [lkMinusStepsValid_append]
        refine (Bool.and_eq_true _ _).mpr ⟨d.valid, ?_⟩
        simp only [lkMinusStepsValid, Bool.and_true, List.nil_append]
        dsimp only [st, LKMinusCNFStep.isValid]
        rw [d.last_getElem]
        exact List.all_eq_true.mpr fun x hx => decide_eq_true (hsub x hx)
      refine ⟨{
        steps := d.steps ++ [st]
        valid := hv
        nonempty := by simp
        last_eq := by simp [st, LKMinusCNFStep.clause] }, ?_⟩
      dsimp only [LKMinusDeriv.width, LKMinusTree.width]
      rw [lkMinusStepsWidth_append]
      have h1 : lkMinusStepsWidth [st] = clauseWidth c := by
        dsimp only [lkMinusStepsWidth]; simp [st, LKMinusCNFStep.clause]
      have hdw : d.width ≤ t.width := r.2
      rw [h1]
      exact Nat.max_le.mpr ⟨le_trans hdw (Nat.le_max_right _ _), Nat.le_max_left _ _⟩
  | c, .clauseDisj cOrig _ hcOrig prems => by
      let W := (LKMinusTree.clauseDisj cOrig c hcOrig prems).width
      have hcW : clauseWidth c ≤ W :=
        ((foldl_attach_max_le cOrig (fun l hl => (prems l hl).width) (clauseWidth c) W).mp
          (le_refl W)).1
      have hpW : ∀ l (hl : l ∈ cOrig), (prems l hl).width ≤ W :=
        ((foldl_attach_max_le cOrig (fun l hl => (prems l hl).width) (clauseWidth c) W).mp
          (le_refl W)).2
      let f : ∀ l ∈ cOrig, { d : LKMinusDeriv cnf (l :: c) // d.width ≤ W } := fun l hl =>
        let r := lkMinusTreeToDeriv (prems l hl)
        ⟨r.1, le_trans r.2 (hpW l hl)⟩
      let comp := lkMinusCompilePrems W c cOrig f
      let st : LKMinusCNFStep n := .clauseDisj cOrig comp.1.2 c
      have hv : lkMinusStepsValid cnf [] (comp.1.1 ++ [st]) = true := by
        rw [lkMinusStepsValid_append]
        refine (Bool.and_eq_true _ _).mpr ⟨comp.2.1, ?_⟩
        simp only [lkMinusStepsValid, Bool.and_true, List.nil_append]
        dsimp only [st, LKMinusCNFStep.isValid]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
        refine ⟨hcOrig, fun l hl => ?_⟩
        obtain ⟨idx, hidx, hget⟩ := comp.2.2.2 l hl
        refine ⟨idx, hidx, ?_⟩
        rw [hget]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨fun x hx => (List.mem_cons.mp hx).elim Or.inl Or.inr, List.mem_cons_self⟩,
          fun x hx => List.mem_cons_of_mem _ hx⟩
      refine ⟨{
        steps := comp.1.1 ++ [st]
        valid := hv
        nonempty := by simp
        last_eq := by simp [st, LKMinusCNFStep.clause] }, ?_⟩
      dsimp only [LKMinusDeriv.width]
      rw [lkMinusStepsWidth_append]
      have h1 : lkMinusStepsWidth [st] = clauseWidth c := by
        dsimp only [lkMinusStepsWidth]; simp [st, LKMinusCNFStep.clause]
      rw [h1]
      exact Nat.max_le.mpr ⟨comp.2.2.1, hcW⟩

/-- Convert a tree-like `LKMinusTree cnf []` into a DAG `LKMinusCNFProof cnf` of
width at most `t.width`. -/
def LKMinusTree.toLKMinusCNF {n : Nat} {cnf : CNF n} (t : LKMinusTree cnf []) :
    { π : LKMinusCNFProof cnf // π.width ≤ t.width } :=
  let r := lkMinusTreeToDeriv t
  ⟨⟨r.1.steps, r.1.valid, r.1.nonempty, r.1.last_eq⟩, r.2⟩

private theorem lkMinusValid_idx_lt {n : Nat} {cnf : CNF n}
    {steps : List (LKMinusCNFStep n)} (hv : lkMinusStepsValid cnf [] steps = true)
    {k : Nat} (hk : k < steps.length) :
    (steps[k]'hk).isValid cnf ((steps.take k).map LKMinusCNFStep.clause) = true := by
  have hsplit : steps = steps.take k ++ steps.drop k := (List.take_append_drop k steps).symm
  rw [hsplit] at hv
  rw [lkMinusStepsValid_append, Bool.and_eq_true] at hv
  have hdrop : steps.drop k = (steps[k]'hk) :: steps.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  have hv2 := hv.2
  rw [hdrop, lkMinusStepsValid, Bool.and_eq_true] at hv2
  simpa using hv2.1

private theorem lkMinusStep_exists_tree {n : Nat} {cnf : CNF n}
    (steps : List (LKMinusCNFStep n)) (hv : lkMinusStepsValid cnf [] steps = true) (W : Nat)
    (hW : ∀ s ∈ steps, clauseWidth s.clause ≤ W) :
    ∀ (k : Nat) (hk : k < steps.length),
      ∃ t : LKMinusTree cnf (steps[k]'hk).clause, t.width ≤ W := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hkW : clauseWidth (steps[k]'hk).clause ≤ W := hW _ (List.getElem_mem hk)
      have hval := lkMinusValid_idx_lt hv hk
      cases hs : steps[k]'hk with
      | axiomTaut v =>
          rw [hs] at hkW
          exact ⟨.axiomTaut v, by dsimp only [LKMinusTree.width]; exact hkW⟩
      | weaken idx c =>
          rw [hs] at hval hkW
          dsimp only [LKMinusCNFStep.isValid] at hval
          let prev := (steps.take k).map LKMinusCNFStep.clause
          rcases hget : prev[idx]? with _ | c₀
          · rw [hget] at hval; cases hval
          · rw [hget] at hval
            obtain ⟨hik, his, heq⟩ := getElem?_map_take_lt LKMinusCNFStep.clause steps hk hget
            obtain ⟨t₀, ht₀⟩ := ih idx hik his
            let t₁ : LKMinusTree cnf c₀ := lkMinusTreeCast heq t₀
            have ht₁ : t₁.width ≤ W := by
              dsimp only [t₁]; rw [lkMinusTreeCast_width heq t₀]; exact ht₀
            exact ⟨.weaken c₀ c (fun l hl => of_decide_eq_true (List.all_eq_true.mp hval l hl)) t₁,
              by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨hkW, ht₁⟩⟩
      | clauseDisj cOrig prems c =>
          rw [hs] at hval hkW
          dsimp only [LKMinusCNFStep.isValid] at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
            at hval
          have hprems : ∀ l ∈ cOrig, ∃ t : LKMinusTree cnf (l :: c), t.width ≤ W := by
            intro l hl
            obtain ⟨idx, _, hprem⟩ := hval.2 l hl
            let prev := (steps.take k).map LKMinusCNFStep.clause
            rcases hget : prev[idx]? with _ | p
            · rw [hget] at hprem; cases hprem
            · rw [hget] at hprem
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
                at hprem
              obtain ⟨hik, his, heq⟩ := getElem?_map_take_lt LKMinusCNFStep.clause steps hk hget
              obtain ⟨t₀, ht₀⟩ := ih idx hik his
              let tp : LKMinusTree cnf p := lkMinusTreeCast heq t₀
              have htp : tp.width ≤ W := by
                dsimp only [tp]; rw [lkMinusTreeCast_width heq t₀]; exact ht₀
              have hsub : ∀ x ∈ p, x ∈ l :: c := fun x hx =>
                (hprem.1.1 x hx).elim (fun he => he ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
              have hsup : ∀ x ∈ l :: c, x ∈ p := fun x hx =>
                (List.mem_cons.mp hx).elim (fun he => he ▸ hprem.1.2) (hprem.2 x)
              have hlcW : clauseWidth (l :: c) ≤ W :=
                le_trans (clauseWidth_subset_le hsup) (le_trans tp.clauseWidth_le_width htp)
              exact ⟨.weaken p (l :: c) hsub tp,
                by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨hlcW, htp⟩⟩
          classical
          let t := LKMinusTree.clauseDisj cOrig c hval.1 fun l hl => Classical.choose (hprems l hl)
          have htw : t.width ≤ W := by
            dsimp only [t, LKMinusTree.width]
            exact (foldl_attach_max_le cOrig
              (fun l hl => (Classical.choose (hprems l hl)).width) (clauseWidth c) W).mpr
              ⟨hkW, fun l hl => Classical.choose_spec (hprems l hl)⟩
          exact ⟨t, htw⟩

/-- Unfold any DAG `LKMinusCNFProof cnf` into a tree-like `LKMinusTree cnf []` of
width at most `π.width`. -/
theorem lkMinusCNF_exists_tree_width_le {n : Nat} {cnf : CNF n} (π : LKMinusCNFProof cnf) :
    ∃ t : LKMinusTree cnf [], t.width ≤ π.width := by
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos (Nat.succ_pos 0)
  have hlast : (π.steps[π.steps.length - 1]'hlt).clause = [] := by
    simpa [List.getLast_eq_getElem] using π.last_nil
  obtain ⟨t₀, ht₀⟩ := lkMinusStep_exists_tree π.steps π.valid π.width
    (fun _ hs => π.step_width_le hs) (π.steps.length - 1) hlt
  exact ⟨lkMinusTreeCast hlast t₀, by simpa [lkMinusTreeCast_width] using ht₀⟩

/-- Whether partial assignment `ρ` satisfies clause `c` (`∃ l ∈ c, ρ l.var = some l.sign`). -/
def paSatisfiesClause {n : Nat} (ρ : PartialAssign n) (c : Clause n) : Prop :=
  ∃ l ∈ c, ρ l.var = some l.sign

/-- **`k`-Dynamic Satisfiability (Esteban–Galesi–Messner / Papamakarios Definition 6.1):**
A CNF formula `cnf` is `k`-dynamically satisfiable iff there exists a nonempty family `mem`
of partial assignments closed under restriction such that any `α ∈ mem` with `paCard α < k`
can be extended inside `mem` to satisfy any clause `c ∈ cnf`. -/
structure DynSatisfiable (n k : Nat) (cnf : CNF n) where
  mem : PartialAssign n → Prop
  nonempty : ∃ α, mem α
  sub_closed : ∀ {α' α}, mem α → paSub α' α → mem α'
  extend : ∀ {α}, mem α → paCard α < k → ∀ c ∈ cnf,
    ∃ α', mem α' ∧ paSub α α' ∧ paSatisfiesClause α' c

private noncomputable def restrictToClause {n : Nat} (α : PartialAssign n) (c : Clause n) :
    PartialAssign n :=
  restrictToVars α (c.map Lit.var)

private theorem restrictToClause_paSub {n : Nat} (α : PartialAssign n) (c : Clause n) :
    paSub (restrictToClause α c) α :=
  restrictToVars_paSub α (c.map Lit.var)

private theorem paCard_restrictToClause_le {n : Nat} (α : PartialAssign n) (c : Clause n) :
    paCard (restrictToClause α c) ≤ clauseWidth c := by
  classical
  dsimp only [restrictToClause, restrictToVars, paCard, clauseWidth]
  have hsub : (Finset.univ.filter fun v : Fin n =>
      ((if v ∈ c.map Lit.var then α v else none)).isSome) ⊆
      ((dedupLits c).map Lit.var).toFinset := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    split_ifs at hv with hmv
    · rw [List.mem_map] at hmv
      rw [List.mem_toFinset, List.mem_map]
      obtain ⟨l, hl, rfl⟩ := hmv
      exact ⟨l, mem_dedupLits.mpr hl, rfl⟩
    · simp at hv
  calc
    (Finset.univ.filter _).card ≤ ((dedupLits c).map Lit.var).toFinset.card :=
      Finset.card_le_card hsub
    _ ≤ ((dedupLits c).map Lit.var).length := List.toFinset_card_le _
    _ = (dedupLits c).length := List.length_map _

/-- Sequent-clause encoding a partial assignment `ρ`: `{ l | ρ l.var = some l.sign }`. -/
def seqOfPartial {n : Nat} (ρ : PartialAssign n) : Clause n :=
  (clauseOfPartial ρ).map negLit

/-- Literal membership in `seqOfPartial ρ` iff `ρ` assigns `l` to `true`. -/
theorem mem_seqOfPartial_iff {n : Nat} (ρ : PartialAssign n) (l : Lit n) :
    l ∈ seqOfPartial ρ ↔ ρ l.var = some l.sign := by
  dsimp only [seqOfPartial]
  rw [List.mem_map]
  constructor
  · rintro ⟨l₀, hl₀, rfl⟩
    have h := (mem_clauseOfPartial_iff ρ l₀).mp hl₀
    rcases l₀ with ⟨v, (_ | _)⟩ <;> simpa [negLit] using h
  · intro hl
    refine ⟨negLit l, (mem_clauseOfPartial_iff ρ (negLit l)).mpr ?_, negLit_negLit l⟩
    rcases l with ⟨v, (_ | _)⟩ <;> simpa [negLit] using hl

/-- Width of `seqOfPartial ρ` equals `paCard ρ`. -/
theorem clauseWidth_seqOfPartial {n : Nat} (ρ : PartialAssign n) :
    clauseWidth (seqOfPartial ρ) = paCard ρ := by
  classical
  have h1 : (dedupLits (seqOfPartial ρ)).length = (seqOfPartial ρ).toFinset.card := by
    have hnd := nodup_dedupLits (seqOfPartial ρ)
    have hto : (dedupLits (seqOfPartial ρ)).toFinset = (seqOfPartial ρ).toFinset := by
      ext l; simp [mem_dedupLits]
    rw [← List.toFinset_card_of_nodup hnd, hto]
  have h2 : (seqOfPartial ρ).toFinset = (clauseOfPartial ρ).toFinset.image negLit := by
    ext l
    simp only [seqOfPartial, List.toFinset_map, Finset.mem_image, List.mem_toFinset]
  have hinj : Function.Injective (negLit (n := n)) := fun a b hab => by
    have h := congrArg negLit hab
    simpa [negLit_negLit] using h
  have hcard : ((clauseOfPartial ρ).toFinset.image negLit).card =
      (clauseOfPartial ρ).toFinset.card :=
    Finset.card_image_of_injective _ hinj
  have h3 : (clauseOfPartial ρ).toFinset.card = clauseWidth (clauseOfPartial ρ) :=
    card_clauseSet_eq_clauseWidth (clauseOfPartial ρ)
  change (dedupLits (seqOfPartial ρ)).length = paCard ρ
  rw [h1, h2, hcard, h3, clauseWidth_clauseOfPartial]

/-- `seqOfPartial (emptyAssign n) = []`. -/
theorem seqOfPartial_emptyAssign (n : Nat) :
    seqOfPartial (emptyAssign n) = [] := by
  simp [seqOfPartial, clauseOfPartial_emptyAssign]

private theorem lkMinusTree_not_dyn_sat {n k : Nat} {cnf : CNF n}
    (ℋ : DynSatisfiable n k cnf) (hnil : [] ∉ cnf) :
    ∀ {c : Clause n} (t : LKMinusTree cnf c), t.width ≤ k →
      ∀ α, ℋ.mem α → ¬ ∀ l ∈ c, α l.var = some l.sign
  | _, .axiomTaut v, _, α, _, hall => by
      have hT := hall ⟨v, true⟩ List.mem_cons_self
      have hF := hall ⟨v, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hT] at hF; cases hF
  | c, .weaken c₀ _ hsub t, hw, α, hα, hall => by
      dsimp only [LKMinusTree.width] at hw
      rw [max_le_iff] at hw
      exact lkMinusTree_not_dyn_sat ℋ hnil t hw.2 α hα fun l hl => hall l (hsub l hl)
  | c, .clauseDisj cOrig _ hcOrig prems, hw, α, hα, hall => by
      have hne : cOrig ≠ [] := fun he => hnil (he ▸ hcOrig)
      dsimp only [LKMinusTree.width] at hw
      have hw' := (foldl_attach_max_le cOrig (fun l hl => (prems l hl).width)
        (clauseWidth c) k).mp hw
      rcases List.exists_mem_of_ne_nil cOrig hne with ⟨l₀, hl₀⟩
      by_cases hl₀c : l₀ ∈ c
      · exact lkMinusTree_not_dyn_sat ℋ hnil (prems l₀ hl₀) (hw'.2 l₀ hl₀) α hα fun x hx =>
          (List.mem_cons.mp hx).elim (fun he => he ▸ hall l₀ hl₀c) (hall x)
      · have hcw_lt : clauseWidth c < k := by
          have hl₀_nin : l₀ ∉ dedupLits c := fun h => hl₀c (mem_dedupLits.mp h)
          have hnd : (l₀ :: dedupLits c).Nodup :=
            List.nodup_cons.mpr ⟨hl₀_nin, nodup_dedupLits c⟩
          have heqv : ∀ x ∈ l₀ :: dedupLits c, x ∈ dedupLits (l₀ :: c) := fun x hx =>
            mem_dedupLits.mpr ((List.mem_cons.mp hx).elim
              (fun he => he ▸ List.mem_cons_self)
              fun hx' => List.mem_cons_of_mem _ (mem_dedupLits.mp hx'))
          have h1 := nodup_length_le_of_subset' (l₀ :: dedupLits c) (dedupLits (l₀ :: c)) hnd heqv
          rw [List.length_cons] at h1
          have hw_l₀ := le_trans (prems l₀ hl₀).clauseWidth_le_width (hw'.2 l₀ hl₀)
          dsimp only [clauseWidth] at hw_l₀ ⊢
          omega
        let α₀ := restrictToClause α c
        have hα₀ : ℋ.mem α₀ := ℋ.sub_closed hα (restrictToClause_paSub α c)
        have hcard₀ : paCard α₀ < k := lt_of_le_of_lt (paCard_restrictToClause_le α c) hcw_lt
        obtain ⟨α', hα', hsub', l, hl, hlsat⟩ := ℋ.extend hα₀ hcard₀ cOrig hcOrig
        apply lkMinusTree_not_dyn_sat ℋ hnil (prems l hl) (hw'.2 l hl) α' hα'
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxc
        · exact hlsat
        · have hvmem : x.var ∈ c.map Lit.var := List.mem_map.mpr ⟨x, hxc, rfl⟩
          have hα₀x : α₀ x.var = some x.sign := by
            dsimp only [α₀, restrictToClause, restrictToVars]
            simp only [hvmem, ↓reduceIte]
            exact hall x hxc
          exact hsub' x.var x.sign hα₀x

/-- **Theorem 6.1 (Papamakarios §6):** Whenever `1 ≤ k ∨ [] ∉ cnf`, a CNF formula `cnf` is
`k`-dynamically satisfiable iff every cut-free `LK⁻` refutation of `cnf` has width strictly
greater than `k`. -/
theorem pm23_thm6_1_dyn_sat_iff {n k : Nat} {cnf : CNF n} (hguard : 1 ≤ k ∨ [] ∉ cnf) :
    Nonempty (DynSatisfiable n k cnf) ↔ ∀ π : LKMinusCNFProof cnf, k < π.width := by
  constructor
  · rintro ⟨ℋ⟩ π
    have hnil : [] ∉ cnf := by
      intro hmem
      rcases hguard with hk | hno
      · obtain ⟨α, hα⟩ := ℋ.nonempty
        have he := ℋ.sub_closed hα (emptyAssign_paSub α)
        have hlt : paCard (emptyAssign n) < k := by rw [paCard_emptyAssign]; exact hk
        obtain ⟨_, _, _, l, hl, _⟩ := ℋ.extend he hlt [] hmem
        cases hl
      · exact hno hmem
    by_contra hle
    obtain ⟨t, ht⟩ := lkMinusCNF_exists_tree_width_le π
    obtain ⟨α, hα⟩ := ℋ.nonempty
    exact lkMinusTree_not_dyn_sat ℋ hnil t (le_trans ht (Nat.le_of_not_lt hle)) α hα
      fun _ hx => by cases hx
  · intro hwide
    refine ⟨{
      mem := fun α => paCard α ≤ k ∧
        ∀ t : LKMinusTree cnf (seqOfPartial α), k < t.width
      nonempty := by
        refine ⟨emptyAssign n, by rw [paCard_emptyAssign]; exact Nat.zero_le _, fun t => ?_⟩
        let t₀ : LKMinusTree cnf [] := lkMinusTreeCast (seqOfPartial_emptyAssign n) t
        have hlt := hwide t₀.toLKMinusCNF.1
        have htw : t₀.width = t.width := lkMinusTreeCast_width (seqOfPartial_emptyAssign n) t
        rw [← htw]
        exact lt_of_lt_of_le hlt t₀.toLKMinusCNF.2
      sub_closed := by
        intro α' α ⟨hcard, hα⟩ hsub
        refine ⟨le_trans (paCard_le_of_paSub hsub) hcard, fun t' => ?_⟩
        have hcl : ∀ l ∈ seqOfPartial α', l ∈ seqOfPartial α := fun l hl =>
          (mem_seqOfPartial_iff α l).mpr (hsub l.var l.sign ((mem_seqOfPartial_iff α' l).mp hl))
        let t : LKMinusTree cnf (seqOfPartial α) :=
          .weaken (seqOfPartial α') (seqOfPartial α) hcl t'
        have hlt := hα t
        dsimp only [t, LKMinusTree.width] at hlt
        rw [lt_max_iff] at hlt
        refine hlt.resolve_left ?_
        rw [clauseWidth_seqOfPartial]
        exact Nat.not_lt_of_ge hcard
      extend := by
        intro α ⟨hcard, hα⟩ hlt c hc
        by_contra hno
        push Not at hno
        have hprems : ∀ l ∈ c, ∃ t : LKMinusTree cnf (l :: seqOfPartial α), t.width ≤ k := by
          intro l hl
          cases hlval : α l.var with
          | some b =>
              by_cases hb : b = l.sign
              · subst hb
                exfalso
                exact hno α ⟨hcard, hα⟩ (paSub_refl α) ⟨l, hl, hlval⟩
              · have hbs : b = !l.sign := by
                  have hne := hb
                  cases b <;> cases hs : l.sign <;> rw [hs] at hne <;> first | rfl | exact absurd rfl hne
                have hneg : negLit l ∈ seqOfPartial α :=
                  (mem_seqOfPartial_iff α (negLit l)).mpr (Eq.trans hlval (congrArg some hbs))
                have hsub : ∀ x ∈ [⟨l.var, true⟩, ⟨l.var, false⟩],
                    x ∈ l :: seqOfPartial α := by
                  intro x hx
                  have hx' : x = ⟨l.var, true⟩ ∨ x = ⟨l.var, false⟩ := by
                    simpa [List.mem_cons, List.mem_singleton] using hx
                  rcases l with ⟨v, (_ | _)⟩ <;> rcases hx' with rfl | rfl
                  · exact List.mem_cons_of_mem _ hneg
                  · exact List.mem_cons_self
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ hneg
                let t : LKMinusTree cnf (l :: seqOfPartial α) :=
                  .weaken _ _ hsub (.axiomTaut l.var)
                have hcard_pos : 1 ≤ paCard α := by
                  classical
                  dsimp only [paCard]
                  exact Finset.card_pos.mpr ⟨l.var, by simp [hlval]⟩
                have hkw : 2 ≤ k := by omega
                have hw1 : clauseWidth (l :: seqOfPartial α) ≤ k := by
                  have hcw := clauseWidth_append_le [l] (seqOfPartial α)
                  rw [clauseWidth_singleton, clauseWidth_seqOfPartial] at hcw
                  have hcons : l :: seqOfPartial α = [l] ++ seqOfPartial α := rfl
                  rw [hcons]; omega
                refine ⟨t, ?_⟩
                dsimp only [t, LKMinusTree.width]
                have haw : clauseWidth [⟨l.var, true⟩, ⟨l.var, false⟩] ≤ 2 := by
                  have h := clauseWidth_append_le [⟨l.var, true⟩] [⟨l.var, false⟩]
                  simpa [clauseWidth_singleton] using h
                exact Nat.max_le.mpr ⟨hw1, le_trans haw hkw⟩
          | none =>
              let α' := assignSet α l.var l.sign
              have hcard' : paCard α' ≤ k := le_trans (paCard_assignSet_le α l.var l.sign) hlt
              have hsub' : paSub α α' := paSub_assignSet_of_none l.sign hlval
              have hsat' : paSatisfiesClause α' c := ⟨l, hl, by simp [α', assignSet]⟩
              have hnot_all : ¬ (paCard α' ≤ k ∧
                  ∀ t : LKMinusTree cnf (seqOfPartial α'), k < t.width) :=
                fun hm => hno α' hm hsub' hsat'
              have hnot_gt : ¬ ∀ t : LKMinusTree cnf (seqOfPartial α'), k < t.width := fun hm =>
                hnot_all ⟨hcard', hm⟩
              have hex_t : ∃ t : LKMinusTree cnf (seqOfPartial α'), t.width ≤ k := by
                by_contra hno_t
                apply hnot_gt
                intro t
                exact Nat.lt_of_not_le fun hle => hno_t ⟨t, hle⟩
              obtain ⟨t', ht'⟩ := hex_t
              have hmem_iff : ∀ x, x ∈ seqOfPartial α' ↔ x ∈ l :: seqOfPartial α := by
                intro x
                rw [List.mem_cons, mem_seqOfPartial_iff, mem_seqOfPartial_iff]
                dsimp only [α', assignSet]
                by_cases hxv : x.var = l.var
                · rw [hxv]
                  simp only [↓reduceIte]
                  constructor
                  · intro hsome
                    have heq : l.sign = x.sign := Option.some.inj hsome
                    left
                    rcases x with ⟨vx, sx⟩; rcases l with ⟨vl, sl⟩
                    dsimp only at hxv heq; subst hxv heq; rfl
                  · intro h
                    rcases h with rfl | hbad
                    · rfl
                    · rw [hlval] at hbad; cases hbad
                · simp only [hxv, ↓reduceIte]
                  constructor
                  · intro hx; exact Or.inr hx
                  · intro h
                    rcases h with rfl | hok
                    · exact False.elim (hxv rfl)
                    · exact hok
              have hcw_le : clauseWidth (l :: seqOfPartial α) ≤ k := by
                have hle := clauseWidth_subset_le fun x hx => (hmem_iff x).mpr hx
                exact le_trans hle (le_trans t'.clauseWidth_le_width ht')
              refine ⟨.weaken (seqOfPartial α') (l :: seqOfPartial α)
                (fun x hx => (hmem_iff x).mp hx) t', ?_⟩
              exact Nat.max_le.mpr ⟨hcw_le, ht'⟩
        classical
        let tα : LKMinusTree cnf (seqOfPartial α) :=
          .clauseDisj c (seqOfPartial α) hc fun l hl => Classical.choose (hprems l hl)
        have htαW : tα.width ≤ k := by
          dsimp only [tα, LKMinusTree.width]
          exact (foldl_attach_max_le c (fun l hl => (Classical.choose (hprems l hl)).width)
            (clauseWidth (seqOfPartial α)) k).mpr
            ⟨le_trans (by rw [clauseWidth_seqOfPartial]; exact le_of_lt hlt) (le_refl _),
              fun l hl => Classical.choose_spec (hprems l hl)⟩
        exact False.elim (Nat.not_lt_of_ge htαW (hα tα))
    }⟩

/-- Concrete `k = 0` empty-clause counterexample: for `cnf = [[]]`, `{emptyAssign}` satisfies
`DynSatisfiable n 0 [[]]` vacuously (`|α| < 0` is false), even though `[] ∈ cnf` yields an
`LKMinusCNFProof` of width `0`. -/
theorem pm23_e2_k0_empty_clause_counterexample (n : Nat) :
    Nonempty (DynSatisfiable n 0 ([[]] : CNF n)) ∧
      ∃ π : LKMinusCNFProof ([[]] : CNF n), π.width = 0 := by
  refine ⟨⟨{
    mem := fun α => α = emptyAssign n
    nonempty := ⟨emptyAssign n, rfl⟩
    sub_closed := by
      intro α' α hα hsub
      subst hα
      funext v
      cases h : α' v with
      | none => rfl
      | some b => exact False.elim (by cases hsub v b h)
    extend := fun _ hlt _ _ => False.elim (Nat.not_lt_zero _ hlt)
  }⟩, ?_⟩
  obtain ⟨π, hw, _⟩ := LKMinusCNFProof.trivial_of_nil_mem (cnf := ([[]] : CNF n)) List.mem_cons_self
  exact ⟨π, hw⟩

/-! ## Section 3: Width Sandwich & Guarded Clause-Space Simulation (Theorems 6.2 & 9.1) -/

/-- Lower width sandwich (Papamakarios §6, Eq. (6.1)): whenever `[] ∉ cnf`, any `LK⁻`
refutation `π` gives a general DAG Resolution refutation of width at most
`π.width + cnfWidth cnf - 1`. -/
theorem res_width_sub_cnfWidth_add_one_le_lk_width {n : Nat} {cnf : CNF n}
    (hnil : [] ∉ cnf) (hunsat : cnf.Unsatisfiable) (π : LKMinusCNFProof cnf) :
    ∃ πR : DAGResProof cnf, πR.width + 1 ≤ π.width + cnfWidth cnf := by
  have h2w : 2 ≤ π.width := π.two_le_width_of_nil_not_mem hnil
  have h1F : 1 ≤ cnfWidth cnf := by
    by_contra h0
    have hcw0 : cnfWidth cnf = 0 := by omega
    cases hcnf : cnf with
    | nil =>
        have he := hunsat (fun _ => false)
        rw [hcnf] at he
        cases he
    | cons c cs =>
        have hcW : clauseWidth c = 0 :=
          Nat.le_zero.mp (hcw0 ▸ clauseWidth_le_cnfWidth (hcnf ▸ List.mem_cons_self))
        have hcnil : c = [] := by
          cases c with
          | nil => rfl
          | cons l ls =>
              dsimp only [clauseWidth] at hcW
              have hne : dedupLits (l :: ls) ≠ [] := by
                intro h
                have := (mem_dedupLits (x := l) (l := l :: ls)).mpr List.mem_cons_self
                rw [h] at this; cases this
              have hpos := List.length_pos_of_ne_nil hne
              omega
        exact hnil (hcnf ▸ hcnil ▸ List.mem_cons_self)
  let W := π.width + cnfWidth cnf - 1
  have hcnfW : cnfWidth cnf ≤ W := by dsimp only [W]; omega
  rcases ad_or_dagRes_of_cnfWidth_le hcnfW with hRes | hAD
  · obtain ⟨πR, hπR⟩ := hRes
    exact ⟨πR, by dsimp only [W] at hπR; omega⟩
  · exfalso
    obtain ⟨ℋ⟩ := hAD
    have hdyn : DynSatisfiable n π.width cnf :=
      { mem := fun α => ℋ.mem α ∧ paCard α ≤ π.width
        nonempty := ⟨emptyAssign n, ℋ.empty_mem, by rw [paCard_emptyAssign]; exact Nat.zero_le _⟩
        sub_closed := fun ⟨hm, hc⟩ hsub =>
          ⟨ℋ.sub_closed hm hsub, le_trans (paCard_le_of_paSub hsub) hc⟩
        extend := by
          intro α ⟨hm, hcW⟩ hlt c hc
          have hbound : paCard α + clauseWidth c ≤ W + 1 := by
            have := clauseWidth_le_cnfWidth hc
            dsimp only [W]
            omega
          obtain ⟨l, hl, β, hβm, hsubβ, hcardβ, hlval⟩ := ℋ.extend_satisfies_clause hm hc hbound
          exact ⟨β, ⟨hβm, by omega⟩, hsubβ, ⟨l, hl, hlval⟩⟩ }
    have hgt := (pm23_thm6_1_dyn_sat_iff (Or.inr hnil)).mp ⟨hdyn⟩ π
    exact Nat.lt_irrefl π.width hgt

private def isConsistentList {n : Nat} (S : Clause n) : Prop :=
  ∀ v : Fin n, ¬ (⟨v, true⟩ ∈ S ∧ ⟨v, false⟩ ∈ S)

private def evalOfConsistent {n : Nat} (S : Clause n) (v : Fin n) : Bool :=
  decide (⟨v, true⟩ ∈ S)

private theorem eval_consistent {n : Nat} {S : Clause n} (hc : isConsistentList S) :
    ∀ l ∈ S, l.eval (evalOfConsistent S) = true := by
  intro l hl
  rcases l with ⟨v, (_ | _)⟩
  · dsimp only [Lit.eval, evalOfConsistent]
    have hnin : ⟨v, true⟩ ∉ S := fun ht => hc v ⟨ht, hl⟩
    simp [hnin]
  · dsimp only [Lit.eval, evalOfConsistent]
    simp [hl]

private theorem entails_single_clause_of_consistent {n : Nat} {S c : Clause n}
    (hc : isConsistentList S)
    (hent : ∀ a : Assignment n, (∀ l ∈ S, l.eval a = true) → c.eval a = true) :
    (∃ v : Fin n, ⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c) ∨ ∃ l ∈ S, l ∈ c := by
  by_cases htaut : ∃ v : Fin n, ⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c
  · exact Or.inl htaut
  · by_cases hhit : ∃ l ∈ S, l ∈ c
    · exact Or.inr hhit
    · exfalso
      let a : Assignment n := fun v =>
        if ⟨v, true⟩ ∈ S then true
        else if ⟨v, false⟩ ∈ S then false
        else if ⟨v, true⟩ ∈ c then false
        else true
      have hS : ∀ l ∈ S, l.eval a = true := by
        intro l hl
        rcases l with ⟨v, (_ | _)⟩
        · dsimp only [Lit.eval, a]
          have hnin : ⟨v, true⟩ ∉ S := fun ht => hc v ⟨ht, hl⟩
          simp [hnin, hl]
        · dsimp only [Lit.eval, a]
          simp [hl]
      have hcT : c.eval a = true := hent a hS
      obtain ⟨l, hlc, hlt⟩ := (Clause.eval_eq_true_iff c a).mp hcT
      have hnlS : l ∉ S := fun hlS => hhit ⟨l, hlS, hlc⟩
      rcases l with ⟨v, (_ | _)⟩
      · dsimp only [Lit.eval, a] at hlt
        by_cases h1 : ⟨v, true⟩ ∈ S
        · simp [h1] at hlt
        · by_cases h2 : ⟨v, false⟩ ∈ S
          · exact hnlS h2
          · by_cases h3 : ⟨v, true⟩ ∈ c
            · exact htaut ⟨v, h3, hlc⟩
            · simp [h1, h2, h3] at hlt
      · dsimp only [Lit.eval, a] at hlt
        by_cases h1 : ⟨v, true⟩ ∈ S
        · exact hnlS h1
        · by_cases h2 : ⟨v, false⟩ ∈ S
          · simp [h1, h2] at hlt
          · by_cases h3 : ⟨v, true⟩ ∈ c
            · simp [h1, h2, h3] at hlt
            · exact h3 hlc

private theorem extractSubsetEntailing {n : Nat} {S : Clause n} (hc : isConsistentList S)
    (cfg : List (Clause n))
    (hent : ∀ a : Assignment n, (∀ l ∈ S, l.eval a = true) → ∀ c ∈ cfg, c.eval a = true) :
    ∃ S' : Clause n, (∀ l ∈ S', l ∈ S) ∧ clauseWidth S' ≤ cfgResClauseSpace cfg ∧
      ∀ a : Assignment n, (∀ l ∈ S', l.eval a = true) → ∀ c ∈ cfg, c.eval a = true := by
  classical
  let U := (cfg.map clauseSet).toFinset
  have hU : ∀ (L : List (Finset (Lit n))), (∀ s ∈ L, s ∈ U) →
      ∃ S' : Clause n, (∀ l ∈ S', l ∈ S) ∧ S'.length ≤ L.length ∧
        ∀ a : Assignment n, (∀ l ∈ S', l.eval a = true) →
          ∀ s ∈ L, ∃ c : Clause n, clauseSet c = s ∧ c.eval a = true := by
    intro L
    induction L with
    | nil =>
        intro _
        refine ⟨[], fun _ h => False.elim (by cases h), Nat.le_refl 0,
          fun _ _ _ h => False.elim (by cases h)⟩
    | cons s ts ih =>
        intro hs
        obtain ⟨S₂, hS₂sub, hS₂len, hS₂ent⟩ := ih fun s' hs' => hs s' (List.mem_cons_of_mem _ hs')
        have hsU : s ∈ U := hs s List.mem_cons_self
        rw [List.mem_toFinset, List.mem_map] at hsU
        obtain ⟨c₀, hc₀cfg, hc₀eq⟩ := hsU
        have hc₀ent : ∀ a : Assignment n, (∀ l ∈ S, l.eval a = true) → c₀.eval a = true :=
          fun a hSa => hent a hSa c₀ hc₀cfg
        rcases entails_single_clause_of_consistent hc hc₀ent with ⟨v, hT, hF⟩ | ⟨l, hlS, hlc₀⟩
        · refine ⟨S₂, hS₂sub, Nat.le_trans hS₂len (Nat.le_succ _), fun a hSa s' hs' => ?_⟩
          rcases List.mem_cons.mp hs' with rfl | hts
          · refine ⟨c₀, hc₀eq, (Clause.eval_eq_true_iff c₀ a).mpr ?_⟩
            cases hav : a v with
            | true => exact ⟨⟨v, true⟩, hT, by simp [Lit.eval, hav]⟩
            | false => exact ⟨⟨v, false⟩, hF, by simp [Lit.eval, hav]⟩
          · exact hS₂ent a hSa s' hts
        · refine ⟨l :: S₂, fun x hx => (List.mem_cons.mp hx).elim (fun he => he ▸ hlS) (hS₂sub x),
            by simpa [List.length_cons] using Nat.succ_le_succ hS₂len, fun a hSa s' hs' => ?_⟩
          rcases List.mem_cons.mp hs' with rfl | hts
          · exact ⟨c₀, hc₀eq, (Clause.eval_eq_true_iff c₀ a).mpr ⟨l, hlc₀, hSa l List.mem_cons_self⟩⟩
          · exact hS₂ent a (fun x hx => hSa x (List.mem_cons_of_mem _ hx)) s' hts
  obtain ⟨S', hS'sub, hS'len, hS'ent⟩ := hU U.toList fun s hs => Finset.mem_toList.mp hs
  refine ⟨S', hS'sub, ?_, fun a hSa c hc_cfg => ?_⟩
  · have hlen1 : clauseWidth S' ≤ S'.length := length_dedupLits_le S'
    have hlenU : U.toList.length = cfgResClauseSpace cfg := Finset.length_toList U
    omega
  · have hsU : clauseSet c ∈ U := List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc_cfg, rfl⟩)
    obtain ⟨c₀, hc₀eq, hc₀sat⟩ := hS'ent a hSa (clauseSet c) (Finset.mem_toList.mpr hsU)
    obtain ⟨l, hl₀, hle⟩ := (Clause.eval_eq_true_iff c₀ a).mp hc₀sat
    have hm : l ∈ clauseSet c := hc₀eq ▸ (List.mem_toFinset.mpr hl₀ : l ∈ clauseSet c₀)
    have hlc : l ∈ c := List.mem_toFinset.mp hm
    exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hlc, hle⟩

private theorem cfgResClauseSpace_append_of_mem {n : Nat} (cfg : List (Clause n)) (c : Clause n)
    (hm : clauseSet c ∈ (cfg.map clauseSet).toFinset) :
    cfgResClauseSpace (cfg ++ [c]) = cfgResClauseSpace cfg := by
  dsimp only [cfgResClauseSpace]
  have heq : ((cfg ++ [c]).map clauseSet).toFinset = (cfg.map clauseSet).toFinset := by
    ext s
    simp only [List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, Finset.union_empty, Finset.mem_union,
      Finset.mem_insert, Finset.notMem_empty, or_false]
    exact ⟨fun h => h.elim id (fun he => he ▸ hm), Or.inl⟩
  rw [heq]

private theorem cfgResClauseSpace_append_succ_of_not_mem {n : Nat} (cfg : List (Clause n))
    (c : Clause n) (hm : clauseSet c ∉ (cfg.map clauseSet).toFinset) :
    cfgResClauseSpace (cfg ++ [c]) = cfgResClauseSpace cfg + 1 := by
  dsimp only [cfgResClauseSpace]
  have heq : ((cfg ++ [c]).map clauseSet).toFinset =
      insert (clauseSet c) (cfg.map clauseSet).toFinset := by
    ext s
    simp [List.map_append, List.toFinset_append]
  rw [heq, Finset.card_insert_of_notMem hm]

private theorem lkMinus_of_inconsistent {n : Nat} {cnf : CNF n} {S : Clause n} {s : Nat}
    (hSW : clauseWidth S ≤ s) (hcon : ¬ isConsistentList S) :
    ∃ t : LKMinusTree cnf S, t.width ≤ s := by
  dsimp only [isConsistentList] at hcon
  push Not at hcon
  obtain ⟨v, hT, hF⟩ := hcon
  let t : LKMinusTree cnf S := .weaken [⟨v, true⟩, ⟨v, false⟩] S (fun x hx =>
    (List.mem_cons.mp hx).elim (fun he => he ▸ hT)
      fun hx' => (List.mem_singleton.mp hx') ▸ hF) (.axiomTaut v)
  have haw : clauseWidth [⟨v, true⟩, ⟨v, false⟩] ≤ clauseWidth S :=
    clauseWidth_subset_le fun x hx =>
      (List.mem_cons.mp hx).elim (fun he => he ▸ hT)
        fun hx' => (List.mem_singleton.mp hx') ▸ hF
  exact ⟨t, by dsimp only [t, LKMinusTree.width]; exact Nat.max_le.mpr ⟨hSW, le_trans haw hSW⟩⟩

private theorem der_of_resSpace_bounded {n : Nat} {cnf : CNF n} (s : Nat) :
    ∀ (ss : List (ResSpaceStep n)) (cfg : List (Clause n)),
      resSpaceValid cnf cfg ss = true →
      [] ∈ resSpaceRun cfg ss →
      (∀ m ∈ resSpaceTrace cfg ss, cfgResClauseSpace m ≤ s) →
      ∀ (S : Clause n), clauseWidth S ≤ cfgResClauseSpace cfg →
        (∀ a : Assignment n, (∀ l ∈ S, l.eval a = true) → ∀ c ∈ cfg, c.eval a = true) →
        ∃ t : LKMinusTree cnf S, t.width ≤ s
  | [], cfg, _, hnil, htrace, S, hSW, hent => by
      classical
      have hcfgS : cfgResClauseSpace cfg ≤ s := htrace cfg List.mem_cons_self
      by_cases hcon : isConsistentList S
      · exfalso
        have hfalse := hent (evalOfConsistent S) (eval_consistent hcon) [] hnil
        cases hfalse
      · exact lkMinus_of_inconsistent (le_trans hSW hcfgS) hcon
  | st :: ss, cfg, hval, hnil, htrace, S, hSW, hent => by
      classical
      have hcfgS : cfgResClauseSpace cfg ≤ s := htrace cfg List.mem_cons_self
      by_cases hcon : isConsistentList S
      · simp only [resSpaceValid, Bool.and_eq_true] at hval
        simp only [resSpaceRun] at hnil
        have htrace_tail : ∀ m ∈ resSpaceTrace (st.next cfg) ss, cfgResClauseSpace m ≤ s :=
          fun m hm => htrace m (List.mem_cons_of_mem _ hm)
        cases st with
        | axiomClause C =>
            have hC : C ∈ cnf := of_decide_eq_true hval.1
            by_cases hCmem : clauseSet C ∈ (cfg.map clauseSet).toFinset
            · have hsp : cfgResClauseSpace (cfg ++ [C]) = cfgResClauseSpace cfg :=
                cfgResClauseSpace_append_of_mem cfg C hCmem
              have hSW' : clauseWidth S ≤ cfgResClauseSpace (cfg ++ [C]) := hsp ▸ hSW
              have hent' : ∀ a, (∀ l ∈ S, l.eval a = true) → ∀ c ∈ cfg ++ [C], c.eval a = true := by
                intro a hSa c hc
                rcases List.mem_append.mp hc with h1 | h2
                · exact hent a hSa c h1
                · rw [List.mem_singleton] at h2; rw [h2]
                  rw [List.mem_toFinset, List.mem_map] at hCmem
                  obtain ⟨c₀, hc₀cfg, hc₀eq⟩ := hCmem
                  obtain ⟨l, hl₀, hlt⟩ := (Clause.eval_eq_true_iff c₀ a).mp (hent a hSa c₀ hc₀cfg)
                  have hm : l ∈ clauseSet C :=
                    hc₀eq ▸ (List.mem_toFinset.mpr hl₀ : l ∈ clauseSet c₀)
                  have hlc : l ∈ C := List.mem_toFinset.mp hm
                  exact (Clause.eval_eq_true_iff C a).mpr ⟨l, hlc, hlt⟩
              exact der_of_resSpace_bounded s ss (cfg ++ [C]) hval.2 hnil htrace_tail S hSW' hent'
            · have hsp : cfgResClauseSpace (cfg ++ [C]) = cfgResClauseSpace cfg + 1 :=
                cfgResClauseSpace_append_succ_of_not_mem cfg C hCmem
              have hprems : ∀ l ∈ C, ∃ t : LKMinusTree cnf (l :: S), t.width ≤ s := fun l hl => by
                have hSW' : clauseWidth (l :: S) ≤ cfgResClauseSpace (cfg ++ [C]) := by
                  have h := clauseWidth_append_le [l] S
                  rw [clauseWidth_singleton] at h
                  have hcons : l :: S = [l] ++ S := rfl
                  rw [hcons, hsp]; omega
                have hent' : ∀ a, (∀ x ∈ l :: S, x.eval a = true) →
                    ∀ c ∈ cfg ++ [C], c.eval a = true := by
                  intro a hSa c hc
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hent a (fun x hx => hSa x (List.mem_cons_of_mem _ hx)) c h1
                  · rw [List.mem_singleton] at h2; rw [h2]
                    exact (Clause.eval_eq_true_iff C a).mpr ⟨l, hl, hSa l List.mem_cons_self⟩
                exact der_of_resSpace_bounded s ss (cfg ++ [C]) hval.2 hnil htrace_tail (l :: S) hSW' hent'
              let t := LKMinusTree.clauseDisj C S hC fun l hl => Classical.choose (hprems l hl)
              refine ⟨t, ?_⟩
              dsimp only [t, LKMinusTree.width]
              exact (foldl_attach_max_le C (fun l hl => (Classical.choose (hprems l hl)).width)
                (clauseWidth S) s).mpr
                ⟨le_trans hSW hcfgS, fun l hl => Classical.choose_spec (hprems l hl)⟩
        | weaken idx C =>
            have hsp : cfgResClauseSpace cfg ≤ cfgResClauseSpace (cfg ++ [C]) :=
              cfgResClauseSpace_le_of_subset fun c hc => List.mem_append_left _ hc
            have hent' : ∀ a, (∀ l ∈ S, l.eval a = true) → ∀ c ∈ cfg ++ [C], c.eval a = true := by
              intro a hSa c hc
              rcases List.mem_append.mp hc with h1 | h2
              · exact hent a hSa c h1
              · rw [List.mem_singleton] at h2; rw [h2]
                dsimp only [ResSpaceStep.isValid] at hval
                rcases hget : cfg[idx]? with _ | c₀
                · rw [hget] at hval; cases hval.1
                · rw [hget] at hval
                  obtain ⟨l, hl₀, hlt⟩ := (Clause.eval_eq_true_iff c₀ a).mp
                    (hent a hSa c₀ (List.mem_of_getElem? hget))
                  have hlc := of_decide_eq_true (List.all_eq_true.mp hval.1 l hl₀)
                  exact (Clause.eval_eq_true_iff C a).mpr ⟨l, hlc, hlt⟩
            exact der_of_resSpace_bounded s ss (cfg ++ [C]) hval.2 hnil htrace_tail S
              (le_trans hSW hsp) hent'
        | resolve v iL iR C =>
            have hsp : cfgResClauseSpace cfg ≤ cfgResClauseSpace (cfg ++ [C]) :=
              cfgResClauseSpace_le_of_subset fun c hc => List.mem_append_left _ hc
            have hent' : ∀ a, (∀ l ∈ S, l.eval a = true) → ∀ c ∈ cfg ++ [C], c.eval a = true := by
              intro a hSa c hc
              rcases List.mem_append.mp hc with h1 | h2
              · exact hent a hSa c h1
              · rw [List.mem_singleton] at h2; rw [h2]
                dsimp only [ResSpaceStep.isValid] at hval
                rcases hL : cfg[iL]? with _ | cL
                · rw [hL] at hval; cases hval.1
                · rcases hR : cfg[iR]? with _ | cR
                  · rw [hL, hR] at hval; cases hval.1
                  · rw [hL, hR] at hval
                    have hval1 := hval.1
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hval1
                    have hLsat := hent a hSa cL (List.mem_of_getElem? hL)
                    have hRsat := hent a hSa cR (List.mem_of_getElem? hR)
                    cases hav : a v with
                    | false =>
                        obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff cL a).mp hLsat
                        have hne : lt ≠ ⟨v, true⟩ := fun he => by
                          subst he; simp [Lit.eval, hav] at hlev
                        have hmem := (hval1.1.2 lt hlt).resolve_left hne
                        exact (Clause.eval_eq_true_iff C a).mpr ⟨lt, hmem, hlev⟩
                    | true =>
                        obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff cR a).mp hRsat
                        have hne : lt ≠ ⟨v, false⟩ := fun he => by
                          subst he; simp [Lit.eval, hav] at hlev
                        have hmem := (hval1.2 lt hlt).resolve_left hne
                        exact (Clause.eval_eq_true_iff C a).mpr ⟨lt, hmem, hlev⟩
            exact der_of_resSpace_bounded s ss (cfg ++ [C]) hval.2 hnil htrace_tail S
              (le_trans hSW hsp) hent'
        | erase keep =>
            let cfg' := keep.map fun i => cfg.getD i []
            have hk_lt : ∀ i ∈ keep, i < cfg.length := by
              have hval1 := hval.1
              simp only [ResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
                decide_eq_true_eq] at hval1
              exact hval1.2
            have hent_cfg' : ∀ a, (∀ l ∈ S, l.eval a = true) → ∀ c ∈ cfg', c.eval a = true :=
              fun a hSa c hc => hent a hSa c (mem_map_getD_of_lt hk_lt hc)
            obtain ⟨S', hS'sub, hS'W, hS'ent⟩ := extractSubsetEntailing hcon cfg' hent_cfg'
            obtain ⟨t', ht'W⟩ := der_of_resSpace_bounded s ss cfg' hval.2 hnil htrace_tail S' hS'W hS'ent
            exact ⟨.weaken S' S hS'sub t',
              by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨le_trans hSW hcfgS, ht'W⟩⟩
      · exact lkMinus_of_inconsistent (le_trans hSW hcfgS) hcon

/-- **Theorem 9.1 (Guarded `CSpace → W_{LK⁻}`):** Every configurational Resolution refutation `π`
can be constructively transformed into an `LK⁻` refutation of width at most `resClauseSpace π`. -/
theorem pm23_thm9_1_cspace_ge_lk_width {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    ∃ πLK : LKMinusCNFProof cnf, πLK.width ≤ resClauseSpace π := by
  obtain ⟨t, htw⟩ := der_of_resSpace_bounded (resClauseSpace π) π.steps [] π.valid π.derives_nil
    (fun _ hm => cfgResClauseSpace_le_resClauseSpace π hm) [] (Nat.zero_le _)
    (fun _ _ _ hc => by cases hc)
  exact ⟨t.toLKMinusCNF.1, le_trans t.toLKMinusCNF.2 htw⟩

/-- **Corollary (Theorem 6.2):** If `cnf` is `k`-dynamically satisfiable (with `1 ≤ k ∨ [] ∉ cnf`),
every configurational Resolution refutation requires clause space at least `k + 1` (hence `≥ k`). -/
theorem pm23_thm6_2_dyn_sat_cspace_lb {n k : Nat} {cnf : CNF n}
    (hguard : 1 ≤ k ∨ [] ∉ cnf) (hdyn : Nonempty (DynSatisfiable n k cnf))
    (π : ResSpaceProof cnf) :
    k + 1 ≤ resClauseSpace π ∧ k ≤ resClauseSpace π := by
  obtain ⟨πLK, hle⟩ := pm23_thm9_1_cspace_ge_lk_width π
  have hgt := (pm23_thm6_1_dyn_sat_iff hguard).mp hdyn πLK
  exact ⟨by omega, by omega⟩

/-- Concrete witness for the unguarded clause-redownload overflow bug in Theorem 9.1:
if memory `M = {[x₀], [x₁]}` (`|M| = 2`), downloading a fresh clause increases `|M|` to `3`,
whereas redownloading an already-present clause `[x₀]` without the `C ∈ M_{i-1}` guard leaves
`|M| = 2` while producing an unguarded child `S ∪ {x₀}` of size `3 > 2`. -/
theorem pm23_e5_redownload_counterexample :
    let x₀ : Lit 2 := ⟨0, true⟩
    let x₁ : Lit 2 := ⟨1, true⟩
    let C : Clause 2 := [x₀]
    let M : List (Clause 2) := [[x₀], [x₁]]
    let S : Clause 2 := [negLit x₀, negLit x₁]
    cfgResClauseSpace M = 2 ∧
      cfgResClauseSpace (M ++ [C]) = 2 ∧
      clauseWidth S = 2 ∧
      clauseWidth (x₀ :: S) = 3 := by
  decide

end PNP.PM23CutFreeSequentWidthAndDynSatCore

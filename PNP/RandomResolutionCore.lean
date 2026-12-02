/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionWidthSize
import PNP.DAGResolutionVerifier
import PNP.MerlinArthurProofSystemsAndCollapse

/-!
# Random Resolution (`RandRes`) Core: Soundness, Amplification, and `MA`/`AM` Bridges

This module formalizes the Pudlák–Thapen (*Computational Complexity* 2019; originally Buss,
Kołodziejczyk, and Thapen, *JSL* 2014) **Random Resolution (`RandRes`)** proof system over
`PNP.DAGResolutionWidthSize.DAGResProof`.

## Main Components

1. **Random Resolution Distributions (`RandResProof F S w errNum errDen`):**
   A finite uniform sample space `Fin numOutcomes` (`0 < numOutcomes`) assigning to each outcome
   `ω` an auxiliary CNF `aux ω : CNF n` and a valid general `DAGResProof (F ++ aux ω)` of size
   `≤ S` and width `≤ w`, subject to the universal soundness-error bound: for **every** truth
   assignment `a : Assignment n`, the fraction of outcomes `ω` on which `a` falsifies `aux ω`
   is at most `errNum / errDen` (stated in exact `Nat` cross-multiplication form).
2. **Exact Soundness (`randRes_sound`, `randRes_sound_unSatWord`):**
   Whenever `errNum < errDen`, the existence of a `RandResProof F S w errNum errDen` implies
   `F.Unsatisfiable` and `unSatWord (encodeFormula F.toFormula) = true`.
3. **Monotonicity & Auxiliary Clause Trimming (`randRes_mono_bounds`, `randRes_mono_cnf`,
   `randRes_trim_aux`):**
   Relaxing bounds, extending `F`, and pruning every `aux ω` to the clauses actually invoked as
   `axiomClause` steps in `proof ω` (so `cnfWidth (aux' ω) ≤ w` and `(aux' ω).length ≤ S`
   without increasing falsification probability).
4. **Deterministic Embeddings (`dagRes_le_randRes`, `treeRes_le_randRes`):**
   General `DAGRes` embeds as the error-`0`, single-outcome special case (`errNum = 0, errDen = 1`),
   and `TreeRes` embeds width-preservingly through `treeRes_embeds_in_dagRes`.
5. **Independent Probability Amplification (`randRes_amplify_two`, `randRes_amplify_pow`,
   `randRes_amplify_singleClause_pow`):**
   Combining two independent distributions over `Fin (m₁ * m₂)` via clause-wise disjunction
   `{ c ++ d | c ∈ aux₁ ω₁, d ∈ aux₂ ω₂ }` multiplies the soundness error `(p₁ * p₂) / (q₁ * q₂)`
   with additive width `w₁ + w₂`. Iterating `t ≥ 1` times shrinks error from `ε` to `ε ^ t` with
   linear width `t * w` (and linear size `≤ 2 * t * S` when each `aux ω` has at most one clause).
6. **Merlin–Arthur / Arthur–Merlin Bridges (`dagRes_to_maProofSystem`, `randRes_to_maProof`,
   `polySampledRandRes_to_amProofSystem`):**
   Embeds deterministic `DAGRes` into `MAProofSystem coSatWord`, certifies `100%` completeness and
   `≤ 1/3` soundness of `checkDAGResProof`-verified `RandRes` protocols over `wordsOfLen rLen`,
   and compiles any `CorePolyTimeFn`-samplable error-`≤ 1/3` `RandRes` family into an
   `AMProofSystem unSatWord` (connecting polynomial-size samplable `RandRes` directly to the
   Boppana–Håstad–Zachos Polynomial Hierarchy collapse).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomResolutionCore

open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.DAGResolutionVerifier
open PNP.MerlinArthurProofSystems
open PNP.BinaryMachine
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge
  (inBM_P_iff_satInP inBM_P_iff_corePolyTimeFn_singleton)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.SecondOrderPHHierarchy (InBM_SigmaP InBM_PiP InBM_PH)

/-! ## Section 1: Basic List & CNF Evaluation Helpers -/

/-- Filtering with a weaker predicate never decreases list length. -/
theorem filter_length_le_of_imp {α : Type} (xs : List α) {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      cases hp : p x <;> cases hq : q x <;> simp [hp, hq]
      · exact ih'
      · exact Nat.le_trans ih' (Nat.le_succ _)
      · exact False.elim (by
          have := h x List.mem_cons_self hp
          rw [hq] at this; cases this)
      · exact ih'

/-- If `p x = true` for every `x ∈ xs`, then `xs.filter p = xs`. -/
theorem filter_eq_self_of_all {α : Type} (xs : List α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      simp [hx, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Evaluating a concatenated clause `c₁ ++ c₂` is the Boolean OR of `c₁.eval a` and `c₂.eval a`. -/
theorem clause_eval_append {n : Nat} (c₁ c₂ : Clause n) (a : Assignment n) :
    Clause.eval (c₁ ++ c₂) a = (Clause.eval c₁ a || Clause.eval c₂ a) := by
  simp only [Clause.eval, List.any_append]

/-- Evaluating a concatenated CNF `F ++ G` is the Boolean AND of `F.eval a` and `G.eval a`. -/
theorem cnf_eval_append {n : Nat} (F G : CNF n) (a : Assignment n) :
    CNF.eval (F ++ G) a = (CNF.eval F a && CNF.eval G a) := by
  simp only [CNF.eval, List.all_append]

/-- If `F ⊆ G` as clause sets and `G` is satisfied by `a`, then `F` is satisfied by `a`. -/
theorem cnf_eval_mono {n : Nat} {F G : CNF n} (hsub : ∀ c ∈ F, c ∈ G) (a : Assignment n)
    (hG : CNF.eval G a = true) : CNF.eval F a = true :=
  (CNF.eval_eq_true_iff F a).mpr fun c hc => (CNF.eval_eq_true_iff G a).mp hG c (hsub c hc)

/-- Contrapositive of `cnf_eval_mono`: falsifying a sub-CNF implies falsifying the super-CNF. -/
theorem cnf_eval_false_mono {n : Nat} {F G : CNF n} (hsub : ∀ c ∈ F, c ∈ G) (a : Assignment n)
    (hF : CNF.eval F a = false) : CNF.eval G a = false := by
  cases hG : CNF.eval G a with
  | false => rfl
  | true =>
      have hFt := cnf_eval_mono hsub a hG
      rw [hFt] at hF
      cases hF

/-- `dagStepsValid` is monotone in the axiom CNF. -/
theorem dagStepsValid_mono {n : Nat} {F G : CNF n} (hsub : ∀ c ∈ F, c ∈ G) :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid F prev steps = true → dagStepsValid G prev steps = true
  | [], _, _ => rfl
  | s :: ss, prev, h => by
      simp only [dagStepsValid, Bool.and_eq_true] at h ⊢
      refine ⟨?_, dagStepsValid_mono hsub ss (prev ++ [s.clause]) h.2⟩
      cases s with
      | axiomClause c =>
          simp only [DAGResStep.isValid, decide_eq_true_eq] at h ⊢
          exact hsub c h.1
      | weaken idx c => exact h.1
      | resolve v iL iR c => exact h.1

/-- Lifting a `DAGResProof` along clause-set inclusion `F ⊆ G` preserves steps, size, and width. -/
def dagResProof_mono {n : Nat} {F G : CNF n} (hsub : ∀ c ∈ F, c ∈ G) (π : DAGResProof F) :
    DAGResProof G where
  steps := π.steps
  valid := dagStepsValid_mono hsub π.steps [] π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- `dagResProof_mono` preserves proof size. -/
theorem dagResProof_mono_size {n : Nat} {F G : CNF n} (hsub : ∀ c ∈ F, c ∈ G) (π : DAGResProof F) :
    (dagResProof_mono hsub π).size = π.size := rfl

/-- `dagResProof_mono` preserves proof width. -/
theorem dagResProof_mono_width {n : Nat} {F G : CNF n} (hsub : ∀ c ∈ F, c ∈ G) (π : DAGResProof F) :
    (dagResProof_mono hsub π).width = π.width := rfl

/-- `cnfWidth` of an appended CNF `F ++ G` is at most `max (cnfWidth F) (cnfWidth G)`. -/
theorem cnfWidth_append_le {n : Nat} (F G : CNF n) :
    cnfWidth (F ++ G) ≤ max (cnfWidth F) (cnfWidth G) := by
  apply cnfWidth_le_of_all
  intro c hc
  rcases List.mem_append.mp hc with hF | hG
  · exact Nat.le_trans (clauseWidth_le_cnfWidth hF) (Nat.le_max_left _ _)
  · exact Nat.le_trans (clauseWidth_le_cnfWidth hG) (Nat.le_max_right _ _)

/-! ## Section 2: Pudlák–Thapen Random Resolution (`RandResProof`) & Exact Soundness -/

/-- **Random Resolution Refutation (`RandResProof F S w errNum errDen`):**
Following Pudlák and Thapen (*Computational Complexity* 2019), a finite uniform distribution over
`numOutcomes > 0` pairs `(aux ω, proof ω)` where each `proof ω` is a general `DAGResProof` of
`F ++ aux ω` with size `≤ S` and width `≤ w`, and for **every** truth assignment
`a : Assignment n`, the fraction of outcomes `ω` on which `a` falsifies `aux ω` is at most
`errNum / errDen` (expressed without division as `count * errDen ≤ errNum * numOutcomes`). -/
structure RandResProof {n : Nat} (F : CNF n) (S w errNum errDen : Nat) where
  -- Number of equally weighted outcomes in the finite sample space `Ω = Fin numOutcomes`.
  numOutcomes : Nat
  -- Sample space is nonempty.
  numOutcomes_pos : 0 < numOutcomes
  -- Auxiliary random CNF clauses added at outcome `ω`.
  aux : Fin numOutcomes → CNF n
  -- Deterministic general `DAGRes` refutation of `F ++ aux ω` at outcome `ω`.
  proof : ∀ ω : Fin numOutcomes, DAGResProof (F ++ aux ω)
  -- Uniform proof-size bound across all outcomes.
  size_le : ∀ ω : Fin numOutcomes, (proof ω).size ≤ S
  -- Uniform proof-width bound across all outcomes.
  width_le : ∀ ω : Fin numOutcomes, (proof ω).width ≤ w
  -- Positive denominator for the rational soundness-error bound `errNum / errDen`.
  errDen_pos : 0 < errDen
  -- Universal soundness-error bound: every assignment `a` falsifies `aux ω` on at most
  -- `errNum / errDen` of outcomes `ω`.
  err_bound : ∀ a : Assignment n,
    ((List.finRange numOutcomes).filter fun ω => !CNF.eval (aux ω) a).length * errDen ≤
      errNum * numOutcomes

/-- Auxiliary clause-width bound predicate on a `RandResProof`. -/
def RandResProof.AuxWidthLe {n : Nat} {F : CNF n} {S w errNum errDen : Nat}
    (π : RandResProof F S w errNum errDen) (wAux : Nat) : Prop :=
  ∀ ω : Fin π.numOutcomes, cnfWidth (π.aux ω) ≤ wAux

/-- Auxiliary clause-count bound predicate on a `RandResProof`. -/
def RandResProof.AuxLenLe {n : Nat} {F : CNF n} {S w errNum errDen : Nat}
    (π : RandResProof F S w errNum errDen) (kAux : Nat) : Prop :=
  ∀ ω : Fin π.numOutcomes, (π.aux ω).length ≤ kAux

/-- **Exact Soundness of Random Resolution (`randRes_sound`):**
If `errNum < errDen` (error strictly less than `1`), then any `RandResProof F S w errNum errDen`
guarantees that `F` is unsatisfiable. -/
theorem randRes_sound {n : Nat} {F : CNF n} {S w errNum errDen : Nat}
    (π : RandResProof F S w errNum errDen) (herr : errNum < errDen) :
    F.Unsatisfiable := by
  intro a
  cases hFa : CNF.eval F a with
  | false => rfl
  | true =>
      exfalso
      have hall : ∀ ω ∈ List.finRange π.numOutcomes, (!CNF.eval (π.aux ω) a) = true := by
        intro ω _
        have hunsat := dagRes_sound (π.proof ω) a
        rw [cnf_eval_append, hFa, Bool.true_and] at hunsat
        rw [hunsat]
        rfl
      have hfilt : ((List.finRange π.numOutcomes).filter fun ω => !CNF.eval (π.aux ω) a) =
          List.finRange π.numOutcomes :=
        filter_eq_self_of_all _ _ hall
      have hb := π.err_bound a
      rw [hfilt, List.length_finRange] at hb
      have hlt : errNum * π.numOutcomes < errDen * π.numOutcomes :=
        Nat.mul_lt_mul_of_pos_right herr π.numOutcomes_pos
      rw [Nat.mul_comm π.numOutcomes errDen] at hb
      omega

/-- Word-level soundness of Random Resolution into `OptimalProofSystems.unSatWord`. -/
theorem randRes_sound_unSatWord {n : Nat} {F : CNF n} {S w errNum errDen : Nat}
    (π : RandResProof F S w errNum errDen) (herr : errNum < errDen) :
    OptimalProofSystems.unSatWord (encodeFormula F.toFormula) = true :=
  (CNF.unsat_iff_unSatWord F).mp (randRes_sound π herr)

/-- Relaxing size, width, or error parameters (`errNum / errDen ≤ errNum' / errDen'`) preserves
`RandResProof`. -/
def randRes_mono_bounds {n : Nat} {F : CNF n} {S w S' w' errNum errDen errNum' errDen' : Nat}
    (π : RandResProof F S w errNum errDen)
    (hS : S ≤ S') (hw : w ≤ w') (hden' : 0 < errDen')
    (herr : errNum * errDen' ≤ errNum' * errDen) :
    RandResProof F S' w' errNum' errDen' where
  numOutcomes := π.numOutcomes
  numOutcomes_pos := π.numOutcomes_pos
  aux := π.aux
  proof := π.proof
  size_le := fun ω => Nat.le_trans (π.size_le ω) hS
  width_le := fun ω => Nat.le_trans (π.width_le ω) hw
  errDen_pos := hden'
  err_bound := fun a => by
    set k := ((List.finRange π.numOutcomes).filter fun ω => !CNF.eval (π.aux ω) a).length
    have h1 : k * errDen ≤ errNum * π.numOutcomes := π.err_bound a
    have h2 : (k * errDen') * errDen ≤ (errNum' * π.numOutcomes) * errDen := by
      calc (k * errDen') * errDen
          = (k * errDen) * errDen' := by ac_rfl
        _ ≤ (errNum * π.numOutcomes) * errDen' := Nat.mul_le_mul_right errDen' h1
        _ = (errNum * errDen') * π.numOutcomes := by ac_rfl
        _ ≤ (errNum' * errDen) * π.numOutcomes := Nat.mul_le_mul_right π.numOutcomes herr
        _ = (errNum' * π.numOutcomes) * errDen := by ac_rfl
    exact Nat.le_of_mul_le_mul_right h2 π.errDen_pos

/-- Lifting a `RandResProof` along clause-set inclusion `F ⊆ G`. -/
def randRes_mono_cnf {n : Nat} {F G : CNF n} {S w errNum errDen : Nat}
    (hsub : ∀ c ∈ F, c ∈ G) (π : RandResProof F S w errNum errDen) :
    RandResProof G S w errNum errDen where
  numOutcomes := π.numOutcomes
  numOutcomes_pos := π.numOutcomes_pos
  aux := π.aux
  proof := fun ω =>
    dagResProof_mono (fun c hc => by
      rcases List.mem_append.mp hc with hF | hA
      · exact List.mem_append_left _ (hsub c hF)
      · exact List.mem_append_right _ hA) (π.proof ω)
  size_le := π.size_le
  width_le := π.width_le
  errDen_pos := π.errDen_pos
  err_bound := π.err_bound

/-! ## Section 3: Auxiliary Clause Trimming & Deterministic Resolution Embeddings -/

/-- Extract the clauses invoked via `DAGResStep.axiomClause` in a step sequence. -/
def usedAxiomClauses {n : Nat} : List (DAGResStep n) → CNF n
  | [] => []
  | .axiomClause c :: ss => c :: usedAxiomClauses ss
  | _ :: ss => usedAxiomClauses ss

/-- Every clause in `usedAxiomClauses steps` is the clause of some step in `steps`. -/
theorem mem_usedAxiomClauses_imp_step {n : Nat} :
    ∀ {steps : List (DAGResStep n)} {c : Clause n},
      c ∈ usedAxiomClauses steps → DAGResStep.axiomClause c ∈ steps
  | [], _, hc => by cases hc
  | .axiomClause d :: ss, c, hc => by
      dsimp only [usedAxiomClauses] at hc
      rcases List.mem_cons.mp hc with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_usedAxiomClauses_imp_step htail)
  | .weaken _ _ :: ss, c, hc =>
      List.mem_cons_of_mem _ (mem_usedAxiomClauses_imp_step hc)
  | .resolve _ _ _ _ :: ss, c, hc =>
      List.mem_cons_of_mem _ (mem_usedAxiomClauses_imp_step hc)

/-- Conversely, every `axiomClause c` step contributes `c` to `usedAxiomClauses steps`. -/
theorem axiomStep_mem_usedAxiomClauses {n : Nat} :
    ∀ {steps : List (DAGResStep n)} {c : Clause n},
      DAGResStep.axiomClause c ∈ steps → c ∈ usedAxiomClauses steps
  | [], _, h => by cases h
  | .axiomClause d :: ss, c, h => by
      dsimp only [usedAxiomClauses]
      rcases List.mem_cons.mp h with heq | htail
      · cases heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (axiomStep_mem_usedAxiomClauses htail)
  | .weaken _ _ :: ss, c, h => by
      dsimp only [usedAxiomClauses]
      rcases List.mem_cons.mp h with heq | htail
      · cases heq
      · exact axiomStep_mem_usedAxiomClauses htail
  | .resolve _ _ _ _ :: ss, c, h => by
      dsimp only [usedAxiomClauses]
      rcases List.mem_cons.mp h with heq | htail
      · cases heq
      · exact axiomStep_mem_usedAxiomClauses htail

/-- The number of used axiom clauses never exceeds the number of steps. -/
theorem usedAxiomClauses_length_le {n : Nat} :
    ∀ (steps : List (DAGResStep n)), (usedAxiomClauses steps).length ≤ steps.length
  | [] => Nat.le_refl 0
  | .axiomClause _ :: ss => Nat.succ_le_succ (usedAxiomClauses_length_le ss)
  | .weaken _ _ :: ss => Nat.le_trans (usedAxiomClauses_length_le ss) (Nat.le_succ _)
  | .resolve _ _ _ _ :: ss => Nat.le_trans (usedAxiomClauses_length_le ss) (Nat.le_succ _)

/-- Validity of `steps` relative to `F ++ A` restricts cleanly to `F ++ (A ∩ usedAxiomClauses steps)`. -/
private theorem dagStepsValid_trim_aux {n : Nat} {F A : CNF n} :
    ∀ (allSteps steps : List (DAGResStep n)) (prev : List (Clause n)),
      (∀ s ∈ steps, s ∈ allSteps) →
      dagStepsValid (F ++ A) prev steps = true →
      dagStepsValid (F ++ A.filter (fun c => memBool c (usedAxiomClauses allSteps))) prev steps = true
  | _, [], _, _, _ => rfl
  | allSteps, s :: ss, prev, hsub, hval => by
      simp only [dagStepsValid, Bool.and_eq_true] at hval ⊢
      refine ⟨?_, dagStepsValid_trim_aux allSteps ss (prev ++ [s.clause])
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hval.2⟩
      cases s with
      | axiomClause c =>
          simp only [DAGResStep.isValid, decide_eq_true_eq] at hval ⊢
          rcases List.mem_append.mp hval.1 with hF | hA
          · exact List.mem_append_left _ hF
          · refine List.mem_append_right _ (List.mem_filter.mpr ⟨hA, ?_⟩)
            have hmem : c ∈ usedAxiomClauses allSteps :=
              axiomStep_mem_usedAxiomClauses (hsub _ List.mem_cons_self)
            dsimp only [memBool]
            exact List.any_eq_true.mpr ⟨c, hmem, decide_eq_true rfl⟩
      | weaken idx c => exact hval.1
      | resolve v iL iR c => exact hval.1

/-- **Auxiliary Clause Trimming (`randRes_trim_aux`):**
Every `RandResProof F S w errNum errDen` can be trimmed without changing `numOutcomes`, `S`, `w`,
or `(errNum, errDen)` so that every auxiliary clause actually appears in the corresponding
refutation (hence `cnfWidth (aux' ω) ≤ w` and `(aux' ω).length ≤ S` for every outcome `ω`). -/
theorem randRes_trim_aux {n : Nat} {F : CNF n} {S w errNum errDen : Nat}
    (π : RandResProof F S w errNum errDen) :
    ∃ π' : RandResProof F S w errNum errDen,
      π'.numOutcomes = π.numOutcomes ∧
      π'.AuxWidthLe w ∧
      π'.AuxLenLe S := by
  let aux' : Fin π.numOutcomes → CNF n := fun ω =>
    (usedAxiomClauses (π.proof ω).steps).filter (fun c => memBool c (π.aux ω))
  have hsub_aux : ∀ ω c, c ∈ aux' ω → c ∈ π.aux ω := by
    intro ω c hc
    have hf := (List.mem_filter.mp hc).2
    obtain ⟨d, hd, heq⟩ := List.any_eq_true.mp hf
    rw [of_decide_eq_true heq]
    exact hd
  have hstep_aux : ∀ ω c, c ∈ aux' ω → DAGResStep.axiomClause c ∈ (π.proof ω).steps := by
    intro ω c hc
    exact mem_usedAxiomClauses_imp_step (List.mem_filter.mp hc).1
  have hval' : ∀ ω, dagStepsValid (F ++ aux' ω) [] (π.proof ω).steps = true := by
    intro ω
    have htr := dagStepsValid_trim_aux (π.proof ω).steps (π.proof ω).steps []
      (fun _ h => h) (π.proof ω).valid
    refine dagStepsValid_mono (fun c hc => ?_) _ _ htr
    rcases List.mem_append.mp hc with hF | hA
    · exact List.mem_append_left _ hF
    · refine List.mem_append_right _ ?_
      obtain ⟨hcA, hcu⟩ := List.mem_filter.mp hA
      obtain ⟨d, hd, heq⟩ := List.any_eq_true.mp hcu
      rw [of_decide_eq_true heq]
      refine List.mem_filter.mpr ⟨hd, ?_⟩
      dsimp only [memBool]
      exact List.any_eq_true.mpr ⟨c, hcA, decide_eq_true (of_decide_eq_true heq).symm⟩
  let proof' : ∀ ω : Fin π.numOutcomes, DAGResProof (F ++ aux' ω) := fun ω =>
    { steps := (π.proof ω).steps
      valid := hval' ω
      nonempty := (π.proof ω).nonempty
      last_nil := (π.proof ω).last_nil }
  let π' : RandResProof F S w errNum errDen :=
    { numOutcomes := π.numOutcomes
      numOutcomes_pos := π.numOutcomes_pos
      aux := aux'
      proof := proof'
      size_le := fun ω => π.size_le ω
      width_le := fun ω => π.width_le ω
      errDen_pos := π.errDen_pos
      err_bound := fun a => by
        have hle : ((List.finRange π.numOutcomes).filter fun ω => !CNF.eval (aux' ω) a).length ≤
            ((List.finRange π.numOutcomes).filter fun ω => !CNF.eval (π.aux ω) a).length := by
          apply filter_length_le_of_imp
          intro ω _ hfa
          cases h1 : CNF.eval (aux' ω) a with
          | true => rw [h1] at hfa; cases hfa
          | false =>
              have h2 := cnf_eval_false_mono (hsub_aux ω) a h1
              rw [h2]; rfl
        exact Nat.le_trans (Nat.mul_le_mul_right errDen hle) (π.err_bound a) }
  refine ⟨π', rfl, fun ω => ?_, fun ω => ?_⟩
  · apply cnfWidth_le_of_all
    intro c hc
    have hs := hstep_aux ω c hc
    have hcw : clauseWidth c ≤ (π.proof ω).width :=
      clauseWidth_le_dagStepsWidth hs
    exact Nat.le_trans hcw (π.width_le ω)
  · calc (aux' ω).length
        ≤ (usedAxiomClauses (π.proof ω).steps).length := List.length_filter_le _ _
      _ ≤ (π.proof ω).steps.length := usedAxiomClauses_length_le _
      _ ≤ S := π.size_le ω

/-- **Deterministic `DAGRes` Embedding (`dagRes_le_randRes`):**
Every deterministic `DAGResProof F` embeds into `RandResProof F π.size π.width 0 1` with `1`
outcome, empty auxiliary CNF, and soundness error `0`. -/
def dagRes_le_randRes {n : Nat} {F : CNF n} (π : DAGResProof F) :
    RandResProof F π.size π.width 0 1 where
  numOutcomes := 1
  numOutcomes_pos := Nat.zero_lt_one
  aux := fun _ => []
  proof := fun _ => dagResProof_mono (fun c hc => List.mem_append_left _ hc) π
  size_le := fun _ => Nat.le_refl _
  width_le := fun _ => Nat.le_refl _
  errDen_pos := Nat.zero_lt_one
  err_bound := fun _ => by simp [CNF.eval]

/-- **Deterministic `TreeRes` Embedding (`treeRes_le_randRes`):**
Every `TreeResProof F` embeds into an error-`0` `RandResProof` with size `≤ t.tree.size` and
width `treeResWidth t.tree`. -/
theorem treeRes_le_randRes {n : Nat} {F : CNF n} (t : TreeResProof F) :
    ∃ π : RandResProof F t.tree.size (treeResWidth t.tree) 0 1, π.numOutcomes = 1 := by
  obtain ⟨δ, hsz, hw⟩ := treeRes_embeds_in_dagRes t
  exact ⟨randRes_mono_bounds (dagRes_le_randRes δ) hsz (Nat.le_of_eq hw) Nat.zero_lt_one (Nat.le_refl 0),
    rfl⟩

/-! ## Section 4: Independent Probability Amplification (`ε ↦ ε ^ t`) -/

/-- Clause-wise disjunction of two CNFs: `{ c ++ d | c ∈ A, d ∈ B }`. -/
def clauseOrCNF {n : Nat} (A B : CNF n) : CNF n :=
  A.flatMap fun c => B.map fun d => c ++ d

/-- Membership characterization for `clauseOrCNF A B`. -/
theorem mem_clauseOrCNF_iff {n : Nat} {A B : CNF n} {e : Clause n} :
    e ∈ clauseOrCNF A B ↔ ∃ c ∈ A, ∃ d ∈ B, e = c ++ d := by
  simp only [clauseOrCNF, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, hc, d, hd, rfl⟩; exact ⟨c, hc, d, hd, rfl⟩
  · rintro ⟨c, hc, d, hd, rfl⟩; exact ⟨c, hc, d, hd, rfl⟩

/-- Exact evaluation semantics: `clauseOrCNF A B` evaluates to `A.eval a || B.eval a`. -/
theorem clauseOrCNF_eval {n : Nat} (A B : CNF n) (a : Assignment n) :
    CNF.eval (clauseOrCNF A B) a = (CNF.eval A a || CNF.eval B a) := by
  cases hA : CNF.eval A a with
  | true =>
      rw [Bool.true_or]
      refine (CNF.eval_eq_true_iff _ a).mpr fun e he => ?_
      obtain ⟨c, hc, d, _, rfl⟩ := mem_clauseOrCNF_iff.mp he
      rw [clause_eval_append, (CNF.eval_eq_true_iff A a).mp hA c hc, Bool.true_or]
  | false =>
      rw [Bool.false_or]
      cases hB : CNF.eval B a with
      | true =>
          refine (CNF.eval_eq_true_iff _ a).mpr fun e he => ?_
          obtain ⟨_, _, d, hd, rfl⟩ := mem_clauseOrCNF_iff.mp he
          rw [clause_eval_append, (CNF.eval_eq_true_iff B a).mp hB d hd, Bool.or_true]
      | false =>
          have ⟨c, hc, hcf⟩ : ∃ c ∈ A, Clause.eval c a = false := by
            by_contra hno
            have hall : ∀ c ∈ A, Clause.eval c a = true := fun c hc => by
              cases hce : Clause.eval c a with
              | true => rfl
              | false => exact False.elim (hno ⟨c, hc, hce⟩)
            have hAt := (CNF.eval_eq_true_iff A a).mpr hall
            rw [hAt] at hA; cases hA
          have ⟨d, hd, hdf⟩ : ∃ d ∈ B, Clause.eval d a = false := by
            by_contra hno
            have hall : ∀ d ∈ B, Clause.eval d a = true := fun d hd => by
              cases hde : Clause.eval d a with
              | true => rfl
              | false => exact False.elim (hno ⟨d, hd, hde⟩)
            have hBt := (CNF.eval_eq_true_iff B a).mpr hall
            rw [hBt] at hB; cases hB
          cases hAB : CNF.eval (clauseOrCNF A B) a with
          | false => rfl
          | true =>
              have he := (CNF.eval_eq_true_iff _ a).mp hAB (c ++ d)
                (mem_clauseOrCNF_iff.mpr ⟨c, hc, d, hd, rfl⟩)
              rw [clause_eval_append, hcf, hdf] at he
              cases he

/-- Exact clause count of `clauseOrCNF A B`. -/
theorem clauseOrCNF_length {n : Nat} (A B : CNF n) :
    (clauseOrCNF A B).length = A.length * B.length := by
  induction A with
  | nil => simp [clauseOrCNF]
  | cons c cs ih =>
      simp only [clauseOrCNF, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons, Nat.succ_mul]
      have h : (cs.flatMap fun c => B.map fun d => c ++ d).length = cs.length * B.length := ih
      rw [h, Nat.add_comm]

/-- Exact width bound for `clauseOrCNF A B`. -/
theorem cnfWidth_clauseOrCNF_le {n : Nat} (A B : CNF n) :
    cnfWidth (clauseOrCNF A B) ≤ cnfWidth A + cnfWidth B := by
  apply cnfWidth_le_of_all
  intro e he
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_clauseOrCNF_iff.mp he
  exact Nat.le_trans (clauseWidth_append_le c d)
    (Nat.add_le_add (clauseWidth_le_cnfWidth hc) (clauseWidth_le_cnfWidth hd))

/-- Pair-product encoding of `Fin m₁ × Fin m₂` into `Fin (m₁ * m₂)`. -/
def finProdFirst {m₁ m₂ : Nat} (_hm₂ : 0 < m₂) (ω : Fin (m₁ * m₂)) : Fin m₁ :=
  ⟨ω.val / m₂, Nat.div_lt_of_lt_mul (Nat.mul_comm m₁ m₂ ▸ ω.isLt)⟩

/-- Second coordinate of `Fin (m₁ * m₂)` modulo `m₂`. -/
def finProdSecond {m₁ m₂ : Nat} (hm₂ : 0 < m₂) (ω : Fin (m₁ * m₂)) : Fin m₂ :=
  ⟨ω.val % m₂, Nat.mod_lt ω.val hm₂⟩

/-- Exact product-filter counting identity on `Fin (m₁ * m₂)`. -/
theorem filter_finProd_length {m₁ m₂ : Nat} (hm₂ : 0 < m₂)
    (p : Fin m₁ → Bool) (q : Fin m₂ → Bool) :
    ((List.finRange (m₁ * m₂)).filter fun ω => p (finProdFirst hm₂ ω) && q (finProdSecond hm₂ ω)).length =
      ((List.finRange m₁).filter p).length * ((List.finRange m₂).filter q).length := by
  let f : Fin (m₁ * m₂) → Fin m₁ × Fin m₂ := fun ω => (finProdFirst hm₂ ω, finProdSecond hm₂ ω)
  let g : Fin m₁ × Fin m₂ → Fin (m₁ * m₂) := fun ⟨i, j⟩ =>
    ⟨i.val * m₂ + j.val, by
      have h1 : (i.val + 1) * m₂ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ i.isLt
      have h2 : i.val * m₂ + m₂ = (i.val + 1) * m₂ := by rw [Nat.succ_mul]
      omega⟩
  have hfg : ∀ ω, g (f ω) = ω := by
    intro ω; apply Fin.ext
    dsimp only [f, g, finProdFirst, finProdSecond]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hgf : ∀ ij, f (g ij) = ij := by
    rintro ⟨i, j⟩
    apply Prod.ext <;> apply Fin.ext
    · dsimp only [f, g, finProdFirst]
      rw [Nat.mul_comm i.val m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · dsimp only [f, g, finProdSecond]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  let lhs := (List.finRange (m₁ * m₂)).filter fun ω =>
    p (finProdFirst hm₂ ω) && q (finProdSecond hm₂ ω)
  let rhs := ((List.finRange m₁).filter p).flatMap fun i =>
    ((List.finRange m₂).filter q).map fun j => (i, j)
  have hrhs_len : rhs.length =
      ((List.finRange m₁).filter p).length * ((List.finRange m₂).filter q).length := by
    have hgen : ∀ (xs : List (Fin m₁)) (ys : List (Fin m₂)),
        (xs.flatMap fun i => ys.map fun j => (i, j)).length = xs.length * ys.length := by
      intro xs ys
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
            List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact hgen _ _
  have hlhs_nd : (lhs.map f).Nodup := by
    refine List.Nodup.map (fun a b hab => ?_) (List.Nodup.filter _ (List.nodup_finRange _))
    have := congrArg g hab
    rwa [hfg, hfg] at this
  have hrhs_nd : rhs.Nodup := by
    have hgen : ∀ (xs : List (Fin m₁)) (ys : List (Fin m₂)),
        xs.Nodup → ys.Nodup → (xs.flatMap fun i => ys.map fun j => (i, j)).Nodup := by
      intro xs ys hxs hys
      induction xs with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
          obtain ⟨hx, hxs'⟩ := List.nodup_cons.mp hxs
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) hys, ih hxs', ?_⟩
          intro a ha b hb heq
          subst heq
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
          obtain ⟨x', hx', hb'⟩ := List.mem_flatMap.mp hb
          obtain ⟨_, _, heq'⟩ := List.mem_map.mp hb'
          exact hx ((Prod.mk.inj heq').1 ▸ hx')
    exact hgen _ _ (List.Nodup.filter _ (List.nodup_finRange _))
      (List.Nodup.filter _ (List.nodup_finRange _))
  have hsub1 : ∀ x ∈ lhs.map f, x ∈ rhs := by
    intro x hx
    obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hx
    have hfω := (List.mem_filter.mp hω).2
    simp only [Bool.and_eq_true] at hfω
    exact List.mem_flatMap.mpr ⟨finProdFirst hm₂ ω,
      List.mem_filter.mpr ⟨List.mem_finRange _, hfω.1⟩,
      List.mem_map.mpr ⟨finProdSecond hm₂ ω,
        List.mem_filter.mpr ⟨List.mem_finRange _, hfω.2⟩, rfl⟩⟩
  have hsub2 : ∀ x ∈ rhs, x ∈ lhs.map f := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx'
    refine List.mem_map.mpr ⟨g (i, j), List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, hgf (i, j)⟩
    have hp := (List.mem_filter.mp hi).2
    have hq := (List.mem_filter.mp hj).2
    have h1 : finProdFirst hm₂ (g (i, j)) = i := congrArg Prod.fst (hgf (i, j))
    have h2 : finProdSecond hm₂ (g (i, j)) = j := congrArg Prod.snd (hgf (i, j))
    rw [h1, h2, hp, hq]; rfl
  have hle1 : (lhs.map f).length ≤ rhs.length :=
    nodup_length_le_of_subset _ _ hlhs_nd hsub1
  have hle2 : rhs.length ≤ (lhs.map f).length :=
    nodup_length_le_of_subset _ _ hrhs_nd hsub2
  rw [List.length_map] at hle1 hle2
  have hEq : lhs.length = rhs.length := Nat.le_antisymm hle1 hle2
  exact hEq.trans hrhs_len

private theorem dagStepsValid_append_iff {n : Nat} {G : CNF n} (prev : List (Clause n))
    (s₁ s₂ : List (DAGResStep n)) :
    dagStepsValid G prev (s₁ ++ s₂) =
      (dagStepsValid G prev s₁ && dagStepsValid G (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc,
        List.append_assoc, List.singleton_append, List.nil_append]


/-- Helper for extending an `Option`-based index map when appending one source clause and a batch of
destination steps ending at index `idx`. -/
private theorem extend_idxMap {α : Type} {f : α → α}
    {prevSrc prevDst extraDst : List α} {idxMap : List Nat} {c : α} {idx : Nat}
    (hlen : idxMap.length = prevSrc.length)
    (hmap : ∀ (i : Nat) (x : α), prevSrc[i]? = some x →
      ∃ k, idxMap[i]? = some k ∧ prevDst[k]? = some (f x))
    (hnew : GetElem?.getElem? (prevDst ++ extraDst) idx = some (f c)) :
    ∀ (i : Nat) (x : α), GetElem?.getElem? (prevSrc ++ [c]) i = some x →
      ∃ k, GetElem?.getElem? (idxMap ++ [idx]) i = some k ∧
        GetElem?.getElem? (prevDst ++ extraDst) k = some (f x) := by
  intro i x hx
  by_cases hi : i < prevSrc.length
  · rw [List.getElem?_append_left hi] at hx
    obtain ⟨k, hk, hdk⟩ := hmap i x hx
    have hklt : k < prevDst.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hdk
      cases hdk
    refine ⟨k, ?_, ?_⟩
    · rw [List.getElem?_append_left (by omega)]; exact hk
    · rw [List.getElem?_append_left hklt]; exact hdk
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hx
    cases hsub : i - prevSrc.length with
    | zero =>
        rw [hsub] at hx
        have hxc : c = x := Option.some.inj hx
        subst hxc
        have hieq : i = prevSrc.length := by omega
        subst hieq
        refine ⟨idx, ?_, hnew⟩
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
    | succ m =>
        rw [hsub] at hx; cases hx

/-- Look up a mapped clause through `idxMap[j]?.getD 0`. -/
private theorem lookup_idxMap {α : Type} {f : α → α}
    {prevSrc prevDst : List α} {idxMap : List Nat}
    (hmap : ∀ (i : Nat) (x : α), prevSrc[i]? = some x →
      ∃ k, idxMap[i]? = some k ∧ prevDst[k]? = some (f x))
    (j : Nat) (x : α) (hj : prevSrc[j]? = some x) :
    prevDst[idxMap[j]?.getD 0]? = some (f x) := by
  obtain ⟨k, hk, hdk⟩ := hmap j x hj
  rw [hk, Option.getD_some]
  exact hdk

/-- Truncate a valid step list at an index `kLast` deriving `[]` to produce a `DAGResProof G`. -/
private theorem truncate_to_dagResProof {n : Nat} {G : CNF n}
    (out : List (DAGResStep n)) (kLast : Nat)
    (hval : dagStepsValid G [] out = true)
    (hget : GetElem?.getElem? (out.map DAGResStep.clause) kLast = some []) :
    ∃ π : DAGResProof G, π.size ≤ out.length ∧ π.width ≤ dagStepsWidth out := by
  have hklt : kLast < out.length := by
    by_contra hge
    have hnone : GetElem?.getElem? (out.map DAGResStep.clause) kLast = none :=
      List.getElem?_eq_none (by rw [List.length_map]; exact Nat.le_of_not_lt hge)
    rw [hnone] at hget; cases hget
  let finalSteps := out.take (kLast + 1)
  have hfinal_val : dagStepsValid G [] finalSteps = true := by
    have hsplit : out = finalSteps ++ out.drop (kLast + 1) := (List.take_append_drop _ _).symm
    rw [hsplit, dagStepsValid_append_iff, Bool.and_eq_true] at hval
    exact hval.1
  have hfinal_len : finalSteps.length = kLast + 1 :=
    List.length_take_of_le (Nat.succ_le_of_lt hklt)
  have hfinal_ne : finalSteps ≠ [] := by
    intro hnil; rw [hnil] at hfinal_len; cases hfinal_len
  have hfinal_last : (finalSteps.getLast hfinal_ne).clause = [] := by
    rw [List.getLast_eq_getElem]
    have hidx : finalSteps.length - 1 = kLast := by omega
    rw [List.getElem?_map, List.getElem?_eq_getElem hklt] at hget
    have hc : (out[kLast]).clause = [] := Option.some.inj hget
    have htk : finalSteps[finalSteps.length - 1] = out[kLast] := by
      simp only [finalSteps, List.getElem_take, hidx]
    rw [htk, hc]
  let π : DAGResProof G :=
    { steps := finalSteps, valid := hfinal_val, nonempty := hfinal_ne, last_nil := hfinal_last }
  refine ⟨π, by dsimp only [π, DAGResProof.size]; omega, ?_⟩
  apply dagStepsWidth_le_of_all
  intro st hst
  exact clauseWidth_le_dagStepsWidth (List.mem_of_mem_take hst)

/-- Extract the `last_nil` clause at index `steps.length - 1` of `steps.map DAGResStep.clause`. -/
private theorem proof_last_getElem? {n : Nat} {F : CNF n} (p : DAGResProof F) :
    GetElem?.getElem? (p.steps.map DAGResStep.clause) (p.steps.length - 1) = some [] := by
  have hpos : 0 < p.steps.length := List.length_pos_of_ne_nil p.nonempty
  have hlt : p.steps.length - 1 < p.steps.length := by omega
  rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
  have heq : p.steps[p.steps.length - 1] = p.steps.getLast p.nonempty :=
    (List.getLast_eq_getElem p.nonempty).symm
  simp only [Option.map_some, heq, p.last_nil]

/-- Shift every clause in `steps` (valid from `F ++ A`) by appending `d`, yielding a valid
derivation from `G` (containing `F` and `{c ++ d | c ∈ A}`). -/
private theorem shift_steps_by_clause {n : Nat} (F A G : CNF n) (d : Clause n)
    (hFG : ∀ c ∈ F, c ∈ G) (hAG : ∀ c ∈ A, c ++ d ∈ G) :
    ∀ (steps : List (DAGResStep n)) (prevSrc prevDst : List (Clause n)) (idxMap : List Nat),
      idxMap.length = prevSrc.length →
      (∀ (i : Nat) (c : Clause n), prevSrc[i]? = some c →
        ∃ k, idxMap[i]? = some k ∧ prevDst[k]? = some (c ++ d)) →
      dagStepsValid (F ++ A) prevSrc steps = true →
      ∃ (added : List (DAGResStep n)) (outMap : List Nat),
        dagStepsValid G prevDst added = true ∧
        added.length ≤ 2 * steps.length ∧
        (∀ st ∈ added, clauseWidth st.clause ≤ max (dagStepsWidth steps + clauseWidth d) (cnfWidth F)) ∧
        outMap.length = prevSrc.length + steps.length ∧
        (∀ (i : Nat) (c : Clause n), GetElem?.getElem? (prevSrc ++ steps.map DAGResStep.clause) i = some c →
          ∃ k, outMap[i]? = some k ∧
            GetElem?.getElem? (prevDst ++ added.map DAGResStep.clause) k = some (c ++ d)) := by
  intro steps
  induction steps with
  | nil =>
      intro prevSrc prevDst idxMap hlen hmap _
      refine ⟨[], idxMap, rfl, Nat.le_refl 0, (fun _ h => by cases h), by simpa using hlen, ?_⟩
      simpa using hmap
  | cons s ss ih =>
      intro prevSrc prevDst idxMap hlen hmap hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      have hs_valid := hval.1
      have hss_valid := hval.2
      have hcw_head : clauseWidth s.clause ≤ dagStepsWidth (s :: ss) :=
        clauseWidth_le_dagStepsWidth List.mem_cons_self
      have hcw_tail : dagStepsWidth ss ≤ dagStepsWidth (s :: ss) :=
        dagStepsWidth_le_of_all fun x hx => clauseWidth_le_dagStepsWidth (List.mem_cons_of_mem _ hx)
      have hone : ∃ (stepBatch : List (DAGResStep n)) (idx : Nat),
          dagStepsValid G prevDst stepBatch = true ∧
          stepBatch.length ≤ 2 ∧
          (∀ st ∈ stepBatch, clauseWidth st.clause ≤ max (clauseWidth s.clause + clauseWidth d) (cnfWidth F)) ∧
          GetElem?.getElem? (prevDst ++ stepBatch.map DAGResStep.clause) idx = some (s.clause ++ d) := by
        cases s with
        | axiomClause c =>
            simp only [DAGResStep.isValid, decide_eq_true_eq] at hs_valid
            rcases List.mem_append.mp hs_valid with hF | hA
            · refine ⟨[.axiomClause c, .weaken prevDst.length (c ++ d)], prevDst.length + 1,
                ?_, Nat.le_refl 2, ?_, ?_⟩
              · simp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause,
                  decide_eq_true (hFG c hF), Bool.true_and, Bool.and_true]
                have hget : GetElem?.getElem? (prevDst ++ [c]) prevDst.length = some c := by
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                rw [hget]
                exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (List.mem_append_left d hlt)
              · intro st hst
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
                rcases hst with rfl | rfl
                · exact Nat.le_trans (clauseWidth_le_cnfWidth hF) (Nat.le_max_right _ _)
                · exact Nat.le_trans (clauseWidth_append_le c d) (Nat.le_max_left _ _)
              · simp only [List.map_cons, List.map_nil, DAGResStep.clause]
                rw [List.getElem?_append_right (by omega)]
                have hsub : prevDst.length + 1 - prevDst.length = 1 := by omega
                rw [hsub]; rfl
            · refine ⟨[.axiomClause (c ++ d)], prevDst.length, ?_, by simp, ?_, ?_⟩
              · simp [dagStepsValid, DAGResStep.isValid, hAG c hA]
              · intro st hst
                rcases List.mem_singleton.mp hst with rfl
                exact Nat.le_trans (clauseWidth_append_le c d) (Nat.le_max_left _ _)
              · simp [DAGResStep.clause]
        | weaken idx c =>
            refine ⟨[.weaken (idxMap[idx]?.getD 0) (c ++ d)], prevDst.length, ?_, by simp, ?_, ?_⟩
            · simp only [dagStepsValid, Bool.and_true]
              dsimp only [DAGResStep.isValid] at hs_valid ⊢
              cases hget : prevSrc[idx]? with
              | none => rw [hget] at hs_valid; cases hs_valid
              | some c₀ =>
                  rw [hget] at hs_valid
                  rw [lookup_idxMap (f := fun x => x ++ d) hmap idx c₀ hget]
                  refine List.all_eq_true.mpr fun lt hlt => ?_
                  rcases List.mem_append.mp hlt with h1 | h2
                  · exact decide_eq_true (List.mem_append_left d
                      (of_decide_eq_true (List.all_eq_true.mp hs_valid lt h1)))
                  · exact decide_eq_true (List.mem_append_right c h2)
            · intro st hst
              rcases List.mem_singleton.mp hst with rfl
              exact Nat.le_trans (clauseWidth_append_le c d) (Nat.le_max_left _ _)
            · simp [DAGResStep.clause]
        | resolve v iL iR c =>
            refine ⟨[.resolve v (idxMap[iL]?.getD 0) (idxMap[iR]?.getD 0) (c ++ d)], prevDst.length,
              ?_, by simp, ?_, ?_⟩
            · simp only [dagStepsValid, Bool.and_true]
              dsimp only [DAGResStep.isValid] at hs_valid ⊢
              cases hL : prevSrc[iL]? with
              | none => rw [hL] at hs_valid; cases hs_valid
              | some cL =>
                  cases hR : prevSrc[iR]? with
                  | none => rw [hL, hR] at hs_valid; cases hs_valid
                  | some cR =>
                      rw [hL, hR] at hs_valid
                      rw [lookup_idxMap (f := fun x => x ++ d) hmap iL cL hL,
                        lookup_idxMap (f := fun x => x ++ d) hmap iR cR hR]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hs_valid ⊢
                      refine ⟨⟨⟨List.mem_append_left d hs_valid.1.1.1,
                        List.mem_append_left d hs_valid.1.1.2⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                      · rcases List.mem_append.mp hlt with h1 | h2
                        · rcases hs_valid.1.2 lt h1 with heq | hinc
                          · exact Or.inl heq
                          · exact Or.inr (List.mem_append_left d hinc)
                        · exact Or.inr (List.mem_append_right c h2)
                      · rcases List.mem_append.mp hlt with h1 | h2
                        · rcases hs_valid.2 lt h1 with heq | hinc
                          · exact Or.inl heq
                          · exact Or.inr (List.mem_append_left d hinc)
                        · exact Or.inr (List.mem_append_right c h2)
            · intro st hst
              rcases List.mem_singleton.mp hst with rfl
              exact Nat.le_trans (clauseWidth_append_le c d) (Nat.le_max_left _ _)
            · simp [DAGResStep.clause]
      obtain ⟨batch, idx, hbv, hblen, hbw, hbget⟩ := hone
      have hmap' := extend_idxMap (f := fun x => x ++ d) hlen hmap hbget
      obtain ⟨rest, outMap, hrv, hrlen, hrw, hmlen, hrmap⟩ :=
        ih (prevSrc ++ [s.clause]) (prevDst ++ batch.map DAGResStep.clause) (idxMap ++ [idx])
          (by simp [hlen]) hmap' hss_valid
      refine ⟨batch ++ rest, outMap, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dagStepsValid_append_iff, hbv, Bool.true_and]; exact hrv
      · rw [List.length_append, List.length_cons]; omega
      · intro st hst
        rcases List.mem_append.mp hst with h1 | h2
        · exact Nat.le_trans (hbw st h1)
            (Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add_right hcw_head _) (Nat.le_max_left _ _),
              Nat.le_max_right _ _⟩)
        · exact Nat.le_trans (hrw st h2)
            (Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add_right hcw_tail _) (Nat.le_max_left _ _),
              Nat.le_max_right _ _⟩)
      · simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hmlen ⊢; omega
      · intro i c hi
        have hsrc : prevSrc ++ (s :: ss).map DAGResStep.clause =
            (prevSrc ++ [s.clause]) ++ ss.map DAGResStep.clause := by simp [List.append_assoc]
        have hdst : prevDst ++ (batch ++ rest).map DAGResStep.clause =
            (prevDst ++ batch.map DAGResStep.clause) ++ rest.map DAGResStep.clause := by
          simp [List.map_append, List.append_assoc]
        rw [hsrc] at hi
        rw [hdst]
        exact hrmap i c hi

/-- Derive clause `d` from `G` (containing `F` and `{c ++ d | c ∈ A}`) given
`p1 : DAGResProof (F ++ A)`, appending at most `2 * p1.size` steps with clause width
`≤ p1.width + clauseWidth d`. -/
private theorem derive_clause_from_shifted {n : Nat} {F A G : CNF n} (d : Clause n)
    (hFG : ∀ c ∈ F, c ∈ G) (hAG : ∀ c ∈ A, c ++ d ∈ G)
    (p1 : DAGResProof (F ++ A)) (prevDst : List (Clause n)) :
    ∃ (added : List (DAGResStep n)) (idx : Nat),
      dagStepsValid G prevDst added = true ∧
      added.length ≤ 2 * p1.size ∧
      (∀ s ∈ added, clauseWidth s.clause ≤ p1.width + clauseWidth d) ∧
      GetElem?.getElem? (prevDst ++ added.map DAGResStep.clause) idx = some d := by
  let F' := F.filter (fun c => memBool c (usedAxiomClauses p1.steps))
  have hF'G : ∀ c ∈ F', c ∈ G := fun c hc => hFG c (List.mem_filter.mp hc).1
  have hF'w : cnfWidth F' ≤ p1.width := by
    apply cnfWidth_le_of_all
    intro c hc
    obtain ⟨_, hcu⟩ := List.mem_filter.mp hc
    obtain ⟨c', hc', heq⟩ := List.any_eq_true.mp hcu
    rw [of_decide_eq_true heq]
    exact clauseWidth_le_dagStepsWidth (mem_usedAxiomClauses_imp_step hc')
  have hval' : dagStepsValid (F' ++ A) [] p1.steps = true := by
    have haux : ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
        (∀ s ∈ steps, s ∈ p1.steps) →
        dagStepsValid (F ++ A) prev steps = true →
        dagStepsValid (F' ++ A) prev steps = true := by
      intro steps
      induction steps with
      | nil => intro _ _ _; rfl
      | cons s ss ih =>
          intro prev hsub hv
          simp only [dagStepsValid, Bool.and_eq_true] at hv ⊢
          refine ⟨?_, ih (prev ++ [s.clause]) (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hv.2⟩
          cases s with
          | axiomClause c =>
              simp only [DAGResStep.isValid, decide_eq_true_eq] at hv ⊢
              rcases List.mem_append.mp hv.1 with hF | hA
              · refine List.mem_append_left _ (List.mem_filter.mpr ⟨hF, ?_⟩)
                have hmem := axiomStep_mem_usedAxiomClauses (hsub _ List.mem_cons_self)
                dsimp only [memBool]
                exact List.any_eq_true.mpr ⟨c, hmem, decide_eq_true rfl⟩
              · exact List.mem_append_right _ hA
          | weaken _ _ => exact hv.1
          | resolve _ _ _ _ => exact hv.1
    exact haux p1.steps [] (fun _ h => h) p1.valid
  obtain ⟨added, outMap, hv, hlen, hw, _, hmap⟩ :=
    shift_steps_by_clause F' A G d hF'G hAG p1.steps [] prevDst [] rfl
      (fun _ _ h => by cases h) hval'
  have hlast : GetElem?.getElem? ([] ++ p1.steps.map DAGResStep.clause) (p1.steps.length - 1) = some [] := by
    simpa using proof_last_getElem? p1
  obtain ⟨k, _, hget⟩ := hmap (p1.steps.length - 1) [] hlast
  rw [List.nil_append] at hget
  refine ⟨added, k, hv, hlen, fun s hs => ?_, hget⟩
  exact Nat.le_trans (hw s hs)
    (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_trans hF'w (Nat.le_add_right _ _)⟩)

/-- Translate a `DAGRes` proof of `F ++ B` into a `DAGRes` proof of `F ++ clauseOrCNF A B` using
`p1 : DAGResProof (F ++ A)` to derive every invoked clause of `B`. -/
private theorem combine_dagRes_steps {n : Nat} {F A B : CNF n}
    (p1 : DAGResProof (F ++ A)) (p2 : DAGResProof (F ++ B)) :
    ∃ π : DAGResProof (F ++ clauseOrCNF A B),
      π.size ≤ (2 * p1.size + 1) * p2.size ∧
      π.width ≤ p1.width + p2.width := by
  let G := F ++ clauseOrCNF A B
  have hFG : ∀ c ∈ F, c ∈ G := fun c hc => List.mem_append_left _ hc
  have hAG : ∀ d ∈ B, ∀ c ∈ A, c ++ d ∈ G := fun d hd c hc =>
    List.mem_append_right _ (mem_clauseOrCNF_iff.mpr ⟨c, hc, d, hd, rfl⟩)
  have haux : ∀ (steps : List (DAGResStep n)) (prevSrc prevDst : List (Clause n)) (idxMap : List Nat),
      idxMap.length = prevSrc.length →
      (∀ (i : Nat) (c : Clause n), prevSrc[i]? = some c →
        ∃ k, idxMap[i]? = some k ∧ prevDst[k]? = some c) →
      dagStepsValid (F ++ B) prevSrc steps = true →
      ∃ (out : List (DAGResStep n)) (outMap : List Nat),
        dagStepsValid G prevDst out = true ∧
        out.length ≤ (2 * p1.size + 1) * steps.length ∧
        (∀ s ∈ out, clauseWidth s.clause ≤ p1.width + dagStepsWidth steps) ∧
        outMap.length = prevSrc.length + steps.length ∧
        (∀ (i : Nat) (c : Clause n), GetElem?.getElem? (prevSrc ++ steps.map DAGResStep.clause) i = some c →
          ∃ k, outMap[i]? = some k ∧
            GetElem?.getElem? (prevDst ++ out.map DAGResStep.clause) k = some c) := by
    intro steps
    induction steps with
    | nil =>
        intro prevSrc prevDst idxMap hlen hmap _
        refine ⟨[], idxMap, rfl, Nat.zero_le _, (fun _ h => by cases h), by simpa using hlen, ?_⟩
        simpa using hmap
    | cons s ss ih =>
        intro prevSrc prevDst idxMap hlen hmap hval
        simp only [dagStepsValid, Bool.and_eq_true] at hval
        have hs_valid := hval.1
        have hss_valid := hval.2
        have hcw_head : clauseWidth s.clause ≤ dagStepsWidth (s :: ss) :=
          clauseWidth_le_dagStepsWidth List.mem_cons_self
        have hcw_tail : dagStepsWidth ss ≤ dagStepsWidth (s :: ss) :=
          dagStepsWidth_le_of_all fun x hx => clauseWidth_le_dagStepsWidth (List.mem_cons_of_mem _ hx)
        have hstep_pack : ∃ (added : List (DAGResStep n)) (idx : Nat),
            dagStepsValid G prevDst added = true ∧
            added.length ≤ 2 * p1.size + 1 ∧
            (∀ st ∈ added, clauseWidth st.clause ≤ p1.width + clauseWidth s.clause) ∧
            GetElem?.getElem? (prevDst ++ added.map DAGResStep.clause) idx = some s.clause := by
          cases s with
          | axiomClause c =>
              simp only [DAGResStep.isValid, decide_eq_true_eq] at hs_valid
              rcases List.mem_append.mp hs_valid with hF | hB
              · refine ⟨[.axiomClause c], prevDst.length, ?_, by simp, ?_, ?_⟩
                · simp [dagStepsValid, DAGResStep.isValid, hFG c hF]
                · intro st hst
                  rcases List.mem_singleton.mp hst with rfl
                  exact Nat.le_add_left _ _
                · simp [DAGResStep.clause]
              · obtain ⟨added, idx, hv, hlenA, hwA, hgetA⟩ :=
                  derive_clause_from_shifted c hFG (hAG c hB) p1 prevDst
                exact ⟨added, idx, hv, Nat.le_trans hlenA (Nat.le_succ _), hwA, hgetA⟩
          | weaken idx c =>
              refine ⟨[.weaken (idxMap[idx]?.getD 0) c], prevDst.length, ?_, by simp, ?_, ?_⟩
              · simp only [dagStepsValid, Bool.and_true]
                dsimp only [DAGResStep.isValid] at hs_valid ⊢
                cases hget : prevSrc[idx]? with
                | none => rw [hget] at hs_valid; cases hs_valid
                | some c₀ =>
                    rw [hget] at hs_valid
                    rw [lookup_idxMap (f := id) hmap idx c₀ hget]
                    exact hs_valid
              · intro st hst
                rcases List.mem_singleton.mp hst with rfl
                exact Nat.le_add_left _ _
              · simp [DAGResStep.clause]
          | resolve v iL iR c =>
              refine ⟨[.resolve v (idxMap[iL]?.getD 0) (idxMap[iR]?.getD 0) c], prevDst.length,
                ?_, by simp, ?_, ?_⟩
              · simp only [dagStepsValid, Bool.and_true]
                dsimp only [DAGResStep.isValid] at hs_valid ⊢
                cases hL : prevSrc[iL]? with
                | none => rw [hL] at hs_valid; cases hs_valid
                | some cL =>
                    cases hR : prevSrc[iR]? with
                    | none => rw [hL, hR] at hs_valid; cases hs_valid
                    | some cR =>
                        rw [hL, hR] at hs_valid
                        rw [lookup_idxMap (f := id) hmap iL cL hL,
                          lookup_idxMap (f := id) hmap iR cR hR]
                        exact hs_valid
              · intro st hst
                rcases List.mem_singleton.mp hst with rfl
                exact Nat.le_add_left _ _
              · simp [DAGResStep.clause]
        obtain ⟨added, idx, hadd_val, hadd_len, hadd_w, hadd_get⟩ := hstep_pack
        have hmap' := extend_idxMap (f := id) hlen hmap hadd_get
        obtain ⟨rest, outMap, hrest_val, hrest_len, hrest_w, hout_len, hout_map⟩ :=
          ih (prevSrc ++ [s.clause]) (prevDst ++ added.map DAGResStep.clause) (idxMap ++ [idx])
            (by simp [hlen]) hmap' hss_valid
        refine ⟨added ++ rest, outMap, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dagStepsValid_append_iff, hadd_val, Bool.true_and]; exact hrest_val
        · rw [List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm _ (2 * p1.size + 1)]
          exact Nat.add_le_add hadd_len hrest_len
        · intro st hst
          rcases List.mem_append.mp hst with h1 | h2
          · exact Nat.le_trans (hadd_w st h1) (Nat.add_le_add_left hcw_head _)
          · exact Nat.le_trans (hrest_w st h2) (Nat.add_le_add_left hcw_tail _)
        · simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hout_len ⊢; omega
        · intro i c hi
          have hsrc : prevSrc ++ (s :: ss).map DAGResStep.clause =
              (prevSrc ++ [s.clause]) ++ ss.map DAGResStep.clause := by simp [List.append_assoc]
          have hdst : prevDst ++ (added ++ rest).map DAGResStep.clause =
              (prevDst ++ added.map DAGResStep.clause) ++ rest.map DAGResStep.clause := by
            simp [List.map_append, List.append_assoc]
          rw [hsrc] at hi
          rw [hdst]
          exact hout_map i c hi
  obtain ⟨out, outMap, hout_val, hout_len, hout_w, _, hout_map⟩ :=
    haux p2.steps [] [] [] rfl (fun _ _ h => by cases h) p2.valid
  have hlast : GetElem?.getElem? ([] ++ p2.steps.map DAGResStep.clause) (p2.steps.length - 1) = some [] := by
    simpa using proof_last_getElem? p2
  obtain ⟨kLast, _, hgetLast⟩ := hout_map (p2.steps.length - 1) [] hlast
  rw [List.nil_append] at hgetLast
  obtain ⟨π, hsz, hw⟩ := truncate_to_dagResProof out kLast hout_val hgetLast
  exact ⟨π, Nat.le_trans hsz hout_len, Nat.le_trans hw (dagStepsWidth_le_of_all hout_w)⟩

/-- Tighter single-clause combination: when `B` contains at most one clause (`B.length ≤ 1`),
every `axiomClause d` for `d ∈ B` shares one pre-derived clause index, giving additive size
`≤ 2 * p1.size + p2.size` and additive width `≤ p1.width + p2.width`. -/
private theorem combine_dagRes_steps_singleClause {n : Nat} {F A B : CNF n}
    (hB1 : B.length ≤ 1)
    (p1 : DAGResProof (F ++ A)) (p2 : DAGResProof (F ++ B)) :
    ∃ π : DAGResProof (F ++ clauseOrCNF A B),
      π.size ≤ 2 * p1.size + p2.size ∧
      π.width ≤ p1.width + p2.width := by
  let G := F ++ clauseOrCNF A B
  have hFG : ∀ c ∈ F, c ∈ G := fun c hc => List.mem_append_left _ hc
  cases B with
  | nil =>
      refine ⟨dagResProof_mono (fun c hc => by
        rcases List.mem_append.mp hc with hF | hB
        · exact List.mem_append_left _ hF
        · cases hB) p2, Nat.le_add_left _ _, Nat.le_add_left _ _⟩
  | cons d bs =>
      cases bs with
      | cons _ _ => simp at hB1
      | nil =>
          have hAG : ∀ c ∈ A, c ++ d ∈ G := fun c hc =>
            List.mem_append_right _ (mem_clauseOrCNF_iff.mpr ⟨c, hc, d, List.mem_cons_self, rfl⟩)
          by_cases hdUsed : d ∈ usedAxiomClauses p2.steps
          · have hdw : clauseWidth d ≤ p2.width :=
              clauseWidth_le_dagStepsWidth (mem_usedAxiomClauses_imp_step hdUsed)
            obtain ⟨pre, idxD, hpre_val, hpre_len, hpre_w, hpre_get⟩ :=
              derive_clause_from_shifted d hFG hAG p1 []
            rw [List.nil_append] at hpre_get
            have hreplay : ∀ (steps : List (DAGResStep n)) (prevSrc prevDst : List (Clause n))
                (idxMap : List Nat),
                idxMap.length = prevSrc.length →
                prevDst[idxD]? = some d →
                (∀ (i : Nat) (c : Clause n), prevSrc[i]? = some c →
                  ∃ k, idxMap[i]? = some k ∧ prevDst[k]? = some c) →
                dagStepsValid (F ++ [d]) prevSrc steps = true →
                ∃ (out : List (DAGResStep n)) (outMap : List Nat),
                  dagStepsValid G prevDst out = true ∧
                  out.length = steps.length ∧
                  (∀ st ∈ out, clauseWidth st.clause ≤ dagStepsWidth steps) ∧
                  outMap.length = prevSrc.length + steps.length ∧
                  (∀ (i : Nat) (c : Clause n), GetElem?.getElem? (prevSrc ++ steps.map DAGResStep.clause) i = some c →
                    ∃ k, outMap[i]? = some k ∧
                      GetElem?.getElem? (prevDst ++ out.map DAGResStep.clause) k = some c) := by
              intro steps
              induction steps with
              | nil =>
                  intro prevSrc prevDst idxMap hlen _ hmap _
                  refine ⟨[], idxMap, rfl, rfl, (fun _ h => by cases h), by simpa using hlen, ?_⟩
                  simpa using hmap
              | cons s ss ih =>
                  intro prevSrc prevDst idxMap hlen hD hmap hval
                  simp only [dagStepsValid, Bool.and_eq_true] at hval
                  have hs_valid := hval.1
                  have hss_valid := hval.2
                  have hcw_head : clauseWidth s.clause ≤ dagStepsWidth (s :: ss) :=
                    clauseWidth_le_dagStepsWidth List.mem_cons_self
                  have hcw_tail : dagStepsWidth ss ≤ dagStepsWidth (s :: ss) :=
                    dagStepsWidth_le_of_all fun x hx =>
                      clauseWidth_le_dagStepsWidth (List.mem_cons_of_mem _ hx)
                  have hone : ∃ st : DAGResStep n,
                      st.clause = s.clause ∧ st.isValid G prevDst = true := by
                    cases s with
                    | axiomClause c =>
                        simp only [DAGResStep.isValid, decide_eq_true_eq] at hs_valid
                        rcases List.mem_append.mp hs_valid with hF | hB
                        · exact ⟨.axiomClause c, rfl, decide_eq_true (hFG c hF)⟩
                        · rcases List.mem_singleton.mp hB with rfl
                          refine ⟨.weaken idxD c, rfl, ?_⟩
                          simp only [DAGResStep.isValid, hD]
                          exact List.all_eq_true.mpr fun lt hlt => decide_eq_true hlt
                    | weaken idx c =>
                        refine ⟨.weaken (idxMap[idx]?.getD 0) c, rfl, ?_⟩
                        dsimp only [DAGResStep.isValid] at hs_valid ⊢
                        cases hget : prevSrc[idx]? with
                        | none => rw [hget] at hs_valid; cases hs_valid
                        | some c₀ =>
                            rw [hget] at hs_valid
                            rw [lookup_idxMap (f := id) hmap idx c₀ hget]
                            exact hs_valid
                    | resolve v iL iR c =>
                        refine ⟨.resolve v (idxMap[iL]?.getD 0) (idxMap[iR]?.getD 0) c, rfl, ?_⟩
                        dsimp only [DAGResStep.isValid] at hs_valid ⊢
                        cases hL : prevSrc[iL]? with
                        | none => rw [hL] at hs_valid; cases hs_valid
                        | some cL =>
                            cases hR : prevSrc[iR]? with
                            | none => rw [hL, hR] at hs_valid; cases hs_valid
                            | some cR =>
                                rw [hL, hR] at hs_valid
                                rw [lookup_idxMap (f := id) hmap iL cL hL,
                                  lookup_idxMap (f := id) hmap iR cR hR]
                                exact hs_valid
                  obtain ⟨st, hst_c, hst_v⟩ := hone
                  have hD' : GetElem?.getElem? (prevDst ++ [st.clause]) idxD = some d := by
                    have hlt : idxD < prevDst.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hD; cases hD
                    rw [List.getElem?_append_left hlt]; exact hD
                  have hnew : GetElem?.getElem? (prevDst ++ [st.clause]) prevDst.length =
                      some s.clause := by
                    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hst_c]; rfl
                  have hmap' := extend_idxMap (f := id) hlen hmap hnew
                  obtain ⟨rest, outMap, hrv, hrlen, hrw, hmlen, hrmap⟩ :=
                    ih (prevSrc ++ [s.clause]) (prevDst ++ [st.clause]) (idxMap ++ [prevDst.length])
                      (by simp [hlen]) hD' hmap' hss_valid
                  refine ⟨st :: rest, outMap, ?_, by simp [hrlen], ?_, ?_, ?_⟩
                  · simp only [dagStepsValid, Bool.and_eq_true]; exact ⟨hst_v, hrv⟩
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | h2
                    · rw [hst_c]; exact hcw_head
                    · exact Nat.le_trans (hrw x h2) hcw_tail
                  · simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hmlen ⊢
                    omega
                  · intro i c hi
                    have hsrc : prevSrc ++ (s :: ss).map DAGResStep.clause =
                        (prevSrc ++ [s.clause]) ++ ss.map DAGResStep.clause := by
                      simp [List.append_assoc]
                    have hdst : prevDst ++ (st :: rest).map DAGResStep.clause =
                        (prevDst ++ [st.clause]) ++ rest.map DAGResStep.clause := by
                      simp [List.append_assoc]
                    rw [hsrc] at hi
                    rw [hdst]
                    exact hrmap i c hi
            obtain ⟨out, outMap, hout_val, hout_len, hout_w, _, hout_map⟩ :=
              hreplay p2.steps [] (pre.map DAGResStep.clause) [] rfl hpre_get
                (fun _ _ h => by cases h) p2.valid
            have hlast : GetElem?.getElem? ([] ++ p2.steps.map DAGResStep.clause)
                (p2.steps.length - 1) = some [] := by
              simpa using proof_last_getElem? p2
            obtain ⟨kLast, _, hgetLast⟩ := hout_map (p2.steps.length - 1) [] hlast
            have hcomb_val : dagStepsValid G [] (pre ++ out) = true := by
              rw [dagStepsValid_append_iff, hpre_val, Bool.true_and, List.nil_append]
              exact hout_val
            have hcomb_get : GetElem?.getElem? ((pre ++ out).map DAGResStep.clause) kLast = some [] := by
              simpa [List.map_append] using hgetLast
            obtain ⟨π, hsz, hw⟩ := truncate_to_dagResProof (pre ++ out) kLast hcomb_val hcomb_get
            refine ⟨π, ?_, ?_⟩
            · calc π.size
                  ≤ (pre ++ out).length := hsz
                _ = pre.length + out.length := List.length_append
                _ ≤ 2 * p1.size + p2.size := by rw [hout_len]; exact Nat.add_le_add_right hpre_len _
            · refine Nat.le_trans hw (dagStepsWidth_le_of_all fun st hst => ?_)
              rcases List.mem_append.mp hst with h1 | h2
              · exact Nat.le_trans (hpre_w st h1) (Nat.add_le_add_left hdw _)
              · exact Nat.le_trans (hout_w st h2) (Nat.le_add_left _ _)
          · have hvalF : dagStepsValid G [] p2.steps = true := by
              have haux : ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
                  (∀ s ∈ steps, s ∈ p2.steps) →
                  dagStepsValid (F ++ [d]) prev steps = true →
                  dagStepsValid G prev steps = true := by
                intro steps
                induction steps with
                | nil => intro _ _ _; rfl
                | cons s ss ih =>
                    intro prev hsub hv
                    simp only [dagStepsValid, Bool.and_eq_true] at hv ⊢
                    refine ⟨?_, ih (prev ++ [s.clause])
                      (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hv.2⟩
                    cases s with
                    | axiomClause c =>
                        simp only [DAGResStep.isValid, decide_eq_true_eq] at hv ⊢
                        rcases List.mem_append.mp hv.1 with hF | hB
                        · exact hFG c hF
                        · rcases List.mem_singleton.mp hB with rfl
                          exact False.elim (hdUsed
                            (axiomStep_mem_usedAxiomClauses (hsub _ List.mem_cons_self)))
                    | weaken _ _ => exact hv.1
                    | resolve _ _ _ _ => exact hv.1
              exact haux p2.steps [] (fun _ h => h) p2.valid
            let π : DAGResProof G :=
              { steps := p2.steps, valid := hvalF, nonempty := p2.nonempty, last_nil := p2.last_nil }
            refine ⟨π, Nat.le_add_left _ _, Nat.le_add_left _ _⟩

/-- **Independent Two-Fold Probability Amplification (`randRes_amplify_two`):**
Combines two `RandResProof`s on `F` over the product space `Fin (m₁ * m₂)` via clause-wise
disjunction, multiplying error `(p₁ * p₂) / (q₁ * q₂)` with additive width `w₁ + w₂` and size
`≤ (2 * S₁ + 1) * S₂`. -/
theorem randRes_amplify_two {n : Nat} {F : CNF n} {S₁ w₁ p₁ q₁ S₂ w₂ p₂ q₂ : Nat}
    (p1 : RandResProof F S₁ w₁ p₁ q₁) (p2 : RandResProof F S₂ w₂ p₂ q₂) :
    ∃ π : RandResProof F ((2 * S₁ + 1) * S₂) (w₁ + w₂) (p₁ * p₂) (q₁ * q₂),
      π.numOutcomes = p1.numOutcomes * p2.numOutcomes ∧
      (∀ wA₁ wA₂, p1.AuxWidthLe wA₁ → p2.AuxWidthLe wA₂ → π.AuxWidthLe (wA₁ + wA₂)) := by
  classical
  let m₁ := p1.numOutcomes
  let m₂ := p2.numOutcomes
  have hm₁ : 0 < m₁ := p1.numOutcomes_pos
  have hm₂ : 0 < m₂ := p2.numOutcomes_pos
  let auxComb : Fin (m₁ * m₂) → CNF n := fun ω =>
    clauseOrCNF (p1.aux (finProdFirst hm₂ ω)) (p2.aux (finProdSecond hm₂ ω))
  have hproof : ∀ ω : Fin (m₁ * m₂),
      ∃ δ : DAGResProof (F ++ auxComb ω),
        δ.size ≤ (2 * S₁ + 1) * S₂ ∧ δ.width ≤ w₁ + w₂ := by
    intro ω
    obtain ⟨δ, hsz, hw⟩ :=
      combine_dagRes_steps (p1.proof (finProdFirst hm₂ ω)) (p2.proof (finProdSecond hm₂ ω))
    refine ⟨δ, ?_, ?_⟩
    · calc δ.size
          ≤ (2 * (p1.proof (finProdFirst hm₂ ω)).size + 1) *
              (p2.proof (finProdSecond hm₂ ω)).size := hsz
        _ ≤ (2 * S₁ + 1) * S₂ :=
            Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (p1.size_le _))) (p2.size_le _)
    · exact Nat.le_trans hw (Nat.add_le_add (p1.width_le _) (p2.width_le _))
  let π : RandResProof F ((2 * S₁ + 1) * S₂) (w₁ + w₂) (p₁ * p₂) (q₁ * q₂) :=
    { numOutcomes := m₁ * m₂
      numOutcomes_pos := Nat.mul_pos hm₁ hm₂
      aux := auxComb
      proof := fun ω => Classical.choose (hproof ω)
      size_le := fun ω => (Classical.choose_spec (hproof ω)).1
      width_le := fun ω => (Classical.choose_spec (hproof ω)).2
      errDen_pos := Nat.mul_pos p1.errDen_pos p2.errDen_pos
      err_bound := fun a => by
        have hpred : (fun ω : Fin (m₁ * m₂) => !CNF.eval (auxComb ω) a) =
            (fun ω => !CNF.eval (p1.aux (finProdFirst hm₂ ω)) a &&
              !CNF.eval (p2.aux (finProdSecond hm₂ ω)) a) := by
          funext ω
          dsimp only [auxComb]
          rw [clauseOrCNF_eval, Bool.not_or]
        rw [hpred, filter_finProd_length hm₂ (fun ω => !CNF.eval (p1.aux ω) a) (fun ω => !CNF.eval (p2.aux ω) a)]
        have h1 := p1.err_bound a
        have h2 := p2.err_bound a
        calc ((List.finRange m₁).filter fun ω => !CNF.eval (p1.aux ω) a).length *
              ((List.finRange m₂).filter fun ω => !CNF.eval (p2.aux ω) a).length * (q₁ * q₂)
            = (((List.finRange m₁).filter fun ω => !CNF.eval (p1.aux ω) a).length * q₁) *
              (((List.finRange m₂).filter fun ω => !CNF.eval (p2.aux ω) a).length * q₂) := by
                ac_rfl
          _ ≤ (p₁ * m₁) * (p₂ * m₂) := Nat.mul_le_mul h1 h2
          _ = p₁ * p₂ * (m₁ * m₂) := by ac_rfl }
  refine ⟨π, rfl, fun wA₁ wA₂ hw₁ hw₂ ω => ?_⟩
  exact Nat.le_trans (cnfWidth_clauseOrCNF_le _ _) (Nat.add_le_add (hw₁ _) (hw₂ _))

/-- **Single-Clause Linear-Size Two-Fold Amplification (`randRes_amplify_two_singleClause`):**
When every `p2.aux ω` has at most one clause (`p2.AuxLenLe 1`), independent two-fold
amplification achieves additive size `2 * S₁ + S₂`, additive width `w₁ + w₂`, and product error
`(p₁ * p₂) / (q₁ * q₂)`, preserving the single-clause property when `p1.AuxLenLe 1`. -/
theorem randRes_amplify_two_singleClause {n : Nat} {F : CNF n} {S₁ w₁ p₁ q₁ S₂ w₂ p₂ q₂ : Nat}
    (p1 : RandResProof F S₁ w₁ p₁ q₁) (p2 : RandResProof F S₂ w₂ p₂ q₂)
    (h1₂ : p2.AuxLenLe 1) :
    ∃ π : RandResProof F (2 * S₁ + S₂) (w₁ + w₂) (p₁ * p₂) (q₁ * q₂),
      π.numOutcomes = p1.numOutcomes * p2.numOutcomes ∧
      (p1.AuxLenLe 1 → π.AuxLenLe 1) ∧
      (∀ wA₁ wA₂, p1.AuxWidthLe wA₁ → p2.AuxWidthLe wA₂ → π.AuxWidthLe (wA₁ + wA₂)) := by
  classical
  let m₁ := p1.numOutcomes
  let m₂ := p2.numOutcomes
  have hm₁ : 0 < m₁ := p1.numOutcomes_pos
  have hm₂ : 0 < m₂ := p2.numOutcomes_pos
  let auxComb : Fin (m₁ * m₂) → CNF n := fun ω =>
    clauseOrCNF (p1.aux (finProdFirst hm₂ ω)) (p2.aux (finProdSecond hm₂ ω))
  have hproof : ∀ ω : Fin (m₁ * m₂),
      ∃ δ : DAGResProof (F ++ auxComb ω),
        δ.size ≤ 2 * S₁ + S₂ ∧ δ.width ≤ w₁ + w₂ := by
    intro ω
    obtain ⟨δ, hsz, hw⟩ :=
      combine_dagRes_steps_singleClause (h1₂ (finProdSecond hm₂ ω))
        (p1.proof (finProdFirst hm₂ ω)) (p2.proof (finProdSecond hm₂ ω))
    refine ⟨δ, ?_, ?_⟩
    · exact Nat.le_trans hsz
        (Nat.add_le_add (Nat.mul_le_mul_left 2 (p1.size_le _)) (p2.size_le _))
    · exact Nat.le_trans hw (Nat.add_le_add (p1.width_le _) (p2.width_le _))
  let π : RandResProof F (2 * S₁ + S₂) (w₁ + w₂) (p₁ * p₂) (q₁ * q₂) :=
    { numOutcomes := m₁ * m₂
      numOutcomes_pos := Nat.mul_pos hm₁ hm₂
      aux := auxComb
      proof := fun ω => Classical.choose (hproof ω)
      size_le := fun ω => (Classical.choose_spec (hproof ω)).1
      width_le := fun ω => (Classical.choose_spec (hproof ω)).2
      errDen_pos := Nat.mul_pos p1.errDen_pos p2.errDen_pos
      err_bound := fun a => by
        have hpred : (fun ω : Fin (m₁ * m₂) => !CNF.eval (auxComb ω) a) =
            (fun ω => !CNF.eval (p1.aux (finProdFirst hm₂ ω)) a &&
              !CNF.eval (p2.aux (finProdSecond hm₂ ω)) a) := by
          funext ω
          dsimp only [auxComb]
          rw [clauseOrCNF_eval, Bool.not_or]
        rw [hpred, filter_finProd_length hm₂ (fun ω => !CNF.eval (p1.aux ω) a) (fun ω => !CNF.eval (p2.aux ω) a)]
        have h1 := p1.err_bound a
        have h2 := p2.err_bound a
        calc ((List.finRange m₁).filter fun ω => !CNF.eval (p1.aux ω) a).length *
              ((List.finRange m₂).filter fun ω => !CNF.eval (p2.aux ω) a).length * (q₁ * q₂)
            = (((List.finRange m₁).filter fun ω => !CNF.eval (p1.aux ω) a).length * q₁) *
              (((List.finRange m₂).filter fun ω => !CNF.eval (p2.aux ω) a).length * q₂) := by
                ac_rfl
          _ ≤ (p₁ * m₁) * (p₂ * m₂) := Nat.mul_le_mul h1 h2
          _ = p₁ * p₂ * (m₁ * m₂) := by ac_rfl }
  refine ⟨π, rfl, fun h1₁ ω => ?_, fun wA₁ wA₂ hw₁ hw₂ ω => ?_⟩
  · dsimp only [π, auxComb]
    rw [clauseOrCNF_length]
    exact Nat.mul_le_mul (h1₁ _) (h1₂ _)
  · exact Nat.le_trans (cnfWidth_clauseOrCNF_le _ _) (Nat.add_le_add (hw₁ _) (hw₂ _))

/-- **`t`-Fold Probability Amplification (`randRes_amplify`):**
For any `t ≥ 1`, `t`-fold independent repetition of `π : RandResProof F S w p q` amplifies error
from `p / q` to `p ^ t / q ^ t` with linear width `t * w` and size `≤ (2 * S + 1) ^ t`. -/
theorem randRes_amplify {n : Nat} {F : CNF n} {S w p q : Nat}
    (π : RandResProof F S w p q) :
    ∀ t : Nat, 1 ≤ t →
      ∃ π' : RandResProof F ((2 * S + 1) ^ t) (t * w) (p ^ t) (q ^ t),
        π'.numOutcomes = π.numOutcomes ^ t ∧
        (∀ wA, π.AuxWidthLe wA → π'.AuxWidthLe (t * wA)) := by
  intro t ht
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero 0 ht)
  | succ k ih =>
      cases k with
      | zero =>
          have hS : S ≤ (2 * S + 1) ^ 1 := by simp; omega
          have hw : w ≤ 1 * w := by simp
          have herr : p * q ^ 1 ≤ p ^ 1 * q := by simp
          refine ⟨randRes_mono_bounds π hS hw (by simpa using π.errDen_pos) herr, ?_, ?_⟩
          · simp [randRes_mono_bounds]
          · intro wA hwA ω; simpa [randRes_mono_bounds] using hwA ω
      | succ k' =>
          obtain ⟨πk, hm_k, hwA_k⟩ := ih (Nat.succ_pos k')
          obtain ⟨πc, hm_c, hwA_c⟩ := randRes_amplify_two π πk
          have hS : (2 * S + 1) * (2 * S + 1) ^ (k' + 1) ≤ (2 * S + 1) ^ (k' + 2) := by
            have heq : (2 * S + 1) * (2 * S + 1) ^ (k' + 1) = (2 * S + 1) ^ (k' + 2) := by ring
            rw [heq]
          have hw : w + (k' + 1) * w ≤ (k' + 2) * w := by
            have heq : w + (k' + 1) * w = (k' + 2) * w := by ring
            rw [heq]
          have hq : 0 < q ^ (k' + 2) := Nat.pow_pos π.errDen_pos
          have herr : p * p ^ (k' + 1) * q ^ (k' + 2) ≤ p ^ (k' + 2) * (q * q ^ (k' + 1)) := by
            have hp : p * p ^ (k' + 1) = p ^ (k' + 2) := by ring
            have hqq : q * q ^ (k' + 1) = q ^ (k' + 2) := by ring
            rw [hp, hqq]
          refine ⟨randRes_mono_bounds πc hS hw hq herr, ?_, ?_⟩
          · dsimp only [randRes_mono_bounds]
            rw [hm_c, hm_k]; ring
          · intro wA hwA ω
            have h := hwA_c wA ((k' + 1) * wA) hwA (hwA_k wA hwA) ω
            dsimp only [randRes_mono_bounds]
            have hadd : wA + (k' + 1) * wA = (k' + 2) * wA := by ring
            rwa [hadd] at h

/-- **Linear-Size `t`-Fold Amplification for Single-Clause Auxiliary Sets
(`randRes_amplify_singleClause`):**
When every `π.aux ω` has at most one clause (`π.AuxLenLe 1`), `t`-fold repetition amplifies error
to `p ^ t / q ^ t` with linear size `≤ 2 * t * S` and linear width `t * w`. -/
theorem randRes_amplify_singleClause {n : Nat} {F : CNF n} {S w p q : Nat}
    (π : RandResProof F S w p q) (h1 : π.AuxLenLe 1) :
    ∀ t : Nat, 1 ≤ t →
      ∃ π' : RandResProof F (2 * t * S) (t * w) (p ^ t) (q ^ t),
        π'.numOutcomes = π.numOutcomes ^ t ∧
        π'.AuxLenLe 1 ∧
        (∀ wA, π.AuxWidthLe wA → π'.AuxWidthLe (t * wA)) := by
  intro t ht
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero 0 ht)
  | succ k ih =>
      cases k with
      | zero =>
          have hS : S ≤ 2 * 1 * S := by omega
          have hw : w ≤ 1 * w := by simp
          have herr : p * q ^ 1 ≤ p ^ 1 * q := by simp
          refine ⟨randRes_mono_bounds π hS hw (by simpa using π.errDen_pos) herr, ?_, ?_, ?_⟩
          · simp [randRes_mono_bounds]
          · intro ω; exact h1 ω
          · intro wA hwA ω; simpa [randRes_mono_bounds] using hwA ω
      | succ k' =>
          obtain ⟨πk, hm_k, h1_k, hwA_k⟩ := ih (Nat.succ_pos k')
          obtain ⟨πc, hm_c, h1_c, hwA_c⟩ := randRes_amplify_two_singleClause π πk h1_k
          have hS : 2 * S + 2 * (k' + 1) * S ≤ 2 * (k' + 2) * S := by
            have : 2 * (k' + 2) * S = 2 * S + 2 * (k' + 1) * S := by ring
            omega
          have hw : w + (k' + 1) * w ≤ (k' + 2) * w := by
            have heq : w + (k' + 1) * w = (k' + 2) * w := by ring
            rw [heq]
          have hq : 0 < q ^ (k' + 2) := Nat.pow_pos π.errDen_pos
          have herr : p * p ^ (k' + 1) * q ^ (k' + 2) ≤ p ^ (k' + 2) * (q * q ^ (k' + 1)) := by
            have hp : p * p ^ (k' + 1) = p ^ (k' + 2) := by ring
            have hqq : q * q ^ (k' + 1) = q ^ (k' + 2) := by ring
            rw [hp, hqq]
          refine ⟨randRes_mono_bounds πc hS hw hq herr, ?_, ?_, ?_⟩
          · dsimp only [randRes_mono_bounds]
            rw [hm_c, hm_k]; ring
          · intro ω; exact h1_c h1 ω
          · intro wA hwA ω
            have h := hwA_c wA ((k' + 1) * wA) hwA (hwA_k wA hwA) ω
            dsimp only [randRes_mono_bounds]
            have hadd : wA + (k' + 1) * wA = (k' + 2) * wA := by ring
            rwa [hadd] at h

/-! ## Section 5: Exact Bridges to `MAProofSystem` & `AMProofSystem` -/

/-- **Deterministic `DAGRes` embeds into `MAProofSystem coSatWord` (`dagRes_to_maProofSystem`):**
`DAGResolutionVerifier.dagResVerifier` yields a zero-randomness, perfect-completeness
`MAProofSystem coSatWord` and `AMProofSystem coSatWord`. -/
theorem dagRes_to_maProofSystem :
    ∃ (M : MAProofSystem coSatWord) (A : AMProofSystem coSatWord),
      M.cr = 0 ∧ M.kr = 0 ∧
      (PolyBoundedFor dagResVerifier →
        PolyBoundedMAProofs M ∧ PerfectCompletenessMA M ∧ PolyBoundedAMProofs A) := by
  obtain ⟨M, hcr, hkr, hM⟩ := cookReckhow_to_maProofSystem dagResVerifier
  obtain ⟨A, hAM⟩ := maProofSystem_to_amProofSystem M
  exact ⟨M, A, hcr, hkr, fun hpb =>
    let ⟨hm, hpc⟩ := hM hpb
    ⟨hm, hpc, hAM hm⟩⟩

open Classical in
/-- **Coin-Indexed `RandRes` Completeness & `1/3` Soundness (`randRes_to_maProof`):**
Given a CNF `F : CNF n` (`0 < n`), coin length `rLen`, and an auxiliary clause map
`auxWord : BinaryMachine.Word → CNF n` whose falsification rate over `wordsOfLen rLen` is at most
`errNum / errDen` for every assignment `a : Assignment n`:
1. *(Perfect `MA`/`AM` Completeness)* If every `r ∈ wordsOfLen rLen` admits a `DAGResProof` of
   `F ++ auxWord r`, then every coin string `r ∈ wordsOfLen rLen` admits a concrete proof word `pf`
   accepted by `checkDAGResProof (encodeFormula (F ++ auxWord r).toFormula) pf = true` (`100%`
   acceptance over all `2 ^ rLen` coin strings!).
2. *(Soundness Error `≤ errNum / errDen`)* Conversely, if `F` is satisfiable (`¬F.Unsatisfiable`),
   then the number of coin strings `r ∈ wordsOfLen rLen` admitting **any** `pf` accepted by
   `checkDAGResProof (encodeFormula (F ++ auxWord r).toFormula) pf = true` satisfies
   `count * errDen ≤ errNum * 2 ^ rLen` (in particular, `≤ (1/3) * 2 ^ rLen` when
   `errNum = 1, errDen = 3`). -/
theorem randRes_to_maProof {n rLen errNum errDen : Nat} (hn : 0 < n) (F : CNF n)
    (auxWord : BinaryMachine.Word → CNF n)
    (herr : ∀ a : Assignment n,
      ((wordsOfLen rLen).filter fun r => !CNF.eval (auxWord r) a).length * errDen ≤
        errNum * 2 ^ rLen) :
    ((∀ r ∈ wordsOfLen rLen, Nonempty (DAGResProof (F ++ auxWord r))) →
      ((wordsOfLen rLen).filter fun r =>
        decide (∃ pf : List Bool,
          checkDAGResProof (encodeFormula (F ++ auxWord r).toFormula) pf = true)).length =
        2 ^ rLen) ∧
    (¬F.Unsatisfiable →
      ((wordsOfLen rLen).filter fun r =>
        decide (∃ pf : List Bool,
          checkDAGResProof (encodeFormula (F ++ auxWord r).toFormula) pf = true)).length * errDen ≤
        errNum * 2 ^ rLen) := by
  refine ⟨fun hall => ?_, fun hsat => ?_⟩
  · have hfilt : (wordsOfLen rLen).filter (fun r =>
        decide (∃ pf : List Bool,
          checkDAGResProof (encodeFormula (F ++ auxWord r).toFormula) pf = true)) =
        wordsOfLen rLen := by
      apply filter_eq_self_of_all
      intro r hr
      obtain ⟨π⟩ := hall r hr
      exact decide_eq_true ⟨_, checkDAGResProof_complete hn π⟩
    rw [hfilt, wordsOfLen_length]
  · have hex_a : ∃ a : Assignment n, CNF.eval F a = true := by
      by_contra hno
      apply hsat
      intro a
      cases h : CNF.eval F a with
      | false => rfl
      | true => exact False.elim (hno ⟨a, h⟩)
    obtain ⟨a, hFa⟩ := hex_a
    have hle : ((wordsOfLen rLen).filter fun r =>
        decide (∃ pf : List Bool,
          checkDAGResProof (encodeFormula (F ++ auxWord r).toFormula) pf = true)).length ≤
        ((wordsOfLen rLen).filter fun r => !CNF.eval (auxWord r) a).length := by
      apply filter_length_le_of_imp
      intro r _ hacc
      obtain ⟨pf, hpf⟩ := of_decide_eq_true hacc
      have hunsat : (F ++ auxWord r).Unsatisfiable :=
        (CNF.unsat_iff_unSatWord (F ++ auxWord r)).mpr (checkDAGResProof_sound hpf)
      have hfa := hunsat a
      rw [cnf_eval_append, hFa, Bool.true_and] at hfa
      rw [hfa]; rfl
    exact Nat.le_trans (Nat.mul_le_mul_right errDen hle) (herr a)

open Classical in
/-- **Poly-Time-Samplable Random Resolution Compiles into `AMProofSystem unSatWord`
(`polySampledRandRes_to_amProofSystem`):**
If a `CorePolyTimeFn` sampler `sampleAux : Word → Word` maps `(x, r)` to an auxiliary-extended
instance `x_r` (with `rLen = cr * (|x| + 1)^kr`) such that:
- every `x` with `unSatWord x = true` has a `DAGRes`-verifiable `x_r` on at least `2/3` of
  `r ∈ wordsOfLen rLen`, and
- every `x` with `unSatWord x = false` has `unSatWord x_r = true` on at most `1/3` of
  `r ∈ wordsOfLen rLen` (as guaranteed by the `RandRes` `≤ 1/3` falsification error bound),
then `sampleAux` paired with `dagResVerifier` compiles into an `AMProofSystem unSatWord`, and
polynomial proof bounds trigger `InBM_AM unSatWord` and the Boppana–Håstad–Zachos Polynomial
Hierarchy collapse (`PH = Σ₂ᵖ = Π₂ᵖ`). -/
theorem polySampledRandRes_to_amProofSystem
    (sampleAux : BinaryMachine.Word → BinaryMachine.Word)
    (hSample : CorePolyTimeFn sampleAux)
    (cr kr : Nat)
    (hComplete : ∀ x : BinaryMachine.Word, OptimalProofSystems.unSatWord x = true →
      2 * 2 ^ (cr * (x.length + 1) ^ kr) ≤
        3 * ((wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r =>
          decide (∃ pf : BinaryMachine.Word,
            dagResVerifier.accepts (sampleAux (pairWord x r)) pf = true)).length)
    (hSound : ∀ x : BinaryMachine.Word, OptimalProofSystems.unSatWord x = false →
      3 * ((wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r =>
        decide (coSatWord (sampleAux (pairWord x r)) = true)).length ≤
        2 ^ (cr * (x.length + 1) ^ kr)) :
    ∃ A : AMProofSystem OptimalProofSystems.unSatWord,
      A.cr = cr ∧ A.kr = kr ∧
      (∀ (cw kw : Nat),
        (∀ x : BinaryMachine.Word, OptimalProofSystems.unSatWord x = true →
          2 * 2 ^ (cr * (x.length + 1) ^ kr) ≤
            3 * ((wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r =>
              decide (∃ pf : BinaryMachine.Word,
                pf.length ≤ cw * (x.length + 1) ^ kw ∧
                dagResVerifier.accepts (sampleAux (pairWord x r)) pf = true)).length) →
        PolyBoundedAMProofs A ∧
        InBM_AM OptimalProofSystems.unSatWord ∧
        (∀ L : BinaryMachine.Word → Bool, InBM_PH L → InBM_SigmaP 2 L) ∧
        (∀ L : BinaryMachine.Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L)) := by
  classical
  let R0 : BinaryMachine.Word → Bool := fun w =>
    (BinaryMachine.evaluate dagResVerifier.prog w
      (dagResVerifier.c * (w.length + 1) ^ dagResVerifier.k) == some true)
  have hR0 : CorePolyTimeFn (fun w => [R0 w]) := by
    refine (inBM_P_iff_corePolyTimeFn_singleton R0).mp
      ((inBM_P_iff_satInP R0).mpr ⟨dagResVerifier.prog, dagResVerifier.c, dagResVerifier.k, fun w => ?_⟩)
    obtain ⟨b, hb⟩ := dagResVerifier.total w
    simp only [R0, hb]
    cases b <;> rfl
  let R : BinaryMachine.Word → Bool := fun z =>
    R0 (pairWord (sampleAux (fstWord z)) (sndWord z))
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    core_comp hR0 (core_pair (core_comp hSample core_fst) core_snd)
  obtain ⟨prog, c, k, hprog⟩ :=
    (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  have hR_pair : ∀ x r pf : BinaryMachine.Word,
      R (pairWord (pairWord x r) pf) = dagResVerifier.accepts (sampleAux (pairWord x r)) pf := by
    intro x r pf
    dsimp only [R, R0]
    rw [fstWord_pairWord, sndWord_pairWord, PolyTimeTransducerBridge.pairWord_eq_pairProof]
    rfl
  let A : AMProofSystem OptimalProofSystems.unSatWord :=
    { prog := prog
      c := c
      k := k
      cr := cr
      kr := kr
      total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        refine Nat.le_trans (hComplete x hx) (Nat.mul_le_mul_left 3
          (filter_length_le_of_imp _ fun r _ hr => ?_))
        obtain ⟨pf, hpf⟩ := of_decide_eq_true hr
        refine decide_eq_true ⟨pf, ?_⟩
        rw [hprog, hR_pair, hpf]
      sound := fun x hx => by
        refine Nat.le_trans (Nat.mul_le_mul_left 3
          (filter_length_le_of_imp _ fun r _ hr => ?_)) (hSound x hx)
        obtain ⟨pf, hpf⟩ := of_decide_eq_true hr
        rw [hprog, hR_pair] at hpf
        exact decide_eq_true (dagResVerifier.accepts_sound (Option.some.inj hpf)) }
  refine ⟨A, rfl, rfl, fun cw kw hpb => ?_⟩
  have hA_pb : PolyBoundedAMProofs A := by
    refine ⟨cw, kw, fun x hx => ?_⟩
    refine Nat.le_trans (hpb x hx) (Nat.mul_le_mul_left 3
      (filter_length_le_of_imp _ fun r _ hr => ?_))
    obtain ⟨pf, hlen, hacc⟩ := of_decide_eq_true hr
    refine decide_eq_true ⟨pf, hlen, ?_⟩
    change (BinaryMachine.evaluate prog (pairWord (pairWord x r) pf) _ == some true) = true
    rw [hprog, hR_pair, hacc]; rfl
  have hInAM : InBM_AM OptimalProofSystems.unSatWord := ⟨A, hA_pb⟩
  have hCol := unSatWord_in_AM_implies_ph_collapse_sigma2 hInAM
  exact ⟨hA_pb, hInAM, hCol.1, hCol.2.2.1⟩

end PNP.RandomResolutionCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kozen83FixedPointParityGameCore
import Mathlib.Logic.Relation

/-!
# Modal μ-Calculus: Exact Embeddings of CTL and PDL, Kozen Axiom Soundness, and Expressiveness Separations

This module establishes the embedding, proof-theoretic soundness, and strict expressiveness
results of Dexter Kozen, *"Results on the propositional μ-calculus"*, *Theoretical Computer
Science* 27(3):333–354 (December 1983, `doi:10.1016/0304-3975(82)90125-6`), together with
alternation-depth-2 Büchi fairness (`infOftenMu`) and strict separations over Hennessy–Milner
logic (`HML`) and Computation Tree Logic (`CTL`), crediting Emerson & Halpern (1986), Emerson &
Jutla (1991), Walukiewicz (1995/2000), Bradfield & Stirling (2007), and prior Coq/Isabelle/Lean
formalizations of modal `μ`-calculus embeddings.

## Main Definitions and Results

1. **Exact Faithful Embedding of `CTL` into `L_μ` (`CTLForm`, `ctlSat`, `ctlToMu`,
   `kozen83_ctl_embedding_exact`)**: translates `EX`, `AX`, `EF`, `AF`, `EG`, `AG`, `EU`, `AU`,
   and negation (via `MuForm.dual`) into closed `L_μ` formulas and proves exact semantic
   equivalence on every serial Kripke structure (finite or infinite).
2. **Exact Faithful Embedding of `PDL` into `L_μ` (`PDLProg`, `PDLForm`, `pdlRel`, `pdlSat`,
   `pdlToMu`, `kozen83_pdl_embedding_exact`)**: translates sequential composition `[α;β]φ`,
   nondeterministic choice `[α∪β]φ`, tests `[?ψ]φ`, and Kleene star `[α*]φ ↦ νX. φ ∧ [α]X`
   with fresh-variable avoidance and proves exact semantic equivalence on arbitrary LTSs.
3. **Kozen's Axiomatic Proof System & Soundness (`KozenEntails`, `KozenProof`,
   `kozen83_axioms_sound`, `kozen83_proof_sound`)**: formalizes Kozen's modal-`μ` axioms
   (Boolean/PNF laws, modal `K`, necessitation, `μ`/`ν`-unfolding, Park induction/coinduction)
   and proves soundness over all `MuLTS` models.
4. **Strict Expressiveness Separations (`HML ⊊ L_μ`, `CTL ⊊ L_μ`, and Alternation-Depth-2
   Fairness)**:
   - `evenStepP p := νX. p ∧ [•][•]X`: exact characterization `kozen83_evenStepP_exact` and
     unconditional separation **`CTL ⊊ L_μ`** (`kozen83_ctl_strict_subset_mu`) via even vs. odd
     cycle distance invariance.
   - `reachMu p := μX. p ∨ ⟨•⟩X`: unconditional separation **`HML ⊊ L_μ`**
     (`kozen83_hml_strict_subset_mu`) via bounded-depth chain locality.
   - `infOftenMu p := νX. μY. (p ∧ ⟨•⟩X) ∨ ⟨•⟩Y` (`altDepth = 2`): exact Büchi path
     characterization (`kozen83_infOften_exact`).
5. **Kernel-Verified Concrete Witnesses (`decide` / `rfl`)**: certifies `decideMuSat` on
   concrete 2-, 3-, and 4-state `FinMuLTS` cycles and lassos for `evenStepP`, `infOftenMu`,
   `ctlToMu`, and De Morgan dualization identities.
-/

namespace PNP.Kozen83CTLEmbeddingAndBisimTheorem

open PNP.Kozen83MuCalcSyntaxKripkeCore
open PNP.Kozen83FixedPointParityGameCore

/-! ## Section 1: Exact Faithful Embedding of `CTL` into `L_μ` -/

/-- A single-action Kripke structure `M : MuLTS S AP Unit` is serial if every state has at least
one outgoing transition. -/
def IsSerial {S AP : Type} (M : MuLTS S AP Unit) : Prop :=
  ∀ s : S, ∃ t : S, t ∈ M.step () s

/-- An infinite path `π : Nat → S` through a single-action Kripke structure `M`. -/
def IsPath {S AP : Type} (M : MuLTS S AP Unit) (π : Nat → S) : Prop :=
  ∀ i : Nat, π (i + 1) ∈ M.step () (π i)

/-- Every state of a serial Kripke structure starts at least one infinite path. -/
theorem exists_path_of_serial {S AP : Type} {M : MuLTS S AP Unit} (hser : IsSerial M) (s : S) :
    ∃ π : Nat → S, π 0 = s ∧ IsPath M π := by
  let nextS : S → S := fun u => Classical.choose (hser u)
  refine ⟨fun n => nextS^[n] s, rfl, fun i => ?_⟩
  change nextS^[i + 1] s ∈ M.step () (nextS^[i] s)
  rw [Function.iterate_succ_apply' nextS i s]
  exact Classical.choose_spec (hser (nextS^[i] s))

/-- Syntax of Computation Tree Logic (`CTL`) over atomic propositions `AP`. -/
inductive CTLForm (AP : Type) : Type where
  -- Logical truth `⊤`.
  | tt : CTLForm AP
  -- Logical falsehood `⊥`.
  | ff : CTLForm AP
  -- Atomic proposition `p`.
  | atom : AP → CTLForm AP
  -- Classical negation `¬φ`.
  | neg : CTLForm AP → CTLForm AP
  -- Conjunction `φ ∧ ψ`.
  | and : CTLForm AP → CTLForm AP → CTLForm AP
  -- Disjunction `φ ∨ ψ`.
  | or : CTLForm AP → CTLForm AP → CTLForm AP
  -- Existential next `EX φ`.
  | ex : CTLForm AP → CTLForm AP
  -- Universal next `AX φ`.
  | ax : CTLForm AP → CTLForm AP
  -- Existential eventually `EF φ`.
  | ef : CTLForm AP → CTLForm AP
  -- Universal eventually `AF φ`.
  | af : CTLForm AP → CTLForm AP
  -- Existential globally `EG φ`.
  | eg : CTLForm AP → CTLForm AP
  -- Universal globally `AG φ`.
  | ag : CTLForm AP → CTLForm AP
  -- Existential until `E[φ U ψ]`.
  | eu : CTLForm AP → CTLForm AP → CTLForm AP
  -- Universal until `A[φ U ψ]`.
  | au : CTLForm AP → CTLForm AP → CTLForm AP
  deriving DecidableEq, Repr

/-- Standard branching-time Kripke semantics of `CTL` over infinite paths. -/
def ctlSat {S AP : Type} (M : MuLTS S AP Unit) : S → CTLForm AP → Prop
  | _, .tt => True
  | _, .ff => False
  | s, .atom p => s ∈ M.val p
  | s, .neg φ => ¬ ctlSat M s φ
  | s, .and φ ψ => ctlSat M s φ ∧ ctlSat M s ψ
  | s, .or φ ψ => ctlSat M s φ ∨ ctlSat M s ψ
  | s, .ex φ => ∃ t ∈ M.step () s, ctlSat M t φ
  | s, .ax φ => ∀ t ∈ M.step () s, ctlSat M t φ
  | s, .ef φ => ∃ π, π 0 = s ∧ IsPath M π ∧ ∃ k, ctlSat M (π k) φ
  | s, .af φ => ∀ π, π 0 = s → IsPath M π → ∃ k, ctlSat M (π k) φ
  | s, .eg φ => ∃ π, π 0 = s ∧ IsPath M π ∧ ∀ k, ctlSat M (π k) φ
  | s, .ag φ => ∀ π, π 0 = s → IsPath M π → ∀ k, ctlSat M (π k) φ
  | s, .eu φ ψ =>
      ∃ π, π 0 = s ∧ IsPath M π ∧ ∃ k, ctlSat M (π k) ψ ∧ ∀ i < k, ctlSat M (π i) φ
  | s, .au φ ψ =>
      ∀ π, π 0 = s → IsPath M π → ∃ k, ctlSat M (π k) ψ ∧ ∀ i < k, ctlSat M (π i) φ

/-- Exact translation from `CTL` to closed PNF modal `μ`-calculus formulas (`ctlToMu`). -/
def ctlToMu {AP : Type} : CTLForm AP → MuForm AP Unit
  | .tt => .tt
  | .ff => .ff
  | .atom p => .atom p
  | .neg φ => (ctlToMu φ).dual
  | .and φ ψ => .and (ctlToMu φ) (ctlToMu ψ)
  | .or φ ψ => .or (ctlToMu φ) (ctlToMu ψ)
  | .ex φ => .dia () (ctlToMu φ)
  | .ax φ => .box () (ctlToMu φ)
  | .ef φ => .mu 0 (.or (ctlToMu φ) (.dia () (.fvar 0)))
  | .af φ => .mu 0 (.or (ctlToMu φ) (.and (.box () (.fvar 0)) (.dia () .tt)))
  | .eg φ => .nu 0 (.and (ctlToMu φ) (.dia () (.fvar 0)))
  | .ag φ => .nu 0 (.and (ctlToMu φ) (.box () (.fvar 0)))
  | .eu φ ψ => .mu 0 (.or (ctlToMu ψ) (.and (ctlToMu φ) (.dia () (.fvar 0))))
  | .au φ ψ => .mu 0 (.or (ctlToMu ψ) (.and (ctlToMu φ) (.and (.box () (.fvar 0)) (.dia () .tt))))

/-- Every translated `CTL` formula `ctlToMu φ` is closed (`freeVars = ∅`). -/
theorem ctlToMu_closed {AP : Type} (φ : CTLForm AP) : (ctlToMu φ).IsClosed := by
  induction φ with
  | tt | ff | atom _ => rfl
  | neg _ ih => exact MuForm.isClosed_dual.mpr ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      simp only [ctlToMu, MuForm.IsClosed, MuForm.freeVars]
      rw [ih₁, ih₂]; simp
  | ex _ ih | ax _ ih => exact ih
  | ef _ ih =>
      simp only [ctlToMu, MuForm.IsClosed, MuForm.freeVars]
      rw [ih]; simp
  | af _ ih =>
      simp only [ctlToMu, MuForm.IsClosed, MuForm.freeVars]
      rw [ih]; simp
  | eg _ ih =>
      simp only [ctlToMu, MuForm.IsClosed, MuForm.freeVars]
      rw [ih]; simp
  | ag _ ih =>
      simp only [ctlToMu, MuForm.IsClosed, MuForm.freeVars]
      rw [ih]; simp
  | eu _ _ ih₁ ih₂ =>
      simp only [ctlToMu, MuForm.IsClosed, MuForm.freeVars]
      rw [ih₁, ih₂]; simp
  | au _ _ ih₁ ih₂ =>
      simp only [ctlToMu, MuForm.IsClosed, MuForm.freeVars]
      rw [ih₁, ih₂]; simp

private theorem eu_mu_exact {S AP : Type} (M : MuLTS S AP Unit) (hser : IsSerial M)
    (ρ : Nat → Set S) {φ ψ : MuForm AP Unit} (hφ : φ.IsClosed) (hψ : ψ.IsClosed) (s : S) :
    (∃ π, π 0 = s ∧ IsPath M π ∧ ∃ k, π k ∈ muDenote M ρ ψ ∧ ∀ i < k, π i ∈ muDenote M ρ φ) ↔
      s ∈ muDenote M ρ (.mu 0 (.or ψ (.and φ (.dia () (.fvar 0))))) := by
  let L := muDenote M ρ (.mu 0 (.or ψ (.and φ (.dia () (.fvar 0)))))
  have hunf : L = muDenote M ρ ψ ∪ (muDenote M ρ φ ∩ diaOp M () L) := by
    change muDenote M ρ (.mu 0 (.or ψ (.and φ (.dia () (.fvar 0))))) = _
    rw [kozen83_mu_unfold]
    simp only [muDenote_or, muDenote_and, muDenote_dia, muDenote_fvar, updateEnv, ↓reduceIte]
    rw [muDenote_closed M hψ _ ρ, muDenote_closed M hφ _ ρ]
  constructor
  · rintro ⟨π, h0, hpath, k, hk, hpre⟩
    subst h0
    have hmem : ∀ n (π' : Nat → S), IsPath M π' → π' n ∈ muDenote M ρ ψ →
        (∀ i < n, π' i ∈ muDenote M ρ φ) → π' 0 ∈ L := by
      intro n
      induction n with
      | zero =>
          intro π' _ h0ψ _
          rw [hunf]; exact Or.inl h0ψ
      | succ n ih =>
          intro π' hp hψ' hφ'
          rw [hunf]
          right
          refine ⟨hφ' 0 (Nat.zero_lt_succ n), π' 1, hp 0, ?_⟩
          exact ih (fun i => π' (i + 1)) (fun i => hp (i + 1)) hψ'
            (fun i hi => hφ' (i + 1) (Nat.succ_lt_succ hi))
    exact hmem k π hpath hk hpre
  · intro hs
    let B : Set S := {u | ∃ π, π 0 = u ∧ IsPath M π ∧
      ∃ k, π k ∈ muDenote M ρ ψ ∧ ∀ i < k, π i ∈ muDenote M ρ φ}
    have hpre : muDenote M (updateEnv ρ 0 B) (.or ψ (.and φ (.dia () (.fvar 0)))) ⊆ B := by
      intro u hu
      simp only [muDenote_or, muDenote_and, muDenote_dia, muDenote_fvar, updateEnv, ↓reduceIte,
        Set.mem_union, Set.mem_inter_iff] at hu
      rw [muDenote_closed M hψ _ ρ, muDenote_closed M hφ _ ρ] at hu
      rcases hu with huψ | ⟨huφ, v, hv, ⟨π, hπ0, hpath, k, hk, hlt⟩⟩
      · obtain ⟨π, hπ0, hpath⟩ := exists_path_of_serial hser u
        exact ⟨π, hπ0, hpath, 0, hπ0 ▸ huψ, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      · let π' : Nat → S := fun i => match i with | 0 => u | i + 1 => π i
        refine ⟨π', rfl, ?_, k + 1, hk, fun i hi => ?_⟩
        · intro i; cases i with
          | zero => simpa [π', hπ0] using hv
          | succ i => exact hpath i
        · cases i with
          | zero => exact huφ
          | succ i => exact hlt i (Nat.lt_of_succ_lt_succ hi)
    exact kozen83_mu_park_induction M ρ 0 _ B hpre hs

private theorem eg_nu_exact {S AP : Type} (M : MuLTS S AP Unit) (ρ : Nat → Set S)
    {φ : MuForm AP Unit} (hφ : φ.IsClosed) (s : S) :
    (∃ π, π 0 = s ∧ IsPath M π ∧ ∀ k, π k ∈ muDenote M ρ φ) ↔
      s ∈ muDenote M ρ (.nu 0 (.and φ (.dia () (.fvar 0)))) := by
  let G := muDenote M ρ (.nu 0 (.and φ (.dia () (.fvar 0))))
  have hunf : G = muDenote M ρ φ ∩ diaOp M () G := by
    change muDenote M ρ (.nu 0 (.and φ (.dia () (.fvar 0)))) = _
    rw [kozen83_nu_unfold]
    simp only [muDenote_and, muDenote_dia, muDenote_fvar, updateEnv, ↓reduceIte]
    rw [muDenote_closed M hφ _ ρ]
  constructor
  · rintro ⟨π, h0, hpath, hall⟩
    let B : Set S := {u | ∃ π', π' 0 = u ∧ IsPath M π' ∧ ∀ k, π' k ∈ muDenote M ρ φ}
    have hpost : B ⊆ muDenote M (updateEnv ρ 0 B) (.and φ (.dia () (.fvar 0))) := by
      rintro u ⟨π', hπ0, hp, ha⟩
      simp only [muDenote_and, muDenote_dia, muDenote_fvar, updateEnv, ↓reduceIte,
        Set.mem_inter_iff]
      rw [muDenote_closed M hφ _ ρ]
      exact ⟨hπ0 ▸ ha 0, π' 1, hπ0 ▸ hp 0, fun i => π' (i + 1), rfl,
        fun i => hp (i + 1), fun i => ha (i + 1)⟩
    exact kozen83_nu_park_coinduction M ρ 0 _ B hpost ⟨π, h0, hpath, hall⟩
  · intro hs
    have hstep : ∀ u ∈ G, u ∈ muDenote M ρ φ ∧ ∃ v ∈ M.step () u, v ∈ G := by
      intro u hu; rw [hunf] at hu; exact hu
    let stepG : {u // u ∈ G} → {u // u ∈ G} := fun ⟨u, hu⟩ =>
      ⟨Classical.choose (hstep u hu).2, (Classical.choose_spec (hstep u hu).2).2⟩
    let seq : Nat → {u // u ∈ G} := fun n => stepG^[n] ⟨s, hs⟩
    refine ⟨fun n => (seq n).1, rfl, fun i => ?_, fun k => (hstep (seq k).1 (seq k).2).1⟩
    change (seq (i + 1)).1 ∈ M.step () (seq i).1
    have h1 : seq (i + 1) = stepG (seq i) := Function.iterate_succ_apply' stepG i ⟨s, hs⟩
    rw [h1]
    exact (Classical.choose_spec (hstep (seq i).1 (seq i).2).2).1

private theorem ag_nu_exact {S AP : Type} (M : MuLTS S AP Unit) (hser : IsSerial M)
    (ρ : Nat → Set S) {φ : MuForm AP Unit} (hφ : φ.IsClosed) (s : S) :
    (∀ π, π 0 = s → IsPath M π → ∀ k, π k ∈ muDenote M ρ φ) ↔
      s ∈ muDenote M ρ (.nu 0 (.and φ (.box () (.fvar 0)))) := by
  let G := muDenote M ρ (.nu 0 (.and φ (.box () (.fvar 0))))
  have hunf : G = muDenote M ρ φ ∩ boxOp M () G := by
    change muDenote M ρ (.nu 0 (.and φ (.box () (.fvar 0)))) = _
    rw [kozen83_nu_unfold]
    simp only [muDenote_and, muDenote_box, muDenote_fvar, updateEnv, ↓reduceIte]
    rw [muDenote_closed M hφ _ ρ]
  constructor
  · intro hall
    let B : Set S := {u | ∀ π, π 0 = u → IsPath M π → ∀ k, π k ∈ muDenote M ρ φ}
    have hpost : B ⊆ muDenote M (updateEnv ρ 0 B) (.and φ (.box () (.fvar 0))) := by
      intro u hu
      simp only [muDenote_and, muDenote_box, muDenote_fvar, updateEnv, ↓reduceIte,
        Set.mem_inter_iff]
      rw [muDenote_closed M hφ _ ρ]
      refine ⟨?_, fun v hv π hπ0 hpath k => ?_⟩
      · obtain ⟨π, hπ0, hpath⟩ := exists_path_of_serial hser u
        exact hπ0 ▸ hu π hπ0 hpath 0
      · let π' : Nat → S := fun i => match i with | 0 => u | i + 1 => π i
        have hp' : IsPath M π' := fun i => by
          cases i with
          | zero => simpa [π', hπ0] using hv
          | succ i => exact hpath i
        exact hu π' rfl hp' (k + 1)
    exact kozen83_nu_park_coinduction M ρ 0 _ B hpost hall
  · intro hs π h0 hpath k
    have hG : ∀ n, π n ∈ G := by
      intro n
      induction n with
      | zero => rw [h0]; exact hs
      | succ n ih =>
          rw [hunf] at ih
          exact ih.2 (π (n + 1)) (hpath n)
    have hk := hG k
    rw [hunf] at hk
    exact hk.1

private theorem au_mu_exact {S AP : Type} (M : MuLTS S AP Unit) (hser : IsSerial M)
    (ρ : Nat → Set S) {φ ψ : MuForm AP Unit} (hφ : φ.IsClosed) (hψ : ψ.IsClosed) (s : S) :
    (∀ π, π 0 = s → IsPath M π → ∃ k, π k ∈ muDenote M ρ ψ ∧ ∀ i < k, π i ∈ muDenote M ρ φ) ↔
      s ∈ muDenote M ρ (.mu 0 (.or ψ (.and φ (.and (.box () (.fvar 0)) (.dia () .tt))))) := by
  let F_form : MuForm AP Unit :=
    .mu 0 (.or ψ (.and φ (.and (.box () (.fvar 0)) (.dia () .tt))))
  have hF_closed : F_form.IsClosed := by
    simp only [F_form, MuForm.IsClosed, MuForm.freeVars]
    rw [hφ, hψ]; simp
  constructor
  · intro hall
    by_contra hnot
    have hdual : s ∈ muDenote M ρ F_form.dual := by
      rw [kozen83_dual_complement_closed M hF_closed ρ]
      exact hnot
    let G := muDenote M ρ F_form.dual
    have hstep : ∀ u ∈ G, u ∉ muDenote M ρ ψ ∧
        (u ∉ muDenote M ρ φ ∨ ∃ v ∈ M.step () u, v ∈ G) := by
      intro u hu
      change u ∈ muDenote M ρ
        (.nu 0 (.and ψ.dual (.or φ.dual (.or (.dia () (.fvar 0)) (.box () .ff))))) at hu
      rw [kozen83_nu_unfold] at hu
      simp only [muDenote_and, muDenote_or, muDenote_dia, muDenote_box, muDenote_ff,
        muDenote_fvar, updateEnv, ↓reduceIte, Set.mem_inter_iff, Set.mem_union] at hu
      rw [kozen83_dual_complement_closed M hψ, kozen83_dual_complement_closed M hφ,
          muDenote_closed M hψ _ ρ, muDenote_closed M hφ _ ρ] at hu
      refine ⟨hu.1, ?_⟩
      rcases hu.2 with hnφ | hdia | hboxff
      · exact Or.inl hnφ
      · exact Or.inr hdia
      · obtain ⟨t, ht⟩ := hser u
        exact False.elim (hboxff t ht)
    -- Build an infinite path staying in G whenever possible
    let nextS : S → S := fun u =>
      @dite _ (∃ v ∈ M.step () u, v ∈ G) (Classical.propDecidable _)
        (fun hex => Classical.choose hex)
        (fun _ => Classical.choose (hser u))
    let π : Nat → S := fun n => nextS^[n] s
    have hpath : IsPath M π := by
      intro i
      rw [show π (i + 1) = nextS (π i) from Function.iterate_succ_apply' nextS i s]
      unfold nextS
      split_ifs with hex
      · exact (Classical.choose_spec hex).1
      · exact Classical.choose_spec (hser (π i))
    obtain ⟨k, hkψ, hkφ⟩ := hall π rfl hpath
    have hstay : ∀ i ≤ k, π i ∈ G := by
      intro i hi
      induction i with
      | zero => exact hdual
      | succ i ih =>
          have hGi := ih (Nat.le_of_succ_le hi)
          have hφi := hkφ i hi
          obtain ⟨_, hrest⟩ := hstep (π i) hGi
          have hex : ∃ v ∈ M.step () (π i), v ∈ G := by
            rcases hrest with hnφ | hex
            · exact absurd hφi hnφ
            · exact hex
          rw [show π (i + 1) = nextS (π i) from Function.iterate_succ_apply' nextS i s]
          simp only [nextS, hex, ↓reduceDIte]
          exact (Classical.choose_spec hex).2
    exact (hstep (π k) (hstay k le_rfl)).1 hkψ
  · intro hs
    let B : Set S := {u | ∀ π, π 0 = u → IsPath M π →
      ∃ k, π k ∈ muDenote M ρ ψ ∧ ∀ i < k, π i ∈ muDenote M ρ φ}
    have hpre : muDenote M (updateEnv ρ 0 B)
        (.or ψ (.and φ (.and (.box () (.fvar 0)) (.dia () .tt)))) ⊆ B := by
      intro u hu π hπ0 hpath
      simp only [muDenote_or, muDenote_and, muDenote_box, muDenote_dia, muDenote_tt,
        muDenote_fvar, updateEnv, ↓reduceIte, Set.mem_union, Set.mem_inter_iff] at hu
      rw [muDenote_closed M hψ _ ρ, muDenote_closed M hφ _ ρ] at hu
      rcases hu with huψ | ⟨huφ, hbox, _⟩
      · exact ⟨0, hπ0 ▸ huψ, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      · have h1B : π 1 ∈ B := hbox (π 1) (hπ0 ▸ hpath 0)
        obtain ⟨k, hkψ, hkφ⟩ := h1B (fun i => π (i + 1)) rfl (fun i => hpath (i + 1))
        refine ⟨k + 1, hkψ, fun i hi => ?_⟩
        cases i with
        | zero => exact hπ0 ▸ huφ
        | succ i => exact hkφ i (Nat.lt_of_succ_lt_succ hi)
    exact kozen83_mu_park_induction M ρ 0 _ B hpre hs

/-- **Flagship Theorem 2A (Kozen 1983 §3 — Exact Faithful Embedding of `CTL` into `L_μ`):**
on every serial Kripke structure `M`, every `CTL` formula `φ` is semantically equivalent to its
closed `L_μ` translation `ctlToMu φ`. -/
theorem kozen83_ctl_embedding_exact {S AP : Type} (M : MuLTS S AP Unit) (hser : IsSerial M)
    (ρ : Nat → Set S) (φ : CTLForm AP) :
    ∀ s : S, ctlSat M s φ ↔ s ∈ muDenote M ρ (ctlToMu φ) := by
  induction φ with
  | tt => intro _; simp [ctlSat, ctlToMu]
  | ff => intro _; simp [ctlSat, ctlToMu]
  | atom _ => intro _; simp [ctlSat, ctlToMu]
  | neg φ ih =>
      intro s
      simp only [ctlSat, ctlToMu, kozen83_dual_complement_closed M (ctlToMu_closed φ) ρ,
        Set.mem_compl_iff]
      exact not_congr (ih s)
  | and _ _ ih₁ ih₂ =>
      intro s; simp only [ctlSat, ctlToMu, muDenote_and, Set.mem_inter_iff]
      exact and_congr (ih₁ s) (ih₂ s)
  | or _ _ ih₁ ih₂ =>
      intro s; simp only [ctlSat, ctlToMu, muDenote_or, Set.mem_union]
      exact or_congr (ih₁ s) (ih₂ s)
  | ex _ ih =>
      intro s
      change (∃ t ∈ M.step () s, ctlSat M t _) ↔ ∃ t ∈ M.step () s, t ∈ muDenote M ρ (ctlToMu _)
      exact exists_congr fun t => and_congr_right fun _ => ih t
  | ax _ ih =>
      intro s
      change (∀ t ∈ M.step () s, ctlSat M t _) ↔ ∀ t ∈ M.step () s, t ∈ muDenote M ρ (ctlToMu _)
      exact forall_congr' fun t => imp_congr_right fun _ => ih t
  | ef φ ih =>
      intro s
      have heq := eu_mu_exact M hser ρ (φ := .tt) (ψ := ctlToMu φ) rfl (ctlToMu_closed φ) s
      have hbody : muDenote M ρ (.mu 0 (.or (ctlToMu φ) (.and .tt (.dia () (.fvar 0))))) =
          muDenote M ρ (ctlToMu (.ef φ)) := by
        simp only [ctlToMu, muDenote_mu]
        congr 1; ext A t
        change t ∈ muDenote M (updateEnv ρ 0 A) (ctlToMu φ) ∪ (Set.univ ∩ diaOp M () A) ↔
          t ∈ muDenote M (updateEnv ρ 0 A) (ctlToMu φ) ∪ diaOp M () A
        simp
      rw [hbody] at heq
      rw [← heq]
      constructor
      · rintro ⟨π, h0, hp, k, hk⟩
        exact ⟨π, h0, hp, k, (ih (π k)).mp hk, fun _ _ => trivial⟩
      · rintro ⟨π, h0, hp, k, hk, _⟩
        exact ⟨π, h0, hp, k, (ih (π k)).mpr hk⟩
  | af φ ih =>
      intro s
      have heq := au_mu_exact M hser ρ (φ := .tt) (ψ := ctlToMu φ) rfl (ctlToMu_closed φ) s
      have hbody : muDenote M ρ
          (.mu 0 (.or (ctlToMu φ) (.and .tt (.and (.box () (.fvar 0)) (.dia () .tt))))) =
          muDenote M ρ (ctlToMu (.af φ)) := by
        simp only [ctlToMu, muDenote_mu]
        congr 1; ext A t
        change t ∈ muDenote M (updateEnv ρ 0 A) (ctlToMu φ) ∪
            (Set.univ ∩ (boxOp M () A ∩ diaOp M () Set.univ)) ↔
          t ∈ muDenote M (updateEnv ρ 0 A) (ctlToMu φ) ∪ (boxOp M () A ∩ diaOp M () Set.univ)
        simp
      rw [hbody] at heq
      rw [← heq]
      constructor
      · intro hall π h0 hp
        obtain ⟨k, hk⟩ := hall π h0 hp
        exact ⟨k, (ih (π k)).mp hk, fun _ _ => trivial⟩
      · intro hall π h0 hp
        obtain ⟨k, hk, _⟩ := hall π h0 hp
        exact ⟨k, (ih (π k)).mpr hk⟩
  | eg φ ih =>
      intro s
      simp only [ctlToMu]
      rw [← eg_nu_exact M ρ (ctlToMu_closed φ) s]
      constructor
      · rintro ⟨π, h0, hp, ha⟩
        exact ⟨π, h0, hp, fun k => (ih (π k)).mp (ha k)⟩
      · rintro ⟨π, h0, hp, ha⟩
        exact ⟨π, h0, hp, fun k => (ih (π k)).mpr (ha k)⟩
  | ag φ ih =>
      intro s
      simp only [ctlToMu]
      rw [← ag_nu_exact M hser ρ (ctlToMu_closed φ) s]
      constructor
      · intro hall π h0 hp k; exact (ih (π k)).mp (hall π h0 hp k)
      · intro hall π h0 hp k; exact (ih (π k)).mpr (hall π h0 hp k)
  | eu φ ψ ih₁ ih₂ =>
      intro s
      simp only [ctlToMu]
      rw [← eu_mu_exact M hser ρ (ctlToMu_closed φ) (ctlToMu_closed ψ) s]
      constructor
      · rintro ⟨π, h0, hp, k, hk, hpre⟩
        exact ⟨π, h0, hp, k, (ih₂ (π k)).mp hk, fun i hi => (ih₁ (π i)).mp (hpre i hi)⟩
      · rintro ⟨π, h0, hp, k, hk, hpre⟩
        exact ⟨π, h0, hp, k, (ih₂ (π k)).mpr hk, fun i hi => (ih₁ (π i)).mpr (hpre i hi)⟩
  | au φ ψ ih₁ ih₂ =>
      intro s
      simp only [ctlToMu]
      rw [← au_mu_exact M hser ρ (ctlToMu_closed φ) (ctlToMu_closed ψ) s]
      constructor
      · intro hall π h0 hp
        obtain ⟨k, hk, hpre⟩ := hall π h0 hp
        exact ⟨k, (ih₂ (π k)).mp hk, fun i hi => (ih₁ (π i)).mp (hpre i hi)⟩
      · intro hall π h0 hp
        obtain ⟨k, hk, hpre⟩ := hall π h0 hp
        exact ⟨k, (ih₂ (π k)).mpr hk, fun i hi => (ih₁ (π i)).mpr (hpre i hi)⟩

/-! ## Section 2: Exact Faithful Embedding of `PDL` into `L_μ` -/

mutual
/-- Programs of Propositional Dynamic Logic (`PDL`): atomic actions, sequential composition,
nondeterministic choice, Kleene star iteration, and formula tests. -/
inductive PDLProg (AP Act : Type) : Type where
  -- Atomic program `a`.
  | atomAct : Act → PDLProg AP Act
  -- Sequential composition `α ; β`.
  | seq : PDLProg AP Act → PDLProg AP Act → PDLProg AP Act
  -- Nondeterministic choice `α ∪ β`.
  | choice : PDLProg AP Act → PDLProg AP Act → PDLProg AP Act
  -- Kleene star iteration `α*`.
  | star : PDLProg AP Act → PDLProg AP Act
  -- Test program `?ψ`.
  | test : PDLForm AP Act → PDLProg AP Act
  deriving DecidableEq

/-- Formulas of Propositional Dynamic Logic (`PDL`). -/
inductive PDLForm (AP Act : Type) : Type where
  -- Logical truth `⊤`.
  | tt : PDLForm AP Act
  -- Logical falsehood `⊥`.
  | ff : PDLForm AP Act
  -- Atomic proposition `p`.
  | atom : AP → PDLForm AP Act
  -- Classical negation `¬φ`.
  | neg : PDLForm AP Act → PDLForm AP Act
  -- Conjunction `φ ∧ ψ`.
  | and : PDLForm AP Act → PDLForm AP Act → PDLForm AP Act
  -- Disjunction `φ ∨ ψ`.
  | or : PDLForm AP Act → PDLForm AP Act → PDLForm AP Act
  -- Universal program modality `[α]φ`.
  | box : PDLProg AP Act → PDLForm AP Act → PDLForm AP Act
  -- Existential program modality `⟨α⟩φ`.
  | dia : PDLProg AP Act → PDLForm AP Act → PDLForm AP Act
  deriving DecidableEq
end

mutual
/-- Structural size of a `PDL` program (used for well-founded mutual recursion). -/
def pdlProgSize {AP Act : Type} : PDLProg AP Act → Nat
  | .atomAct _ => 1
  | .seq α β => 1 + pdlProgSize α + pdlProgSize β
  | .choice α β => 1 + pdlProgSize α + pdlProgSize β
  | .star α => 1 + pdlProgSize α
  | .test χ => 1 + pdlFormSize χ

/-- Structural size of a `PDL` formula (used for well-founded mutual recursion). -/
def pdlFormSize {AP Act : Type} : PDLForm AP Act → Nat
  | .tt => 1
  | .ff => 1
  | .atom _ => 1
  | .neg φ => 1 + pdlFormSize φ
  | .and φ ψ => 1 + pdlFormSize φ + pdlFormSize ψ
  | .or φ ψ => 1 + pdlFormSize φ + pdlFormSize ψ
  | .box α φ => 1 + pdlProgSize α + pdlFormSize φ
  | .dia α φ => 1 + pdlProgSize α + pdlFormSize φ
end

mutual
/-- Relational input-output semantics `pdlRel M α s t` of a `PDL` program `α`. -/
def pdlRel {S AP Act : Type} (M : MuLTS S AP Act) : PDLProg AP Act → S → S → Prop
  | .atomAct a, s, t => t ∈ M.step a s
  | .seq α β, s, t => ∃ u, pdlRel M α s u ∧ pdlRel M β u t
  | .choice α β, s, t => pdlRel M α s t ∨ pdlRel M β s t
  | .star α, s, t => Relation.ReflTransGen (pdlRel M α) s t
  | .test χ, s, t => s = t ∧ pdlSat M s χ
termination_by α => pdlProgSize α
decreasing_by all_goals (simp only [pdlProgSize]; omega)

/-- Satisfaction semantics `pdlSat M s φ` of a `PDL` formula `φ`. -/
def pdlSat {S AP Act : Type} (M : MuLTS S AP Act) : S → PDLForm AP Act → Prop
  | _, .tt => True
  | _, .ff => False
  | s, .atom p => s ∈ M.val p
  | s, .neg φ => ¬ pdlSat M s φ
  | s, .and φ ψ => pdlSat M s φ ∧ pdlSat M s ψ
  | s, .or φ ψ => pdlSat M s φ ∨ pdlSat M s ψ
  | s, .box α φ => ∀ t, pdlRel M α s t → pdlSat M t φ
  | s, .dia α φ => ∃ t, pdlRel M α s t ∧ pdlSat M t φ
termination_by _ φ => pdlFormSize φ
decreasing_by all_goals (simp only [pdlFormSize]; omega)
end

mutual
/-- Translates `[α]ψ` into `L_μ` for any `MuForm` target `ψ`, allocating fresh fixpoint variables
via `ψ.freshVar` for Kleene star `[α*]ψ ↦ νX. ψ ∧ [α]X`. -/
def pdlBoxToMu {AP Act : Type} : PDLProg AP Act → MuForm AP Act → MuForm AP Act
  | .atomAct a, ψ => .box a ψ
  | .seq α β, ψ => pdlBoxToMu α (pdlBoxToMu β ψ)
  | .choice α β, ψ => .and (pdlBoxToMu α ψ) (pdlBoxToMu β ψ)
  | .test χ, ψ => .or (pdlToMu χ).dual ψ
  | .star α, ψ =>
      let X := ψ.freshVar
      .nu X (.and ψ (pdlBoxToMu α (.fvar X)))
termination_by α => pdlProgSize α
decreasing_by all_goals (simp only [pdlProgSize]; omega)

/-- Exact translation from `PDL` formulas into closed `L_μ` formulas (`pdlToMu`). -/
def pdlToMu {AP Act : Type} : PDLForm AP Act → MuForm AP Act
  | .tt => .tt
  | .ff => .ff
  | .atom p => .atom p
  | .neg φ => (pdlToMu φ).dual
  | .and φ ψ => .and (pdlToMu φ) (pdlToMu ψ)
  | .or φ ψ => .or (pdlToMu φ) (pdlToMu ψ)
  | .box α φ => pdlBoxToMu α (pdlToMu φ)
  | .dia α φ => (pdlBoxToMu α (pdlToMu φ).dual).dual
termination_by φ => pdlFormSize φ
decreasing_by all_goals (simp only [pdlFormSize]; omega)
end

mutual
private theorem pdlBoxToMu_freeVars {AP Act : Type} (α : PDLProg AP Act) (ψ : MuForm AP Act) :
    (pdlBoxToMu α ψ).freeVars ⊆ ψ.freeVars := by
  cases α with
  | atomAct _ => simp [pdlBoxToMu, MuForm.freeVars]
  | seq α₁ α₂ =>
      simp only [pdlBoxToMu]
      exact (pdlBoxToMu_freeVars α₁ _).trans (pdlBoxToMu_freeVars α₂ ψ)
  | choice α₁ α₂ =>
      simp only [pdlBoxToMu, MuForm.freeVars]
      exact Finset.union_subset (pdlBoxToMu_freeVars α₁ ψ) (pdlBoxToMu_freeVars α₂ ψ)
  | test χ =>
      simp only [pdlBoxToMu, MuForm.freeVars, MuForm.freeVars_dual]
      rw [pdlToMu_closed χ]
      simp
  | star α₁ =>
      simp only [pdlBoxToMu, MuForm.freeVars]
      intro Y hY
      simp only [Finset.mem_erase, Finset.mem_union] at hY
      rcases hY.2 with h1 | h2
      · exact h1
      · have hsub := pdlBoxToMu_freeVars α₁ (.fvar ψ.freshVar) h2
        simp only [MuForm.freeVars, Finset.mem_singleton] at hsub
        exact absurd hsub hY.1
termination_by pdlProgSize α
decreasing_by all_goals (simp only [pdlProgSize]; omega)

/-- Every translated `PDL` formula `pdlToMu φ` is closed (`freeVars = ∅`). -/
theorem pdlToMu_closed {AP Act : Type} (φ : PDLForm AP Act) : (pdlToMu φ).IsClosed := by
  cases φ with
  | tt | ff | atom _ => simp [pdlToMu, MuForm.IsClosed, MuForm.freeVars]
  | neg φ₁ =>
      simp only [pdlToMu]
      exact MuForm.isClosed_dual.mpr (pdlToMu_closed φ₁)
  | and φ₁ φ₂ | or φ₁ φ₂ =>
      simp only [pdlToMu, MuForm.IsClosed, MuForm.freeVars]
      rw [pdlToMu_closed φ₁, pdlToMu_closed φ₂]; simp
  | box α φ₁ =>
      simp only [pdlToMu, MuForm.IsClosed]
      have h := pdlBoxToMu_freeVars α (pdlToMu φ₁)
      rw [pdlToMu_closed φ₁] at h
      exact Finset.subset_empty.mp h
  | dia α φ₁ =>
      simp only [pdlToMu, MuForm.IsClosed, MuForm.freeVars_dual]
      have h := pdlBoxToMu_freeVars α (pdlToMu φ₁).dual
      rw [MuForm.freeVars_dual, pdlToMu_closed φ₁] at h
      exact Finset.subset_empty.mp h
termination_by pdlFormSize φ
decreasing_by all_goals (simp only [pdlFormSize]; omega)
end

mutual
/-- Exact semantics of `pdlBoxToMu α ψ`: `s ∈ ⟦[α]ψ⟧_ρ ↔ ∀ t, pdlRel M α s t → t ∈ ⟦ψ⟧_ρ`. -/
theorem kozen83_pdl_box_exact {S AP Act : Type} (M : MuLTS S AP Act) (α : PDLProg AP Act) :
    ∀ (ψ : MuForm AP Act) (ρ : Nat → Set S) (s : S),
      (∀ t, pdlRel M α s t → t ∈ muDenote M ρ ψ) ↔ s ∈ muDenote M ρ (pdlBoxToMu α ψ) := by
  cases α with
  | atomAct a =>
      intro ψ ρ s; simp [pdlRel, pdlBoxToMu, boxOp]
  | seq α₁ α₂ =>
      intro ψ ρ s
      simp only [pdlRel, pdlBoxToMu]
      rw [← kozen83_pdl_box_exact M α₁ (pdlBoxToMu α₂ ψ) ρ s]
      constructor
      · intro hall u hu
        rw [← kozen83_pdl_box_exact M α₂ ψ ρ u]
        exact fun t ht => hall t ⟨u, hu, ht⟩
      · rintro hall t ⟨u, hu, ht⟩
        exact (kozen83_pdl_box_exact M α₂ ψ ρ u).mpr (hall u hu) t ht
  | choice α₁ α₂ =>
      intro ψ ρ s
      simp only [pdlRel, pdlBoxToMu, muDenote_and, Set.mem_inter_iff]
      rw [← kozen83_pdl_box_exact M α₁ ψ ρ s, ← kozen83_pdl_box_exact M α₂ ψ ρ s]
      constructor
      · intro h; exact ⟨fun t ht => h t (Or.inl ht), fun t ht => h t (Or.inr ht)⟩
      · rintro ⟨h₁, h₂⟩ t (ht | ht)
        · exact h₁ t ht
        · exact h₂ t ht
  | test χ =>
      intro ψ ρ s
      simp only [pdlRel, pdlBoxToMu, muDenote_or,
        kozen83_dual_complement_closed M (pdlToMu_closed χ) ρ, Set.mem_union, Set.mem_compl_iff]
      have hχ := kozen83_pdl_embedding_exact M ρ χ s
      constructor
      · intro h
        by_cases hs : s ∈ muDenote M ρ (pdlToMu χ)
        · exact Or.inr (h s ⟨rfl, hχ.mpr hs⟩)
        · exact Or.inl hs
      · rintro (hn | hψ) t ⟨rfl, hsat⟩
        · exact absurd (hχ.mp hsat) hn
        · exact hψ
  | star α₁ =>
      intro ψ ρ s
      simp only [pdlRel, pdlBoxToMu]
      set X := ψ.freshVar
      have hXnot : X ∉ ψ.freeVars := MuForm.not_mem_freeVars_of_freshVar_le le_rfl
      let G := muDenote M ρ (.nu X (.and ψ (pdlBoxToMu α₁ (.fvar X))))
      have hunf : ∀ u, u ∈ G ↔ u ∈ muDenote M ρ ψ ∧ ∀ v, pdlRel M α₁ u v → v ∈ G := by
        intro u
        change u ∈ muDenote M ρ (.nu X (.and ψ (pdlBoxToMu α₁ (.fvar X)))) ↔ _
        rw [kozen83_nu_unfold, muDenote_and, Set.mem_inter_iff,
            muDenote_updateEnv_of_not_mem M ρ hXnot _]
        rw [← kozen83_pdl_box_exact M α₁ (.fvar X) (updateEnv ρ X G) u]
        simp [updateEnv]
      constructor
      · intro hall
        let B : Set S := {u | ∀ t, Relation.ReflTransGen (pdlRel M α₁) u t → t ∈ muDenote M ρ ψ}
        have hpost : B ⊆ muDenote M (updateEnv ρ X B) (.and ψ (pdlBoxToMu α₁ (.fvar X))) := by
          intro u hu
          simp only [muDenote_and, Set.mem_inter_iff,
            muDenote_updateEnv_of_not_mem M ρ hXnot B]
          refine ⟨hu u .refl, ?_⟩
          rw [← kozen83_pdl_box_exact M α₁ (.fvar X) (updateEnv ρ X B) u]
          intro v hv
          simp only [muDenote_fvar, updateEnv, ↓reduceIte]
          exact fun t ht => hu t (.head hv ht)
        exact kozen83_nu_park_coinduction M ρ X _ B hpost hall
      · intro hs t hrt
        have hG : t ∈ G := by
          induction hrt using Relation.ReflTransGen.head_induction_on with
          | refl => exact hs
          | head hstep _ ih => exact ih ((hunf _).mp hs |>.2 _ hstep)
        exact ((hunf t).mp hG).1
termination_by pdlProgSize α
decreasing_by all_goals (simp only [pdlProgSize]; omega)

/-- **Flagship Theorem 2B (Kozen 1983 §3 — Exact Faithful Embedding of `PDL` into `L_μ`):**
on every `MuLTS` (finite or infinite), every `PDL` formula `φ` is semantically equivalent to its
closed `L_μ` translation `pdlToMu φ`. -/
theorem kozen83_pdl_embedding_exact {S AP Act : Type} (M : MuLTS S AP Act)
    (ρ : Nat → Set S) (φ : PDLForm AP Act) :
    ∀ s : S, pdlSat M s φ ↔ s ∈ muDenote M ρ (pdlToMu φ) := by
  cases φ with
  | tt => intro _; simp [pdlSat, pdlToMu]
  | ff => intro _; simp [pdlSat, pdlToMu]
  | atom _ => intro _; simp [pdlSat, pdlToMu]
  | neg φ₁ =>
      intro s
      simp only [pdlSat, pdlToMu, kozen83_dual_complement_closed M (pdlToMu_closed φ₁) ρ,
        Set.mem_compl_iff]
      exact not_congr (kozen83_pdl_embedding_exact M ρ φ₁ s)
  | and φ₁ φ₂ =>
      intro s
      simp only [pdlSat, pdlToMu, muDenote_and, Set.mem_inter_iff]
      exact and_congr (kozen83_pdl_embedding_exact M ρ φ₁ s)
        (kozen83_pdl_embedding_exact M ρ φ₂ s)
  | or φ₁ φ₂ =>
      intro s
      simp only [pdlSat, pdlToMu, muDenote_or, Set.mem_union]
      exact or_congr (kozen83_pdl_embedding_exact M ρ φ₁ s)
        (kozen83_pdl_embedding_exact M ρ φ₂ s)
  | box α φ₁ =>
      intro s
      simp only [pdlSat, pdlToMu]
      rw [← kozen83_pdl_box_exact M α (pdlToMu φ₁) ρ s]
      exact forall_congr' fun t => imp_congr_right fun _ =>
        kozen83_pdl_embedding_exact M ρ φ₁ t
  | dia α φ₁ =>
      intro s
      simp only [pdlSat, pdlToMu]
      have hbox_closed : (pdlBoxToMu α (pdlToMu φ₁).dual).IsClosed := by
        have h := pdlBoxToMu_freeVars α (pdlToMu φ₁).dual
        rw [MuForm.freeVars_dual, pdlToMu_closed φ₁] at h
        exact Finset.subset_empty.mp h
      rw [kozen83_dual_complement_closed M hbox_closed ρ, Set.mem_compl_iff,
          ← kozen83_pdl_box_exact M α (pdlToMu φ₁).dual ρ s]
      push Not
      refine exists_congr fun t => and_congr_right fun _ => ?_
      rw [kozen83_dual_complement_closed M (pdlToMu_closed φ₁) ρ, Set.mem_compl_iff, not_not]
      exact kozen83_pdl_embedding_exact M ρ φ₁ t
termination_by pdlFormSize φ
decreasing_by all_goals (simp only [pdlFormSize]; omega)
end

/-! ## Section 3: Kozen's 1983 Axiomatic Proof System and Soundness -/

/-- Kozen's (1983, Section 5) algebraic-entailment proof system `KozenEntails φ ψ` (`φ ⊢ ψ`) for
the PNF modal `μ`-calculus: Boolean distributive lattice laws, closed De Morgan complementation,
normal modal logic `K` with monotonicity, `μ`/`ν`-unfolding axioms, and Kozen's Park induction
and coinduction rules. -/
inductive KozenEntails {AP Act : Type} : MuForm AP Act → MuForm AP Act → Prop where
  -- Reflexivity `φ ⊢ φ`.
  | refl (φ) : KozenEntails φ φ
  -- Transitivity (Cut) `φ ⊢ ψ → ψ ⊢ χ → φ ⊢ χ`.
  | trans {φ ψ χ} : KozenEntails φ ψ → KozenEntails ψ χ → KozenEntails φ χ
  -- Top introduction `φ ⊢ ⊤`.
  | top_intro (φ) : KozenEntails φ .tt
  -- Bottom elimination `⊥ ⊢ φ`.
  | bot_elim (φ) : KozenEntails .ff φ
  -- Conjunction introduction.
  | and_intro {χ φ ψ} : KozenEntails χ φ → KozenEntails χ ψ → KozenEntails χ (.and φ ψ)
  -- Left conjunction elimination.
  | and_elim_l (φ ψ) : KozenEntails (.and φ ψ) φ
  -- Right conjunction elimination.
  | and_elim_r (φ ψ) : KozenEntails (.and φ ψ) ψ
  -- Left disjunction introduction.
  | or_intro_l (φ ψ) : KozenEntails φ (.or φ ψ)
  -- Right disjunction introduction.
  | or_intro_r (φ ψ) : KozenEntails ψ (.or φ ψ)
  -- Disjunction elimination.
  | or_elim {φ ψ χ} : KozenEntails φ χ → KozenEntails ψ χ → KozenEntails (.or φ ψ) χ
  -- Distributivity of `∧` over `∨`.
  | distrib (φ ψ χ) : KozenEntails (.and φ (.or ψ χ)) (.or (.and φ ψ) (.and φ χ))
  -- Atomic excluded middle `⊤ ⊢ p ∨ ¬p`.
  | atom_em (p) : KozenEntails .tt (.or (.atom p) (.negAtom p))
  -- Atomic non-contradiction `p ∧ ¬p ⊢ ⊥`.
  | atom_contra (p) : KozenEntails (.and (.atom p) (.negAtom p)) .ff
  -- Excluded middle for closed PNF formulas `⊤ ⊢ φ ∨ φ.dual`.
  | closed_em {φ} : φ.IsClosed → KozenEntails .tt (.or φ φ.dual)
  -- Non-contradiction for closed PNF formulas `φ ∧ φ.dual ⊢ ⊥`.
  | closed_contra {φ} : φ.IsClosed → KozenEntails (.and φ φ.dual) .ff
  -- Monotonicity of `[a]`.
  | box_mono (a) {φ ψ} : KozenEntails φ ψ → KozenEntails (.box a φ) (.box a ψ)
  -- Monotonicity of `⟨a⟩`.
  | dia_mono (a) {φ ψ} : KozenEntails φ ψ → KozenEntails (.dia a φ) (.dia a ψ)
  -- Modal `K` conjunction distribution `[a]φ ∧ [a]ψ ⊢ [a](φ ∧ ψ)`.
  | box_and (a) (φ ψ) : KozenEntails (.and (.box a φ) (.box a ψ)) (.box a (.and φ ψ))
  -- Modal necessitation of truth `⊤ ⊢ [a]⊤`.
  | box_tt (a) : KozenEntails .tt (.box a .tt)
  -- Modal `K` implication distribution `[a](φ → ψ) ∧ [a]φ ⊢ [a]ψ` (closed `φ`).
  | modal_K (a) {φ} (ψ) : φ.IsClosed →
      KozenEntails (.and (.box a (φ.imp ψ)) (.box a φ)) (.box a ψ)
  -- Kozen's `μ`-unfolding axiom `φ[μX. φ / X] ⊢ μX. φ`.
  | mu_unfold {X φ} : MuForm.CaptureAvoiding φ X (.mu X φ) →
      KozenEntails (φ.subst X (.mu X φ)) (.mu X φ)
  -- Kozen's Park induction rule: `φ[ψ/X] ⊢ ψ` implies `μX. φ ⊢ ψ`.
  | park_mu {X φ ψ} : MuForm.CaptureAvoiding φ X ψ →
      KozenEntails (φ.subst X ψ) ψ → KozenEntails (.mu X φ) ψ
  -- Kozen's dual `ν`-unfolding axiom `νX. φ ⊢ φ[νX. φ / X]`.
  | nu_unfold {X φ} : MuForm.CaptureAvoiding φ X (.nu X φ) →
      KozenEntails (.nu X φ) (φ.subst X (.nu X φ))
  -- Kozen's dual Park coinduction rule: `ψ ⊢ φ[ψ/X]` implies `ψ ⊢ νX. φ`.
  | park_nu {X φ ψ} : MuForm.CaptureAvoiding φ X ψ →
      KozenEntails ψ (φ.subst X ψ) → KozenEntails ψ (.nu X φ)

/-- Single-formula provability in Kozen's 1983 modal `μ`-calculus axiom system (`⊤ ⊢ φ`). -/
def KozenProof {AP Act : Type} (φ : MuForm AP Act) : Prop :=
  KozenEntails .tt φ

/-- Derived modal necessitation rule in `KozenProof`: `⊢ φ` implies `⊢ [a]φ`. -/
theorem kozenProof_nec {AP Act : Type} {a : Act} {φ : MuForm AP Act} (h : KozenProof φ) :
    KozenProof (.box a φ) :=
  .trans (.box_tt a) (.box_mono a h)

/-- Derived modus ponens rule in `KozenProof` for closed antecedents: `⊢ φ → ψ` and `⊢ φ`
yield `⊢ ψ`. -/
theorem kozenProof_mp {AP Act : Type} {φ ψ : MuForm AP Act} (hclosed : φ.IsClosed)
    (himp : KozenProof (φ.imp ψ)) (hφ : KozenProof φ) : KozenProof ψ := by
  have h1 : KozenEntails .tt (.and φ (.or φ.dual ψ)) := .and_intro hφ himp
  have h2 : KozenEntails (.and φ (.or φ.dual ψ)) (.or (.and φ φ.dual) (.and φ ψ)) :=
    .distrib φ φ.dual ψ
  have h3 : KozenEntails (.or (.and φ φ.dual) (.and φ ψ)) ψ :=
    .or_elim (.trans (.closed_contra hclosed) (.bot_elim ψ)) (.and_elim_r φ ψ)
  exact .trans h1 (.trans h2 h3)

/-- **Soundness of Kozen's 1983 Entailment System (`kozen83_axioms_sound`):**
every derivable entailment `φ ⊢ ψ` holds as semantic inclusion `⟦φ⟧^M_ρ ⊆ ⟦ψ⟧^M_ρ` in every
transition system `M` and environment `ρ`. -/
theorem kozen83_axioms_sound {AP Act : Type} {φ ψ : MuForm AP Act}
    (h : KozenEntails φ ψ) :
    ∀ {S : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S),
      muDenote M ρ φ ⊆ muDenote M ρ ψ := by
  induction h with
  | refl _ => intro _ _ _; exact le_rfl
  | trans _ _ ih₁ ih₂ => intro _ M ρ; exact (ih₁ M ρ).trans (ih₂ M ρ)
  | top_intro _ => intro _ _ _ _ _; trivial
  | bot_elim _ => intro _ _ _ _ hs; exact False.elim hs
  | and_intro _ _ ih₁ ih₂ => intro _ M ρ s hs; exact ⟨ih₁ M ρ hs, ih₂ M ρ hs⟩
  | and_elim_l _ _ => intro _ _ _ _ hs; exact hs.1
  | and_elim_r _ _ => intro _ _ _ _ hs; exact hs.2
  | or_intro_l _ _ => intro _ _ _ _ hs; exact Or.inl hs
  | or_intro_r _ _ => intro _ _ _ _ hs; exact Or.inr hs
  | or_elim _ _ ih₁ ih₂ =>
      intro _ M ρ s hs
      rcases hs with h1 | h2
      · exact ih₁ M ρ h1
      · exact ih₂ M ρ h2
  | distrib _ _ _ =>
      rintro _ _ _ s ⟨h1, h2 | h3⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h3⟩
  | atom_em p =>
      intro _ M _ s _
      by_cases hp : s ∈ M.val p
      · exact Or.inl hp
      · exact Or.inr hp
  | atom_contra _ => intro _ _ _ _ ⟨h1, h2⟩; exact h2 h1
  | closed_em hc =>
      intro _ M ρ s _
      simp only [muDenote_or, kozen83_dual_complement_closed M hc ρ, Set.mem_union,
        Set.mem_compl_iff]
      exact Classical.em _
  | closed_contra hc =>
      intro _ M ρ s ⟨h1, h2⟩
      change s ∈ muDenote M ρ _ at h2
      rw [kozen83_dual_complement_closed M hc ρ] at h2
      exact h2 h1
  | box_mono a _ ih => intro _ M ρ; exact boxOp_mono M a (ih M ρ)
  | dia_mono a _ ih => intro _ M ρ; exact diaOp_mono M a (ih M ρ)
  | box_and _ _ _ => intro _ _ _ _ ⟨h1, h2⟩ t ht; exact ⟨h1 t ht, h2 t ht⟩
  | box_tt _ => intro _ _ _ _ _ _ _; trivial
  | modal_K _ _ hc =>
      intro _ M ρ s ⟨h1, h2⟩ t ht
      have himp := (muDenote_imp_closed M hc ρ t).mp (h1 t ht)
      exact himp (h2 t ht)
  | mu_unfold hCA =>
      intro _ M ρ
      exact (kozen83_mu_unfold_subst M ρ _ _ hCA).symm.subset
  | park_mu hCA _ ih =>
      intro _ M ρ
      exact kozen83_mu_park_induction_subst M ρ _ _ _ hCA (ih M ρ)
  | nu_unfold hCA =>
      intro _ M ρ
      exact (kozen83_nu_unfold_subst M ρ _ _ hCA).subset
  | park_nu hCA _ ih =>
      intro _ M ρ
      exact kozen83_nu_park_coinduction_subst M ρ _ _ _ hCA (ih M ρ)

/-- **Soundness of `KozenProof` (`kozen83_proof_sound`):**
every theorem provable in Kozen's axiom system is valid at every state of every `MuLTS`. -/
theorem kozen83_proof_sound {AP Act : Type} {φ : MuForm AP Act} (h : KozenProof φ) :
    ∀ {S : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S) (s : S), s ∈ muDenote M ρ φ :=
  fun M ρ _ => kozen83_axioms_sound h M ρ trivial

/-! ## Section 4: Flagship Theorem 3 — Strict Expressiveness Separations (`HML ⊊ L_μ`, `CTL ⊊ L_μ`, and `infOftenMu`) -/

/-- `ReachIn M n s t`: state `t` is reachable from `s` in exactly `n` steps of `M`. -/
def ReachIn {S AP : Type} (M : MuLTS S AP Unit) : Nat → S → S → Prop
  | 0, s, t => s = t
  | n + 1, s, t => ∃ u ∈ M.step () s, ReachIn M n u t

/-- The modulo-2 even-step property `evenStepP p := νX. p ∧ [•][•]X` ("every even-numbered step
from the current state satisfies `p`"). -/
def evenStepP {AP : Type} (p : AP) : MuForm AP Unit :=
  .nu 0 (.and (.atom p) (.box () (.box () (.fvar 0))))

/-- `evenStepP p` is closed. -/
theorem evenStepP_closed {AP : Type} (p : AP) : (evenStepP p).IsClosed := rfl

/-- `evenStepP p` has alternation depth `1`. -/
theorem altDepth_evenStepP {AP : Type} (p : AP) : altDepth (evenStepP p) = 1 := rfl

/-- **Exact Characterization of `evenStepP` (`kozen83_evenStepP_exact`):**
`s` satisfies `νX. p ∧ [•][•]X` iff every state reachable in `2 * k` steps satisfies `p`. -/
theorem kozen83_evenStepP_exact {S AP : Type} (M : MuLTS S AP Unit) (ρ : Nat → Set S)
    (p : AP) (s : S) :
    s ∈ muDenote M ρ (evenStepP p) ↔ ∀ k : Nat, ∀ t, ReachIn M (2 * k) s t → t ∈ M.val p := by
  let G := muDenote M ρ (evenStepP p)
  have hunf : ∀ u, u ∈ G ↔ u ∈ M.val p ∧ ∀ v ∈ M.step () u, ∀ w ∈ M.step () v, w ∈ G := by
    intro u
    change u ∈ muDenote M ρ (.nu 0 (.and (.atom p) (.box () (.box () (.fvar 0))))) ↔ _
    rw [kozen83_nu_unfold]
    simp only [muDenote_and, muDenote_atom, muDenote_box, muDenote_fvar, Set.mem_inter_iff,
      boxOp, updateEnv, ↓reduceIte]
    rfl
  constructor
  · intro hs k
    induction k generalizing s with
    | zero =>
        intro t h0; cases h0; exact ((hunf s).mp hs).1
    | succ k ih =>
        intro t hreach
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2] at hreach
        obtain ⟨u, hu, v, hv, hrest⟩ := hreach
        exact ih v (((hunf s).mp hs).2 u hu v hv) t hrest
  · intro hall
    let B : Set S := {u | ∀ k t, ReachIn M (2 * k) u t → t ∈ M.val p}
    have hpost : B ⊆ muDenote M (updateEnv ρ 0 B)
        (.and (.atom p) (.box () (.box () (.fvar 0)))) := by
      intro u hu
      simp only [muDenote_and, muDenote_atom, muDenote_box, muDenote_fvar, updateEnv, ↓reduceIte,
        Set.mem_inter_iff, boxOp]
      refine ⟨hu 0 u rfl, fun v hv w hw k t hreach => ?_⟩
      exact hu (k + 1) t (by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        exact ⟨v, hv, w, hw, hreach⟩)
    exact kozen83_nu_park_coinduction M ρ 0 _ B hpost hall

/-! ### Part 4A: `HML ⊊ L_μ` Separation via Reachability `μX. p ∨ ⟨•⟩X` -/

/-- Modal nesting depth of a formula (counting `dia` and `box` layers). -/
def modalDepth {AP Act : Type} : MuForm AP Act → Nat
  | .tt | .ff | .atom _ | .negAtom _ | .fvar _ => 0
  | .and φ ψ | .or φ ψ => max (modalDepth φ) (modalDepth ψ)
  | .dia _ φ | .box _ φ => modalDepth φ + 1
  | .mu _ φ | .nu _ φ => modalDepth φ

/-- Existential reachability `reachMu p := μX. p ∨ ⟨•⟩X`. -/
def reachMu {AP : Type} (p : AP) : MuForm AP Unit :=
  .mu 0 (.or (.atom p) (.dia () (.fvar 0)))

/-- Finite chain of length `N + 1` states `0 → 1 → ... → N` (with self-loop at `N`), where atom
`()` holds at state `N` iff `hasTarget = true`. -/
def chainLTS (N : Nat) (hasTarget : Bool) : MuLTS (Fin (N + 1)) Unit Unit where
  val _ := if hasTarget then {s | s.val = N} else ∅
  step _ s := if h : s.val < N then {⟨s.val + 1, by omega⟩} else {s}

private theorem hml_chain_agree {N : Nat} (φ : MuForm Unit Unit) (hHML : IsHML φ) :
    ∀ (s : Fin (N + 1)), s.val + modalDepth φ < N →
      (s ∈ muDenote (chainLTS N true) (fun _ => ∅) φ ↔
       s ∈ muDenote (chainLTS N false) (fun _ => ∅) φ) := by
  induction φ with
  | tt | ff => intro _ _; simp
  | atom _ =>
      intro s hlt
      have hne : s.val ≠ N := by simp [modalDepth] at hlt; omega
      simp [chainLTS, hne]
  | negAtom _ =>
      intro s hlt
      have hne : s.val ≠ N := by simp [modalDepth] at hlt; omega
      simp [chainLTS, hne]
  | fvar _ => exact False.elim hHML
  | and _ _ ih₁ ih₂ =>
      intro s hlt
      simp only [modalDepth] at hlt
      exact and_congr (ih₁ hHML.1 s (by omega)) (ih₂ hHML.2 s (by omega))
  | or _ _ ih₁ ih₂ =>
      intro s hlt
      simp only [modalDepth] at hlt
      exact or_congr (ih₁ hHML.1 s (by omega)) (ih₂ hHML.2 s (by omega))
  | dia a _ ih =>
      cases a
      intro s hlt
      simp only [modalDepth] at hlt
      have hltN : s.val < N := by omega
      change (∃ t ∈ (chainLTS N true).step () s, t ∈ muDenote (chainLTS N true) (fun _ => ∅) _) ↔
        (∃ t ∈ (chainLTS N false).step () s, t ∈ muDenote (chainLTS N false) (fun _ => ∅) _)
      simp only [chainLTS, hltN, ↓reduceDIte, Set.mem_singleton_iff, exists_eq_left]
      exact ih hHML ⟨s.val + 1, by omega⟩ (by dsimp only; omega)
  | box a _ ih =>
      cases a
      intro s hlt
      simp only [modalDepth] at hlt
      have hltN : s.val < N := by omega
      change (∀ t ∈ (chainLTS N true).step () s, t ∈ muDenote (chainLTS N true) (fun _ => ∅) _) ↔
        (∀ t ∈ (chainLTS N false).step () s, t ∈ muDenote (chainLTS N false) (fun _ => ∅) _)
      simp only [chainLTS, hltN, ↓reduceDIte, Set.mem_singleton_iff, forall_eq]
      exact ih hHML ⟨s.val + 1, by omega⟩ (by dsimp only; omega)
  | mu _ _ | nu _ _ => exact False.elim hHML

/-- **Strict Expressiveness Separation `HML ⊊ L_μ` (`kozen83_hml_strict_subset_mu`):**
no fixpoint-free Hennessy–Milner formula (`IsHML φ`) can express unbounded reachability
`reachMu () = μX. p ∨ ⟨•⟩X` across all finite transition systems. -/
theorem kozen83_hml_strict_subset_mu :
    ¬ ∃ φ : MuForm Unit Unit, IsHML φ ∧
      ∀ (n : Nat) (M : MuLTS (Fin n) Unit Unit) (s : Fin n),
        s ∈ muDenote M (fun _ => ∅) φ ↔ s ∈ muDenote M (fun _ => ∅) (reachMu ()) := by
  rintro ⟨φ, hHML, hequiv⟩
  let N := modalDepth φ + 1
  let s₀ : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  have hagree : s₀ ∈ muDenote (chainLTS N true) (fun _ => ∅) φ ↔
      s₀ ∈ muDenote (chainLTS N false) (fun _ => ∅) φ :=
    hml_chain_agree φ hHML s₀ (by simp [s₀, N])
  have htrue : s₀ ∈ muDenote (chainLTS N true) (fun _ => ∅) (reachMu ()) := by
    have hstep : ∀ k ≤ N, (⟨N - k, by omega⟩ : Fin (N + 1)) ∈
        muDenote (chainLTS N true) (fun _ => ∅) (reachMu ()) := by
      intro k hk
      induction k with
      | zero =>
          change _ ∈ muDenote (chainLTS N true) (fun _ => ∅) (.mu 0 (.or (.atom ()) (.dia () (.fvar 0))))
          rw [kozen83_mu_unfold]
          exact Or.inl (by show (⟨N - 0, _⟩ : Fin (N + 1)).val = N; simp)
      | succ k ih =>
          change _ ∈ muDenote (chainLTS N true) (fun _ => ∅) (.mu 0 (.or (.atom ()) (.dia () (.fvar 0))))
          rw [kozen83_mu_unfold]
          right
          have hlt : N - (k + 1) < N := by omega
          refine ⟨⟨N - k, by omega⟩, ?_, ?_⟩
          · simp only [chainLTS, hlt, ↓reduceDIte, Set.mem_singleton_iff]
            ext; dsimp; omega
          · exact ih (Nat.le_of_succ_le hk)
    simpa [s₀] using hstep N le_rfl
  have hfalse : s₀ ∉ muDenote (chainLTS N false) (fun _ => ∅) (reachMu ()) := by
    have hsub : muDenote (chainLTS N false) (fun _ => ∅) (reachMu ()) ⊆ ∅ := by
      apply kozen83_mu_park_induction
      intro u hu
      simp only [muDenote_or, muDenote_atom, muDenote_dia, muDenote_fvar, updateEnv, ↓reduceIte,
        Set.mem_union, chainLTS, Bool.false_eq_true, ↓reduceIte, Set.mem_empty_iff_false,
        false_or] at hu
      obtain ⟨_, _, hv⟩ := hu
      exact hv
    exact fun h => hsub h
  have h1 := (hequiv (N + 1) (chainLTS N true) s₀).mpr htrue
  have h2 := hagree.mp h1
  exact hfalse ((hequiv (N + 1) (chainLTS N false) s₀).mp h2)

/-! ### Part 4B: `CTL ⊊ L_μ` Separation via Modulo-2 Cycle Invariance -/

/-- Deterministic `L`-state cycle `0 → 1 → ... → L - 1 → 0` (for `L ≥ 1`) where atom `()` is
true at every state EXCEPT `L - 1`. -/
def cycleModel (L : Nat) (hL : 0 < L) : MuLTS (Fin L) Unit Unit where
  val _ := {s | s.val ≠ L - 1}
  step _ s := {⟨(s.val + 1) % L, Nat.mod_lt _ hL⟩}

private theorem cycleModel_serial (L : Nat) (hL : 0 < L) : IsSerial (cycleModel L hL) :=
  fun s => ⟨⟨(s.val + 1) % L, Nat.mod_lt _ hL⟩, rfl⟩

private def cycleNext {L : Nat} (hL : 0 < L) (s : Fin L) : Fin L :=
  ⟨(s.val + 1) % L, Nat.mod_lt _ hL⟩

private theorem cyclePath_eq {L : Nat} (hL : 0 < L) {π : Nat → Fin L}
    (hpath : IsPath (cycleModel L hL) π) : ∀ n, π n = (cycleNext hL)^[n] (π 0) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have hs : π (n + 1) = cycleNext hL (π n) := hpath n
      rw [hs, ih, Function.iterate_succ_apply' (cycleNext hL)]

private theorem cycleNext_iterate_val {L : Nat} (hL : 0 < L) (s : Fin L) (n : Nat) :
    ((cycleNext hL)^[n] s).val = (s.val + n) % L := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt s.isLt]
  | succ n ih =>
      rw [Function.iterate_succ_apply' (cycleNext hL)]
      simp only [cycleNext, ih]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private def cycleDist {L : Nat} (s : Fin L) : Nat := L - 1 - s.val

private theorem cycleDist_lt {L : Nat} (s : Fin L) : cycleDist s < L := by
  unfold cycleDist; omega

private theorem cycleDist_next_pos {L : Nat} (hL : 0 < L) {s : Fin L} (h : 0 < cycleDist s) :
    cycleDist (cycleNext hL s) = cycleDist s - 1 := by
  unfold cycleDist at h ⊢
  simp only [cycleNext]
  have hlt : s.val + 1 < L := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

private theorem cycleDist_next_zero {L : Nat} (hL : 0 < L) {s : Fin L} (h : cycleDist s = 0) :
    cycleDist (cycleNext hL s) = L - 1 := by
  unfold cycleDist at h ⊢
  simp only [cycleNext]
  have heq : s.val + 1 = L := by omega
  rw [heq, Nat.mod_self]
  omega

/-- Next-operator nesting depth of a `CTL` formula (used for cycle distance invariance). -/
def ctlDepth {AP : Type} : CTLForm AP → Nat
  | .tt | .ff => 0
  | .atom _ => 1
  | .neg φ => ctlDepth φ
  | .and φ ψ | .or φ ψ => max (ctlDepth φ) (ctlDepth ψ)
  | .ex φ | .ax φ => ctlDepth φ + 1
  | .ef φ | .af φ | .eg φ | .ag φ => ctlDepth φ
  | .eu φ ψ | .au φ ψ => max (ctlDepth φ) (ctlDepth ψ)

private theorem cycle_eu_iff_iter {L : Nat} (hL : 0 < L) (s : Fin L) (φ ψ : CTLForm Unit) :
    ctlSat (cycleModel L hL) s (.eu φ ψ) ↔
      ∃ k, ctlSat (cycleModel L hL) ((cycleNext hL)^[k] s) ψ ∧
        ∀ i < k, ctlSat (cycleModel L hL) ((cycleNext hL)^[i] s) φ := by
  constructor
  · rintro ⟨π, h0, hp, k, hk, hpre⟩
    refine ⟨k, ?_, fun i hi => ?_⟩
    · rw [cyclePath_eq hL hp k, h0] at hk; exact hk
    · have hi' := hpre i hi; rw [cyclePath_eq hL hp i, h0] at hi'; exact hi'
  · rintro ⟨k, hk, hpre⟩
    refine ⟨fun n => (cycleNext hL)^[n] s, rfl, fun i => ?_, k, hk, hpre⟩
    change (cycleNext hL)^[i + 1] s ∈ (cycleModel L hL).step () ((cycleNext hL)^[i] s)
    rw [Function.iterate_succ_apply' (cycleNext hL)]; rfl

private theorem cycle_au_iff_eu {L : Nat} (hL : 0 < L) (s : Fin L) (φ ψ : CTLForm Unit) :
    ctlSat (cycleModel L hL) s (.au φ ψ) ↔ ctlSat (cycleModel L hL) s (.eu φ ψ) := by
  rw [cycle_eu_iff_iter hL s φ ψ]
  constructor
  · intro hall
    exact hall (fun n => (cycleNext hL)^[n] s) rfl
      (fun i => by
        change (cycleNext hL)^[i + 1] s ∈ (cycleModel L hL).step () ((cycleNext hL)^[i] s)
        rw [Function.iterate_succ_apply' (cycleNext hL)]; rfl)
  · rintro ⟨k, hk, hpre⟩ π h0 hp
    refine ⟨k, ?_, fun i hi => ?_⟩
    · rw [cyclePath_eq hL hp k, h0]; exact hk
    · rw [cyclePath_eq hL hp i, h0]; exact hpre i hi

private theorem cycle_dist_exists {L : Nat} {r : Nat} (hr : r < L) :
    ∃ s : Fin L, cycleDist s = r :=
  ⟨⟨L - 1 - r, by omega⟩, by unfold cycleDist; dsimp only; omega⟩

private theorem cycle_reach_all {L : Nat} (hL : 0 < L) (s t : Fin L) :
    ∃ k, (cycleNext hL)^[k] s = t := by
  refine ⟨(t.val + L - s.val) % L, ?_⟩
  ext
  rw [cycleNext_iterate_val hL]
  have h1 : (s.val + (t.val + L - s.val) % L) % L = (s.val + (t.val + L - s.val)) % L := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : s.val + (t.val + L - s.val) = t.val + L := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

private theorem cycle_eu_one_dir {La Lb : Nat} (hLa : 0 < La) (hLb : 0 < Lb)
    {D : Nat} (hDa : D < La) (hDb : D < Lb) {φ ψ : CTLForm Unit}
    (hφI : ∀ (u : Fin La) (v : Fin Lb),
      (cycleDist u = cycleDist v ∨ (D ≤ cycleDist u ∧ D ≤ cycleDist v)) →
      (ctlSat (cycleModel La hLa) u φ ↔ ctlSat (cycleModel Lb hLb) v φ))
    (hψI : ∀ (u : Fin La) (v : Fin Lb),
      (cycleDist u = cycleDist v ∨ (D ≤ cycleDist u ∧ D ≤ cycleDist v)) →
      (ctlSat (cycleModel La hLa) u ψ ↔ ctlSat (cycleModel Lb hLb) v ψ))
    (u : Fin La) (v : Fin Lb)
    (huv : cycleDist u = cycleDist v ∨ (D ≤ cycleDist u ∧ D ≤ cycleDist v))
    (heu : ctlSat (cycleModel La hLa) u (.eu φ ψ)) :
    ctlSat (cycleModel Lb hLb) v (.eu φ ψ) := by
  rw [cycle_eu_iff_iter hLa] at heu
  rw [cycle_eu_iff_iter hLb]
  obtain ⟨k, hkψ, hkφ⟩ := heu
  induction k generalizing u v with
  | zero =>
      exact ⟨0, (hψI u v huv).mp hkψ, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ihk =>
      by_cases hψv : ctlSat (cycleModel Lb hLb) v ψ
      · exact ⟨0, hψv, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      · have hφv : ctlSat (cycleModel Lb hLb) v φ :=
          (hφI u v huv).mp (hkφ 0 (Nat.zero_lt_succ k))
        have hnext_ψ : ctlSat (cycleModel La hLa) ((cycleNext hLa)^[k] (cycleNext hLa u)) ψ := by
          simpa [Function.iterate_succ_apply] using hkψ
        have hnext_φ : ∀ i < k,
            ctlSat (cycleModel La hLa) ((cycleNext hLa)^[i] (cycleNext hLa u)) φ := by
          intro i hi
          simpa [Function.iterate_succ_apply] using hkφ (i + 1) (Nat.succ_lt_succ hi)
        by_cases hu_hi : D ≤ cycleDist u
        · have hv_hi : D ≤ cycleDist v := by
            rcases huv with heq | ⟨_, h2⟩ <;> omega
          by_cases hu_gt : D < cycleDist u
          · have hdu : D ≤ cycleDist (cycleNext hLa u) := by
              rw [cycleDist_next_pos hLa (by omega)]; omega
            exact ihk (cycleNext hLa u) v (Or.inr ⟨hdu, hv_hi⟩) hnext_ψ hnext_φ
          · have hdu_eq : cycleDist u = D := by omega
            by_cases hD0 : D = 0
            · exact ihk (cycleNext hLa u) v (Or.inr ⟨by omega, hv_hi⟩) hnext_ψ hnext_φ
            · let m := cycleDist v - D + 1
              have hval : ∀ j ≤ m, cycleDist ((cycleNext hLb)^[j] v) = cycleDist v - j := by
                intro j hj
                induction j with
                | zero => simp
                | succ j ihj =>
                    have h1 := ihj (Nat.le_of_succ_le hj)
                    rw [Function.iterate_succ_apply' (cycleNext hLb),
                        cycleDist_next_pos hLb (by omega), h1]; omega
              have hm_steps : ∀ j < m, D ≤ cycleDist ((cycleNext hLb)^[j] v) := fun j hj => by
                rw [hval j (Nat.le_of_succ_le hj)]; omega
              have hm_dist : cycleDist ((cycleNext hLb)^[m] v) = D - 1 := by
                rw [hval m le_rfl]; omega
              have hnext_u_dist : cycleDist (cycleNext hLa u) = D - 1 := by
                rw [cycleDist_next_pos hLa (by omega), hdu_eq]
              obtain ⟨k', hk'ψ, hk'φ⟩ := ihk (cycleNext hLa u) ((cycleNext hLb)^[m] v)
                (Or.inl (by rw [hnext_u_dist, hm_dist])) hnext_ψ hnext_φ
              refine ⟨m + k', ?_, fun i hi => ?_⟩
              · rw [Nat.add_comm, Function.iterate_add_apply]; exact hk'ψ
              · by_cases him : i < m
                · exact (hφI u ((cycleNext hLb)^[i] v)
                    (Or.inr ⟨hu_hi, hm_steps i him⟩)).mp (hkφ 0 (Nat.zero_lt_succ k))
                · have hi' : i - m < k' := by omega
                  have heq_i : i = (i - m) + m := by omega
                  rw [heq_i, Function.iterate_add_apply]
                  exact hk'φ (i - m) hi'
        · have heq : cycleDist u = cycleDist v := by
            rcases huv with h1 | ⟨h1, _⟩
            · exact h1
            · omega
          have hnext_rel : cycleDist (cycleNext hLa u) = cycleDist (cycleNext hLb v) ∨
              (D ≤ cycleDist (cycleNext hLa u) ∧ D ≤ cycleDist (cycleNext hLb v)) := by
            by_cases hz : cycleDist u = 0
            · right
              rw [cycleDist_next_zero hLa hz, cycleDist_next_zero hLb (heq ▸ hz)]
              omega
            · left
              rw [cycleDist_next_pos hLa (by omega), cycleDist_next_pos hLb (by omega), heq]
          obtain ⟨k', hk'ψ, hk'φ⟩ := ihk (cycleNext hLa u) (cycleNext hLb v)
            hnext_rel hnext_ψ hnext_φ
          refine ⟨k' + 1, ?_, fun i hi => ?_⟩
          · simpa [Function.iterate_succ_apply] using hk'ψ
          · cases i with
            | zero => exact hφv
            | succ i =>
                simpa [Function.iterate_succ_apply] using hk'φ i (Nat.lt_of_succ_lt_succ hi)

private theorem cycle_ctl_dist_invariant {L₁ L₂ : Nat} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (φ : CTLForm Unit) (hD₁ : ctlDepth φ < L₁) (hD₂ : ctlDepth φ < L₂) :
    ∀ (s₁ : Fin L₁) (s₂ : Fin L₂),
      (cycleDist s₁ = cycleDist s₂ ∨ (ctlDepth φ ≤ cycleDist s₁ ∧ ctlDepth φ ≤ cycleDist s₂)) →
      (ctlSat (cycleModel L₁ hL₁) s₁ φ ↔ ctlSat (cycleModel L₂ hL₂) s₂ φ) := by
  induction φ with
  | tt | ff => intro _ _ _; simp [ctlSat]
  | atom _ =>
      intro s₁ s₂ h
      change s₁.val ≠ L₁ - 1 ↔ s₂.val ≠ L₂ - 1
      unfold cycleDist ctlDepth at h
      omega
  | neg φ ih =>
      intro s₁ s₂ h
      exact not_congr (ih hD₁ hD₂ s₁ s₂ h)
  | and φ ψ ih₁ ih₂ =>
      intro s₁ s₂ h
      simp only [ctlDepth] at hD₁ hD₂ h
      have h₁ : cycleDist s₁ = cycleDist s₂ ∨
          (ctlDepth φ ≤ cycleDist s₁ ∧ ctlDepth φ ≤ cycleDist s₂) := by
        rcases h with heq | ⟨h1, h2⟩
        · exact Or.inl heq
        · exact Or.inr ⟨le_trans (Nat.le_max_left _ _) h1, le_trans (Nat.le_max_left _ _) h2⟩
      have h₂ : cycleDist s₁ = cycleDist s₂ ∨
          (ctlDepth ψ ≤ cycleDist s₁ ∧ ctlDepth ψ ≤ cycleDist s₂) := by
        rcases h with heq | ⟨h1, h2⟩
        · exact Or.inl heq
        · exact Or.inr ⟨le_trans (Nat.le_max_right _ _) h1, le_trans (Nat.le_max_right _ _) h2⟩
      exact and_congr (ih₁ (by omega) (by omega) s₁ s₂ h₁) (ih₂ (by omega) (by omega) s₁ s₂ h₂)
  | or φ ψ ih₁ ih₂ =>
      intro s₁ s₂ h
      simp only [ctlDepth] at hD₁ hD₂ h
      have h₁ : cycleDist s₁ = cycleDist s₂ ∨
          (ctlDepth φ ≤ cycleDist s₁ ∧ ctlDepth φ ≤ cycleDist s₂) := by
        rcases h with heq | ⟨h1, h2⟩
        · exact Or.inl heq
        · exact Or.inr ⟨le_trans (Nat.le_max_left _ _) h1, le_trans (Nat.le_max_left _ _) h2⟩
      have h₂ : cycleDist s₁ = cycleDist s₂ ∨
          (ctlDepth ψ ≤ cycleDist s₁ ∧ ctlDepth ψ ≤ cycleDist s₂) := by
        rcases h with heq | ⟨h1, h2⟩
        · exact Or.inl heq
        · exact Or.inr ⟨le_trans (Nat.le_max_right _ _) h1, le_trans (Nat.le_max_right _ _) h2⟩
      exact or_congr (ih₁ (by omega) (by omega) s₁ s₂ h₁) (ih₂ (by omega) (by omega) s₁ s₂ h₂)
  | ex φ ih =>
      intro s₁ s₂ h
      simp only [ctlDepth] at hD₁ hD₂ h
      simp only [ctlSat, cycleModel, Set.mem_singleton_iff, exists_eq_left]
      apply ih (by omega) (by omega) (cycleNext hL₁ s₁) (cycleNext hL₂ s₂)
      rcases h with heq | ⟨h1, h2⟩
      · by_cases hz : cycleDist s₁ = 0
        · right
          rw [cycleDist_next_zero hL₁ hz, cycleDist_next_zero hL₂ (heq ▸ hz)]
          omega
        · left
          rw [cycleDist_next_pos hL₁ (by omega), cycleDist_next_pos hL₂ (by omega), heq]
      · right
        rw [cycleDist_next_pos hL₁ (by omega), cycleDist_next_pos hL₂ (by omega)]
        omega
  | ax φ ih =>
      intro s₁ s₂ h
      simp only [ctlDepth] at hD₁ hD₂ h
      simp only [ctlSat, cycleModel, Set.mem_singleton_iff, forall_eq]
      apply ih (by omega) (by omega) (cycleNext hL₁ s₁) (cycleNext hL₂ s₂)
      rcases h with heq | ⟨h1, h2⟩
      · by_cases hz : cycleDist s₁ = 0
        · right
          rw [cycleDist_next_zero hL₁ hz, cycleDist_next_zero hL₂ (heq ▸ hz)]
          omega
        · left
          rw [cycleDist_next_pos hL₁ (by omega), cycleDist_next_pos hL₂ (by omega), heq]
      · right
        rw [cycleDist_next_pos hL₁ (by omega), cycleDist_next_pos hL₂ (by omega)]
        omega
  | ef φ ih =>
      intro s₁ s₂ _
      have ih' := ih hD₁ hD₂
      constructor
      · rintro ⟨π, _, _, k, hk⟩
        have ht : ∃ t₂ : Fin L₂, ctlSat (cycleModel L₂ hL₂) t₂ φ := by
          by_cases hlt : cycleDist (π k) < ctlDepth φ
          · obtain ⟨t₂, ht₂⟩ := cycle_dist_exists (lt_trans hlt hD₂)
            exact ⟨t₂, (ih' (π k) t₂ (Or.inl ht₂.symm)).mp hk⟩
          · obtain ⟨t₂, ht₂⟩ := cycle_dist_exists hD₂
            exact ⟨t₂, (ih' (π k) t₂ (Or.inr ⟨by omega, ht₂.ge⟩)).mp hk⟩
        obtain ⟨t₂, ht₂⟩ := ht
        obtain ⟨m, hm⟩ := cycle_reach_all hL₂ s₂ t₂
        refine ⟨fun n => (cycleNext hL₂)^[n] s₂, rfl, fun i => ?_, m, ?_⟩
        · change (cycleNext hL₂)^[i + 1] s₂ ∈ (cycleModel L₂ hL₂).step () ((cycleNext hL₂)^[i] s₂)
          rw [Function.iterate_succ_apply' (cycleNext hL₂)]; rfl
        · change ctlSat (cycleModel L₂ hL₂) ((cycleNext hL₂)^[m] s₂) φ
          rw [hm]; exact ht₂
      · rintro ⟨π, _, _, k, hk⟩
        have ht : ∃ t₁ : Fin L₁, ctlSat (cycleModel L₁ hL₁) t₁ φ := by
          by_cases hlt : cycleDist (π k) < ctlDepth φ
          · obtain ⟨t₁, ht₁⟩ := cycle_dist_exists (lt_trans hlt hD₁)
            exact ⟨t₁, (ih' t₁ (π k) (Or.inl ht₁)).mpr hk⟩
          · obtain ⟨t₁, ht₁⟩ := cycle_dist_exists hD₁
            exact ⟨t₁, (ih' t₁ (π k) (Or.inr ⟨ht₁.ge, by omega⟩)).mpr hk⟩
        obtain ⟨t₁, ht₁⟩ := ht
        obtain ⟨m, hm⟩ := cycle_reach_all hL₁ s₁ t₁
        refine ⟨fun n => (cycleNext hL₁)^[n] s₁, rfl, fun i => ?_, m, ?_⟩
        · change (cycleNext hL₁)^[i + 1] s₁ ∈ (cycleModel L₁ hL₁).step () ((cycleNext hL₁)^[i] s₁)
          rw [Function.iterate_succ_apply' (cycleNext hL₁)]; rfl
        · change ctlSat (cycleModel L₁ hL₁) ((cycleNext hL₁)^[m] s₁) φ
          rw [hm]; exact ht₁
  | af φ ih =>
      intro s₁ s₂ _
      have ih' := ih hD₁ hD₂
      have hall_iff : ∀ (L : Nat) (hL : 0 < L) (s : Fin L),
          ctlSat (cycleModel L hL) s (.af φ) ↔ ∃ t : Fin L, ctlSat (cycleModel L hL) t φ := by
        intro L hL s
        constructor
        · intro hall
          obtain ⟨k, hk⟩ := hall (fun n => (cycleNext hL)^[n] s) rfl
            (fun i => by
              change (cycleNext hL)^[i + 1] s ∈ (cycleModel L hL).step () ((cycleNext hL)^[i] s)
              rw [Function.iterate_succ_apply' (cycleNext hL)]; rfl)
          exact ⟨_, hk⟩
        · rintro ⟨t, ht⟩ π h0 hp
          obtain ⟨m, hm⟩ := cycle_reach_all hL s t
          exact ⟨m, by rw [cyclePath_eq hL hp m, h0, hm]; exact ht⟩
      rw [hall_iff L₁ hL₁ s₁, hall_iff L₂ hL₂ s₂]
      constructor
      · rintro ⟨t₁, ht₁⟩
        by_cases hlt : cycleDist t₁ < ctlDepth φ
        · obtain ⟨t₂, ht₂⟩ := cycle_dist_exists (lt_trans hlt hD₂)
          exact ⟨t₂, (ih' t₁ t₂ (Or.inl ht₂.symm)).mp ht₁⟩
        · obtain ⟨t₂, ht₂⟩ := cycle_dist_exists hD₂
          exact ⟨t₂, (ih' t₁ t₂ (Or.inr ⟨by omega, ht₂.ge⟩)).mp ht₁⟩
      · rintro ⟨t₂, ht₂⟩
        by_cases hlt : cycleDist t₂ < ctlDepth φ
        · obtain ⟨t₁, ht₁⟩ := cycle_dist_exists (lt_trans hlt hD₁)
          exact ⟨t₁, (ih' t₁ t₂ (Or.inl ht₁)).mpr ht₂⟩
        · obtain ⟨t₁, ht₁⟩ := cycle_dist_exists hD₁
          exact ⟨t₁, (ih' t₁ t₂ (Or.inr ⟨ht₁.ge, by omega⟩)).mpr ht₂⟩
  | eg φ ih =>
      intro s₁ s₂ _
      have ih' := ih hD₁ hD₂
      have hall_iff : ∀ (L : Nat) (hL : 0 < L) (s : Fin L),
          ctlSat (cycleModel L hL) s (.eg φ) ↔ ∀ t : Fin L, ctlSat (cycleModel L hL) t φ := by
        intro L hL s
        constructor
        · rintro ⟨π, h0, hp, ha⟩ t
          obtain ⟨m, hm⟩ := cycle_reach_all hL s t
          have h := ha m; rw [cyclePath_eq hL hp m, h0, hm] at h; exact h
        · intro hall
          exact ⟨fun n => (cycleNext hL)^[n] s, rfl,
            fun i => by
              change (cycleNext hL)^[i + 1] s ∈ (cycleModel L hL).step () ((cycleNext hL)^[i] s)
              rw [Function.iterate_succ_apply' (cycleNext hL)]; rfl,
            fun k => hall _⟩
      rw [hall_iff L₁ hL₁ s₁, hall_iff L₂ hL₂ s₂]
      constructor
      · intro hall t₂
        by_cases hlt : cycleDist t₂ < ctlDepth φ
        · obtain ⟨t₁, ht₁⟩ := cycle_dist_exists (lt_trans hlt hD₁)
          exact (ih' t₁ t₂ (Or.inl ht₁)).mp (hall t₁)
        · obtain ⟨t₁, ht₁⟩ := cycle_dist_exists hD₁
          exact (ih' t₁ t₂ (Or.inr ⟨ht₁.ge, by omega⟩)).mp (hall t₁)
      · intro hall t₁
        by_cases hlt : cycleDist t₁ < ctlDepth φ
        · obtain ⟨t₂, ht₂⟩ := cycle_dist_exists (lt_trans hlt hD₂)
          exact (ih' t₁ t₂ (Or.inl ht₂.symm)).mpr (hall t₂)
        · obtain ⟨t₂, ht₂⟩ := cycle_dist_exists hD₂
          exact (ih' t₁ t₂ (Or.inr ⟨by omega, ht₂.ge⟩)).mpr (hall t₂)
  | ag φ ih =>
      intro s₁ s₂ _
      have ih' := ih hD₁ hD₂
      have hall_iff : ∀ (L : Nat) (hL : 0 < L) (s : Fin L),
          ctlSat (cycleModel L hL) s (.ag φ) ↔ ∀ t : Fin L, ctlSat (cycleModel L hL) t φ := by
        intro L hL s
        constructor
        · intro hall t
          obtain ⟨m, hm⟩ := cycle_reach_all hL s t
          have h := hall (fun n => (cycleNext hL)^[n] s) rfl
            (fun i => by
              change (cycleNext hL)^[i + 1] s ∈ (cycleModel L hL).step () ((cycleNext hL)^[i] s)
              rw [Function.iterate_succ_apply' (cycleNext hL)]; rfl) m
          exact hm ▸ h
        · intro hall π _ _ k; exact hall (π k)
      rw [hall_iff L₁ hL₁ s₁, hall_iff L₂ hL₂ s₂]
      constructor
      · intro hall t₂
        by_cases hlt : cycleDist t₂ < ctlDepth φ
        · obtain ⟨t₁, ht₁⟩ := cycle_dist_exists (lt_trans hlt hD₁)
          exact (ih' t₁ t₂ (Or.inl ht₁)).mp (hall t₁)
        · obtain ⟨t₁, ht₁⟩ := cycle_dist_exists hD₁
          exact (ih' t₁ t₂ (Or.inr ⟨ht₁.ge, by omega⟩)).mp (hall t₁)
      · intro hall t₁
        by_cases hlt : cycleDist t₁ < ctlDepth φ
        · obtain ⟨t₂, ht₂⟩ := cycle_dist_exists (lt_trans hlt hD₂)
          exact (ih' t₁ t₂ (Or.inl ht₂.symm)).mpr (hall t₂)
        · obtain ⟨t₂, ht₂⟩ := cycle_dist_exists hD₂
          exact (ih' t₁ t₂ (Or.inr ⟨by omega, ht₂.ge⟩)).mpr (hall t₂)
  | eu φ ψ ih₁ ih₂ =>
      intro s₁ s₂ h
      simp only [ctlDepth] at hD₁ hD₂ h
      set D := max (ctlDepth φ) (ctlDepth ψ)
      have hφ_inv : ∀ (u₁ : Fin L₁) (u₂ : Fin L₂),
          (cycleDist u₁ = cycleDist u₂ ∨ (D ≤ cycleDist u₁ ∧ D ≤ cycleDist u₂)) →
          (ctlSat (cycleModel L₁ hL₁) u₁ φ ↔ ctlSat (cycleModel L₂ hL₂) u₂ φ) := by
        intro u₁ u₂ hu; apply ih₁ (by omega) (by omega)
        rcases hu with heq | ⟨h1, h2⟩
        · exact Or.inl heq
        · exact Or.inr ⟨le_trans (Nat.le_max_left _ _) h1, le_trans (Nat.le_max_left _ _) h2⟩
      have hψ_inv : ∀ (u₁ : Fin L₁) (u₂ : Fin L₂),
          (cycleDist u₁ = cycleDist u₂ ∨ (D ≤ cycleDist u₁ ∧ D ≤ cycleDist u₂)) →
          (ctlSat (cycleModel L₁ hL₁) u₁ ψ ↔ ctlSat (cycleModel L₂ hL₂) u₂ ψ) := by
        intro u₁ u₂ hu; apply ih₂ (by omega) (by omega)
        rcases hu with heq | ⟨h1, h2⟩
        · exact Or.inl heq
        · exact Or.inr ⟨le_trans (Nat.le_max_right _ _) h1, le_trans (Nat.le_max_right _ _) h2⟩
      constructor
      · exact cycle_eu_one_dir hL₁ hL₂ hD₁ hD₂ hφ_inv hψ_inv s₁ s₂ h
      · exact cycle_eu_one_dir hL₂ hL₁ hD₂ hD₁
          (fun u v huv => (hφ_inv v u (by rcases huv with e | ⟨a, b⟩; exact Or.inl e.symm; exact Or.inr ⟨b, a⟩)).symm)
          (fun u v huv => (hψ_inv v u (by rcases huv with e | ⟨a, b⟩; exact Or.inl e.symm; exact Or.inr ⟨b, a⟩)).symm)
          s₂ s₁ (by rcases h with e | ⟨a, b⟩; exact Or.inl e.symm; exact Or.inr ⟨b, a⟩)
  | au φ ψ ih₁ ih₂ =>
      intro s₁ s₂ h
      rw [cycle_au_iff_eu hL₁, cycle_au_iff_eu hL₂]
      simp only [ctlDepth] at hD₁ hD₂ h
      set D := max (ctlDepth φ) (ctlDepth ψ)
      have hφ_inv : ∀ (u₁ : Fin L₁) (u₂ : Fin L₂),
          (cycleDist u₁ = cycleDist u₂ ∨ (D ≤ cycleDist u₁ ∧ D ≤ cycleDist u₂)) →
          (ctlSat (cycleModel L₁ hL₁) u₁ φ ↔ ctlSat (cycleModel L₂ hL₂) u₂ φ) := by
        intro u₁ u₂ hu; apply ih₁ (by omega) (by omega)
        rcases hu with heq | ⟨h1, h2⟩
        · exact Or.inl heq
        · exact Or.inr ⟨le_trans (Nat.le_max_left _ _) h1, le_trans (Nat.le_max_left _ _) h2⟩
      have hψ_inv : ∀ (u₁ : Fin L₁) (u₂ : Fin L₂),
          (cycleDist u₁ = cycleDist u₂ ∨ (D ≤ cycleDist u₁ ∧ D ≤ cycleDist u₂)) →
          (ctlSat (cycleModel L₁ hL₁) u₁ ψ ↔ ctlSat (cycleModel L₂ hL₂) u₂ ψ) := by
        intro u₁ u₂ hu; apply ih₂ (by omega) (by omega)
        rcases hu with heq | ⟨h1, h2⟩
        · exact Or.inl heq
        · exact Or.inr ⟨le_trans (Nat.le_max_right _ _) h1, le_trans (Nat.le_max_right _ _) h2⟩
      constructor
      · exact cycle_eu_one_dir hL₁ hL₂ hD₁ hD₂ hφ_inv hψ_inv s₁ s₂ h
      · exact cycle_eu_one_dir hL₂ hL₁ hD₂ hD₁
          (fun u v huv => (hφ_inv v u (by rcases huv with e | ⟨a, b⟩; exact Or.inl e.symm; exact Or.inr ⟨b, a⟩)).symm)
          (fun u v huv => (hψ_inv v u (by rcases huv with e | ⟨a, b⟩; exact Or.inl e.symm; exact Or.inr ⟨b, a⟩)).symm)
          s₂ s₁ (by rcases h with e | ⟨a, b⟩; exact Or.inl e.symm; exact Or.inr ⟨b, a⟩)

/-- **Strict Expressiveness Separation `CTL ⊊ L_μ` (`kozen83_ctl_strict_subset_mu`):**
no `CTL` formula can express the modulo-2 even-step property `evenStepP () = νX. p ∧ [•][•]X`
across all finite serial Kripke structures. -/
theorem kozen83_ctl_strict_subset_mu :
    ¬ ∃ φ : CTLForm Unit,
      ∀ (n : Nat) (M : MuLTS (Fin n) Unit Unit), IsSerial M →
        ∀ s : Fin n, ctlSat M s φ ↔ s ∈ muDenote M (fun _ => ∅) (evenStepP ()) := by
  rintro ⟨φ, hequiv⟩
  let k := ctlDepth φ + 1
  let L₁ := 2 * k
  let L₂ := 2 * k + 1
  have hL₁ : 0 < L₁ := by omega
  have hL₂ : 0 < L₂ := by omega
  let s₁ : Fin L₁ := ⟨0, hL₁⟩
  let s₂ : Fin L₂ := ⟨0, hL₂⟩
  have hagree : ctlSat (cycleModel L₁ hL₁) s₁ φ ↔ ctlSat (cycleModel L₂ hL₂) s₂ φ := by
    apply cycle_ctl_dist_invariant hL₁ hL₂ φ (by omega) (by omega) s₁ s₂
    right
    unfold cycleDist; dsimp [s₁, s₂]; omega
  -- State 0 of even cycle `L₁ = 2k` satisfies `evenStepP ()`: every even step is even ≠ 2k - 1
  have hsat₁ : s₁ ∈ muDenote (cycleModel L₁ hL₁) (fun _ => ∅) (evenStepP ()) := by
    rw [kozen83_evenStepP_exact]
    intro m t hreach
    have hval : ∀ n (a b : Fin L₁), ReachIn (cycleModel L₁ hL₁) n a b →
        b.val = (a.val + n) % L₁ := by
      intro n
      induction n with
      | zero => intro a b h; cases h; simp [Nat.mod_eq_of_lt a.isLt]
      | succ n ih =>
          rintro a b ⟨u, hu, hrest⟩
          have hu_eq : u = cycleNext hL₁ a := hu
          subst hu_eq
          rw [ih _ _ hrest]
          simp only [cycleNext]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 n]
    have htval := hval (2 * m) s₁ t hreach
    simp only [s₁, Nat.zero_add] at htval
    show t.val ≠ L₁ - 1
    rw [htval]
    have hmul : (2 * m) % (2 * k) = 2 * (m % k) := Nat.mul_mod_mul_left 2 m k
    rw [show L₁ = 2 * k from rfl, hmul]
    omega
  -- State 0 of odd cycle `L₂ = 2k + 1` fails `evenStepP ()`: step `2k` lands at `2k = L₂ - 1`
  have hnsat₂ : s₂ ∉ muDenote (cycleModel L₂ hL₂) (fun _ => ∅) (evenStepP ()) := by
    rw [kozen83_evenStepP_exact]
    intro hall
    have hreach : ∀ n (a : Fin L₂), ReachIn (cycleModel L₂ hL₂) n a ((cycleNext hL₂)^[n] a) := by
      intro n
      induction n with
      | zero => intro a; rfl
      | succ n ih =>
          intro a
          refine ⟨cycleNext hL₂ a, rfl, ?_⟩
          simpa [Function.iterate_succ_apply] using ih (cycleNext hL₂ a)
    have hbad := hall k ((cycleNext hL₂)^[2 * k] s₂) (hreach (2 * k) s₂)
    have hval := cycleNext_iterate_val hL₂ s₂ (2 * k)
    simp only [s₂, Nat.zero_add] at hval
    have hmod : (2 * k) % L₂ = 2 * k := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hval
    change ((cycleNext hL₂)^[2 * k] s₂).val ≠ L₂ - 1 at hbad
    exact hbad (by rw [hval]; omega)
  have h1 := (hequiv L₁ (cycleModel L₁ hL₁) (cycleModel_serial L₁ hL₁) s₁).mpr hsat₁
  have h2 := hagree.mp h1
  exact hnsat₂ ((hequiv L₂ (cycleModel L₂ hL₂) (cycleModel_serial L₂ hL₂) s₂).mp h2)

/-! ### Part 4C: Alternation-Depth-2 Büchi Fairness (`infOftenMu`) -/

/-- The classic alternation-depth-2 modal `μ`-calculus fairness formula
`infOftenMu p := νX. μY. (p ∧ ⟨•⟩X) ∨ ⟨•⟩Y` ("there exists an infinite path visiting `p`
infinitely often"). -/
def infOftenMu {AP : Type} (p : AP) : MuForm AP Unit :=
  .nu 0 (.mu 1 (.or (.and (.atom p) (.dia () (.fvar 0))) (.dia () (.fvar 1))))

/-- `infOftenMu p` is closed. -/
theorem infOftenMu_closed {AP : Type} (p : AP) : (infOftenMu p).IsClosed := rfl

/-- `infOftenMu p` has unique binders. -/
theorem infOftenMu_uniqueBinders {AP : Type} (p : AP) : UniqueBinders (infOftenMu p) := by
  simp [infOftenMu, UniqueBinders, boundVars]

/-- `infOftenMu p` has syntactic alternation depth exactly `2` (genuine `νμ` alternation). -/
theorem altDepth_infOftenMu {AP : Type} (p : AP) : altDepth (infOftenMu p) = 2 := rfl

private theorem infOften_inner_exact {S AP : Type} (M : MuLTS S AP Unit) (p : AP)
    (ρ : Nat → Set S) (G : Set S) (s : S) :
    s ∈ muDenote M (updateEnv ρ 0 G)
      (.mu 1 (.or (.and (.atom p) (.dia () (.fvar 0))) (.dia () (.fvar 1)))) ↔
    ∃ (k : Nat) (seg : Nat → S), seg 0 = s ∧ (∀ i < k + 1, seg (i + 1) ∈ M.step () (seg i)) ∧
      seg k ∈ M.val p ∧ seg (k + 1) ∈ G := by
  let L := muDenote M (updateEnv ρ 0 G)
    (.mu 1 (.or (.and (.atom p) (.dia () (.fvar 0))) (.dia () (.fvar 1))))
  have hunf : ∀ u, u ∈ L ↔ (u ∈ M.val p ∧ ∃ v ∈ M.step () u, v ∈ G) ∨
      (∃ v ∈ M.step () u, v ∈ L) := by
    intro u
    change u ∈ muDenote M (updateEnv ρ 0 G)
      (.mu 1 (.or (.and (.atom p) (.dia () (.fvar 0))) (.dia () (.fvar 1)))) ↔ _
    rw [kozen83_mu_unfold]
    simp only [muDenote_or, muDenote_and, muDenote_atom, muDenote_dia, muDenote_fvar,
      Set.mem_union, Set.mem_inter_iff, diaOp, updateEnv, Nat.zero_ne_one, ↓reduceIte]
    rfl
  constructor
  · intro hs
    let B : Set S := {u | ∃ (k : Nat) (seg : Nat → S), seg 0 = u ∧
      (∀ i < k + 1, seg (i + 1) ∈ M.step () (seg i)) ∧ seg k ∈ M.val p ∧ seg (k + 1) ∈ G}
    have hpre : muDenote M (updateEnv (updateEnv ρ 0 G) 1 B)
        (.or (.and (.atom p) (.dia () (.fvar 0))) (.dia () (.fvar 1))) ⊆ B := by
      intro u hu
      simp only [muDenote_or, muDenote_and, muDenote_atom, muDenote_dia, muDenote_fvar,
        updateEnv, ↓reduceIte, Set.mem_union, Set.mem_inter_iff, diaOp] at hu
      rcases hu with ⟨hup, v, hv, hvG⟩ | ⟨v, hv, ⟨k, seg, hseg0, hstep, hpk, hGk⟩⟩
      · refine ⟨0, fun i => if i = 0 then u else v, rfl, fun i hi => ?_, hup, hvG⟩
        have hi0 : i = 0 := by omega
        subst hi0; exact hv
      · let seg' : Nat → S := fun i => match i with | 0 => u | i + 1 => seg i
        refine ⟨k + 1, seg', rfl, fun i hi => ?_, hpk, hGk⟩
        cases i with
        | zero => simpa [seg', hseg0] using hv
        | succ i => exact hstep i (Nat.lt_of_succ_lt_succ hi)
    exact kozen83_mu_park_induction M (updateEnv ρ 0 G) 1 _ B hpre hs
  · rintro ⟨k, seg, h0, hstep, hpk, hGk⟩
    subst h0
    have hmem : ∀ n (f : Nat → S), (∀ i < n + 1, f (i + 1) ∈ M.step () (f i)) →
        f n ∈ M.val p → f (n + 1) ∈ G → f 0 ∈ L := by
      intro n
      induction n with
      | zero =>
          intro f hs hp hG
          exact (hunf (f 0)).mpr (Or.inl ⟨hp, f 1, hs 0 (Nat.zero_lt_one), hG⟩)
      | succ n ih =>
          intro f hs hp hG
          refine (hunf (f 0)).mpr (Or.inr ⟨f 1, hs 0 (Nat.zero_lt_succ _), ?_⟩)
          exact ih (fun i => f (i + 1)) (fun i hi => hs (i + 1) (Nat.succ_lt_succ hi)) hp hG
    exact hmem k seg hstep hpk hGk

/-- **Exact Büchi Fairness Characterization (`kozen83_infOften_exact`):**
`s ∈ ⟦νX. μY. (p ∧ ⟨•⟩X) ∨ ⟨•⟩Y⟧` iff there exists an infinite path from `s` visiting `p`
infinitely often. -/
theorem kozen83_infOften_exact {S AP : Type} (M : MuLTS S AP Unit) (ρ : Nat → Set S)
    (p : AP) (s : S) :
    s ∈ muDenote M ρ (infOftenMu p) ↔
      ∃ π : Nat → S, π 0 = s ∧ IsPath M π ∧ InfOften (fun i => π i ∈ M.val p) := by
  let G := muDenote M ρ (infOftenMu p)
  have hunf : ∀ u, u ∈ G ↔ ∃ (k : Nat) (seg : Nat → S), seg 0 = u ∧
      (∀ i < k + 1, seg (i + 1) ∈ M.step () (seg i)) ∧ seg k ∈ M.val p ∧ seg (k + 1) ∈ G := by
    intro u
    change u ∈ muDenote M ρ (infOftenMu p) ↔ _
    rw [infOftenMu, kozen83_nu_unfold]
    exact infOften_inner_exact M p ρ G u
  constructor
  · intro hs
    -- Define a state machine stepping through consecutive finite p-hitting segments
    let SegState := {u : S // u ∈ G} × (Nat × (Nat → S))
    -- Given u ∈ G, choose its finite witness segment (k, seg) with seg 0 = u, seg k ∈ p, seg (k+1) ∈ G
    let mkSeg (u : {x : S // x ∈ G}) : {w : Nat × (Nat → S) //
        w.2 0 = u.1 ∧ (∀ i < w.1 + 1, w.2 (i + 1) ∈ M.step () (w.2 i)) ∧
        w.2 w.1 ∈ M.val p ∧ w.2 (w.1 + 1) ∈ G} :=
      let h := (hunf u.1).mp u.2
      let k := Classical.choose h
      let hk := Classical.choose_spec h
      let seg := Classical.choose hk
      ⟨(k, seg), Classical.choose_spec hk⟩
    -- Track `(currSegEnd : {x // x ∈ G}, remaining : Nat, seg : Nat → S, idx : Nat)`
    let Cfg := {c : Nat × Nat × (Nat → S) //
      c.1 ≤ c.2.1 ∧ (∀ i < c.2.1 + 1, c.2.2 (i + 1) ∈ M.step () (c.2.2 i)) ∧
      c.2.2 c.2.1 ∈ M.val p ∧ c.2.2 (c.2.1 + 1) ∈ G}
    let initW := mkSeg ⟨s, hs⟩
    let c₀ : Cfg := ⟨(0, initW.1.1, initW.1.2), Nat.zero_le _, initW.2.2.1,
      initW.2.2.2.1, initW.2.2.2.2⟩
    let stepCfg (c : Cfg) : Cfg :=
      if hlt : c.1.1 < c.1.2.1 then
        ⟨(c.1.1 + 1, c.1.2.1, c.1.2.2), Nat.succ_le_of_lt hlt, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
      else
        let nextU : {x : S // x ∈ G} := ⟨c.1.2.2 (c.1.2.1 + 1), c.2.2.2.2⟩
        let w := mkSeg nextU
        ⟨(0, w.1.1, w.1.2), Nat.zero_le _, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩
    let run : Nat → Cfg := fun n => stepCfg^[n] c₀
    let π : Nat → S := fun n => (run n).1.2.2 (run n).1.1
    have hπ0 : π 0 = s := initW.2.1
    have hpath : IsPath M π := by
      intro i
      have hr : run (i + 1) = stepCfg (run i) := Function.iterate_succ_apply' stepCfg i c₀
      change (run (i + 1)).1.2.2 (run (i + 1)).1.1 ∈ M.step () ((run i).1.2.2 (run i).1.1)
      rw [hr]
      by_cases hlt : (run i).1.1 < (run i).1.2.1
      · simp only [stepCfg, hlt, ↓reduceDIte]
        exact (run i).2.2.1 (run i).1.1 (by omega)
      · simp only [stepCfg, hlt, ↓reduceDIte]
        have heq : (run i).1.1 = (run i).1.2.1 := by have := (run i).2.1; omega
        have hstart := (mkSeg ⟨(run i).1.2.2 ((run i).1.2.1 + 1), (run i).2.2.2.2⟩).2.1
        dsimp only at hstart ⊢
        rw [hstart]
        have hstep_end := (run i).2.2.1 (run i).1.2.1 (Nat.lt_succ_self _)
        rw [heq]
        exact hstep_end
    have hinf : InfOften (fun i => π i ∈ M.val p) := by
      intro N
      have hhit : ∀ rem : Nat, ∀ m : Nat, (run m).1.2.1 - (run m).1.1 = rem →
          ∃ j ≥ m, π j ∈ M.val p := by
        intro rem
        induction rem with
        | zero =>
            intro m hrem
            refine ⟨m, le_rfl, ?_⟩
            have heq : (run m).1.1 = (run m).1.2.1 := by have := (run m).2.1; omega
            show (run m).1.2.2 (run m).1.1 ∈ M.val p
            rw [heq]; exact (run m).2.2.2.1
        | succ rem ih =>
            intro m hrem
            have hlt : (run m).1.1 < (run m).1.2.1 := by omega
            have hr : run (m + 1) = stepCfg (run m) := Function.iterate_succ_apply' stepCfg m c₀
            have hrem1 : (run (m + 1)).1.2.1 - (run (m + 1)).1.1 = rem := by
              simp only [hr, stepCfg, hlt, ↓reduceDIte]; omega
            obtain ⟨j, hj, hjp⟩ := ih (m + 1) hrem1
            exact ⟨j, by omega, hjp⟩
      exact hhit ((run N).1.2.1 - (run N).1.1) N rfl
    exact ⟨π, hπ0, hpath, hinf⟩
  · rintro ⟨π, h0, hpath, hinf⟩
    let B : Set S := {u | ∃ π', π' 0 = u ∧ IsPath M π' ∧ InfOften (fun i => π' i ∈ M.val p)}
    have hpost : B ⊆ muDenote M (updateEnv ρ 0 B)
        (.mu 1 (.or (.and (.atom p) (.dia () (.fvar 0))) (.dia () (.fvar 1)))) := by
      rintro u ⟨π', hπ0, hp, hi⟩
      rw [infOften_inner_exact]
      obtain ⟨k, _, hk⟩ := hi 0
      refine ⟨k, π', hπ0, fun i _ => hp i, hk, ?_⟩
      refine ⟨fun i => π' (k + 1 + i), by simp, fun i => ?_, fun N => ?_⟩
      · change π' (k + 1 + (i + 1)) ∈ M.step () (π' (k + 1 + i))
        rw [show k + 1 + (i + 1) = (k + 1 + i) + 1 by omega]
        exact hp (k + 1 + i)
      · obtain ⟨j, hj, hjp⟩ := hi (k + 1 + N)
        refine ⟨j - (k + 1), by omega, ?_⟩
        change π' (k + 1 + (j - (k + 1))) ∈ M.val p
        rwa [show k + 1 + (j - (k + 1)) = j by omega]
    exact kozen83_nu_park_coinduction M ρ 0 _ B hpost ⟨π, h0, hpath, hinf⟩

/-! ## Section 5: Kernel-Verified Concrete Witnesses (`decide` / `rfl`) -/

/-- Concrete 2-state cycle `0 → 1 → 0` with `p` holding only at `0`. -/
def finCycle2 : FinMuLTS 2 Unit Unit where
  val _ s := s.val == 0
  succs _ s := [⟨(s.val + 1) % 2, Nat.mod_lt _ (by omega)⟩]

/-- Concrete 3-state cycle `0 → 1 → 2 → 0` with `p` holding only at `0`. -/
def finCycle3 : FinMuLTS 3 Unit Unit where
  val _ s := s.val == 0
  succs _ s := [⟨(s.val + 1) % 3, Nat.mod_lt _ (by omega)⟩]

/-- Concrete 4-state cycle `0 → 1 → 2 → 3 → 0` with `p` holding only at `0`. -/
def finCycle4 : FinMuLTS 4 Unit Unit where
  val _ s := s.val == 0
  succs _ s := [⟨(s.val + 1) % 4, Nat.mod_lt _ (by omega)⟩]

/-- Concrete 3-state lasso LTS: `0 → 1`, `1 → 0`, `1 → 2`, `2 → 2`, with `p` holding only at `0`.
States `0` and `1` have an infinite path visiting `p` infinitely often; state `2` is a sink. -/
def finLasso3 : FinMuLTS 3 Unit Unit where
  val _ s := s.val == 0
  succs _ s :=
    match s.val with
    | 0 => [⟨1, by omega⟩]
    | 1 => [⟨0, by omega⟩, ⟨2, by omega⟩]
    | _ => [⟨2, by omega⟩]

/-- Kernel-verified `decide` witness: state `0` of `C_2` satisfies `evenStepP`. -/
theorem witness_evenStepP_cycle2 :
    decideMuSat finCycle2 (evenStepP ()) ⟨0, by omega⟩ = true := by
  decide

/-- Kernel-verified `decide` witness: state `0` of `C_3` fails `evenStepP`. -/
theorem witness_evenStepP_cycle3 :
    decideMuSat finCycle3 (evenStepP ()) ⟨0, by omega⟩ = false := by
  decide

/-- Kernel-verified `decide` witness: state `0` of `C_4` (with `p` only at `0`) fails `evenStepP`. -/
theorem witness_evenStepP_cycle4 :
    decideMuSat finCycle4 (evenStepP ()) ⟨0, by omega⟩ = false := by
  decide

/-- Kernel-verified `decide` witness: state `0` of `finLasso3` satisfies `infOftenMu` (depth 2). -/
theorem witness_infOften_lasso3_accept :
    decideMuSat finLasso3 (infOftenMu ()) ⟨0, by omega⟩ = true := by
  decide

/-- Kernel-verified `decide` witness: sink state `2` of `finLasso3` fails `infOftenMu`. -/
theorem witness_infOften_lasso3_reject :
    decideMuSat finLasso3 (infOftenMu ()) ⟨2, by omega⟩ = false := by
  decide

/-- Kernel-verified `decide` witness: `ctlToMu (EF (atom ()))` holds at state `1` of `finLasso3`. -/
theorem witness_ctlToMu_ef_lasso3 :
    decideMuSat finLasso3 (ctlToMu (.ef (.atom ()))) ⟨1, by omega⟩ = true := by
  decide

/-- Kernel-verified `decide` witness: `ctlToMu (AG (EF (atom ())))` fails at state `1` of
`finLasso3` (since `1` can transition to sink `2`). -/
theorem witness_ctlToMu_agef_lasso3 :
    decideMuSat finLasso3 (ctlToMu (.ag (.ef (.atom ())))) ⟨1, by omega⟩ = false := by
  decide

/-- Kernel-verified `rfl` witness: double De Morgan dualization of `evenStepP`. -/
theorem witness_dual_evenStepP : (evenStepP ()).dual.dual = evenStepP () := rfl

/-- Kernel-verified `rfl` witness: double De Morgan dualization of `infOftenMu`. -/
theorem witness_dual_infOftenMu : (infOftenMu ()).dual.dual = infOftenMu () := rfl

end PNP.Kozen83CTLEmbeddingAndBisimTheorem

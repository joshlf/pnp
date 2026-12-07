/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Craig57MaeharaInterpolationCore

/-!
# Craig (1957), Beth (1953) & Robinson (1956): Definability, Joint Consistency & Sharpness

This module establishes the classical model-theoretic consequences of Craig's Interpolation Theorem
together with quantitative proof-size bounds, fragment interpolation failures, and concrete
kernel-checked interpolant witnesses.

## Main Results

1. **Flagship Theorem 3 — Beth's Definability Theorem (`craig57_beth_definability_theorem`,
   `craig57_beth_definability_iff`):**
   - For any first-order sentence theory `T` over `Σ ∪ {P}` (`P ∉ Σ`) and any predicate arity `k`,
     `T` **implicitly defines** `P` (any two models of `T` with the same domain agreeing on `Σ`
     agree on `k`-ary tuples of `P`) if and only if `T` **explicitly defines** `P` by a locally
     closed formula `θ` using solely predicates in `Σ` and free parameters in `{0, …, k - 1}`.
   - Proved from first-order compactness/completeness (`fol_compactness_and_completeness`) and
     constructive Maehara split-sequent interpolation (`maehara_split_interpolation`) via an
     injective two-copy predicate encoding (`encLeft`, `encRight`, `decPred`).
2. **Flagship Theorem 4 — Robinson's Joint Consistency Theorem (`craig57_robinson_joint_consistency`,
   `craig57_robinson_joint_consistency_syntactic`):**
   - If sentence theories `T₁` (over `Σ₁`) and `T₂` (over `Σ₂`) are each consistent and `T₁ ∩ T₂`
     is complete on shared-vocabulary sentences (`Σ₁ ∩ Σ₂`), then `T₁ ∪ T₂` is consistent.
3. **Quantitative Bound & Sharpness (`craig57_linear_proof_size_interpolant_bound`,
   `fragment_interpolation_failure`):**
   - Linear proof-size bound `(propMaeharaInterp π tΓ tΔ).propSize ≤ 2 * π.size` on cut-free
     propositional proofs, contrasting proof-guided feasible interpolation with semantic interpolation.
   - Four genuine interpolation/positivity sharpness results:
     - Failure of interpolation in equality-free FOL and positive-equality-only FOL (the cardinality
       entailment `(∃ x, P(x)) ∧ (∃ y, ¬P(y)) ⊨ ∃ x ∃ y, x ≠ y` has no equality-free or
       positive-equality interpolant, proved via surjection preservation `Bool → Unit`).
     - Failure of interpolation in the conjunction-free positive propositional fragment (even with
       both `⊥` and `⊤`).
     - Failure of interpolation in the constant-free propositional fragment (`⊥`-free).
     - Sharpness of Lyndon positivity (`¬x ⊨ ¬x` admits no monotone/positive-only interpolant).
4. **Kernel-Checked `rfl` / `decide` Witnesses:**
   - Concrete propositional Craig–Lyndon interpolants computed by `propCraigInterp` and checked
     with `rfl` / `decide` (including the linear proof-size bound).
   - Concrete relational first-order Craig–Lyndon interpolant computed directly by `maeharaInterp`
     on an explicit quantifier `LKCutFree` derivation exercising capture-free `closeAt` closure.
-/

namespace PNP.Craig57BethDefinabilityAndSharpnessTheorem

open PNP.Craig57SequentAndCutFreeCore
open PNP.Craig57PropSequentCore
open PNP.Craig57MaeharaInterpolationCore

/-! ## Section 1: Flagship Theorem 3 — Beth's Definability Theorem -/

/-- Canonical `k`-ary atomic formula `P(a₀, …, a_{k-1})` with free parameters `0, …, k - 1`. -/
def arityAtom (P k : Nat) : FOLFormula :=
  .atom P ((List.range k).map Term.fvar)

/-- Every `arityAtom P k` is locally closed. -/
theorem lc_arityAtom (P k : Nat) : (arityAtom P k).LC := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨_, _, rfl⟩
  trivial

/-- Free parameters of `arityAtom P k` are precisely `{0, …, k - 1}`. -/
theorem mem_fvars_arityAtom {P k a : Nat} : a ∈ (arityAtom P k).fvars ↔ a < k := by
  simp only [arityAtom, FOLFormula.fvars, termsFVars, List.mem_flatMap, List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨t, ⟨i, hi, rfl⟩, ha⟩
    simp only [Term.fvars, List.mem_singleton] at ha
    omega
  · intro ha
    exact ⟨Term.fvar a, ⟨a, ha, rfl⟩, by simp [Term.fvars]⟩

/-- Vocabulary of `arityAtom P k` is the singleton `[P]`. -/
@[simp] theorem vocab_arityAtom (P k : Nat) : (arityAtom P k).vocab = [P] := rfl

/-- Evaluation of `arityAtom P k` checks `M.interp P` on the tuple `[env 0, …, env (k - 1)]`. -/
theorem eval_arityAtom (M : FOLModel) (env : Nat → M.Domain) (benv : List M.Domain) (P k : Nat) :
    eval M env benv (arityAtom P k) ↔ M.interp P ((List.range k).map env) := by
  simp only [arityAtom, eval, List.map_map]
  have hcomp : evalTerm M env benv ∘ Term.fvar = env := rfl
  rw [hcomp]

/-- Left-copy predicate renaming for Beth definability: sends `P ↦ 0` and every `R ≠ P` to `R + 2`. -/
def encLeft (P R : Nat) : Nat :=
  if R = P then 0 else R + 2

/-- Right-copy predicate renaming for Beth definability: sends `P ↦ 1` and every `R ≠ P` to `R + 2`. -/
def encRight (P R : Nat) : Nat :=
  if R = P then 1 else R + 2

/-- Decoding map inverting both `encLeft P` and `encRight P`: sends `0, 1 ↦ P` and `r ≥ 2 ↦ r - 2`. -/
def decPred (P r : Nat) : Nat :=
  if r = 0 ∨ r = 1 then P else r - 2

private theorem decPred_encLeft (P R : Nat) : decPred P (encLeft P R) = R := by
  by_cases h : R = P
  · subst h; simp [encLeft, decPred]
  · simp [encLeft, decPred, h]

private theorem decPred_encRight (P R : Nat) : decPred P (encRight P R) = R := by
  by_cases h : R = P
  · subst h; simp [encRight, decPred]
  · simp [encRight, decPred, h]

private theorem encLeft_ne_one (P R : Nat) : encLeft P R ≠ 1 := by
  dsimp only [encLeft]; split_ifs <;> omega

private theorem encRight_ne_zero (P R : Nat) : encRight P R ≠ 0 := by
  dsimp only [encRight]; split_ifs <;> omega

private theorem encLeft_eq_encRight_of_ne {P R : Nat} (hne : R ≠ P) :
    encLeft P R = encRight P R := by
  simp [encLeft, encRight, hne]

/-- Implicit definability of a `k`-ary predicate symbol `P` by a sentence theory `T` over `Sig ∪ {P}`:
any two models of `T` on the same domain agreeing on every predicate in `Sig` agree on all `k`-ary
tuples of `P`. -/
def ImplicitlyDefines (T : Set FOLFormula) (Sig : Set Nat) (P k : Nat) : Prop :=
  ∀ (D : Type) (ne : Nonempty D) (I₁ I₂ : Nat → List D → Prop),
    (∀ r ∈ Sig, I₁ r = I₂ r) →
    (∀ φ ∈ T, eval ⟨D, ne, I₁⟩ (fun _ => Classical.choice ne) [] φ) →
    (∀ φ ∈ T, eval ⟨D, ne, I₂⟩ (fun _ => Classical.choice ne) [] φ) →
    ∀ xs : List D, xs.length = k → (I₁ P xs ↔ I₂ P xs)

/-- Explicit definability of a `k`-ary predicate symbol `P` by a theory `T` over base vocabulary `Sig`:
there exists a locally closed formula `θ` with `vocab(θ) ⊆ Sig` and `fvars(θ) ⊆ {0, …, k - 1}` such
that `T ⊨ P(a₀, …, a_{k-1}) ↔ θ(a₀, …, a_{k-1})`. -/
def ExplicitlyDefines (T : Set FOLFormula) (Sig : Set Nat) (P k : Nat) : Prop :=
  ∃ θ : FOLFormula,
    θ.LC ∧
    (∀ r ∈ θ.vocab, r ∈ Sig) ∧
    (∀ a ∈ θ.fvars, a < k) ∧
    ∀ (M : FOLModel) (env : Nat → M.Domain),
      (∀ φ ∈ T, eval M env [] φ) →
      (M.interp P ((List.range k).map env) ↔ eval M env [] θ)

/-- **Flagship Theorem 3 (Beth's Definability Theorem via Craig Interpolation):**
For any first-order sentence theory `T` over vocabulary `Sig ∪ {P}` with `P ∉ Sig`, if `T` implicitly
defines the `k`-ary relation `P` over `Sig`, then `T` explicitly defines `P` by a locally closed
first-order formula `θ` over `Sig` alone with free parameters in `{0, …, k - 1}`. -/
theorem craig57_beth_definability_theorem {T : Set FOLFormula} {Sig : Set Nat} {P k : Nat}
    (hSent : ∀ φ ∈ T, φ.IsSentence)
    (hVoc : ∀ φ ∈ T, ∀ r ∈ φ.vocab, r ∈ Sig ∨ r = P)
    (hP : P ∉ Sig)
    (hImp : ImplicitlyDefines T Sig P k) :
    ExplicitlyDefines T Sig P k := by
  let T₁ : Set FOLFormula :=
    { χ | (∃ φ ∈ T, renamePred (encLeft P) φ = χ) ∨ χ = arityAtom 0 k }
  let T₂ : Set FOLFormula :=
    { χ | ∃ φ ∈ T, renamePred (encRight P) φ = χ }
  let U : Set FOLFormula := { arityAtom 1 k }
  have hLCT₁ : ∀ χ ∈ T₁, χ.LC := by
    rintro χ (⟨φ, hφ, rfl⟩ | rfl)
    · exact lcAt_renamePred (hSent φ hφ).1
    · exact lc_arityAtom 0 k
  have hLCT₂ : ∀ χ ∈ T₂, χ.LC := by
    rintro χ ⟨φ, hφ, rfl⟩
    exact lcAt_renamePred (hSent φ hφ).1
  have hLCUnion : ∀ χ ∈ T₁ ∪ T₂, χ.LC := by
    rintro χ (h1 | h2)
    · exact hLCT₁ χ h1
    · exact hLCT₂ χ h2
  have hLCU : ∀ ψ ∈ U, ψ.LC := by
    intro ψ hψ; simp only [U, Set.mem_singleton_iff] at hψ; subst hψ; exact lc_arityAtom 1 k
  have hent : SemEntails (T₁ ∪ T₂) U := by
    intro M env hsat
    let I₁ : Nat → List M.Domain → Prop := fun R => M.interp (encLeft P R)
    let I₂ : Nat → List M.Domain → Prop := fun R => M.interp (encRight P R)
    have hAgree : ∀ r ∈ Sig, I₁ r = I₂ r := by
      intro r hr
      have hne : r ≠ P := fun heq => hP (heq ▸ hr)
      change M.interp (encLeft P r) = M.interp (encRight P r)
      rw [encLeft_eq_encRight_of_ne hne]
    have hsat₁ : ∀ φ ∈ T, eval ⟨M.Domain, M.nonempty, I₁⟩ (fun _ => Classical.choice M.nonempty) [] φ := by
      intro φ hφ
      have h1 : eval M env [] (renamePred (encLeft P) φ) :=
        hsat _ (Or.inl (Or.inl ⟨φ, hφ, rfl⟩))
      have h2 := (eval_renamePred M env [] (encLeft P) φ).mp h1
      exact (eval_congr_fvar (fun a ha => by rw [(hSent φ hφ).2] at ha; cases ha)).mp h2
    have hsat₂ : ∀ φ ∈ T, eval ⟨M.Domain, M.nonempty, I₂⟩ (fun _ => Classical.choice M.nonempty) [] φ := by
      intro φ hφ
      have h1 : eval M env [] (renamePred (encRight P) φ) :=
        hsat _ (Or.inr ⟨φ, hφ, rfl⟩)
      have h2 := (eval_renamePred M env [] (encRight P) φ).mp h1
      exact (eval_congr_fvar (fun a ha => by rw [(hSent φ hφ).2] at ha; cases ha)).mp h2
    have hP1 : I₁ P ((List.range k).map env) := by
      have ha0 : eval M env [] (arityAtom 0 k) := hsat _ (Or.inl (Or.inr rfl))
      have h0 : M.interp 0 ((List.range k).map env) := (eval_arityAtom M env [] 0 k).mp ha0
      simpa [I₁, encLeft] using h0
    have hlen : ((List.range k).map env).length = k := by simp
    have hP2 : I₂ P ((List.range k).map env) :=
      (hImp M.Domain M.nonempty I₁ I₂ hAgree hsat₁ hsat₂ _ hlen).mp hP1
    refine ⟨arityAtom 1 k, Set.mem_singleton _, ?_⟩
    exact (eval_arityAtom M env [] 1 k).mpr (by simpa [I₂, encRight] using hP2)
  rcases fol_compactness_and_completeness hLCUnion hLCU hent with ⟨Γ, Δ, hΓ, hΔ, ⟨π⟩⟩
  classical
  let Γ₁ : List FOLFormula := Γ.filter (fun χ => decide (χ ∈ T₁))
  let Γ₂ : List FOLFormula := Γ.filter (fun χ => !decide (χ ∈ T₁))
  have hΓ₁sub : ∀ χ ∈ Γ₁, χ ∈ T₁ := by
    intro χ hχ
    have := (List.mem_filter.mp hχ).2
    simpa using this
  have hΓ₂sub : ∀ χ ∈ Γ₂, χ ∈ T₂ := by
    intro χ hχ
    rcases List.mem_filter.mp hχ with ⟨hm, hnf⟩
    have hnot1 : χ ∉ T₁ := by simpa using hnf
    exact (hΓ χ hm).resolve_left hnot1
  have hΓw : ∀ χ ∈ Γ, χ ∈ Γ₁ ++ Γ₂ := by
    intro χ hχ
    rw [List.mem_append]
    by_cases h1 : χ ∈ T₁
    · exact Or.inl (List.mem_filter.mpr ⟨hχ, by simp [h1]⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨hχ, by simp [h1]⟩)
  have hΔw : ∀ ψ ∈ Δ, ψ ∈ ([] ++ [arityAtom 1 k] : List FOLFormula) := by
    intro ψ hψ
    have hEq : ψ = arityAtom 1 k := hΔ ψ hψ
    simp [hEq]
  let π' : LKCutFree (Γ₁ ++ Γ₂) ([] ++ [arityAtom 1 k]) := lk_weak hΓw hΔw π
  have hLCΓ₁ : ∀ φ ∈ Γ₁, φ.LC := fun φ hφ => hLCT₁ φ (hΓ₁sub φ hφ)
  have hLCΓ₂ : ∀ φ ∈ Γ₂, φ.LC := fun φ hφ => hLCT₂ φ (hΓ₂sub φ hφ)
  have hLCΔ₁ : ∀ ψ ∈ ([] : List FOLFormula), ψ.LC := fun _ h => by cases h
  have hLCΔ₂ : ∀ ψ ∈ ([arityAtom 1 k] : List FOLFormula), ψ.LC := fun ψ hψ => by
    simp only [List.mem_singleton] at hψ; subst hψ; exact lc_arityAtom 1 k
  have hspec := maehara_split_interpolation π' hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
  set I := maeharaInterp π' hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
  rcases hspec with ⟨hLCI, _, _, hvL, hvR, hvocI, hfvarI, _⟩
  have hvocI_clean : ∀ r ∈ I.vocab, r ≠ 0 ∧ r ≠ 1 ∧ decPred P r ∈ Sig := by
    intro r hr
    rcases hvocI r hr with ⟨s1, s2⟩
    have hr1 : r ∈ listVocab Γ₁ := by simpa [listVocab] using s1
    have hr2 : r ∈ listVocab Γ₂ ∨ r = 1 := by
      simpa [listVocab, vocab_arityAtom] using s2
    rcases List.mem_flatMap.mp hr1 with ⟨χ₁, hχ₁, hrχ₁⟩
    have hr_ne1 : r ≠ 1 := by
      rcases hΓ₁sub χ₁ hχ₁ with ⟨φ, _, rfl⟩ | rfl
      · rcases mem_vocab_renamePred.mp hrχ₁ with ⟨R, _, rfl⟩
        exact encLeft_ne_one P R
      · simp only [vocab_arityAtom, List.mem_singleton] at hrχ₁
        subst hrχ₁
        exact Nat.zero_ne_one
    have hrΓ₂ : r ∈ listVocab Γ₂ := hr2.resolve_right hr_ne1
    rcases List.mem_flatMap.mp hrΓ₂ with ⟨χ₂, hχ₂, hrχ₂⟩
    rcases hΓ₂sub χ₂ hχ₂ with ⟨φ₂, hφ₂, rfl⟩
    rcases mem_vocab_renamePred.mp hrχ₂ with ⟨R₂, hR₂, rfl⟩
    have hR₂neP : R₂ ≠ P := by
      intro heq
      subst heq
      exact hr_ne1 (by simp [encRight])
    have hR₂Sig : R₂ ∈ Sig := (hVoc φ₂ hφ₂ R₂ hR₂).resolve_right hR₂neP
    refine ⟨encRight_ne_zero P R₂, hr_ne1, ?_⟩
    rw [decPred_encRight]
    exact hR₂Sig
  let θ : FOLFormula := renamePred (decPred P) I
  refine ⟨θ, lcAt_renamePred hLCI, ?_, ?_, ?_⟩
  · intro r hr
    rcases mem_vocab_renamePred.mp hr with ⟨r', hr', rfl⟩
    exact (hvocI_clean r' hr').2.2
  · intro a ha
    rw [fvars_renamePred] at ha
    rcases (hfvarI a ha).2 with h2 | h3
    · rcases List.mem_flatMap.mp h2 with ⟨χ₂, hχ₂, haχ₂⟩
      rcases hΓ₂sub χ₂ hχ₂ with ⟨φ₂, hφ₂, rfl⟩
      rw [fvars_renamePred, (hSent φ₂ hφ₂).2] at haχ₂
      cases haχ₂
    · simp only [listFVars, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h3
      exact mem_fvars_arityAtom.mp h3
  · intro M env hsatT
    let M' : FOLModel := ⟨M.Domain, M.nonempty, fun r => M.interp (decPred P r)⟩
    have hM'T₁ : ∀ φ ∈ T, eval M' env [] (renamePred (encLeft P) φ) := by
      intro φ hφ
      rw [eval_renamePred]
      have hc := eval_congr_vocab
        (M₁ := ⟨M'.Domain, M'.nonempty, fun r => M'.interp (encLeft P r)⟩)
        (M₂ := M) (env := env) (benv := []) (φ := φ) rfl
        (fun R _ => congrArg M.interp (decPred_encLeft P R))
      exact hc.mpr (hsatT φ hφ)
    have hM'T₂ : ∀ φ ∈ T, eval M' env [] (renamePred (encRight P) φ) := by
      intro φ hφ
      rw [eval_renamePred]
      have hc := eval_congr_vocab
        (M₁ := ⟨M'.Domain, M'.nonempty, fun r => M'.interp (encRight P r)⟩)
        (M₂ := M) (env := env) (benv := []) (φ := φ) rfl
        (fun R _ => congrArg M.interp (decPred_encRight P R))
      exact hc.mpr (hsatT φ hφ)
    have hIθ : eval M' env [] I ↔ eval M env [] θ :=
      (eval_renamePred M env [] (decPred P) I).symm
    constructor
    · intro hPxs
      have hsatΓ₁ : ∀ χ ∈ Γ₁, eval M' env [] χ := by
        intro χ hχ
        rcases hΓ₁sub χ hχ with ⟨φ, hφ, rfl⟩ | rfl
        · exact hM'T₁ φ hφ
        · exact (eval_arityAtom M' env [] 0 k).mpr (by simpa [M', decPred] using hPxs)
      rcases hvL M' env hsatΓ₁ with ⟨ψ, hψ, hsatψ⟩
      simp only [List.mem_singleton] at hψ
      subst hψ
      exact hIθ.mp hsatψ
    · intro hθ
      have hsatIΓ₂ : ∀ χ ∈ I :: Γ₂, eval M' env [] χ := by
        intro χ hχ
        rcases List.mem_cons.mp hχ with rfl | hm
        · exact hIθ.mpr hθ
        · rcases hΓ₂sub χ hm with ⟨φ, hφ, rfl⟩
          exact hM'T₂ φ hφ
      rcases hvR M' env hsatIΓ₂ with ⟨ψ, hψ, hsatψ⟩
      simp only [List.mem_singleton] at hψ
      subst hψ
      have h1 := (eval_arityAtom M' env [] 1 k).mp hsatψ
      simpa [M', decPred] using h1

/-- Converse of Beth's theorem: explicit definability immediately implies implicit definability. -/
theorem implicitlyDefines_of_explicitlyDefines {T : Set FOLFormula} {Sig : Set Nat} {P k : Nat}
    (hSent : ∀ φ ∈ T, φ.IsSentence)
    (hExp : ExplicitlyDefines T Sig P k) :
    ImplicitlyDefines T Sig P k := by
  rcases hExp with ⟨θ, _, hvocθ, _, hiff⟩
  intro D ne I₁ I₂ hAgree hsat₁ hsat₂ xs hlen
  let env : Nat → D := fun i => xs.getD i (Classical.choice ne)
  have hmap : (List.range k).map env = xs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, env, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi2, Option.getD_some]
  have h1 : ∀ φ ∈ T, eval ⟨D, ne, I₁⟩ env [] φ := fun φ hφ =>
    (eval_congr_fvar (fun a ha => by rw [(hSent φ hφ).2] at ha; cases ha)).mp (hsat₁ φ hφ)
  have h2 : ∀ φ ∈ T, eval ⟨D, ne, I₂⟩ env [] φ := fun φ hφ =>
    (eval_congr_fvar (fun a ha => by rw [(hSent φ hφ).2] at ha; cases ha)).mp (hsat₂ φ hφ)
  have heqθ : eval ⟨D, ne, I₁⟩ env [] θ ↔ eval ⟨D, ne, I₂⟩ env [] θ := by
    have hc := eval_congr_vocab (M₁ := ⟨D, ne, I₁⟩) (M₂ := ⟨D, ne, I₂⟩) (env := env) (benv := [])
      rfl (fun r hr => hAgree r (hvocθ r hr))
    simpa using hc
  rw [← hmap]
  exact (hiff ⟨D, ne, I₁⟩ env h1).trans (heqθ.trans (hiff ⟨D, ne, I₂⟩ env h2).symm)

/-- **Full Equivalence Form of Beth's Definability Theorem (`craig57_beth_definability_iff`):**
For any first-order sentence theory `T` over `Sig ∪ {P}` (`P ∉ Sig`), implicit definability and
explicit definability of `P` over `Sig` are logically equivalent. -/
theorem craig57_beth_definability_iff {T : Set FOLFormula} {Sig : Set Nat} {P k : Nat}
    (hSent : ∀ φ ∈ T, φ.IsSentence)
    (hVoc : ∀ φ ∈ T, ∀ r ∈ φ.vocab, r ∈ Sig ∨ r = P)
    (hP : P ∉ Sig) :
    ImplicitlyDefines T Sig P k ↔ ExplicitlyDefines T Sig P k :=
  ⟨craig57_beth_definability_theorem hSent hVoc hP,
   implicitlyDefines_of_explicitlyDefines hSent⟩

/-! ## Section 2: Flagship Theorem 4 — Robinson's Joint Consistency Theorem -/

/-- A first-order theory `T` is semantically consistent if it has a Tarski model. -/
def Consistent (T : Set FOLFormula) : Prop :=
  ∃ (M : FOLModel) (env : Nat → M.Domain), ∀ φ ∈ T, eval M env [] φ

/-- A theory `T` is semantically complete on vocabulary `Sig` if for every `Sig`-sentence `φ`,
either `T ⊨ φ` or `T ⊨ ¬φ`. -/
def CompleteOn (T : Set FOLFormula) (Sig : Set Nat) : Prop :=
  ∀ φ : FOLFormula, φ.IsSentence → (∀ r ∈ φ.vocab, r ∈ Sig) →
    (∀ (M : FOLModel) (env : Nat → M.Domain), (∀ ψ ∈ T, eval M env [] ψ) → eval M env [] φ) ∨
    (∀ (M : FOLModel) (env : Nat → M.Domain), (∀ ψ ∈ T, eval M env [] ψ) → eval M env [] (.neg φ))

/-- **Flagship Theorem 4 (Robinson's Joint Consistency Theorem via Craig Interpolation):**
Let `T₁` (sentences over `Sig₁`) and `T₂` (sentences over `Sig₂`) be consistent first-order
theories. If `T₁ ∩ T₂` is complete on the shared vocabulary `Sig₁ ∩ Sig₂`, then `T₁ ∪ T₂` is
consistent. -/
theorem craig57_robinson_joint_consistency {T₁ T₂ : Set FOLFormula} {Sig₁ Sig₂ : Set Nat}
    (hS₁ : ∀ φ ∈ T₁, φ.IsSentence) (hS₂ : ∀ φ ∈ T₂, φ.IsSentence)
    (hV₁ : ∀ φ ∈ T₁, ∀ r ∈ φ.vocab, r ∈ Sig₁)
    (hV₂ : ∀ φ ∈ T₂, ∀ r ∈ φ.vocab, r ∈ Sig₂)
    (hCon₁ : Consistent T₁) (hCon₂ : Consistent T₂)
    (hComp : CompleteOn (T₁ ∩ T₂) (Sig₁ ∩ Sig₂)) :
    Consistent (T₁ ∪ T₂) := by
  by_contra hIncon
  have hunsat : ∀ (M : FOLModel) (env : Nat → M.Domain), ¬ ∀ φ ∈ T₁ ∪ T₂, eval M env [] φ := by
    intro M env h
    exact hIncon ⟨M, env, h⟩
  have hLC : ∀ φ ∈ T₁ ∪ T₂, φ.LC := by
    rintro φ (h1 | h2)
    · exact (hS₁ φ h1).1
    · exact (hS₂ φ h2).1
  rcases fol_compactness hLC hunsat with ⟨Γ, hΓ, ⟨π⟩⟩
  classical
  let Γ₁ : List FOLFormula := Γ.filter (fun χ => decide (χ ∈ T₁))
  let Γ₂ : List FOLFormula := Γ.filter (fun χ => !decide (χ ∈ T₁))
  have hΓ₁sub : ∀ χ ∈ Γ₁, χ ∈ T₁ := fun χ hχ => by
    have := (List.mem_filter.mp hχ).2; simpa using this
  have hΓ₂sub : ∀ χ ∈ Γ₂, χ ∈ T₂ := fun χ hχ => by
    rcases List.mem_filter.mp hχ with ⟨hm, hnf⟩
    exact (hΓ χ hm).resolve_left (by simpa using hnf)
  have hΓw : ∀ χ ∈ Γ, χ ∈ Γ₁ ++ Γ₂ := fun χ hχ => by
    rw [List.mem_append]
    by_cases h1 : χ ∈ T₁
    · exact Or.inl (List.mem_filter.mpr ⟨hχ, by simp [h1]⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨hχ, by simp [h1]⟩)
  let π' : LKCutFree (Γ₁ ++ Γ₂) ([] ++ []) := lk_weak hΓw (fun _ h => h) π
  have hLCΓ₁ : ∀ φ ∈ Γ₁, φ.LC := fun φ hφ => (hS₁ φ (hΓ₁sub φ hφ)).1
  have hLCΓ₂ : ∀ φ ∈ Γ₂, φ.LC := fun φ hφ => (hS₂ φ (hΓ₂sub φ hφ)).1
  have hLCnil : ∀ ψ ∈ ([] : List FOLFormula), ψ.LC := fun _ h => by cases h
  have hspec := maehara_split_interpolation π' hLCΓ₁ hLCΓ₂ hLCnil hLCnil
  set I := maeharaInterp π' hLCΓ₁ hLCΓ₂ hLCnil hLCnil
  rcases hspec with ⟨hLCI, _, _, hvL, hvR, hvocI, hfvarI, _⟩
  have hIfvars : I.fvars = [] := by
    cases hf : I.fvars with
    | nil => rfl
    | cons a _ =>
        rcases (hfvarI a (by rw [hf]; exact List.mem_cons_self)).1 with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨χ, hχ, haχ⟩
          rw [(hS₁ χ (hΓ₁sub χ hχ)).2] at haχ; cases haχ
        · cases h2
  have hIvoc : ∀ r ∈ I.vocab, r ∈ Sig₁ ∩ Sig₂ := by
    intro r hr
    rcases hvocI r hr with ⟨s1, s2⟩
    have h1 : r ∈ listVocab Γ₁ := by simpa [listVocab] using s1
    have h2 : r ∈ listVocab Γ₂ := by simpa [listVocab] using s2
    rcases List.mem_flatMap.mp h1 with ⟨χ₁, hχ₁, hr₁⟩
    rcases List.mem_flatMap.mp h2 with ⟨χ₂, hχ₂, hr₂⟩
    exact ⟨hV₁ χ₁ (hΓ₁sub χ₁ hχ₁) r hr₁, hV₂ χ₂ (hΓ₂sub χ₂ hχ₂) r hr₂⟩
  rcases hCon₁ with ⟨M₁, env₁, hM₁⟩
  rcases hCon₂ with ⟨M₂, env₂, hM₂⟩
  have hM₁I : eval M₁ env₁ [] I := by
    rcases hvL M₁ env₁ (fun χ hχ => hM₁ χ (hΓ₁sub χ hχ)) with ⟨ψ, hψ, hs⟩
    simp only [List.mem_singleton] at hψ; subst hψ; exact hs
  have hM₂nI : eval M₂ env₂ [] (.neg I) := by
    intro hI2
    have hsat : ∀ χ ∈ I :: Γ₂, eval M₂ env₂ [] χ := fun χ hχ => by
      rcases List.mem_cons.mp hχ with rfl | hm
      · exact hI2
      · exact hM₂ χ (hΓ₂sub χ hm)
    rcases hvR M₂ env₂ hsat with ⟨_, hψ, _⟩
    cases hψ
  rcases hComp I ⟨hLCI, hIfvars⟩ hIvoc with hEntI | hEntnI
  · exact hM₂nI (hEntI M₂ env₂ (fun ψ hψ => hM₂ ψ hψ.2))
  · exact hEntnI M₁ env₁ (fun ψ hψ => hM₁ ψ hψ.1) hM₁I

/-- Syntactic-completeness corollary of Robinson's Joint Consistency Theorem: if for every
`(Sig₁ ∩ Sig₂)`-sentence `φ`, either `φ ∈ T₁ ∩ T₂` or `¬φ ∈ T₁ ∩ T₂`, then `T₁ ∪ T₂` is
consistent. -/
theorem craig57_robinson_joint_consistency_syntactic {T₁ T₂ : Set FOLFormula} {Sig₁ Sig₂ : Set Nat}
    (hS₁ : ∀ φ ∈ T₁, φ.IsSentence) (hS₂ : ∀ φ ∈ T₂, φ.IsSentence)
    (hV₁ : ∀ φ ∈ T₁, ∀ r ∈ φ.vocab, r ∈ Sig₁)
    (hV₂ : ∀ φ ∈ T₂, ∀ r ∈ φ.vocab, r ∈ Sig₂)
    (hCon₁ : Consistent T₁) (hCon₂ : Consistent T₂)
    (hSyn : ∀ φ : FOLFormula, φ.IsSentence → (∀ r ∈ φ.vocab, r ∈ Sig₁ ∩ Sig₂) →
      φ ∈ T₁ ∩ T₂ ∨ FOLFormula.neg φ ∈ T₁ ∩ T₂) :
    Consistent (T₁ ∪ T₂) :=
  craig57_robinson_joint_consistency hS₁ hS₂ hV₁ hV₂ hCon₁ hCon₂ fun φ hS hV =>
    (hSyn φ hS hV).imp (fun h _ _ hs => hs φ h) (fun h _ _ hs => hs (.neg φ) h)

/-! ## Section 3: Quantitative Proof-Size Bound & Fragment Interpolation Failures -/

/-- **Quantitative Proof-Size vs. Formula-Size Interpolant Bound:**
Given any cut-free propositional derivation `π : PropLKCutFree Γ Δ` and any boolean partition
`(tΓ, tΔ)` matching `(Γ, Δ)` in length, `propMaeharaInterp π tΓ tΔ` extracts a valid Craig–Lyndon
interpolant `I` whose formula size is bounded **linearly** in the derivation size
(`I.propSize ≤ 2 * π.size`). In proof complexity, this linear upper bound on cut-free proofs
contrasts sharply with general semantic interpolation (where minimal interpolants can require
superpolynomial formula size unless the proof system admits feasible interpolation). -/
theorem craig57_linear_proof_size_interpolant_bound {Γ Δ : List PropFormula}
    (π : PropLKCutFree Γ Δ) (tΓ tΔ : List Bool)
    (htΓ : tΓ.length = Γ.length) (htΔ : tΔ.length = Δ.length) :
    let I := propMaeharaInterp π tΓ tΔ
    I.propSize ≤ 2 * π.size ∧
    PropValidSeq (filterBySide true Γ tΓ) (I :: filterBySide true Δ tΔ) ∧
    PropValidSeq (I :: filterBySide false Γ tΓ) (filterBySide false Δ tΔ) ∧
    (∀ v ∈ I.vocab,
      (v ∈ propListVocab (filterBySide true Γ tΓ) ∨ v ∈ propListVocab (filterBySide true Δ tΔ)) ∧
      (v ∈ propListVocab (filterBySide false Γ tΓ) ∨ v ∈ propListVocab (filterBySide false Δ tΔ))) := by
  have hsize := propMaeharaInterp_size_le π tΓ tΔ
  rcases propMaeharaInterp_spec π tΓ tΔ htΓ htΔ with ⟨hL, hR, hpos, hneg⟩
  refine ⟨hsize, hL, hR, ?_⟩
  intro v hv
  have liftV : ∀ {pol : Bool} {L : List PropFormula},
      v ∈ propListSignedVocab pol L → v ∈ propListVocab L := by
    intro pol L h
    rcases List.mem_flatMap.mp h with ⟨χ, hχ, hvc⟩
    refine List.mem_flatMap.mpr ⟨χ, hχ, (χ.mem_vocab_iff v).mpr ?_⟩
    cases pol
    · exact Or.inr hvc
    · exact Or.inl hvc
  rcases (PropFormula.mem_vocab_iff _ v).mp hv with hp | hn
  · rcases hpos v hp with ⟨s1, s2⟩
    exact ⟨s1.imp liftV liftV, s2.imp liftV liftV⟩
  · rcases hneg v hn with ⟨s1, s2⟩
    exact ⟨s1.imp liftV liftV, s2.imp liftV liftV⟩

/-! ### 3A. Failure of Interpolation in Equality-Free & Positive-Equality-Only First-Order Logic -/

/-- First-order relational formulas extended with built-in equality `eq t₁ t₂`, used to separate
full FOL-with-equality from its equality-free and positive-equality-only fragments. -/
inductive EQFormula : Type
  | atom (rel : Nat) (args : List Term)
  | eq (t₁ t₂ : Term)
  | bot
  | neg (φ : EQFormula)
  | and (φ ψ : EQFormula)
  | or (φ ψ : EQFormula)
  | imp (φ ψ : EQFormula)
  | all (φ : EQFormula)
  | ex (φ : EQFormula)
  deriving DecidableEq, Repr

/-- Non-logical predicate vocabulary of an `EQFormula` (excluding built-in equality). -/
def EQFormula.vocab : EQFormula → List Nat
  | .atom r _ => [r]
  | .eq _ _ => []
  | .bot => []
  | .neg φ => φ.vocab
  | .and φ ψ => φ.vocab ++ ψ.vocab
  | .or φ ψ => φ.vocab ++ ψ.vocab
  | .imp φ ψ => φ.vocab ++ ψ.vocab
  | .all φ => φ.vocab
  | .ex φ => φ.vocab

/-- Tarski semantics for `EQFormula` with standard identity for `eq`. -/
noncomputable def evalEq (M : FOLModel) (env : Nat → M.Domain)
    (benv : List M.Domain) : EQFormula → Prop
  | .atom r ts => M.interp r (ts.map (evalTerm M env benv))
  | .eq t₁ t₂ => evalTerm M env benv t₁ = evalTerm M env benv t₂
  | .bot => False
  | .neg φ => ¬ evalEq M env benv φ
  | .and φ ψ => evalEq M env benv φ ∧ evalEq M env benv ψ
  | .or φ ψ => evalEq M env benv φ ∨ evalEq M env benv ψ
  | .imp φ ψ => evalEq M env benv φ → evalEq M env benv ψ
  | .all φ => ∀ d : M.Domain, evalEq M env (d :: benv) φ
  | .ex φ => ∃ d : M.Domain, evalEq M env (d :: benv) φ

/-- Syntactic fragment of **equality-free** first-order formulas (full classical connectives and
quantifiers, no `eq`). -/
def EQFormula.IsEqFree : EQFormula → Prop
  | .atom _ _ => True
  | .eq _ _ => False
  | .bot => True
  | .neg φ => φ.IsEqFree
  | .and φ ψ => φ.IsEqFree ∧ ψ.IsEqFree
  | .or φ ψ => φ.IsEqFree ∧ ψ.IsEqFree
  | .imp φ ψ => φ.IsEqFree ∧ ψ.IsEqFree
  | .all φ => φ.IsEqFree
  | .ex φ => φ.IsEqFree

/-- Syntactic fragment of **positive-equality** first-order formulas (`eq` allowed positively alongside
`⊥, ∧, ∨, ∀, ∃`, with negation/implication restricted to equality-free subformulas so no negated
equality `≠` can be formed). -/
def EQFormula.IsPosEqOnly : EQFormula → Prop
  | .atom _ _ => True
  | .eq _ _ => True
  | .bot => True
  | .neg φ => φ.IsEqFree
  | .and φ ψ => φ.IsPosEqOnly ∧ ψ.IsPosEqOnly
  | .or φ ψ => φ.IsPosEqOnly ∧ ψ.IsPosEqOnly
  | .imp φ ψ => φ.IsEqFree ∧ ψ.IsPosEqOnly
  | .all φ => φ.IsPosEqOnly
  | .ex φ => φ.IsPosEqOnly

private theorem evalTerm_map_surj {M₁ M₂ : FOLModel} (f : M₁.Domain → M₂.Domain)
    (env : Nat → M₁.Domain) (benv : List M₁.Domain) (t : Term)
    (hLC : t.LCAt benv.length) :
    evalTerm M₂ (f ∘ env) (benv.map f) t = f (evalTerm M₁ env benv t) := by
  cases t with
  | fvar a => rfl
  | bvar j =>
      dsimp only [Term.LCAt] at hLC
      simp only [evalTerm, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hLC, Option.map_some, Option.getD_some]

/-- Local closedness for `EQFormula`. -/
def EQFormula.LCAt (k : Nat) : EQFormula → Prop
  | .atom _ ts => ∀ t ∈ ts, t.LCAt k
  | .eq t₁ t₂ => t₁.LCAt k ∧ t₂.LCAt k
  | .bot => True
  | .neg φ => φ.LCAt k
  | .and φ ψ => φ.LCAt k ∧ ψ.LCAt k
  | .or φ ψ => φ.LCAt k ∧ ψ.LCAt k
  | .imp φ ψ => φ.LCAt k ∧ ψ.LCAt k
  | .all φ => φ.LCAt (k + 1)
  | .ex φ => φ.LCAt (k + 1)

/-- Equality-free formulas over the empty predicate vocabulary are invariant (biconditionally) under
every surjection between non-empty domains. -/
theorem evalEq_eqFree_surj_iff {M₁ M₂ : FOLModel} {f : M₁.Domain → M₂.Domain}
    (hsurj : Function.Surjective f) (env : Nat → M₁.Domain) (benv : List M₁.Domain)
    {φ : EQFormula} (hfree : φ.IsEqFree) (hvoc : φ.vocab = []) :
    evalEq M₁ env benv φ ↔ evalEq M₂ (f ∘ env) (benv.map f) φ := by
  induction φ generalizing benv with
  | atom _ _ => simp [EQFormula.vocab] at hvoc
  | eq _ _ => cases hfree
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih benv hfree hvoc)
  | and _ _ ih1 ih2 =>
      simp only [EQFormula.vocab, List.append_eq_nil_iff] at hvoc
      exact and_congr (ih1 benv hfree.1 hvoc.1) (ih2 benv hfree.2 hvoc.2)
  | or _ _ ih1 ih2 =>
      simp only [EQFormula.vocab, List.append_eq_nil_iff] at hvoc
      exact or_congr (ih1 benv hfree.1 hvoc.1) (ih2 benv hfree.2 hvoc.2)
  | imp _ _ ih1 ih2 =>
      simp only [EQFormula.vocab, List.append_eq_nil_iff] at hvoc
      exact imp_congr (ih1 benv hfree.1 hvoc.1) (ih2 benv hfree.2 hvoc.2)
  | all _ ih =>
      constructor
      · intro h y
        rcases hsurj y with ⟨x, rfl⟩
        exact (ih (x :: benv) hfree hvoc).mp (h x)
      · intro h x
        exact (ih (x :: benv) hfree hvoc).mpr (h (f x))
  | ex _ ih =>
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨f x, (ih (x :: benv) hfree hvoc).mp hx⟩
      · rintro ⟨y, hy⟩
        rcases hsurj y with ⟨x, rfl⟩
        exact ⟨x, (ih (x :: benv) hfree hvoc).mpr hy⟩

/-- Positive-equality formulas (with `LCAt benv.length` and empty predicate vocabulary) are preserved
forward under every surjection between non-empty domains. -/
theorem evalEq_posEq_surj_preserve {M₁ M₂ : FOLModel} {f : M₁.Domain → M₂.Domain}
    (hsurj : Function.Surjective f) (env : Nat → M₁.Domain) (benv : List M₁.Domain)
    {φ : EQFormula} (hpos : φ.IsPosEqOnly) (hvoc : φ.vocab = []) (hLC : φ.LCAt benv.length) :
    evalEq M₁ env benv φ → evalEq M₂ (f ∘ env) (benv.map f) φ := by
  induction φ generalizing benv with
  | atom _ _ => simp [EQFormula.vocab] at hvoc
  | eq t₁ t₂ =>
      intro heq
      simp only [evalEq] at heq ⊢
      rw [evalTerm_map_surj f env benv t₁ hLC.1, evalTerm_map_surj f env benv t₂ hLC.2, heq]
  | bot => exact id
  | neg _ _ =>
      exact fun hnot h2 => hnot ((evalEq_eqFree_surj_iff hsurj env benv hpos hvoc).mpr h2)
  | and _ _ ih1 ih2 =>
      simp only [EQFormula.vocab, List.append_eq_nil_iff] at hvoc
      exact fun ⟨h1, h2⟩ => ⟨ih1 benv hpos.1 hvoc.1 hLC.1 h1, ih2 benv hpos.2 hvoc.2 hLC.2 h2⟩
  | or _ _ ih1 ih2 =>
      simp only [EQFormula.vocab, List.append_eq_nil_iff] at hvoc
      exact fun h => h.imp (ih1 benv hpos.1 hvoc.1 hLC.1) (ih2 benv hpos.2 hvoc.2 hLC.2)
  | imp φ ψ _ ih2 =>
      simp only [EQFormula.vocab, List.append_eq_nil_iff] at hvoc
      intro himp hφ2
      exact ih2 benv hpos.2 hvoc.2 hLC.2
        (himp ((evalEq_eqFree_surj_iff hsurj env benv hpos.1 hvoc.1).mpr hφ2))
  | all _ ih =>
      intro h y
      rcases hsurj y with ⟨x, rfl⟩
      dsimp only [EQFormula.LCAt] at hLC
      exact ih (x :: benv) hpos hvoc (by simpa [List.length_cons] using hLC) (h x)
  | ex _ ih =>
      rintro ⟨x, hx⟩
      dsimp only [EQFormula.LCAt] at hLC
      exact ⟨f x, ih (x :: benv) hpos hvoc (by simpa [List.length_cons] using hLC) hx⟩

/-- Cardinality witness antecedent `φ_card2 := (∃ x, P(x)) ∧ (∃ y, ¬P(y))` (uses only predicate `0`,
no equality). -/
def phiCard2 : EQFormula :=
  .and (.ex (.atom 0 [.bvar 0])) (.ex (.neg (.atom 0 [.bvar 0])))

/-- Cardinality witness consequent `ψ_card2 := ∃ x, ∃ y, x ≠ y` (uses no predicate symbols, only
negated equality). -/
def psiCard2 : EQFormula :=
  .ex (.ex (.neg (.eq (.bvar 1) (.bvar 0))))

/-- Semantic validity of the cardinality entailment `φ_card2 ⊨ ψ_card2`. -/
theorem phiCard2_entails_psiCard2 (M : FOLModel) (env : Nat → M.Domain) :
    evalEq M env [] phiCard2 → evalEq M env [] psiCard2 := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  refine ⟨x, y, ?_⟩
  intro heq
  change x = y at heq
  subst heq
  exact hy hx

/-- **Failure of Interpolation in Equality-Free & Positive-Equality-Only FOL:**
Although `φ_card2 ⊨ ψ_card2` holds in every first-order structure and `vocab(φ_card2) ∩ vocab(ψ_card2) = ∅`,
no locally closed formula `I` over the empty predicate vocabulary in the positive-equality fragment
(in particular, no equality-free first-order formula) interpolates `φ_card2 → ψ_card2`. -/
theorem fol_posEq_and_eqFree_interpolation_failure :
    (∀ (M : FOLModel) (env : Nat → M.Domain), evalEq M env [] phiCard2 → evalEq M env [] psiCard2) ∧
    (∀ I : EQFormula, I.LCAt 0 → I.IsPosEqOnly → I.vocab = [] →
      ¬ ((∀ (M : FOLModel) (env : Nat → M.Domain), evalEq M env [] phiCard2 → evalEq M env [] I) ∧
         (∀ (M : FOLModel) (env : Nat → M.Domain), evalEq M env [] I → evalEq M env [] psiCard2))) := by
  refine ⟨phiCard2_entails_psiCard2, ?_⟩
  rintro I hLC hPos hVoc ⟨h1, h2⟩
  let M₂ : FOLModel := ⟨Bool, ⟨true⟩, fun _ xs => xs = [true]⟩
  let M₁ : FOLModel := ⟨Unit, ⟨()⟩, fun _ _ => False⟩
  have hphi : evalEq M₂ (fun _ => true) [] phiCard2 := by
    refine ⟨⟨true, ?_⟩, ⟨false, ?_⟩⟩
    · simp [M₂, evalEq, evalTerm]
    · simp [M₂, evalEq, evalTerm]
  have hI₂ : evalEq M₂ (fun _ => true) [] I := h1 M₂ (fun _ => true) hphi
  have hsurj : Function.Surjective (fun _ : Bool => ()) := fun u => ⟨true, Subsingleton.elim _ u⟩
  have hI₁ : evalEq M₁ ((fun _ : Bool => ()) ∘ (fun _ => true)) [] I :=
    evalEq_posEq_surj_preserve (M₁ := M₂) (M₂ := M₁) hsurj (fun _ => true) [] hPos hVoc hLC hI₂
  rcases h2 M₁ _ hI₁ with ⟨x, y, hne⟩
  exact hne (Subsingleton.elim _ _)

/-! ### 3B. Failure of Interpolation in Conjunction-Free & Constant-Free Propositional Fragments -/

/-- Propositional formulas restricted to the **conjunction-free positive fragment** with both
constants `⊥` and `⊤ := ¬⊥` (`var`, `bot`, `neg bot`, `or`). -/
def isConjFreePos : PropFormula → Prop
  | .var _ => True
  | .bot => True
  | .neg .bot => True
  | .neg _ => False
  | .or φ ψ => isConjFreePos φ ∧ isConjFreePos ψ
  | .and _ _ => False
  | .imp _ _ => False

/-- Propositional formulas restricted to the **constant-free** (`⊥`-free) fragment. -/
def isBotFree : PropFormula → Prop
  | .var _ => True
  | .bot => False
  | .neg φ => isBotFree φ
  | .and φ ψ => isBotFree φ ∧ isBotFree ψ
  | .or φ ψ => isBotFree φ ∧ isBotFree ψ
  | .imp φ ψ => isBotFree φ ∧ isBotFree ψ

private theorem conjFreePos_dichotomy {I : PropFormula}
    (hcf : isConjFreePos I) (hvoc : ∀ v ∈ I.vocab, v = 1 ∨ v = 2)
    (hTT : propEval (fun v => decide (v = 1 ∨ v = 2)) I = true)
    (hFF : propEval (fun _ => false) I = false) :
    propEval (fun v => decide (v = 1)) I = true ∨ propEval (fun v => decide (v = 2)) I = true := by
  induction I with
  | var v =>
      rcases hvoc v (by simp [PropFormula.vocab]) with rfl | rfl
      · exact Or.inl (by simp [propEval])
      · exact Or.inr (by simp [propEval])
  | bot => simp [propEval] at hTT
  | neg φ _ =>
      cases φ with
      | bot => simp [propEval] at hFF
      | _ => cases hcf
  | and _ _ _ _ => cases hcf
  | imp _ _ _ _ => cases hcf
  | or φ ψ ih1 ih2 =>
      simp only [propEval, Bool.or_eq_true, Bool.or_eq_false_iff] at hTT hFF ⊢
      rcases hTT with h1 | h2
      · rcases ih1 hcf.1 (fun v hv => hvoc v (List.mem_append_left _ hv)) h1 hFF.1 with a | b
        · exact Or.inl (Or.inl a)
        · exact Or.inr (Or.inl b)
      · rcases ih2 hcf.2 (fun v hv => hvoc v (List.mem_append_right _ hv)) h2 hFF.2 with a | b
        · exact Or.inl (Or.inr a)
        · exact Or.inr (Or.inr b)

private theorem botFree_vocab_nonempty {I : PropFormula} (hbf : isBotFree I) :
    I.vocab ≠ [] := by
  induction I with
  | var v => simp [PropFormula.vocab]
  | bot => cases hbf
  | neg _ ih => exact ih hbf
  | and _ _ ih1 _ | or _ _ ih1 _ | imp _ _ ih1 _ =>
      intro h
      simp only [PropFormula.vocab, List.append_eq_nil_iff] at h
      exact ih1 hbf.1 h.1

/-- **Failure of Interpolation in Conjunction-Free Positive Propositional Logic:**
Even with both constants `⊥` and `⊤`, the valid entailment
`((x ∧ (x → z₁)) ∧ (x → z₂)) ⊨ ((z₁ → (z₂ → y)) → y)` (shared vocabulary `{z₁, z₂}`) admits NO
interpolant in the conjunction-free positive fragment (`isConjFreePos`). -/
theorem prop_conjFree_pos_interpolation_failure :
    let φ : PropFormula := .and (.and (.var 0) (.imp (.var 0) (.var 1))) (.imp (.var 0) (.var 2))
    let ψ : PropFormula := .imp (.imp (.var 1) (.imp (.var 2) (.var 3))) (.var 3)
    (∀ ρ, propEval ρ φ = true → propEval ρ ψ = true) ∧
    (∀ I : PropFormula, isConjFreePos I → (∀ v ∈ I.vocab, v ∈ φ.vocab ∧ v ∈ ψ.vocab) →
      ¬ ((∀ ρ, propEval ρ φ = true → propEval ρ I = true) ∧
         (∀ ρ, propEval ρ I = true → propEval ρ ψ = true))) := by
  refine ⟨?_, ?_⟩
  · intro ρ hφ
    simp only [propEval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hφ ⊢
    rcases hφ with ⟨⟨h0, h01⟩, h02⟩
    have h1 : ρ 1 = true := by rcases h01 with hf | ht; rw [h0] at hf; cases hf; exact ht
    have h2 : ρ 2 = true := by rcases h02 with hf | ht; rw [h0] at hf; cases hf; exact ht
    cases h3 : ρ 3
    · exact Or.inl (by simp [h1, h2])
    · exact Or.inr rfl
  · rintro I hcf hvoc ⟨h1, h2⟩
    have hvoc12 : ∀ v ∈ I.vocab, v = 1 ∨ v = 2 := by
      intro v hv
      rcases hvoc v hv with ⟨hv1, hv2⟩
      simp only [PropFormula.vocab, List.append_assoc, List.mem_append, List.mem_singleton] at hv1 hv2
      omega
    have hTT : propEval (fun v => decide (v = 1 ∨ v = 2)) I = true := by
      have hφTT : propEval (fun v => decide (v = 0 ∨ v = 1 ∨ v = 2))
          (.and (.and (.var 0) (.imp (.var 0) (.var 1))) (.imp (.var 0) (.var 2))) = true := by
        simp [propEval]
      have hI0 := h1 _ hφTT
      rw [propEval_congr (ρ₂ := fun v => decide (v = 1 ∨ v = 2))] at hI0
      · exact hI0
      · intro v hv
        rcases hvoc12 v hv with rfl | rfl <;> rfl
    have hFF : propEval (fun _ => false) I = false := by
      cases hval : propEval (fun _ => false) I
      · rfl
      · have hψ := h2 (fun _ => false) hval
        simp [propEval] at hψ
    rcases conjFreePos_dichotomy hcf hvoc12 hTT hFF with hTF | hFT
    · have hψ := h2 (fun v => decide (v = 1)) hTF
      simp [propEval] at hψ
    · have hψ := h2 (fun v => decide (v = 2)) hFT
      simp [propEval] at hψ

/-- **Failure of Interpolation in Constant-Free (`⊥`-Free) Propositional Logic:**
`x ∧ ¬x ⊨ y ∧ ¬y` has empty shared vocabulary `{0} ∩ {1} = ∅`, so no constant-free formula can
interpolate it. -/
theorem prop_botFree_interpolation_failure :
    let φ : PropFormula := .and (.var 0) (.neg (.var 0))
    let ψ : PropFormula := .and (.var 1) (.neg (.var 1))
    (∀ ρ, propEval ρ φ = true → propEval ρ ψ = true) ∧
    (∀ I : PropFormula, isBotFree I → (∀ v ∈ I.vocab, v ∈ φ.vocab ∧ v ∈ ψ.vocab) → False) := by
  refine ⟨fun ρ h => by simp [propEval] at h, ?_⟩
  intro I hbf hvoc
  apply botFree_vocab_nonempty hbf
  cases h : I.vocab with
  | nil => rfl
  | cons v _ =>
      rcases hvoc v (by rw [h]; exact List.mem_cons_self) with ⟨h1, h2⟩
      simp [PropFormula.vocab] at h1 h2
      omega

/-- **Lyndon Positivity Sharpness:**
`¬x ⊨ ¬x` is valid, yet admits NO syntactically positive (`negVocab = []`) interpolant, showing
that the negative-occurrence side condition in `craig57_prop_lyndon_monotone_interpolation` is
genuinely necessary. -/
theorem lyndon_positivity_sharpness :
    (∀ ρ : Nat → Bool, propEval ρ (.neg (.var 0)) = true → propEval ρ (.neg (.var 0)) = true) ∧
    (∀ I : PropFormula, I.negVocab = [] →
      ¬ ((∀ ρ, propEval ρ (.neg (.var 0)) = true → propEval ρ I = true) ∧
         (∀ ρ, propEval ρ I = true → propEval ρ (.neg (.var 0)) = true))) := by
  refine ⟨fun _ h => h, ?_⟩
  rintro I hpos ⟨h1, h2⟩
  have hI0 : propEval (fun _ => false) I = true := h1 (fun _ => false) rfl
  have hI1 : propEval (fun _ => true) I = true :=
    propEval_monotone_of_negVocab_nil (fun _ h => by cases h) hpos hI0
  have hbot := h2 (fun _ => true) hI1
  simp [propEval] at hbot

/-- **Unified Fragment Interpolation Failure Theorem (`fragment_interpolation_failure`):**
Bundles all four sharpness results:
1. Equality-free and positive-equality-only FOL cardinality failure;
2. Conjunction-free positive propositional failure (even with `⊥` and `⊤`);
3. Constant-free (`⊥`-free) propositional failure;
4. Lyndon positivity necessity for non-monotone entailments. -/
theorem fragment_interpolation_failure :
    (∀ I : EQFormula, I.LCAt 0 → I.IsPosEqOnly → I.vocab = [] →
      ¬ ((∀ (M : FOLModel) (env : Nat → M.Domain), evalEq M env [] phiCard2 → evalEq M env [] I) ∧
         (∀ (M : FOLModel) (env : Nat → M.Domain), evalEq M env [] I → evalEq M env [] psiCard2))) ∧
    (∀ I : PropFormula, isConjFreePos I →
      (∀ v ∈ I.vocab,
        v ∈ (PropFormula.and (.and (.var 0) (.imp (.var 0) (.var 1)))
              (.imp (.var 0) (.var 2))).vocab ∧
        v ∈ (PropFormula.imp (.imp (.var 1) (.imp (.var 2) (.var 3))) (.var 3)).vocab) →
      ¬ ((∀ ρ, propEval ρ (.and (.and (.var 0) (.imp (.var 0) (.var 1)))
              (.imp (.var 0) (.var 2))) = true → propEval ρ I = true) ∧
         (∀ ρ, propEval ρ I = true →
              propEval ρ (.imp (.imp (.var 1) (.imp (.var 2) (.var 3))) (.var 3)) = true))) ∧
    (∀ I : PropFormula, isBotFree I →
      (∀ v ∈ I.vocab,
        v ∈ (PropFormula.and (.var 0) (.neg (.var 0))).vocab ∧
        v ∈ (PropFormula.and (.var 1) (.neg (.var 1))).vocab) → False) ∧
    (∀ I : PropFormula, I.negVocab = [] →
      ¬ ((∀ ρ, propEval ρ (.neg (.var 0)) = true → propEval ρ I = true) ∧
         (∀ ρ, propEval ρ I = true → propEval ρ (.neg (.var 0)) = true))) :=
  ⟨fol_posEq_and_eqFree_interpolation_failure.2,
   prop_conjFree_pos_interpolation_failure.2,
   prop_botFree_interpolation_failure.2,
   lyndon_positivity_sharpness.2⟩

/-! ## Section 4: Kernel-Checked `rfl` / `decide` Propositional & Relational Witnesses -/

/-- Propositional Witness 1 antecedent: `x₀ ∧ (x₀ → x₁)`. -/
def propWitness1Phi : PropFormula := .and (.var 0) (.imp (.var 0) (.var 1))

/-- Propositional Witness 1 consequent: `x₁ ∨ x₂`. -/
def propWitness1Psi : PropFormula := .or (.var 1) (.var 2)

/-- Explicit cut-free propositional derivation of `[propWitness1Phi] ⊢ [propWitness1Psi]`. -/
def propWitness1Proof : PropLKCutFree [propWitness1Phi] [propWitness1Psi] :=
  .andL (Γ₁ := []) (Γ₂ := [])
    (.impL (Γ₁ := [.var 0]) (Γ₂ := [])
      (.ax (Γ₁ := []) (Γ₂ := []) (Δ₁ := []) (Δ₂ := [propWitness1Psi]) 0)
      (.orR (Δ₁ := []) (Δ₂ := [])
        (.ax (Γ₁ := []) (Γ₂ := [.var 0]) (Δ₁ := []) (Δ₂ := [.var 2]) 1)))

/-- Exact propositional Craig–Lyndon interpolant extracted by `propMaeharaInterp` on Witness 1,
together with its linear proof-size witness (`size(I) = 3 ≤ 2 * 5`), verified by `rfl` and `decide`. -/
theorem propWitness1_craig_rfl :
    propMaeharaInterp propWitness1Proof [true] [false] = .or .bot (.var 1) ∧
    (propMaeharaInterp propWitness1Proof [true] [false]).propSize = 3 ∧
    propWitness1Proof.size = 5 ∧
    (propMaeharaInterp propWitness1Proof [true] [false]).propSize ≤ 2 * propWitness1Proof.size := by
  exact ⟨rfl, rfl, rfl, by decide⟩

/-- Witness 1 interpolant uses only the shared variable `1` and has empty negative vocabulary
(Lyndon monotone), verified by `decide`. -/
theorem propWitness1_vocab_and_polarity_decide :
    (PropFormula.or .bot (.var 1)).vocab = [1] ∧
    (PropFormula.or .bot (.var 1)).posVocab = [1] ∧
    (PropFormula.or .bot (.var 1)).negVocab = [] := by
  decide

/-- Propositional Witness 2 antecedent: `(x₀ ∧ x₁) ∨ (¬x₀ ∧ x₂)` (case split eliminating `x₀`). -/
def propWitness2Phi : PropFormula :=
  .or (.and (.var 0) (.var 1)) (.and (.neg (.var 0)) (.var 2))

/-- Propositional Witness 2 consequent: `(x₁ ∨ x₂) ∨ x₃`. -/
def propWitness2Psi : PropFormula := .or (.or (.var 1) (.var 2)) (.var 3)

/-- Explicit cut-free propositional derivation of `[propWitness2Phi] ⊢ [propWitness2Psi]`. -/
def propWitness2Proof : PropLKCutFree [propWitness2Phi] [propWitness2Psi] :=
  .orL (Γ₁ := []) (Γ₂ := [])
    (.andL (Γ₁ := []) (Γ₂ := [])
      (.orR (Δ₁ := []) (Δ₂ := [])
        (.orR (Δ₁ := []) (Δ₂ := [.var 3])
          (.ax (Γ₁ := [.var 0]) (Γ₂ := []) (Δ₁ := []) (Δ₂ := [.var 2, .var 3]) 1))))
    (.andL (Γ₁ := []) (Γ₂ := [])
      (.orR (Δ₁ := []) (Δ₂ := [])
        (.orR (Δ₁ := []) (Δ₂ := [.var 3])
          (.ax (Γ₁ := [.neg (.var 0)]) (Γ₂ := []) (Δ₁ := [.var 1]) (Δ₂ := [.var 3]) 2))))

/-- Exact propositional Craig–Lyndon interpolant extracted by `propMaeharaInterp` on Witness 2,
eliminating private variable `x₀` and preserving Lyndon monotonicity, verified by `rfl`. -/
theorem propWitness2_craig_rfl :
    propMaeharaInterp propWitness2Proof [true] [false] = .or (.var 1) (.var 2) ∧
    (propMaeharaInterp propWitness2Proof [true] [false]).propSize = 3 ∧
    propWitness2Proof.size = 9 ∧
    (propMaeharaInterp propWitness2Proof [true] [false]).propSize ≤ 2 * propWitness2Proof.size := by
  exact ⟨rfl, rfl, rfl, by decide⟩

/-- Witness 2 interpolant uses only shared variables `{1, 2}` and is purely positive (Lyndon
monotone), verified by `decide`. -/
theorem propWitness2_vocab_and_polarity_decide :
    (PropFormula.or (.var 1) (.var 2)).vocab = [1, 2] ∧
    (PropFormula.or (.var 1) (.var 2)).posVocab = [1, 2] ∧
    (PropFormula.or (.var 1) (.var 2)).negVocab = [] := by
  decide

/-- First-order relational witness antecedent: `(∀ x, P(x) → R(x)) ∧ P(a₀)` (`P = 0`, `R = 1`,
free parameter `a₀ = 0`). -/
def folWitnessPhi : FOLFormula :=
  .and (.all (.imp (.atom 0 [.bvar 0]) (.atom 1 [.bvar 0]))) (.atom 0 [.fvar 0])

/-- First-order relational witness consequent: `(∃ x, R(x)) ∨ Q(a₁)` (`R = 1`, `Q = 2`,
free parameter `a₁ = 1`, disjoint from `a₀ = 0`). -/
def folWitnessPsi : FOLFormula :=
  .or (.ex (.atom 1 [.bvar 0])) (.atom 2 [.fvar 1])

/-- Concrete cut-free first-order `LK⁻` derivation of `[folWitnessPhi] ++ [] ⊢ [] ++ [folWitnessPsi]`,
instantiating `∀ x, P(x) → R(x)` and `∃ x, R(x)` at the non-shared parameter `a₀ = 0`. -/
def folWitnessProof : LKCutFree ([folWitnessPhi] ++ []) ([] ++ [folWitnessPsi]) :=
  .andL List.mem_cons_self
    (.orR List.mem_cons_self
      (.allL 0 List.mem_cons_self
        (.exR 0 List.mem_cons_self
          (.impL List.mem_cons_self
            (.ax 0 [.fvar 0] (by simp [folWitnessPhi, openAt, openTerm]) List.mem_cons_self)
            (.ax 1 [.fvar 0] List.mem_cons_self List.mem_cons_self)))))

/-- **Kernel-Checked Relational FOL Craig–Lyndon Witness (`folWitness_maehara_rfl`):**
Executing `maeharaInterp` directly on `folWitnessProof` exercises capture-free `closeAt`
existential closure (eliminating the non-shared parameter `a₀ = 0`) and computes the exact
positive sentence interpolant `∃ x, ⊥ ∨ R(x)` by `rfl`, with vocabulary `[1]` and empty
`negVocab` and `fvars`. -/
theorem folWitness_maehara_rfl :
    let hLC1 : ∀ φ ∈ ([folWitnessPhi] : List FOLFormula), φ.LC := fun φ hφ => by
      simp only [List.mem_singleton] at hφ; subst hφ
      exact ⟨⟨fun t ht => by
                simp only [List.mem_singleton] at ht; subst ht; exact Nat.zero_lt_one,
              fun t ht => by
                simp only [List.mem_singleton] at ht; subst ht; exact Nat.zero_lt_one⟩,
             fun t ht => by simp only [List.mem_singleton] at ht; subst ht; trivial⟩
    let hLC2 : ∀ φ ∈ ([] : List FOLFormula), φ.LC := fun _ h => by cases h
    let hLC3 : ∀ ψ ∈ ([] : List FOLFormula), ψ.LC := fun _ h => by cases h
    let hLC4 : ∀ ψ ∈ ([folWitnessPsi] : List FOLFormula), ψ.LC := fun ψ hψ => by
      simp only [List.mem_singleton] at hψ; subst hψ
      exact ⟨fun t ht => by
               simp only [List.mem_singleton] at ht; subst ht; exact Nat.zero_lt_one,
             fun t ht => by simp only [List.mem_singleton] at ht; subst ht; trivial⟩
    let I := maeharaInterp folWitnessProof hLC1 hLC2 hLC3 hLC4
    I = .ex (.or .bot (.atom 1 [.bvar 0])) ∧
    I.vocab = [1] ∧ I.posVocab = [1] ∧ I.negVocab = [] ∧ I.fvars = [] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end PNP.Craig57BethDefinabilityAndSharpnessTheorem

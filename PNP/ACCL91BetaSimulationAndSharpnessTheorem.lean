/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ACCL91SigmaConfluenceSNCore

set_option autoImplicit false

/-!
# Abadi–Cardelli–Curien–Lévy (1991) `λσ ↔ λ_β` Simulation, Ground Confluence, & Sharpness

This module establishes the simulation, ground confluence, sharpness, and executable trace
theorems of Martín Abadi, Luca Cardelli, Pierre-Louis Curien, and Jean-Jacques Lévy,
*"Explicit substitutions"*, *Journal of Functional Programming* **1**(4):375–416 (October 1991),
`doi:10.1017/s0956796800000186` (Sections 3–4), together with Hardin's interpretation method and
open-term non-confluence analysis (Hardin 1992; Curien–Hardin–Lévy *JACM* 1996).

## Main Definitions and Results

1. **Standard `λ_β` on `PureTerm` & Takahashi Confluence (`BetaStep`, `BetaStar`, `confluent_beta`):**
   - Standard single-step and multi-step `β`-reduction on de Bruijn `PureTerm`s.
   - Tait–Martin-Löf parallel `β`-reduction (`ParBeta`) and Takahashi's complete development (`cd`),
     proving Takahashi's triangle property (`parBeta_cd`), the diamond property (`diamond_parBeta`),
     and global Church–Rosser confluence of `λ_β` (`confluent_beta`).
2. **Flagship Theorem 3 — Exact `λσ ↔ λ_β` Simulation & Ground Confluence (Hardin's Method):**
   - **Completeness (`betaStep_simulated_by_lambdaSigma`, `betaStar_simulated_by_lambdaSigmaStar`):**
     every single `β`-step `M →_β N` on pure `λ`-terms is simulated by `1` `Beta`-step followed by
     `σ`-normalization (`embedPure M →_Beta · →_σ* embedPure N`).
   - **Soundness (`lambdaSigmaStepT_projects_to_betaStar`, `lambdaSigmaStarT_projects_to_betaStar`):**
     every `λσ`-step `a →_{λσ} b` projects under `nfSigma` to `nfSigma a →_β* nfSigma b`.
   - **Exact Equational Equivalence (`lambdaSigmaStarT_embedPure_iff_betaStar`,
     `lambdaSigmaConvT_iff_betaConv`):** `λσ` on embedded pure terms agrees identically with `λ_β`,
     and `λσ`-convertibility on arbitrary ground terms coincides with `β`-convertibility of their
     `σ`-normal forms.
   - **Confluence of `λσ` on Ground Terms (`confluent_lambdaSigmaT`):** proved via Hardin's
     interpretation method combining `SN_sigmaT`, `Confluent_sigmaT`, `confluent_beta`, and
     exact projection/simulation.
3. **Flagship Theorem 4 — Sharpness & Concrete Kernel-Verified Traces:**
   - **Associativity Sharpness (`sigmaNoAss_not_WCR`, `sigmaNoAss_not_confluent`):** omitting
     `Ass` (`(s ∘ t) ∘ u → s ∘ (t ∘ u)`) breaks local and global confluence already on the ground
     term `((1[↑])[↑])[↑]`, whose two 1-step `Clos` reducts normalize to distinct `σ \ {Ass}`
     normal forms `1[↑ ∘ (↑ ∘ ↑)] ≠ 1[(↑ ∘ ↑) ∘ ↑]`.
   - **Open-Term Non-Confluence Sharpness (`open_lambdaSigma_not_confluent`):** extending `λσ`
     with term and substitution metavariables (`OpenLTerm`, `OpenLSubst`), the open term
     `((λ X) 1)[S]` reduces in `λσ` to two distinct normal forms `X[1[S] · S]` and
     `X[1[S] · (S ∘ id)]` (joined in one step if `IdR` is added).
   - **Concrete `rfl` / `decide` Traces (`accl91_concrete_traces`):** kernel-checked `σ` and `λσ`
     reductions for Church `I`, `K`, `S`, Church addition `add 2 3 = 5`, and nested closure
     shifting `((λ 1)[↑]) →_σ* λ 1` and `((λ 1[↑])[↑]) →_σ* λ (1[↑ ∘ ↑])`.

## Prior Art Credit & Honest Scope Notes

- **Prior Art Credit:** `λσ` simulation and ground confluence via Hardin's interpretation method
  follow Abadi, Cardelli, Curien, & Lévy (*JFP* 1991, `doi:10.1017/s0956796800000186`) and
  Curien, Hardin, & Lévy (*JACM* 1996). Parallel `β`-confluence follows Tait–Martin-Löf and
  M. Takahashi (*Information and Computation* 1995). Non-confluence of `λσ` on open terms with
  metavariables was established by T. Hardin (1992) and P.-L. Curien, T. Hardin, & J.-J. Lévy
  (1996); non-preservation of strong normalization (non-PSN) was shown by P.-A. Melliès (1995).
- **Honest Scope Note:** The open-term non-confluence witness `((λ X) 1)[S]` uses one term
  metavariable `X` and one substitution metavariable `S` to produce two distinct normal forms in
  exact ACCL `λσ` (without `IdR`). Curien–Hardin–Lévy (1996) further showed non-confluence on open
  terms with a single term metavariable alone (via self-application even when `IdR` is included).
-/

namespace PNP.ACCL91BetaSimulationAndSharpnessTheorem

open PNP.ACCL91LambdaSigmaSyntaxCore
open PNP.ACCL91SigmaConfluenceSNCore

/-! ## Section 1: Standard `λ_β` on `PureTerm` & Takahashi Confluence (`confluent_beta`) -/

/-- One-step `β`-reduction on pure de Bruijn `λ`-terms. -/
inductive BetaStep : PureTerm → PureTerm → Prop
  | beta (M N : PureTerm) : BetaStep (.app (.lam M) N) (subst0 M N)
  | appL {M M' : PureTerm} (N : PureTerm) : BetaStep M M' → BetaStep (.app M N) (.app M' N)
  | appR (M : PureTerm) {N N' : PureTerm} : BetaStep N N' → BetaStep (.app M N) (.app M N')
  | lam {M M' : PureTerm} : BetaStep M M' → BetaStep (.lam M) (.lam M')

/-- Reflexive-transitive closure of `BetaStep` (`→_β*`). -/
inductive BetaStar : PureTerm → PureTerm → Prop
  | refl (M : PureTerm) : BetaStar M M
  | head {M N P : PureTerm} : BetaStep M N → BetaStar N P → BetaStar M P

/-- Single-step lift into `BetaStar`. -/
theorem BetaStar.single {M N : PureTerm} (h : BetaStep M N) : BetaStar M N :=
  .head h (.refl N)

/-- Transitivity of `BetaStar`. -/
theorem BetaStar.trans {M N P : PureTerm} (h₁ : BetaStar M N) (h₂ : BetaStar N P) :
    BetaStar M P := by
  induction h₁ with
  | refl => exact h₂
  | head step _ ih => exact .head step (ih h₂)

/-- Congruence of `BetaStar` in the left argument of `app`. -/
theorem betaStar_appL {M M' : PureTerm} (N : PureTerm) (h : BetaStar M M') :
    BetaStar (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.appL N step) ih

/-- Congruence of `BetaStar` in the right argument of `app`. -/
theorem betaStar_appR (M : PureTerm) {N N' : PureTerm} (h : BetaStar N N') :
    BetaStar (.app M N) (.app M N') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.appR M step) ih

/-- Combined congruence of `BetaStar` in both arguments of `app`. -/
theorem betaStar_app {M M' N N' : PureTerm} (hM : BetaStar M M') (hN : BetaStar N N') :
    BetaStar (.app M N) (.app M' N') :=
  (betaStar_appL N hM).trans (betaStar_appR M' hN)

/-- Congruence of `BetaStar` under `lam`. -/
theorem betaStar_lam {M M' : PureTerm} (h : BetaStar M M') :
    BetaStar (.lam M) (.lam M') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.lam step) ih

/-- Renaming commutes with single-variable substitution `subst0`. -/
theorem renPure_subst0 (ξ : Nat → Nat) (M N : PureTerm) :
    renPure ξ (subst0 M N) = subst0 (renPure (liftRen ξ) M) (renPure ξ N) := by
  unfold subst0
  rw [renPure_substPure, substPure_renPure]
  apply substPure_ext
  intro k
  cases k with
  | zero => rfl
  | succ n => rfl

/-- Single-step `β`-reduction is preserved under any variable renaming `ξ`. -/
theorem betaStep_renPure (ξ : Nat → Nat) {M N : PureTerm} (h : BetaStep M N) :
    BetaStep (renPure ξ M) (renPure ξ N) := by
  induction h generalizing ξ with
  | beta M N =>
      simp only [renPure]
      rw [renPure_subst0]
      exact .beta _ _
  | appL N _ ih => exact .appL _ (ih ξ)
  | appR M _ ih => exact .appR _ (ih ξ)
  | lam _ ih => exact .lam (ih (liftRen ξ))

/-- Multi-step `β`-reduction is preserved under any variable renaming `ξ`. -/
theorem betaStar_renPure (ξ : Nat → Nat) {M N : PureTerm} (h : BetaStar M N) :
    BetaStar (renPure ξ M) (renPure ξ N) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (betaStep_renPure ξ step) ih

/-- Tait–Martin-Löf parallel `β`-reduction on `PureTerm`. -/
inductive ParBeta : PureTerm → PureTerm → Prop
  | var (n : Nat) : ParBeta (.var n) (.var n)
  | app {M M' N N' : PureTerm} :
      ParBeta M M' → ParBeta N N' → ParBeta (.app M N) (.app M' N')
  | lam {M M' : PureTerm} : ParBeta M M' → ParBeta (.lam M) (.lam M')
  | beta {M M' N N' : PureTerm} :
      ParBeta M M' → ParBeta N N' → ParBeta (.app (.lam M) N) (subst0 M' N')

/-- Parallel `β`-reduction is reflexive. -/
theorem parBeta_refl (M : PureTerm) : ParBeta M M := by
  induction M with
  | var n => exact .var n
  | app M N ihM ihN => exact .app ihM ihN
  | lam M ih => exact .lam ih

/-- Every single `BetaStep` is a `ParBeta` step. -/
theorem betaStep_to_parBeta {M N : PureTerm} (h : BetaStep M N) : ParBeta M N := by
  induction h with
  | beta M N => exact .beta (parBeta_refl M) (parBeta_refl N)
  | appL N _ ih => exact .app ih (parBeta_refl N)
  | appR M _ ih => exact .app (parBeta_refl M) ih
  | lam _ ih => exact .lam ih

/-- Parallel `β`-reduction is preserved by renaming. -/
theorem parBeta_ren (ξ : Nat → Nat) {M M' : PureTerm} (h : ParBeta M M') :
    ParBeta (renPure ξ M) (renPure ξ M') := by
  induction h generalizing ξ with
  | var n => exact .var (ξ n)
  | app _ _ ihM ihN => exact .app (ihM ξ) (ihN ξ)
  | lam _ ih => exact .lam (ih (liftRen ξ))
  | beta _ _ ihM ihN =>
      simp only [renPure]
      rw [renPure_subst0]
      exact .beta (ihM (liftRen ξ)) (ihN ξ)

/-- Parallel `β`-reduction is preserved by lifting environments. -/
theorem parBeta_liftEnv {ρ₁ ρ₂ : Nat → PureTerm} (h : ∀ n, ParBeta (ρ₁ n) (ρ₂ n)) :
    ∀ n, ParBeta (liftEnv ρ₁ n) (liftEnv ρ₂ n)
  | 0 => .var 0
  | n + 1 => parBeta_ren (· + 1) (h n)

/-- Simultaneous substitution distributes over single-variable substitution `subst0`. -/
theorem substPure_subst0 (ρ : Nat → PureTerm) (M N : PureTerm) :
    substPure ρ (subst0 M N) = subst0 (substPure (liftEnv ρ) M) (substPure ρ N) := by
  rw [subst0_liftEnv]
  unfold subst0
  rw [substPure_comp]
  apply substPure_ext
  intro k
  cases k with
  | zero => rfl
  | succ n => rfl

/-- Parallel `β`-reduction is preserved by simultaneous capture-avoiding substitution. -/
theorem parBeta_subst {ρ₁ ρ₂ : Nat → PureTerm} (hρ : ∀ n, ParBeta (ρ₁ n) (ρ₂ n))
    {M M' : PureTerm} (hM : ParBeta M M') :
    ParBeta (substPure ρ₁ M) (substPure ρ₂ M') := by
  induction hM generalizing ρ₁ ρ₂ with
  | var n => exact hρ n
  | app _ _ ihM ihN => exact .app (ihM hρ) (ihN hρ)
  | lam _ ih => exact .lam (ih (parBeta_liftEnv hρ))
  | beta _ _ ihM ihN =>
      simp only [substPure]
      rw [substPure_subst0]
      exact .beta (ihM (parBeta_liftEnv hρ)) (ihN hρ)

/-- Parallel `β`-reduction is preserved by single-variable substitution `subst0`. -/
theorem parBeta_subst0 {M M' N N' : PureTerm} (hM : ParBeta M M') (hN : ParBeta N N') :
    ParBeta (subst0 M N) (subst0 M' N') := by
  apply parBeta_subst _ hM
  intro k
  cases k with
  | zero => exact hN
  | succ n => exact .var n

/-- Takahashi's complete development function contracting all existing `β`-redexes simultaneously. -/
def cd : PureTerm → PureTerm
  | .var n => .var n
  | .lam M => .lam (cd M)
  | .app (.lam M) N => subst0 (cd M) (cd N)
  | .app M N => .app (cd M) (cd N)

/-- **Takahashi's Triangle Property (`parBeta_cd`):**
Every parallel `β`-reduct `N` of `M` reduces in one parallel step to the complete development
`cd M`. -/
theorem parBeta_cd {M N : PureTerm} (h : ParBeta M N) : ParBeta N (cd M) := by
  induction h with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | beta _ _ ihM ihN =>
      exact parBeta_subst0 ihM ihN
  | app hM hN ihM ihN =>
      cases hM with
      | lam hM' =>
          cases ihM with
          | lam ihM' =>
              exact .beta ihM' ihN
      | var n => exact .app ihM ihN
      | app _ _ => exact .app ihM ihN
      | beta _ _ => exact .app ihM ihN

/-- Diamond property of parallel `β`-reduction (via Takahashi's complete development). -/
theorem diamond_parBeta {M N₁ N₂ : PureTerm} (h₁ : ParBeta M N₁) (h₂ : ParBeta M N₂) :
    ∃ P, ParBeta N₁ P ∧ ParBeta N₂ P :=
  ⟨cd M, parBeta_cd h₁, parBeta_cd h₂⟩

/-- Every `ParBeta` step is simulated by multi-step `BetaStar`. -/
theorem parBeta_to_betaStar {M N : PureTerm} (h : ParBeta M N) : BetaStar M N := by
  induction h with
  | var n => exact .refl _
  | app _ _ ihM ihN => exact betaStar_app ihM ihN
  | lam _ ih => exact betaStar_lam ih
  | beta _ _ ihM ihN =>
      refine (betaStar_app (betaStar_lam ihM) ihN).trans (.single (.beta _ _))

/-- Reflexive-transitive closure of `ParBeta`. -/
inductive ParBetaStar : PureTerm → PureTerm → Prop
  | refl (M : PureTerm) : ParBetaStar M M
  | head {M N P : PureTerm} : ParBeta M N → ParBetaStar N P → ParBetaStar M P

/-- Transitivity of `ParBetaStar`. -/
theorem ParBetaStar.trans {M N P : PureTerm}
    (h₁ : ParBetaStar M N) (h₂ : ParBetaStar N P) : ParBetaStar M P := by
  induction h₁ with
  | refl => exact h₂
  | head s _ ih => exact .head s (ih h₂)

/-- Strip lemma for `ParBeta` from its diamond property. -/
theorem parBeta_strip {M N₁ N₂ : PureTerm} (h₁ : ParBeta M N₁) (h₂ : ParBetaStar M N₂) :
    ∃ P, ParBetaStar N₁ P ∧ ParBeta N₂ P := by
  induction h₂ generalizing N₁ with
  | refl => exact ⟨N₁, .refl N₁, h₁⟩
  | head step _ ih =>
      obtain ⟨Q, hN₁Q, hMidQ⟩ := diamond_parBeta h₁ step
      obtain ⟨P, hQP, hEndP⟩ := ih hMidQ
      exact ⟨P, .head hN₁Q hQP, hEndP⟩

/-- Confluence of `ParBetaStar`. -/
theorem confluent_parBetaStar {M N₁ N₂ : PureTerm}
    (h₁ : ParBetaStar M N₁) (h₂ : ParBetaStar M N₂) :
    ∃ P, ParBetaStar N₁ P ∧ ParBetaStar N₂ P := by
  induction h₁ generalizing N₂ with
  | refl => exact ⟨N₂, h₂, .refl N₂⟩
  | head step _ ih =>
      obtain ⟨Q, hMidQ, hN₂Q⟩ := parBeta_strip step h₂
      obtain ⟨P, hN₁P, hQP⟩ := ih hMidQ
      exact ⟨P, hN₁P, .head hN₂Q hQP⟩

/-- `BetaStar` implies `ParBetaStar`. -/
theorem betaStar_to_parBetaStar {M N : PureTerm} (h : BetaStar M N) : ParBetaStar M N := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (betaStep_to_parBeta step) ih

/-- `ParBetaStar` implies `BetaStar`. -/
theorem parBetaStar_to_betaStar {M N : PureTerm} (h : ParBetaStar M N) : BetaStar M N := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact (parBeta_to_betaStar step).trans ih

/-- **Church–Rosser Confluence of Pure `λ_β` (`confluent_beta`):**
Every divergent pair of multi-step `β`-reductions on pure de Bruijn `λ`-terms is joinable. -/
theorem confluent_beta {M N₁ N₂ : PureTerm} (h₁ : BetaStar M N₁) (h₂ : BetaStar M N₂) :
    ∃ P, BetaStar N₁ P ∧ BetaStar N₂ P := by
  obtain ⟨P, hP₁, hP₂⟩ :=
    confluent_parBetaStar (betaStar_to_parBetaStar h₁) (betaStar_to_parBetaStar h₂)
  exact ⟨P, parBetaStar_to_betaStar hP₁, parBetaStar_to_betaStar hP₂⟩

/-! ## Section 2: Flagship Theorem 3 — Exact `λσ ↔ λ_β` Simulation & Ground Confluence -/

/-- **Simulation Completeness (`betaStep_simulated_by_lambdaSigma`):**
Every single `β`-step `M →_β N` on pure `λ`-terms is simulated in `λσ` by `1` `Beta`-step
followed by `σ`-normalization (`embedPure M →_Beta t →_σ* embedPure N`). -/
theorem betaStep_simulated_by_lambdaSigma {M N : PureTerm} (h : BetaStep M N) :
    ∃ t : LTerm, LambdaSigmaStepT (embedPure M) t ∧ SigmaStarT t (embedPure N) := by
  induction h with
  | beta M N =>
      refine ⟨.clos (embedPure M) (.cons (embedPure N) .id), .beta (embedPure M) (embedPure N), ?_⟩
      have hnf : nfSigma (.clos (embedPure M) (.cons (embedPure N) .id)) = subst0 M N := by
        unfold nfSigma subst0
        simp only [evalSigma, evalSubst]
        rw [evalSigma_embedPure]
        apply substPure_ext
        intro k
        cases k with
        | zero =>
            simp only [envCons]
            rw [evalSigma_embedPure, substPure_id]
        | succ n => rfl
      rw [← hnf]
      exact sigmaStarT_to_embedPure_nfSigma _
  | appL N _ ih =>
      obtain ⟨t, hstep, hsig⟩ := ih
      exact ⟨.app t (embedPure N), .appL (embedPure N) hstep, sigmaStarT_appL (embedPure N) hsig⟩
  | appR M _ ih =>
      obtain ⟨t, hstep, hsig⟩ := ih
      exact ⟨.app (embedPure M) t, .appR (embedPure M) hstep, sigmaStarT_appR (embedPure M) hsig⟩
  | lam _ ih =>
      obtain ⟨t, hstep, hsig⟩ := ih
      exact ⟨.lam t, .lam hstep, sigmaStarT_lam hsig⟩

/-- Every multi-step `β`-reduction `M →_β* N` is simulated by `embedPure M →_{λσ}* embedPure N`. -/
theorem betaStar_simulated_by_lambdaSigmaStar {M N : PureTerm} (h : BetaStar M N) :
    LambdaSigmaStarT (embedPure M) (embedPure N) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih =>
      obtain ⟨t, hls, hsig⟩ := betaStep_simulated_by_lambdaSigma step
      exact (LambdaSigmaStarT.head hls (sigmaStarT_to_lambdaSigma hsig)).trans ih

/-- Pointwise `BetaStar` on environments lifts under `liftEnv`. -/
theorem betaStar_liftEnv {ρ₁ ρ₂ : Nat → PureTerm} (h : ∀ n, BetaStar (ρ₁ n) (ρ₂ n)) :
    ∀ n, BetaStar (liftEnv ρ₁ n) (liftEnv ρ₂ n)
  | 0 => .refl _
  | n + 1 => betaStar_renPure (· + 1) (h n)

mutual
  /-- Pointwise `BetaStar` on environments lifts through `evalSigma`. -/
  theorem evalSigma_betaStar_env (a : LTerm) {ρ₁ ρ₂ : Nat → PureTerm}
      (h : ∀ n, BetaStar (ρ₁ n) (ρ₂ n)) :
      BetaStar (evalSigma a ρ₁) (evalSigma a ρ₂) := by
    cases a with
    | one => exact h 0
    | app a b =>
        exact betaStar_app (evalSigma_betaStar_env a h) (evalSigma_betaStar_env b h)
    | lam a =>
        exact betaStar_lam (evalSigma_betaStar_env a (betaStar_liftEnv h))
    | clos a s =>
        exact evalSigma_betaStar_env a (fun n => evalSubst_betaStar_env s h n)

  /-- Pointwise `BetaStar` on environments lifts through `evalSubst`. -/
  theorem evalSubst_betaStar_env (s : LSubst) {ρ₁ ρ₂ : Nat → PureTerm}
      (h : ∀ n, BetaStar (ρ₁ n) (ρ₂ n)) (n : Nat) :
      BetaStar (evalSubst s ρ₁ n) (evalSubst s ρ₂ n) := by
    cases s with
    | id => exact h n
    | shift => exact h (n + 1)
    | cons a s =>
        cases n with
        | zero => exact evalSigma_betaStar_env a h
        | succ k => exact evalSubst_betaStar_env s h k
    | comp s t =>
        exact evalSubst_betaStar_env s (fun k => evalSubst_betaStar_env t h k) n
end

mutual
  /-- **Simulation Soundness on Terms (`lambdaSigmaStepT_projects_to_betaStar`):**
  Every single `λσ`-step on terms projects under `evalSigma _ ρ` to `BetaStar`
  (`0` `β`-steps for `σ`-rules; `1` `β`-step for root `Beta`). -/
  theorem lambdaSigmaStepT_projects_to_betaStar {a b : LTerm} (h : LambdaSigmaStepT a b)
      (ρ : Nat → PureTerm) : BetaStar (evalSigma a ρ) (evalSigma b ρ) := by
    cases h with
    | beta a₀ b₀ =>
        simp only [evalSigma, evalSubst]
        have heq : subst0 (evalSigma a₀ (liftEnv ρ)) (evalSigma b₀ ρ) =
            evalSigma a₀ (envCons (evalSigma b₀ ρ) ρ) := by
          unfold subst0
          rw [evalSigma_substPure]
          apply evalSigma_ext
          intro k
          cases k with
          | zero => rfl
          | succ n =>
              simp only [liftEnv, envCons]
              rw [substPure_renPure]
              exact substPure_id (ρ n)
        rw [← heq]
        exact .single (.beta _ _)
    | varId => exact .refl _
    | varCons _ _ => exact .refl _
    | appDist _ _ _ => exact .refl _
    | absDist a₀ s₀ =>
        rw [evalSigma_invariant_sigma (.absDist a₀ s₀) ρ]
        exact .refl _
    | closComp _ _ _ => exact .refl _
    | appL b₀ hL => exact betaStar_appL _ (lambdaSigmaStepT_projects_to_betaStar hL ρ)
    | appR a₀ hR => exact betaStar_appR _ (lambdaSigmaStepT_projects_to_betaStar hR ρ)
    | lam hM => exact betaStar_lam (lambdaSigmaStepT_projects_to_betaStar hM (liftEnv ρ))
    | closL s₀ hL =>
        exact lambdaSigmaStepT_projects_to_betaStar hL (evalSubst s₀ ρ)
    | closR a₀ hR =>
        exact evalSigma_betaStar_env a₀
          (fun n => lambdaSigmaStepS_projects_to_betaStar hR ρ n)

  /-- **Simulation Soundness on Substitutions (`lambdaSigmaStepS_projects_to_betaStar`):**
  Every single `λσ`-step on substitutions projects pointwise under `evalSubst _ ρ` to `BetaStar`. -/
  theorem lambdaSigmaStepS_projects_to_betaStar {s t : LSubst} (h : LambdaSigmaStepS s t)
      (ρ : Nat → PureTerm) (n : Nat) : BetaStar (evalSubst s ρ n) (evalSubst t ρ n) := by
    cases h with
    | idL _ => exact .refl _
    | shiftId => exact .refl _
    | shiftCons _ _ => exact .refl _
    | mapCons _ _ _ =>
        cases n <;> exact .refl _
    | assComp _ _ _ => exact .refl _
    | consL s₀ hL =>
        cases n with
        | zero => exact lambdaSigmaStepT_projects_to_betaStar hL ρ
        | succ k => exact .refl _
    | consR a₀ hR =>
        cases n with
        | zero => exact .refl _
        | succ k => exact lambdaSigmaStepS_projects_to_betaStar hR ρ k
    | compL t₀ hL =>
        exact lambdaSigmaStepS_projects_to_betaStar hL (evalSubst t₀ ρ) n
    | compR s₀ hR =>
        exact evalSubst_betaStar_env s₀
          (fun k => lambdaSigmaStepS_projects_to_betaStar hR ρ k) n
end

/-- Multi-step `λσ`-reduction projects under `nfSigma` to multi-step `β`-reduction. -/
theorem lambdaSigmaStarT_projects_to_betaStar {a b : LTerm} (h : LambdaSigmaStarT a b) :
    BetaStar (nfSigma a) (nfSigma b) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih =>
      exact (lambdaSigmaStepT_projects_to_betaStar step envId).trans ih

/-- **Exact Reachability Equivalence on Pure Terms (`lambdaSigmaStarT_embedPure_iff_betaStar`):**
For pure de Bruijn `λ`-terms `M, N`, `embedPure M →_{λσ}* embedPure N` iff `M →_β* N`. -/
theorem lambdaSigmaStarT_embedPure_iff_betaStar (M N : PureTerm) :
    LambdaSigmaStarT (embedPure M) (embedPure N) ↔ BetaStar M N := by
  constructor
  · intro h
    have hproj := lambdaSigmaStarT_projects_to_betaStar h
    rw [nfSigma_embedPure, nfSigma_embedPure] at hproj
    exact hproj
  · exact betaStar_simulated_by_lambdaSigmaStar

/-- Symmetric-reflexive-transitive `β`-convertibility on `PureTerm`. -/
inductive BetaConv : PureTerm → PureTerm → Prop
  | refl (M : PureTerm) : BetaConv M M
  | step {M N : PureTerm} : BetaStep M N → BetaConv M N
  | symm {M N : PureTerm} : BetaConv M N → BetaConv N M
  | trans {M N P : PureTerm} : BetaConv M N → BetaConv N P → BetaConv M P

/-- Lift `BetaStar` into `BetaConv`. -/
theorem betaStar_to_betaConv {M N : PureTerm} (h : BetaStar M N) : BetaConv M N := by
  induction h with
  | refl => exact .refl _
  | head s _ ih => exact .trans (.step s) ih

/-- Symmetric-reflexive-transitive `λσ`-convertibility on `LTerm`. -/
inductive LambdaSigmaConvT : LTerm → LTerm → Prop
  | refl (a : LTerm) : LambdaSigmaConvT a a
  | step {a b : LTerm} : LambdaSigmaStepT a b → LambdaSigmaConvT a b
  | symm {a b : LTerm} : LambdaSigmaConvT a b → LambdaSigmaConvT b a
  | trans {a b c : LTerm} : LambdaSigmaConvT a b → LambdaSigmaConvT b c → LambdaSigmaConvT a c

/-- Lift `LambdaSigmaStarT` into `LambdaSigmaConvT`. -/
theorem lambdaSigmaStarT_to_conv {a b : LTerm} (h : LambdaSigmaStarT a b) :
    LambdaSigmaConvT a b := by
  induction h with
  | refl => exact .refl _
  | head s _ ih => exact .trans (.step s) ih

/-- **Exact Equational Equivalence (`lambdaSigmaConvT_iff_betaConv`):**
Two ground `λσ`-terms are `λσ`-convertible if and only if their `σ`-normal forms are
`β`-convertible. -/
theorem lambdaSigmaConvT_iff_betaConv (a b : LTerm) :
    LambdaSigmaConvT a b ↔ BetaConv (nfSigma a) (nfSigma b) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | step s => exact betaStar_to_betaConv (lambdaSigmaStepT_projects_to_betaStar s envId)
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · intro h
    have hEmbed : ∀ {M N : PureTerm}, BetaConv M N →
        LambdaSigmaConvT (embedPure M) (embedPure N) := by
      intro M N hMN
      induction hMN with
      | refl => exact .refl _
      | step s =>
          exact lambdaSigmaStarT_to_conv
            (betaStar_simulated_by_lambdaSigmaStar (.single s))
      | symm _ ih => exact .symm ih
      | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    have ha := lambdaSigmaStarT_to_conv
      (sigmaStarT_to_lambdaSigma (sigmaStarT_to_embedPure_nfSigma a))
    have hb := lambdaSigmaStarT_to_conv
      (sigmaStarT_to_lambdaSigma (sigmaStarT_to_embedPure_nfSigma b))
    exact .trans ha (.trans (hEmbed h) (.symm hb))

/-- **Flagship Theorem 3 — Ground Confluence of `λσ` via Hardin's Interpretation Method
(`confluent_lambdaSigmaT`):**
The full 11-rule `λσ`-calculus is Church–Rosser confluent on all ground `λσ`-terms. -/
theorem confluent_lambdaSigmaT {a b c : LTerm}
    (hb : LambdaSigmaStarT a b) (hc : LambdaSigmaStarT a c) :
    ∃ d : LTerm, LambdaSigmaStarT b d ∧ LambdaSigmaStarT c d := by
  have hpb : BetaStar (nfSigma a) (nfSigma b) := lambdaSigmaStarT_projects_to_betaStar hb
  have hpc : BetaStar (nfSigma a) (nfSigma c) := lambdaSigmaStarT_projects_to_betaStar hc
  obtain ⟨P, hbP, hcP⟩ := confluent_beta hpb hpc
  refine ⟨embedPure P, ?_, ?_⟩
  · exact (sigmaStarT_to_lambdaSigma (sigmaStarT_to_embedPure_nfSigma b)).trans
      (betaStar_simulated_by_lambdaSigmaStar hbP)
  · exact (sigmaStarT_to_lambdaSigma (sigmaStarT_to_embedPure_nfSigma c)).trans
      (betaStar_simulated_by_lambdaSigmaStar hcP)

/-- Normal form predicate for full `λσ`-reduction on `LTerm`. -/
def LambdaSigmaNormalT (a : LTerm) : Prop :=
  ∀ b, ¬ LambdaSigmaStepT a b

/-- Every ground `λσ`-term has at most one `λσ`-normal form. -/
theorem lambdaSigma_normalFormT_unique {a b c : LTerm}
    (hb : LambdaSigmaStarT a b) (hc : LambdaSigmaStarT a c)
    (hnb : LambdaSigmaNormalT b) (hnc : LambdaSigmaNormalT c) : b = c := by
  obtain ⟨d, hbd, hcd⟩ := confluent_lambdaSigmaT hb hc
  have h1 : d = b := by
    cases hbd with
    | refl => rfl
    | head s _ => exact False.elim (hnb _ s)
  have h2 : d = c := by
    cases hcd with
    | refl => rfl
    | head s _ => exact False.elim (hnc _ s)
  exact h1.symm.trans h2

/-! ## Section 3: Flagship Theorem 4A — Associativity Sharpness (`σ \ {Ass}` Non-Confluence) -/

mutual
  /-- One-step reduction in the 9-rule subcalculus `σ \ {Ass}` on terms (omitting `Ass`). -/
  inductive SigmaNoAssStepT : LTerm → LTerm → Prop
    | varId : SigmaNoAssStepT (.clos .one .id) .one
    | varCons (a : LTerm) (s : LSubst) : SigmaNoAssStepT (.clos .one (.cons a s)) a
    | appDist (a b : LTerm) (s : LSubst) :
        SigmaNoAssStepT (.clos (.app a b) s) (.app (.clos a s) (.clos b s))
    | absDist (a : LTerm) (s : LSubst) :
        SigmaNoAssStepT (.clos (.lam a) s) (.lam (.clos a (.cons .one (.comp s .shift))))
    | closComp (a : LTerm) (s t : LSubst) :
        SigmaNoAssStepT (.clos (.clos a s) t) (.clos a (.comp s t))
    | appL {a a' : LTerm} (b : LTerm) :
        SigmaNoAssStepT a a' → SigmaNoAssStepT (.app a b) (.app a' b)
    | appR (a : LTerm) {b b' : LTerm} :
        SigmaNoAssStepT b b' → SigmaNoAssStepT (.app a b) (.app a b')
    | lam {a a' : LTerm} : SigmaNoAssStepT a a' → SigmaNoAssStepT (.lam a) (.lam a')
    | closL {a a' : LTerm} (s : LSubst) :
        SigmaNoAssStepT a a' → SigmaNoAssStepT (.clos a s) (.clos a' s)
    | closR (a : LTerm) {s s' : LSubst} :
        SigmaNoAssStepS s s' → SigmaNoAssStepT (.clos a s) (.clos a s')

  /-- One-step reduction in the 9-rule subcalculus `σ \ {Ass}` on substitutions
  (omitting `Ass`: `(s ∘ t) ∘ u → s ∘ (t ∘ u)`). -/
  inductive SigmaNoAssStepS : LSubst → LSubst → Prop
    | idL (s : LSubst) : SigmaNoAssStepS (.comp .id s) s
    | shiftId : SigmaNoAssStepS (.comp .shift .id) .shift
    | shiftCons (a : LTerm) (s : LSubst) : SigmaNoAssStepS (.comp .shift (.cons a s)) s
    | mapCons (a : LTerm) (s t : LSubst) :
        SigmaNoAssStepS (.comp (.cons a s) t) (.cons (.clos a t) (.comp s t))
    | consL {a a' : LTerm} (s : LSubst) :
        SigmaNoAssStepT a a' → SigmaNoAssStepS (.cons a s) (.cons a' s)
    | consR (a : LTerm) {s s' : LSubst} :
        SigmaNoAssStepS s s' → SigmaNoAssStepS (.cons a s) (.cons a s')
    | compL {s s' : LSubst} (t : LSubst) :
        SigmaNoAssStepS s s' → SigmaNoAssStepS (.comp s t) (.comp s' t)
    | compR (s : LSubst) {t t' : LSubst} :
        SigmaNoAssStepS t t' → SigmaNoAssStepS (.comp s t) (.comp s t')
end

/-- Ground associativity critical-pair witness `((1[↑])[↑])[↑]`. -/
def assWitnessTerm : LTerm :=
  .clos (.clos (.clos .one .shift) .shift) .shift

/-- Right-associated normal form `1[↑ ∘ (↑ ∘ ↑)]`. -/
def assRightNF : LTerm :=
  .clos .one (.comp .shift (.comp .shift .shift))

/-- Left-associated `σ \ {Ass}`-normal form `1[(↑ ∘ ↑) ∘ ↑]`. -/
def assLeftNF : LTerm :=
  .clos .one (.comp (.comp .shift .shift) .shift)

private theorem shift_noAss_normal : ∀ s', ¬ SigmaNoAssStepS .shift s' := by
  intro s' h; cases h

private theorem shiftCompShift_noAss_normal :
    ∀ s', ¬ SigmaNoAssStepS (.comp .shift .shift) s' := by
  intro s' h
  cases h with
  | compL _ hL => exact shift_noAss_normal _ hL
  | compR _ hR => exact shift_noAss_normal _ hR

/-- `1[↑ ∘ (↑ ∘ ↑)]` is normal in `σ \ {Ass}`. -/
theorem assRightNF_noAss_normal : NormalForm SigmaNoAssStepT assRightNF := by
  intro b h
  cases h with
  | closL _ hL => cases hL
  | closR _ hR =>
      cases hR with
      | compL _ hL => exact shift_noAss_normal _ hL
      | compR _ hR => exact shiftCompShift_noAss_normal _ hR

/-- `1[(↑ ∘ ↑) ∘ ↑]` is normal in `σ \ {Ass}` (because `Ass` is omitted). -/
theorem assLeftNF_noAss_normal : NormalForm SigmaNoAssStepT assLeftNF := by
  intro b h
  cases h with
  | closL _ hL => cases hL
  | closR _ hR =>
      cases hR with
      | compL _ hL => exact shiftCompShift_noAss_normal _ hL
      | compR _ hR => exact shift_noAss_normal _ hR

/-- Any `σ \ {Ass}`-step from the outer `Clos` reduct `(1[↑])[↑ ∘ ↑]` yields `1[↑ ∘ (↑ ∘ ↑)]`. -/
theorem assOuterMid_unique_step {x : LTerm}
    (h : SigmaNoAssStepT (.clos (.clos .one .shift) (.comp .shift .shift)) x) :
    x = assRightNF := by
  cases h with
  | closComp => rfl
  | closL _ hL =>
      cases hL with
      | closL _ h1 => cases h1
      | closR _ h2 => exact False.elim (shift_noAss_normal _ h2)
  | closR _ hR => exact False.elim (shiftCompShift_noAss_normal _ hR)

/-- Any `σ \ {Ass}`-step from the inner `Clos` reduct `(1[↑ ∘ ↑])[↑]` yields `1[(↑ ∘ ↑) ∘ ↑]`. -/
theorem assInnerMid_unique_step {x : LTerm}
    (h : SigmaNoAssStepT (.clos (.clos .one (.comp .shift .shift)) .shift) x) :
    x = assLeftNF := by
  cases h with
  | closComp => rfl
  | closL _ hL =>
      cases hL with
      | closL _ h1 => cases h1
      | closR _ h2 => exact False.elim (shiftCompShift_noAss_normal _ h2)
  | closR _ hR => exact False.elim (shift_noAss_normal _ hR)

/-- **Flagship Theorem 4A (`sigmaNoAss_not_WCR`, `sigmaNoAss_not_confluent`):**
Omitting `Ass` (`(s ∘ t) ∘ u → s ∘ (t ∘ u)`) breaks local confluence (`WCR`) and global
confluence of `σ` already on the ground term `((1[↑])[↑])[↑]`. -/
theorem sigmaNoAss_not_WCR : ¬ WCR SigmaNoAssStepT := by
  intro hwcr
  have h1 : SigmaNoAssStepT assWitnessTerm (.clos (.clos .one .shift) (.comp .shift .shift)) :=
    .closComp (.clos .one .shift) .shift .shift
  have h2 : SigmaNoAssStepT assWitnessTerm (.clos (.clos .one (.comp .shift .shift)) .shift) :=
    .closL .shift (.closComp .one .shift .shift)
  obtain ⟨w, hw1, hw2⟩ := hwcr _ _ _ h1 h2
  have hRight : w = .clos (.clos .one .shift) (.comp .shift .shift) ∨ w = assRightNF := by
    cases hw1 with
    | refl => exact Or.inl rfl
    | head s₁ rest₁ =>
        have hEq := assOuterMid_unique_step s₁
        subst hEq
        exact Or.inr (redStar_of_normalForm assRightNF_noAss_normal rest₁)
  have hLeft : w = .clos (.clos .one (.comp .shift .shift)) .shift ∨ w = assLeftNF := by
    cases hw2 with
    | refl => exact Or.inl rfl
    | head s₂ rest₂ =>
        have hEq := assInnerMid_unique_step s₂
        subst hEq
        exact Or.inr (redStar_of_normalForm assLeftNF_noAss_normal rest₂)
  rcases hRight with rfl | rfl <;> rcases hLeft with hEq | hEq <;>
    simp [assRightNF, assLeftNF] at hEq

/-- Omitting `Ass` also breaks global confluence of `σ \ {Ass}`. -/
theorem sigmaNoAss_not_confluent : ¬ Confluent SigmaNoAssStepT := by
  intro hconf
  have h1 : RedStar SigmaNoAssStepT assWitnessTerm assRightNF :=
    .head (.closComp (.clos .one .shift) .shift .shift)
      (.single (.closComp .one .shift (.comp .shift .shift)))
  have h2 : RedStar SigmaNoAssStepT assWitnessTerm assLeftNF :=
    .head (.closL .shift (.closComp .one .shift .shift))
      (.single (.closComp .one (.comp .shift .shift) .shift))
  have hEq : assRightNF = assLeftNF :=
    confluent_normalForm_unique hconf h1 h2 assRightNF_noAss_normal assLeftNF_noAss_normal
  simp [assRightNF, assLeftNF] at hEq

/-! ## Section 4: Flagship Theorem 4B — Open-Term Non-Confluence Sharpness of `λσ` -/

mutual
  /-- Open `λσ`-terms extending `LTerm` with term metavariables `metaT k`. -/
  inductive OpenLTerm : Type
    | one : OpenLTerm
    | metaT : Nat → OpenLTerm
    | app : OpenLTerm → OpenLTerm → OpenLTerm
    | lam : OpenLTerm → OpenLTerm
    | clos : OpenLTerm → OpenLSubst → OpenLTerm
    deriving Repr, DecidableEq

  /-- Open `λσ`-substitutions extending `LSubst` with substitution metavariables `metaS k`. -/
  inductive OpenLSubst : Type
    | id : OpenLSubst
    | shift : OpenLSubst
    | metaS : Nat → OpenLSubst
    | cons : OpenLTerm → OpenLSubst → OpenLSubst
    | comp : OpenLSubst → OpenLSubst → OpenLSubst
    deriving Repr, DecidableEq
end

mutual
  /-- One-step `λσ`-reduction on open terms with metavariables (exact 11 ACCL rules). -/
  inductive OpenLambdaSigmaStepT : OpenLTerm → OpenLTerm → Prop
    | beta (a b : OpenLTerm) : OpenLambdaSigmaStepT (.app (.lam a) b) (.clos a (.cons b .id))
    | varId : OpenLambdaSigmaStepT (.clos .one .id) .one
    | varCons (a : OpenLTerm) (s : OpenLSubst) : OpenLambdaSigmaStepT (.clos .one (.cons a s)) a
    | appDist (a b : OpenLTerm) (s : OpenLSubst) :
        OpenLambdaSigmaStepT (.clos (.app a b) s) (.app (.clos a s) (.clos b s))
    | absDist (a : OpenLTerm) (s : OpenLSubst) :
        OpenLambdaSigmaStepT (.clos (.lam a) s) (.lam (.clos a (.cons .one (.comp s .shift))))
    | closComp (a : OpenLTerm) (s t : OpenLSubst) :
        OpenLambdaSigmaStepT (.clos (.clos a s) t) (.clos a (.comp s t))
    | appL {a a' : OpenLTerm} (b : OpenLTerm) :
        OpenLambdaSigmaStepT a a' → OpenLambdaSigmaStepT (.app a b) (.app a' b)
    | appR (a : OpenLTerm) {b b' : OpenLTerm} :
        OpenLambdaSigmaStepT b b' → OpenLambdaSigmaStepT (.app a b) (.app a b')
    | lam {a a' : OpenLTerm} :
        OpenLambdaSigmaStepT a a' → OpenLambdaSigmaStepT (.lam a) (.lam a')
    | closL {a a' : OpenLTerm} (s : OpenLSubst) :
        OpenLambdaSigmaStepT a a' → OpenLambdaSigmaStepT (.clos a s) (.clos a' s)
    | closR (a : OpenLTerm) {s s' : OpenLSubst} :
        OpenLambdaSigmaStepS s s' → OpenLambdaSigmaStepT (.clos a s) (.clos a s')

  /-- One-step `λσ`-reduction on open substitutions with metavariables. -/
  inductive OpenLambdaSigmaStepS : OpenLSubst → OpenLSubst → Prop
    | idL (s : OpenLSubst) : OpenLambdaSigmaStepS (.comp .id s) s
    | shiftId : OpenLambdaSigmaStepS (.comp .shift .id) .shift
    | shiftCons (a : OpenLTerm) (s : OpenLSubst) :
        OpenLambdaSigmaStepS (.comp .shift (.cons a s)) s
    | mapCons (a : OpenLTerm) (s t : OpenLSubst) :
        OpenLambdaSigmaStepS (.comp (.cons a s) t) (.cons (.clos a t) (.comp s t))
    | assComp (s t u : OpenLSubst) :
        OpenLambdaSigmaStepS (.comp (.comp s t) u) (.comp s (.comp t u))
    | consL {a a' : OpenLTerm} (s : OpenLSubst) :
        OpenLambdaSigmaStepT a a' → OpenLambdaSigmaStepS (.cons a s) (.cons a' s)
    | consR (a : OpenLTerm) {s s' : OpenLSubst} :
        OpenLambdaSigmaStepS s s' → OpenLambdaSigmaStepS (.cons a s) (.cons a s')
    | compL {s s' : OpenLSubst} (t : OpenLSubst) :
        OpenLambdaSigmaStepS s s' → OpenLambdaSigmaStepS (.comp s t) (.comp s' t)
    | compR (s : OpenLSubst) {t t' : OpenLSubst} :
        OpenLambdaSigmaStepS t t' → OpenLambdaSigmaStepS (.comp s t) (.comp s t')
end

/-- Open non-confluence witness term `((λ X) 1)[S]`. -/
def openWitnessTerm : OpenLTerm :=
  .clos (.app (.lam (.metaT 0)) .one) (.metaS 0)

/-- First open `λσ`-normal form `X[1[S] · S]` (obtained by contracting `Beta` first). -/
def openWitnessNF1 : OpenLTerm :=
  .clos (.metaT 0) (.cons (.clos .one (.metaS 0)) (.metaS 0))

/-- Second open `λσ`-normal form `X[1[S] · (S ∘ id)]` (obtained by pushing `[S]` first). -/
def openWitnessNF2 : OpenLTerm :=
  .clos (.metaT 0) (.cons (.clos .one (.metaS 0)) (.comp (.metaS 0) .id))

/-- Reduction path 1 (`Beta` first): `((λ X) 1)[S] →_{λσ}* X[1[S] · S]`. -/
theorem openWitness_to_NF1 :
    RedStar OpenLambdaSigmaStepT openWitnessTerm openWitnessNF1 :=
  .head (.closL (.metaS 0) (.beta (.metaT 0) .one))
    (.head (.closComp (.metaT 0) (.cons .one .id) (.metaS 0))
      (.head (.closR (.metaT 0) (.mapCons .one .id (.metaS 0)))
        (.single (.closR (.metaT 0) (.consR (.clos .one (.metaS 0)) (.idL (.metaS 0)))))))

/-- Reduction path 2 (`App` + `Abs` + `Beta` first): `((λ X) 1)[S] →_{λσ}* X[1[S] · (S ∘ id)]`. -/
theorem openWitness_to_NF2 :
    RedStar OpenLambdaSigmaStepT openWitnessTerm openWitnessNF2 :=
  .head (.appDist (.lam (.metaT 0)) .one (.metaS 0))
    (.head (.appL (.clos .one (.metaS 0)) (.absDist (.metaT 0) (.metaS 0)))
      (.head (.beta (.clos (.metaT 0) (.cons .one (.comp (.metaS 0) .shift)))
          (.clos .one (.metaS 0)))
        (.head (.closComp (.metaT 0) (.cons .one (.comp (.metaS 0) .shift))
            (.cons (.clos .one (.metaS 0)) .id))
          (.head (.closR (.metaT 0) (.mapCons .one (.comp (.metaS 0) .shift)
              (.cons (.clos .one (.metaS 0)) .id)))
            (.head (.closR (.metaT 0) (.consL _
                (.varCons (.clos .one (.metaS 0)) .id)))
              (.head (.closR (.metaT 0) (.consR _
                  (.assComp (.metaS 0) .shift (.cons (.clos .one (.metaS 0)) .id))))
                (.single (.closR (.metaT 0) (.consR _
                  (.compR (.metaS 0) (.shiftCons (.clos .one (.metaS 0)) .id)))))))))))

/-- `openWitnessNF1` (`X[1[S] · S]`) is a `λσ`-normal form on open terms. -/
theorem openWitnessNF1_normal : NormalForm OpenLambdaSigmaStepT openWitnessNF1 := by
  intro b h
  cases h with
  | closL _ hL => cases hL
  | closR _ hR =>
      cases hR with
      | consL _ h1 =>
          cases h1 with
          | closL _ h2 => cases h2
          | closR _ h2 => cases h2
      | consR _ h1 => cases h1

/-- `openWitnessNF2` (`X[1[S] · (S ∘ id)]`) is a `λσ`-normal form on open terms (no `IdR`). -/
theorem openWitnessNF2_normal : NormalForm OpenLambdaSigmaStepT openWitnessNF2 := by
  intro b h
  cases h with
  | closL _ hL => cases hL
  | closR _ hR =>
      cases hR with
      | consL _ h1 =>
          cases h1 with
          | closL _ h2 => cases h2
          | closR _ h2 => cases h2
      | consR _ h1 =>
          cases h1 with
          | compL _ h2 => cases h2
          | compR _ h2 => cases h2

/-- **Flagship Theorem 4B (`open_lambdaSigma_not_confluent`):**
Unlike ground `λσ` (which is confluent by `confluent_lambdaSigmaT`), open `λσ` with term and
substitution metavariables is NOT confluent: `((λ X) 1)[S]` reaches two distinct normal forms
`X[1[S] · S] ≠ X[1[S] · (S ∘ id)]`. -/
theorem open_lambdaSigma_not_confluent : ¬ Confluent OpenLambdaSigmaStepT := by
  intro hconf
  have hEq : openWitnessNF1 = openWitnessNF2 :=
    confluent_normalForm_unique hconf openWitness_to_NF1 openWitness_to_NF2
      openWitnessNF1_normal openWitnessNF2_normal
  simp [openWitnessNF1, openWitnessNF2] at hEq

/-! ## Section 5: Flagship Theorem 4C — Concrete `rfl` / `decide` Traces -/

/-- Leftmost-outermost one-step `β`-reducer on `PureTerm`. -/
def betaStepLeft : PureTerm → Option PureTerm
  | .var _ => none
  | .lam M => (betaStepLeft M).map PureTerm.lam
  | .app (.lam M) N => some (subst0 M N)
  | .app M N =>
      match betaStepLeft M with
      | some M' => some (.app M' N)
      | none => (betaStepLeft N).map (.app M)

/-- Soundness of `betaStepLeft`: every returned step is a valid `BetaStep`. -/
theorem betaStepLeft_sound {M N : PureTerm} (h : betaStepLeft M = some N) : BetaStep M N := by
  induction M generalizing N with
  | var _ => simp [betaStepLeft] at h
  | lam M ih =>
      simp only [betaStepLeft, Option.map_eq_some_iff] at h
      obtain ⟨M', hM', rfl⟩ := h
      exact .lam (ih hM')
  | app M₁ M₂ ih₁ ih₂ =>
      cases M₁ with
      | lam body =>
          simp only [betaStepLeft, Option.some.injEq] at h
          subst h
          exact .beta body M₂
      | var k =>
          simp only [betaStepLeft, Option.map_eq_some_iff] at h
          obtain ⟨N', hN', rfl⟩ := h
          exact .appR (.var k) (ih₂ hN')
      | app A B =>
          simp only [betaStepLeft] at h
          cases hL : betaStepLeft (.app A B) with
          | some M' =>
              rw [hL] at h
              simp only [Option.some.injEq] at h
              subst h
              exact .appL M₂ (ih₁ hL)
          | none =>
              rw [hL] at h
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨N', hN', rfl⟩ := h
              exact .appR (.app A B) (ih₂ hN')

/-- Fuel-bounded normal-order `β`-evaluator on `PureTerm`. -/
def betaEvalFuel : Nat → PureTerm → PureTerm
  | 0, M => M
  | k + 1, M =>
      match betaStepLeft M with
      | some M' => betaEvalFuel k M'
      | none => M

/-- Soundness of `betaEvalFuel`: every result is reachable by `BetaStar`. -/
theorem betaEvalFuel_sound (k : Nat) (M : PureTerm) : BetaStar M (betaEvalFuel k M) := by
  induction k generalizing M with
  | zero => exact .refl M
  | succ k ih =>
      simp only [betaEvalFuel]
      cases h : betaStepLeft M with
      | none => exact .refl M
      | some M' => exact .head (betaStepLeft_sound h) (ih M')

/-- Combined computable `λσ`-evaluator: computes `nfSigma` then runs `k` normal-order `β`-steps. -/
def lsigEvalFuel (k : Nat) (a : LTerm) : LTerm :=
  embedPure (betaEvalFuel k (nfSigma a))

/-- Soundness of `lsigEvalFuel`: `a →_{λσ}* lsigEvalFuel k a`. -/
theorem lsigEvalFuel_sound (k : Nat) (a : LTerm) :
    LambdaSigmaStarT a (lsigEvalFuel k a) :=
  (sigmaStarT_to_lambdaSigma (sigmaStarT_to_embedPure_nfSigma a)).trans
    (betaStar_simulated_by_lambdaSigmaStar (betaEvalFuel_sound k (nfSigma a)))

/-- Pure de Bruijn Church combinator `I := λ x. x`. -/
def churchIPure : PureTerm := .lam (.var 0)

/-- Pure de Bruijn Church combinator `K := λ x. λ y. x`. -/
def churchKPure : PureTerm := .lam (.lam (.var 1))

/-- Pure de Bruijn Church combinator `S := λ x. λ y. λ z. (x z) (y z)`. -/
def churchSPure : PureTerm :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

/-- Apply `f` `n` times to `x` in `PureTerm`. -/
def iterAppPure (f : PureTerm) : Nat → PureTerm → PureTerm
  | 0, x => x
  | n + 1, x => .app f (iterAppPure f n x)

/-- Pure de Bruijn Church numeral `c_n := λ f. λ x. f^n x`. -/
def churchNatPure (n : Nat) : PureTerm :=
  .lam (.lam (iterAppPure (.var 1) n (.var 0)))

/-- Pure de Bruijn Church addition `add := λ m. λ n. λ f. λ x. m f (n f x)`. -/
def churchAddPure : PureTerm :=
  .lam (.lam (.lam (.lam
    (.app (.app (.var 3) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0))))))

/-- `λσ`-embedded Church combinators `I`, `K`, `S`, numerals, and addition. -/
def churchIL : LTerm := embedPure churchIPure

/-- `λσ`-embedded Church combinator `K`. -/
def churchKL : LTerm := embedPure churchKPure

/-- `λσ`-embedded Church combinator `S`. -/
def churchSL : LTerm := embedPure churchSPure

/-- `λσ`-embedded Church numeral `n`. -/
def churchNatL (n : Nat) : LTerm := embedPure (churchNatPure n)

/-- `λσ`-embedded Church addition. -/
def churchAddL : LTerm := embedPure churchAddPure

/-- Nested closure shifting witness 1: `(λ 1)[↑]`. -/
def shiftBoundWitness : LTerm := .clos (.lam .one) .shift

/-- Nested closure shifting witness 2: `(λ 1[↑])[↑]` (shifts free index `0` under `λ`). -/
def shiftFreeWitness : LTerm := .clos (.lam (.clos .one .shift)) .shift

/-- Explicit `σ`-normalization trace for `(λ 1)[↑] →_σ* λ 1`. -/
theorem shiftBoundWitness_sigmaStar :
    SigmaStarT shiftBoundWitness (.lam .one) :=
  .head (.absDist .one .shift)
    (.single (.lam (.varCons .one (.comp .shift .shift))))

/-- Explicit `σ`-normalization trace for `(λ 1[↑])[↑] →_σ* λ (1[↑ ∘ ↑])`. -/
theorem shiftFreeWitness_sigmaStar :
    SigmaStarT shiftFreeWitness (.lam (.clos .one (.comp .shift .shift))) :=
  .head (.absDist (.clos .one .shift) .shift)
    (.head (.lam (.closComp .one .shift (.cons .one (.comp .shift .shift))))
      (.single (.lam (.closR .one (.shiftCons .one (.comp .shift .shift))))))

/-- **Flagship Theorem 4C — Concrete `rfl` / `decide` Traces (`accl91_concrete_traces`):**
Kernel-verified `σ`-normalization and `λσ`-reduction witnesses for Church `I`, `K`, `S`,
Church addition `add 2 3 = 5`, and nested closure shifting `(λ 1)[↑]` & `(λ 1[↑])[↑]`. -/
theorem accl91_concrete_traces :
    -- (1) Church `I`: `I (var 7) →_{λσ}* var 7`
    (lsigEvalFuel 5 (.app churchIL (embedPure (.var 7))) = embedPure (.var 7) ∧
      LambdaSigmaStarT (.app churchIL (embedPure (.var 7))) (embedPure (.var 7))) ∧
    -- (2) Church `K`: `K (var 3) (var 5) →_{λσ}* var 3`
    (lsigEvalFuel 10 (.app (.app churchKL (embedPure (.var 3))) (embedPure (.var 5))) =
        embedPure (.var 3) ∧
      LambdaSigmaStarT (.app (.app churchKL (embedPure (.var 3))) (embedPure (.var 5)))
        (embedPure (.var 3))) ∧
    -- (3) Church `S`: `S (var 3) (var 4) (var 5) →_{λσ}* (var 3 (var 5)) (var 4 (var 5))`
    (lsigEvalFuel 15 (.app (.app (.app churchSL (embedPure (.var 3)))
          (embedPure (.var 4))) (embedPure (.var 5))) =
        embedPure (.app (.app (.var 3) (.var 5)) (.app (.var 4) (.var 5))) ∧
      LambdaSigmaStarT (.app (.app (.app churchSL (embedPure (.var 3)))
          (embedPure (.var 4))) (embedPure (.var 5)))
        (embedPure (.app (.app (.var 3) (.var 5)) (.app (.var 4) (.var 5))))) ∧
    -- (4) Church arithmetic `add 2 3 = 5`
    (lsigEvalFuel 30 (.app (.app churchAddL (churchNatL 2)) (churchNatL 3)) = churchNatL 5 ∧
      LambdaSigmaStarT (.app (.app churchAddL (churchNatL 2)) (churchNatL 3)) (churchNatL 5)) ∧
    -- (5) Nested closure shifting `((λ 1)[↑])` and `((λ 1[↑])[↑])`
    (nfSigma shiftBoundWitness = .lam (.var 0) ∧
      SigmaStarT shiftBoundWitness (.lam .one) ∧
      nfSigma shiftFreeWitness = .lam (.var 2) ∧
      SigmaStarT shiftFreeWitness (.lam (.clos .one (.comp .shift .shift)))) := by
  have hI : lsigEvalFuel 5 (.app churchIL (embedPure (.var 7))) = embedPure (.var 7) := by rfl
  have hK : lsigEvalFuel 10 (.app (.app churchKL (embedPure (.var 3))) (embedPure (.var 5))) =
      embedPure (.var 3) := by rfl
  have hS : lsigEvalFuel 15 (.app (.app (.app churchSL (embedPure (.var 3)))
      (embedPure (.var 4))) (embedPure (.var 5))) =
      embedPure (.app (.app (.var 3) (.var 5)) (.app (.var 4) (.var 5))) := by rfl
  have hAdd : lsigEvalFuel 30 (.app (.app churchAddL (churchNatL 2)) (churchNatL 3)) =
      churchNatL 5 := by rfl
  refine ⟨⟨hI, hI ▸ lsigEvalFuel_sound 5 _⟩,
          ⟨hK, hK ▸ lsigEvalFuel_sound 10 _⟩,
          ⟨hS, hS ▸ lsigEvalFuel_sound 15 _⟩,
          ⟨hAdd, hAdd ▸ lsigEvalFuel_sound 30 _⟩,
          ⟨rfl, shiftBoundWitness_sigmaStar, rfl, shiftFreeWitness_sigmaStar⟩⟩

end PNP.ACCL91BetaSimulationAndSharpnessTheorem

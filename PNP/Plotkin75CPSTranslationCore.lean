/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Plotkin75CBVLambdaCore

/-!
# Plotkin (1975) CPS Translations and Administrative-Reduction Colon Invariant

This module formalizes the Call-by-Value (CBV) and Call-by-Name (CBN) Continuation-Passing Style
(CPS) translations from Section 6 of Gordon D. Plotkin, *"Call-by-name, call-by-value and the
`λ`-calculus"*, *Theoretical Computer Science* **1**(2):125–159 (December 1975),
`doi:10.1016/0304-3975(75)90017-1`, together with Plotkin's administrative-reduction **colon
translations** `colonV M K` (`M : K`) and `colonN M K` (`M :_n K`) and the syntactic CPS value-arg
invariant `AllArgsVal`.

## Contents

1. **Shift Helpers, Value Preservation, and the `AllArgsVal` Evaluation-Order Invariant:**
   - De Bruijn shift identities for depth-1 and depth-2 continuation binders (`shift2`,
     `shift1_shift1`, `shift1_ren`, `shift2_ren`, `shift1_subst`, `shift2_subst`,
     `subst_liftSubst_consSubst_shift2`, `subst_liftSubst_consSubst_liftRen_succ`).
   - Syntactic invariant `AllArgsVal t` (every application argument in `t` is a value `IsVal`).
   - Proves `AllArgsVal` is preserved by renaming, value-substitution, `EvalNStep`, `EvalVStep`,
     and full `BetaStep`, and implies **step-for-step coincidence of CBN and CBV**:
     `AllArgsVal.evalNStep_iff_evalVStep`, `AllArgsVal.evalN_iff_evalV`, and
     `AllArgsVal.betaStep_iff_betaVStep`!
2. **Plotkin's Call-by-Value CPS Translation (`cpsV`, `psiV`) and Colon Invariant (`colonV`):**
   - `cpsV (var n) = λk. k (n + 1)`, `cpsV (lam M) = λk. k (λx. ⟦M⟧_v)`,
     `cpsV (app M N) = λk. ⟦M⟧_v (λm. ⟦N⟧_v (λn. m n k))`, and value translation `psiV`.
   - Exact renaming (`cpsV_ren`, `psiV_ren`), value-substitution commutation (`cpsV_subst`,
     `psiV_subst`, `cpsV_subst0`, `psiV_subst0`), closedness, and `allArgsVal_cpsV`.
   - Plotkin's two-case CBV colon translation `colonV M K`:
     - `colonV V K = K (psiV V)` for values `V`,
     - `colonV (app V N) K = colonV N (λn. (shift1 (psiV V)) n (shift1 K))` for values `V`,
     - `colonV (app P N) K = colonV P (λm. (shift1 (cpsV N)) (λn. m n (shift2 K)))` for non-values.
   - Proves `colonV_ren`, `colonV_subst`, administrative bridges (`cpsV_app_to_colonV_evalV`,
     `cpsV_app_to_colonV_evalN`, `cpsV_app_to_colonV_betaV`, `cpsV_app_to_colonV_beta`,
     `cpsV_to_lam_colonV_betaV`), and **One-Step CBV Colon Simulation** under weak `EvalVStep`
     (in BOTH `EvalVStar` and `EvalNStar`) AND under full `BetaVStep` (in BOTH `BetaVConv` and
     `BetaConv`)!
3. **Plotkin's Call-by-Name CPS Translation (`cpsN`, `psiN`) and Colon Invariant (`colonN`):**
   - `cpsN (var n) = var n`, `cpsN (lam M) = λk. k (λx. ⟦M⟧_n)`,
     `cpsN (app M N) = λk. ⟦M⟧_n (λm. m ⟦N⟧_n k)`, and `psiN`.
   - Every `cpsN M` is a value (`isVal_cpsN`) and satisfies `AllArgsVal` (`allArgsVal_cpsN`).
   - Exact renaming (`cpsN_ren`) and arbitrary-term substitution commutation (`cpsN_subst`,
     `cpsN_subst0`).
   - CBN colon translation `colonN M K`, administrative bridges (`cpsN_app_to_colonN_evalV`,
     `cpsN_app_to_colonN_evalN`), and **One-Step CBN Colon Simulation** under `EvalNStep` in BOTH
     `EvalVStar` and `EvalNStar` (`colonN_sim_evalNStep_evalV`, `colonN_sim_evalNStep_evalN`).

## Prior Art

The CPS translations and colon invariant formalize G. D. Plotkin (1975, §6), building on M. J.
Fischer (1972) and J. C. Reynolds (1972); administrative-free formulations were refined by O. Danvy
and A. Filinski (1992) and A. Sabry and M. Felleisen (1992), and mechanized across Coq, Agda,
Isabelle/HOL, and Lean. Note that without an `η`-rule, `cpsV` preserves full `λ_v`-conversion
`BetaVConv` directly (every `cpsV M` is an abstraction), while `cpsN` maps variables to bare
variables so its exact equational correspondence without `η` operates at the weak evaluation level
`EvalN` (Plotkin 1975 §6).
-/

namespace PNP.Plotkin75CPSTranslationCore

open PNP.Plotkin75CBVLambdaCore

/-! ## Section 1: De Bruijn Shift Helpers and the `AllArgsVal` Invariant -/

/-- Shift all free de Bruijn indices upward by 2 (`ren (fun n => n + 2)`). -/
abbrev shift2 (t : Term) : Term := ren (fun n => n + 2) t

/-- Composing two `shift1` operations yields `shift2`. -/
theorem shift1_shift1 (t : Term) : shift1 (shift1 t) = shift2 t := by
  simp only [shift1, shift2, ren_comp]
  apply ren_ext
  intro n
  rfl

/-- `subst0 s` cancels one layer of `shift2`, leaving `shift1`. -/
theorem subst0_shift2 (s t : Term) : subst0 s (shift2 t) = shift1 t := by
  rw [← shift1_shift1, subst0_shift1]

/-- Shifting after a renaming `ρ` equals renaming by `liftRen ρ` after shifting. -/
theorem shift1_ren (ρ : Nat → Nat) (t : Term) :
    shift1 (ren ρ t) = ren (liftRen ρ) (shift1 t) := by
  simp only [shift1, ren_comp]
  apply ren_ext
  intro n
  rfl

/-- Double-shifting after a renaming `ρ` equals renaming by `liftRen (liftRen ρ)` after double-shifting. -/
theorem shift2_ren (ρ : Nat → Nat) (t : Term) :
    shift2 (ren ρ t) = ren (liftRen (liftRen ρ)) (shift2 t) := by
  simp only [shift2, ren_comp]
  apply ren_ext
  intro n
  rfl

/-- Shifting after a simultaneous substitution `σ` equals substituting `liftSubst σ` after shifting. -/
theorem shift1_subst (σ : Nat → Term) (t : Term) :
    shift1 (subst σ t) = subst (liftSubst σ) (shift1 t) := by
  simp only [shift1, ren_subst, subst_ren]
  apply subst_ext
  intro n
  rfl

/-- Double-shifting after a simultaneous substitution `σ` equals substituting
`liftSubst (liftSubst σ)` after double-shifting. -/
theorem shift2_subst (σ : Nat → Term) (t : Term) :
    shift2 (subst σ t) = subst (liftSubst (liftSubst σ)) (shift2 t) := by
  rw [← shift1_shift1, shift1_subst, shift1_subst, shift1_shift1]

/-- `subst0 s` distributes over `app`. -/
theorem subst0_app (s A B : Term) :
    subst0 s (.app A B) = .app (subst0 s A) (subst0 s B) := rfl

/-- `subst0 s` distributes over `lam`. -/
theorem subst0_lam (s M : Term) :
    subst0 s (.lam M) = .lam (subst (liftSubst (consSubst s)) M) := rfl

/-- Under one lifted binder, `consSubst s` decrements `shift2 t` to `shift1 t`. -/
theorem subst_liftSubst_consSubst_shift2 (s t : Term) :
    subst (liftSubst (consSubst s)) (shift2 t) = shift1 t := by
  simp only [shift2, shift1, subst_ren]
  rw [ren_eq_subst]
  apply subst_ext
  intro n
  rfl

/-- Under one lifted binder, `consSubst s` cancels `ren (liftRen Nat.succ)` completely. -/
theorem subst_liftSubst_consSubst_liftRen_succ (s t : Term) :
    subst (liftSubst (consSubst s)) (ren (liftRen Nat.succ) t) = t := by
  rw [subst_ren]
  calc
    subst (fun n => liftSubst (consSubst s) (liftRen Nat.succ n)) t = subst Term.var t := by
      apply subst_ext
      intro n
      cases n <;> rfl
    _ = t := subst_var t

/-- Full `BetaStep` preserves `IsVal` (a variable cannot step; an abstraction steps only to an abstraction). -/
theorem betaStep_preserves_isVal {M N : Term} (h : BetaStep M N) (hM : IsVal M) : IsVal N := by
  cases h with
  | beta _ _ => exact False.elim hM
  | lam _ => trivial
  | appL _ => exact False.elim hM
  | appR _ => exact False.elim hM

/-- `BetaVConv` is stable under variable renaming. -/
theorem betaVConv_ren {M N : Term} (h : BetaVConv M N) (ρ : Nat → Nat) :
    BetaVConv (PNP.Plotkin75CBVLambdaCore.ren ρ M) (PNP.Plotkin75CBVLambdaCore.ren ρ N) :=
  h.lift (PNP.Plotkin75CBVLambdaCore.ren ρ) (fun _ _ hs => EquivClos.step (hs.ren ρ))

/-- `BetaConv` is stable under variable renaming. -/
theorem betaConv_ren {M N : Term} (h : BetaConv M N) (ρ : Nat → Nat) :
    BetaConv (PNP.Plotkin75CBVLambdaCore.ren ρ M) (PNP.Plotkin75CBVLambdaCore.ren ρ N) :=
  h.lift (PNP.Plotkin75CBVLambdaCore.ren ρ) (fun _ _ hs => EquivClos.step (hs.ren ρ))

/-- Syntactic CPS value-argument invariant `AllArgsVal t`: every argument position `B` of every
application `.app A B` inside `t` is already a syntactic value (`IsVal B`).

Every term in the image of Plotkin's CBV or CBN CPS translation (applied to any value continuation
such as `idTerm`) satisfies `AllArgsVal`. Crucially, on `AllArgsVal` terms, weak CBN and weak CBV
evaluation coincide step-for-step (`EvalNStep ↔ EvalVStep`), and full `λ_β` and `λ_v` reduction
likewise coincide step-for-step (`BetaStep ↔ BetaVStep`). -/
def AllArgsVal : Term → Prop
  | .var _ => True
  | .lam M => AllArgsVal M
  | .app A B => AllArgsVal A ∧ AllArgsVal B ∧ IsVal B

/-- `idTerm` satisfies `AllArgsVal`. -/
theorem allArgsVal_idTerm : AllArgsVal idTerm := trivial

/-- `AllArgsVal` is preserved by variable renaming. -/
theorem AllArgsVal.ren {t : Term} (ht : AllArgsVal t) (ρ : Nat → Nat) :
    AllArgsVal (PNP.Plotkin75CBVLambdaCore.ren ρ t) := by
  induction t generalizing ρ with
  | var _ => trivial
  | lam M ih => exact ih ht (liftRen ρ)
  | app A B ihA ihB => exact ⟨ihA ht.1 ρ, ihB ht.2.1 ρ, ht.2.2.ren ρ⟩

/-- `AllArgsVal` is preserved by simultaneous value-substitutions whose images satisfy `AllArgsVal`. -/
theorem AllArgsVal.subst {t : Term} (ht : AllArgsVal t)
    {σ : Nat → Term} (hσVal : IsValSubst σ) (hσ : ∀ n, AllArgsVal (σ n)) :
    AllArgsVal (PNP.Plotkin75CBVLambdaCore.subst σ t) := by
  induction t generalizing σ with
  | var n => exact hσ n
  | lam M ih =>
    apply ih ht hσVal.lift
    intro n
    cases n with
    | zero => trivial
    | succ k => exact (hσ k).ren Nat.succ
  | app A B ihA ihB =>
    exact ⟨ihA ht.1 hσVal hσ, ihB ht.2.1 hσVal hσ, ht.2.2.subst hσVal⟩

/-- `AllArgsVal` is preserved by single value-substitution `subst0 V M`. -/
theorem AllArgsVal.subst0 {M V : Term} (hM : AllArgsVal M) (hV : IsVal V) (hVa : AllArgsVal V) :
    AllArgsVal (PNP.Plotkin75CBVLambdaCore.subst0 V M) := by
  apply hM.subst (isValSubst_cons hV)
  intro n
  cases n with
  | zero => exact hVa
  | succ _ => trivial

/-- `EvalNStep` preserves `AllArgsVal`. -/
theorem AllArgsVal.evalNStep {M N : Term} (hM : AllArgsVal M) (h : EvalNStep M N) :
    AllArgsVal N := by
  induction h with
  | betaN body arg =>
    have hbody : AllArgsVal body := hM.1
    exact hbody.subst0 hM.2.2 hM.2.1
  | appL _ ih => exact ⟨ih hM.1, hM.2.1, hM.2.2⟩

/-- On `AllArgsVal` terms, one-step weak CBN and weak CBV transitions coincide identically. -/
theorem AllArgsVal.evalNStep_iff_evalVStep {M N : Term} (hM : AllArgsVal M) :
    EvalNStep M N ↔ EvalVStep M N := by
  constructor
  · intro h
    induction h with
    | betaN body arg => exact .betaV body arg hM.2.2
    | appL _ ih => exact .appL (ih hM.1)
  · intro h
    induction h with
    | betaV body V _ => exact .betaN body V
    | appL _ ih => exact .appL (ih hM.1)
    | appR _ hB _ => exact False.elim (hB.not_of_isVal hM.2.2)

/-- `EvalVStep` preserves `AllArgsVal`. -/
theorem AllArgsVal.evalVStep {M N : Term} (hM : AllArgsVal M) (h : EvalVStep M N) :
    AllArgsVal N :=
  hM.evalNStep (hM.evalNStep_iff_evalVStep.mpr h)

/-- On `AllArgsVal` terms, multi-step weak CBN and weak CBV reductions coincide identically. -/
theorem AllArgsVal.evalNStar_iff_evalVStar {M N : Term} (hM : AllArgsVal M) :
    EvalNStar M N ↔ EvalVStar M N := by
  constructor
  · intro h
    induction h with
    | refl x => exact .refl x
    | head hstep _ ih =>
      have hV := hM.evalNStep_iff_evalVStep.mp hstep
      exact .head hV (ih (hM.evalNStep hstep))
  · intro h
    induction h with
    | refl x => exact .refl x
    | head hstep _ ih =>
      have hN := hM.evalNStep_iff_evalVStep.mpr hstep
      exact .head hN (ih (hM.evalVStep hstep))

/-- **Structural Indifference Lemma:** On any `AllArgsVal` term `M`, weak CBN evaluation and weak
CBV evaluation produce the exact same value results (`EvalN M W ↔ EvalV M W`). -/
theorem AllArgsVal.evalN_iff_evalV {M W : Term} (hM : AllArgsVal M) :
    EvalN M W ↔ EvalV M W := by
  simp only [EvalN, EvalV, hM.evalNStar_iff_evalVStar]

/-- Full `BetaStep` preserves `AllArgsVal`. -/
theorem AllArgsVal.betaStep {M N : Term} (hM : AllArgsVal M) (h : BetaStep M N) :
    AllArgsVal N := by
  induction h with
  | beta body arg =>
    have hbody : AllArgsVal body := hM.1
    exact hbody.subst0 hM.2.2 hM.2.1
  | lam _ ih => exact ih hM
  | appL _ ih => exact ⟨ih hM.1, hM.2.1, hM.2.2⟩
  | appR hB ih => exact ⟨hM.1, ih hM.2.1, betaStep_preserves_isVal hB hM.2.2⟩

/-- On `AllArgsVal` terms, full `β`-reduction and full `β_v`-reduction coincide step-for-step. -/
theorem AllArgsVal.betaStep_iff_betaVStep {M N : Term} (hM : AllArgsVal M) :
    BetaStep M N ↔ BetaVStep M N := by
  constructor
  · intro h
    induction h with
    | beta body arg => exact .betaV body arg hM.2.2
    | lam _ ih => exact .lam (ih hM)
    | appL _ ih => exact .appL (ih hM.1)
    | appR _ ih => exact .appR (ih hM.2.1)
  · exact BetaVStep.toBetaStep

/-- On `AllArgsVal` terms, multi-step `BetaStar` and `BetaVStar` coincide identically. -/
theorem AllArgsVal.betaStar_iff_betaVStar {M N : Term} (hM : AllArgsVal M) :
    BetaStar M N ↔ BetaVStar M N := by
  constructor
  · intro h
    induction h with
    | refl x => exact .refl x
    | head hstep _ ih =>
      have hV := hM.betaStep_iff_betaVStep.mp hstep
      exact .head hV (ih (hM.betaStep hstep))
  · exact BetaVStar.toBetaStar

/-! ## Section 2: Plotkin's Call-by-Value CPS Translation (`cpsV`, `psiV`) -/

/-- Plotkin's call-by-value CPS translation `cpsV M` (`⟦M⟧_v`, Plotkin 1975 §6):
- `⟦x⟧_v = λk. k x`
- `⟦λx. M⟧_v = λk. k (λx. ⟦M⟧_v)`
- `⟦M N⟧_v = λk. ⟦M⟧_v (λm. ⟦N⟧_v (λn. m n k))` -/
def cpsV : Term → Term
  | .var n => .lam (.app (.var 0) (.var (n + 1)))
  | .lam M => .lam (.app (.var 0) (.lam (ren (liftRen Nat.succ) (cpsV M))))
  | .app M N =>
    .lam (.app (shift1 (cpsV M))
      (.lam (.app (shift2 (cpsV N))
        (.lam (.app (.app (.var 1) (.var 0)) (.var 2))))))

/-- Plotkin's call-by-value value translation `psiV V` (`Ψ(V)`, Plotkin 1975 §6):
- `Ψ(x) = x`
- `Ψ(λx. M) = λx. ⟦M⟧_v` -/
def psiV : Term → Term
  | .var n => .var n
  | .lam M => .lam (cpsV M)
  | .app M N => cpsV (.app M N)

/-- Every `cpsV M` is an abstraction, hence a value. -/
theorem isVal_cpsV (M : Term) : IsVal (cpsV M) := by
  cases M <;> trivial

/-- Every `psiV V` of a value `V` is a value. -/
theorem isVal_psiV {V : Term} (hV : IsVal V) : IsVal (psiV V) := by
  cases V with
  | var _ => trivial
  | lam _ => trivial
  | app _ _ => exact False.elim hV

/-- Every `cpsV M` satisfies the `AllArgsVal` invariant. -/
theorem allArgsVal_cpsV (M : Term) : AllArgsVal (cpsV M) := by
  induction M with
  | var _ => exact ⟨trivial, trivial, trivial⟩
  | lam M ih => exact ⟨trivial, ih.ren (liftRen Nat.succ), trivial⟩
  | app M N ihM ihN =>
    refine ⟨ihM.ren Nat.succ, ?_, trivial⟩
    refine ⟨ihN.ren (fun n => n + 2), ?_, trivial⟩
    exact ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩

/-- Every `psiV M` satisfies the `AllArgsVal` invariant. -/
theorem allArgsVal_psiV (M : Term) : AllArgsVal (psiV M) := by
  cases M with
  | var _ => trivial
  | lam M => exact allArgsVal_cpsV M
  | app M N => exact allArgsVal_cpsV (.app M N)

/-- For every value `V`, `cpsV V = λk. k (shift1 (psiV V))`. -/
theorem cpsV_eq_of_isVal {V : Term} (hV : IsVal V) :
    cpsV V = .lam (.app (.var 0) (shift1 (psiV V))) := by
  cases V with
  | var _ => rfl
  | lam _ => rfl
  | app _ _ => exact False.elim hV

/-- `cpsV` commutes with variable renaming: `ren ρ (cpsV M) = cpsV (ren ρ M)`. -/
theorem cpsV_ren (ρ : Nat → Nat) (M : Term) : ren ρ (cpsV M) = cpsV (ren ρ M) := by
  induction M generalizing ρ with
  | var _ => rfl
  | lam M ih =>
    simp only [cpsV, ren, liftRen]
    congr 3
    rw [ren_comp, ← ih (liftRen ρ), ren_comp]
    apply ren_ext
    intro n
    cases n <;> rfl
  | app M N ihM ihN =>
    simp only [cpsV, ren, liftRen]
    congr 1
    rw [← shift1_ren, ihM ρ]
    congr 2
    rw [← shift2_ren, ihN ρ]

/-- `psiV` commutes with variable renaming on every term. -/
theorem psiV_ren (ρ : Nat → Nat) (M : Term) : ren ρ (psiV M) = psiV (ren ρ M) := by
  cases M with
  | var _ => rfl
  | lam M => simp only [psiV, ren, cpsV_ren]
  | app M N => exact cpsV_ren ρ (.app M N)

/-- Value-substitution commutation for `cpsV` (Plotkin 1975 Lemma 6.1):
for any value-substitution `σ`, `subst (psiV ∘ σ) (cpsV M) = cpsV (subst σ M)`. -/
theorem cpsV_subst {σ : Nat → Term} (hσ : IsValSubst σ) (M : Term) :
    subst (fun n => psiV (σ n)) (cpsV M) = cpsV (subst σ M) := by
  induction M generalizing σ with
  | var n =>
    simp only [cpsV, subst, liftSubst]
    rw [cpsV_eq_of_isVal (hσ n)]
  | lam M ih =>
    simp only [cpsV, subst, liftSubst]
    congr 3
    have hshift :
        subst (liftSubst (liftSubst (fun n => psiV (σ n)))) (ren (liftRen Nat.succ) (cpsV M)) =
          ren (liftRen Nat.succ) (subst (fun n => psiV (liftSubst σ n)) (cpsV M)) := by
      rw [subst_ren, ren_subst]
      apply subst_ext
      intro n
      cases n with
      | zero => rfl
      | succ k =>
        simp only [liftRen, liftSubst, shift1]
        rw [← psiV_ren, ren_comp, ren_comp]
        apply ren_ext
        intro m
        rfl
    rw [hshift, ih hσ.lift]
  | app M N ihM ihN =>
    simp only [cpsV, subst, ← shift1_subst, ← shift2_subst, ihM hσ, ihN hσ]
    rfl

/-- Value-substitution commutation for `psiV`: if `IsValSubst σ` and `IsVal V`, then
`subst (psiV ∘ σ) (psiV V) = psiV (subst σ V)`. -/
theorem psiV_subst {σ : Nat → Term} (hσ : IsValSubst σ) {V : Term} (hV : IsVal V) :
    subst (fun n => psiV (σ n)) (psiV V) = psiV (subst σ V) := by
  cases V with
  | var _ => rfl
  | lam M =>
    change Term.lam (subst (liftSubst (fun n => psiV (σ n))) (cpsV M)) =
      Term.lam (cpsV (subst (liftSubst σ) M))
    congr 1
    have hEq : liftSubst (fun n => psiV (σ n)) = (fun n => psiV (liftSubst σ n)) := by
      funext n
      cases n with
      | zero => rfl
      | succ k => exact psiV_ren Nat.succ (σ k)
    rw [hEq, cpsV_subst hσ.lift M]
  | app _ _ => exact False.elim hV

/-- Single value-substitution commutation for `cpsV`: for any value `V`,
`subst0 (psiV V) (cpsV M) = cpsV (subst0 V M)`. -/
theorem cpsV_subst0 {V : Term} (hV : IsVal V) (M : Term) :
    subst0 (psiV V) (cpsV M) = cpsV (subst0 V M) := by
  unfold subst0
  have hEq : consSubst (psiV V) = (fun n => psiV (consSubst V n)) := by
    funext n
    cases n <;> rfl
  rw [hEq]
  exact cpsV_subst (isValSubst_cons hV) M

/-- Single value-substitution commutation for `psiV`: for values `V, W`,
`subst0 (psiV V) (psiV W) = psiV (subst0 V W)`. -/
theorem psiV_subst0 {V W : Term} (hV : IsVal V) (hW : IsVal W) :
    subst0 (psiV V) (psiV W) = psiV (subst0 V W) := by
  unfold subst0
  have hEq : consSubst (psiV V) = (fun n => psiV (consSubst V n)) := by
    funext n
    cases n <;> rfl
  rw [hEq]
  exact psiV_subst (isValSubst_cons hV) hW

/-- `cpsV` preserves scopedness `ClosedAt k`. -/
theorem closedAt_cpsV {k : Nat} {M : Term} (hc : ClosedAt k M) : ClosedAt k (cpsV M) := by
  induction M generalizing k with
  | var _ =>
    exact ⟨Nat.zero_lt_succ k, Nat.succ_lt_succ hc⟩
  | lam M ih =>
    refine ⟨Nat.zero_lt_succ k, ?_⟩
    exact (ih hc).ren (fun j hj => by
      cases j with
      | zero => exact Nat.zero_lt_succ (k + 1)
      | succ _ => exact Nat.succ_lt_succ hj)
  | app M N ihM ihN =>
    refine ⟨(ihM hc.1).ren (fun _ hj => Nat.succ_lt_succ hj), ?_⟩
    refine ⟨(ihN hc.2).ren (fun _ hj => Nat.succ_lt_succ (Nat.succ_lt_succ hj)), ?_⟩
    exact ⟨⟨Nat.succ_lt_succ (Nat.zero_lt_succ (k + 1)), Nat.zero_lt_succ (k + 2)⟩,
      Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ k))⟩

/-- `psiV` preserves scopedness `ClosedAt k`. -/
theorem closedAt_psiV {k : Nat} {M : Term} (hc : ClosedAt k M) : ClosedAt k (psiV M) := by
  cases M with
  | var _ => exact hc
  | lam _ => exact closedAt_cpsV hc
  | app _ _ => exact closedAt_cpsV hc

/-! ## Section 3: Plotkin's CBV Administrative-Reduction Colon Translation (`colonV`) -/

/-- Plotkin's call-by-value administrative-reduction colon translation `colonV M K` (`M : K`,
Plotkin 1975 §6):
- For values `V`: `colonV V K = K (psiV V)`.
- For applications `V N` with value `V`:
  `colonV (V N) K = colonV N (λn. (shift1 (psiV V)) n (shift1 K))`.
- For applications `P N` with non-value `P`:
  `colonV (P N) K = colonV P (λm. (shift1 (cpsV N)) (λn. m n (shift2 K)))`. -/
def colonV : Term → Term → Term
  | .var n, K => .app K (.var n)
  | .lam M, K => .app K (.lam (cpsV M))
  | .app (.var n) N, K =>
    colonV N (.lam (.app (.app (shift1 (.var n)) (.var 0)) (shift1 K)))
  | .app (.lam M) N, K =>
    colonV N (.lam (.app (.app (shift1 (.lam (cpsV M))) (.var 0)) (shift1 K)))
  | .app (.app P Q) N, K =>
    colonV (.app P Q)
      (.lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K)))))

/-- For every value `V`, `colonV V K = app K (psiV V)`. -/
theorem colonV_eq_of_isVal {V : Term} (hV : IsVal V) (K : Term) :
    colonV V K = .app K (psiV V) := by
  cases V with
  | var _ => rfl
  | lam _ => rfl
  | app _ _ => exact False.elim hV

/-- For every value `V`, `colonV (.app V N) K = colonV N (λn. (shift1 (psiV V)) n (shift1 K))`. -/
theorem colonV_app_of_isVal {V : Term} (hV : IsVal V) (N K : Term) :
    colonV (.app V N) K =
      colonV N (.lam (.app (.app (shift1 (psiV V)) (.var 0)) (shift1 K))) := by
  cases V with
  | var _ => rfl
  | lam _ => rfl
  | app _ _ => exact False.elim hV

/-- `colonV` preserves `AllArgsVal` whenever `K` is a value satisfying `AllArgsVal`. -/
theorem allArgsVal_colonV_of_isVal (M : Term) {K : Term} (hK : AllArgsVal K) (hKVal : IsVal K) :
    AllArgsVal (colonV M K) := by
  induction M generalizing K with
  | var _ => exact ⟨hK, trivial, trivial⟩
  | lam M => exact ⟨hK, allArgsVal_cpsV M, trivial⟩
  | app P N ihP ihN =>
    cases P with
    | var n =>
      apply ihN
      · exact ⟨⟨trivial, trivial, trivial⟩, hK.ren Nat.succ, hKVal.ren Nat.succ⟩
      · trivial
    | lam M =>
      apply ihN
      · exact ⟨⟨(allArgsVal_cpsV M).ren (liftRen Nat.succ), trivial, trivial⟩,
          hK.ren Nat.succ, hKVal.ren Nat.succ⟩
      · trivial
    | app P₁ P₂ =>
      apply ihP
      · refine ⟨(allArgsVal_cpsV N).ren Nat.succ, ?_, trivial⟩
        exact ⟨⟨trivial, trivial, trivial⟩, hK.ren (fun n => n + 2), hKVal.ren (fun n => n + 2)⟩
      · trivial

/-- `colonV` commutes with variable renaming. -/
theorem colonV_ren (ρ : Nat → Nat) (M K : Term) :
    ren ρ (colonV M K) = colonV (ren ρ M) (ren ρ K) := by
  induction M generalizing ρ K with
  | var _ => rfl
  | lam M _ => simp only [colonV, ren, cpsV_ren]
  | app P N ihP ihN =>
    cases P with
    | var n =>
      simp only [colonV, ren]
      rw [ihN ρ]
      congr 1
      change Term.lam (Term.app (Term.app (ren (liftRen ρ) (shift1 (.var n))) (.var 0))
          (ren (liftRen ρ) (shift1 K))) =
        Term.lam (Term.app (Term.app (shift1 (.var (ρ n))) (.var 0)) (shift1 (ren ρ K)))
      rw [← shift1_ren, ← shift1_ren]
      rfl
    | lam M =>
      simp only [colonV, ren]
      rw [ihN ρ]
      congr 1
      change Term.lam (Term.app (Term.app (ren (liftRen ρ) (shift1 (.lam (cpsV M)))) (.var 0))
          (ren (liftRen ρ) (shift1 K))) =
        Term.lam (Term.app (Term.app (shift1 (.lam (cpsV (ren (liftRen ρ) M)))) (.var 0))
          (shift1 (ren ρ K)))
      rw [← shift1_ren, ← shift1_ren]
      simp only [ren, cpsV_ren]
    | app P₁ P₂ =>
      simp only [colonV, ren]
      rw [ihP ρ]
      congr 1
      change Term.lam (Term.app (ren (liftRen ρ) (shift1 (cpsV N)))
          (Term.lam (Term.app (Term.app (.var 1) (.var 0))
            (ren (liftRen (liftRen ρ)) (shift2 K))))) =
        Term.lam (Term.app (shift1 (cpsV (ren ρ N)))
          (Term.lam (Term.app (Term.app (.var 1) (.var 0)) (shift2 (ren ρ K)))))
      rw [← shift1_ren, ← shift2_ren, cpsV_ren]

/-- Value-substitution commutation for `colonV` (Plotkin 1975 Lemma 6.2):
for any value-substitution `σ`,
`subst (psiV ∘ σ) (colonV M K) = colonV (subst σ M) (subst (psiV ∘ σ) K)`. -/
theorem colonV_subst {σ : Nat → Term} (hσ : IsValSubst σ) (M K : Term) :
    subst (fun n => psiV (σ n)) (colonV M K) =
      colonV (subst σ M) (subst (fun n => psiV (σ n)) K) := by
  induction M generalizing σ K with
  | var n =>
    simp only [colonV, subst]
    rw [colonV_eq_of_isVal (hσ n)]
  | lam M _ =>
    change Term.app (subst (fun n => psiV (σ n)) K)
        (Term.lam (subst (liftSubst (fun n => psiV (σ n))) (cpsV M))) =
      Term.app (subst (fun n => psiV (σ n)) K)
        (Term.lam (cpsV (subst (liftSubst σ) M)))
    congr 2
    have hEq : liftSubst (fun n => psiV (σ n)) = (fun n => psiV (liftSubst σ n)) := by
      funext n
      cases n with
      | zero => rfl
      | succ k => exact psiV_ren Nat.succ (σ k)
    rw [hEq, cpsV_subst hσ.lift M]
  | app P N ihP ihN =>
    cases P with
    | var n =>
      simp only [colonV, subst]
      rw [ihN hσ, colonV_app_of_isVal (hσ n)]
      congr 1
      simp only [subst, ← shift1_subst]
      rfl
    | lam M =>
      change subst (fun n => psiV (σ n))
          (colonV N (.lam (.app (.app (shift1 (.lam (cpsV M))) (.var 0)) (shift1 K)))) =
        colonV (subst σ N)
          (.lam (.app (.app (shift1 (.lam (cpsV (subst (liftSubst σ) M)))) (.var 0))
            (shift1 (subst (fun n => psiV (σ n)) K))))
      rw [ihN hσ]
      congr 1
      change Term.lam
          (Term.app
            (Term.app (subst (liftSubst (fun n => psiV (σ n))) (shift1 (Term.lam (cpsV M))))
              (Term.var 0))
            (subst (liftSubst (fun n => psiV (σ n))) (shift1 K))) =
        Term.lam
          (Term.app
            (Term.app (shift1 (Term.lam (cpsV (subst (liftSubst σ) M)))) (Term.var 0))
            (shift1 (subst (fun n => psiV (σ n)) K)))
      rw [← shift1_subst, ← shift1_subst]
      congr 4
      change Term.lam (subst (liftSubst (fun n => psiV (σ n))) (cpsV M)) =
        Term.lam (cpsV (subst (liftSubst σ) M))
      congr 1
      have hEq : liftSubst (fun n => psiV (σ n)) = (fun n => psiV (liftSubst σ n)) := by
        funext n
        cases n with
        | zero => rfl
        | succ k => exact psiV_ren Nat.succ (σ k)
      rw [hEq, cpsV_subst hσ.lift M]
    | app P₁ P₂ =>
      change subst (fun n => psiV (σ n))
          (colonV (.app P₁ P₂)
            (.lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K)))))) =
        colonV (subst σ (.app P₁ P₂))
          (.lam (.app (shift1 (cpsV (subst σ N)))
            (.lam (.app (.app (.var 1) (.var 0)) (shift2 (subst (fun n => psiV (σ n)) K))))))
      rw [ihP hσ]
      congr 1
      change Term.lam
          (Term.app (subst (liftSubst (fun n => psiV (σ n))) (shift1 (cpsV N)))
            (Term.lam (Term.app (Term.app (.var 1) (.var 0))
              (subst (liftSubst (liftSubst (fun n => psiV (σ n)))) (shift2 K))))) =
        Term.lam
          (Term.app (shift1 (cpsV (subst σ N)))
            (Term.lam (Term.app (Term.app (.var 1) (.var 0))
              (shift2 (subst (fun n => psiV (σ n)) K)))))
      rw [← shift1_subst, ← shift2_subst, cpsV_subst hσ N]

/-- Single value-substitution commutation for `colonV`. -/
theorem colonV_subst0 {V : Term} (hV : IsVal V) (M K : Term) :
    subst0 (psiV V) (colonV M K) = colonV (subst0 V M) (subst0 (psiV V) K) := by
  unfold subst0
  have hEq : consSubst (psiV V) = (fun n => psiV (consSubst V n)) := by
    funext n
    cases n <;> rfl
  rw [hEq]
  exact colonV_subst (isValSubst_cons hV) M K

/-- Administrative bridge under deterministic weak CBV (`EvalVStar`):
for every term `M` and every value continuation `K`, `app (cpsV M) K ↦*_evalV colonV M K`. -/
theorem cpsV_app_to_colonV_evalV (M : Term) {K : Term} (hK : IsVal K) :
    EvalVStar (.app (cpsV M) K) (colonV M K) := by
  induction M generalizing K with
  | var n =>
    have hstep : EvalVStep (.app (cpsV (.var n)) K) (.app K (.var n)) := by
      simpa [cpsV, subst0, subst, consSubst] using
        EvalVStep.betaV (.app (.var 0) (.var (n + 1))) K hK
    exact .single hstep
  | lam M _ =>
    have hstep : EvalVStep (.app (cpsV (.lam M)) K) (.app K (.lam (cpsV M))) := by
      have heq : subst0 K (.app (.var 0) (.lam (ren (liftRen Nat.succ) (cpsV M)))) =
          .app K (.lam (cpsV M)) := by
        simp only [subst0, subst, consSubst]
        congr 2
        exact subst_liftSubst_consSubst_liftRen_succ K (cpsV M)
      rw [← heq]
      exact EvalVStep.betaV _ K hK
    exact .single hstep
  | app P N ihP ihN =>
    let K_N : Term :=
      .lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K))))
    have hstep : EvalVStep (.app (cpsV (.app P N)) K) (.app (cpsV P) K_N) := by
      have heq :
          subst0 K
            (.app (shift1 (cpsV P))
              (.lam (.app (shift2 (cpsV N))
                (.lam (.app (.app (.var 1) (.var 0)) (.var 2)))))) =
            .app (cpsV P) K_N := by
        simp only [K_N, subst0_app, subst0_shift1]
        congr 1
        simp only [subst0_lam, subst, liftSubst, consSubst,
          subst_liftSubst_consSubst_shift2, shift1_shift1]
        rfl
      rw [← heq]
      exact EvalVStep.betaV _ K hK
    have htoP : EvalVStar (.app (cpsV (.app P N)) K) (colonV P K_N) :=
      .head hstep (ihP (isVal_lam _))
    cases P with
    | app P₁ P₂ => exact htoP
    | var n =>
      let innerK : Term := .lam (.app (.app (shift1 (.var n)) (.var 0)) (shift1 K))
      have hKstep : EvalVStep (colonV (.var n) K_N) (.app (cpsV N) innerK) := by
        have heq :
            subst0 (.var n)
              (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K)))) =
              .app (cpsV N) innerK := by
          simp only [innerK, subst0_app, subst0_shift1]
          congr 1
          simp only [subst0_lam, subst, liftSubst, consSubst, subst_liftSubst_consSubst_shift2]
        rw [← heq]
        exact EvalVStep.betaV _ (.var n) (isVal_var n)
      exact (htoP.tail hKstep).trans (ihN (isVal_lam _))
    | lam M =>
      let fnVal : Term := .lam (cpsV M)
      let innerK : Term := .lam (.app (.app (shift1 fnVal) (.var 0)) (shift1 K))
      have hKstep : EvalVStep (colonV (.lam M) K_N) (.app (cpsV N) innerK) := by
        have heq :
            subst0 fnVal
              (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K)))) =
              .app (cpsV N) innerK := by
          simp only [innerK, subst0_app, subst0_shift1]
          congr 1
          simp only [subst0_lam, subst, liftSubst, consSubst, subst_liftSubst_consSubst_shift2]
        rw [← heq]
        exact EvalVStep.betaV _ fnVal (isVal_lam _)
      exact (htoP.tail hKstep).trans (ihN (isVal_lam _))

/-- Administrative bridge under deterministic weak CBN (`EvalNStar`):
for every term `M` and arbitrary continuation `K`, `app (cpsV M) K ↦*_evalN colonV M K`. -/
theorem cpsV_app_to_colonV_evalN (M K : Term) :
    EvalNStar (.app (cpsV M) K) (colonV M K) := by
  induction M generalizing K with
  | var n =>
    have hstep : EvalNStep (.app (cpsV (.var n)) K) (.app K (.var n)) := by
      simpa [cpsV, subst0, subst, consSubst] using
        EvalNStep.betaN (.app (.var 0) (.var (n + 1))) K
    exact .single hstep
  | lam M _ =>
    have hstep : EvalNStep (.app (cpsV (.lam M)) K) (.app K (.lam (cpsV M))) := by
      have heq : subst0 K (.app (.var 0) (.lam (ren (liftRen Nat.succ) (cpsV M)))) =
          .app K (.lam (cpsV M)) := by
        simp only [subst0, subst, consSubst]
        congr 2
        exact subst_liftSubst_consSubst_liftRen_succ K (cpsV M)
      rw [← heq]
      exact EvalNStep.betaN _ K
    exact .single hstep
  | app P N ihP ihN =>
    let K_N : Term :=
      .lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K))))
    have hstep : EvalNStep (.app (cpsV (.app P N)) K) (.app (cpsV P) K_N) := by
      have heq :
          subst0 K
            (.app (shift1 (cpsV P))
              (.lam (.app (shift2 (cpsV N))
                (.lam (.app (.app (.var 1) (.var 0)) (.var 2)))))) =
            .app (cpsV P) K_N := by
        simp only [K_N, subst0_app, subst0_shift1]
        congr 1
        simp only [subst0_lam, subst, liftSubst, consSubst,
          subst_liftSubst_consSubst_shift2, shift1_shift1]
        rfl
      rw [← heq]
      exact EvalNStep.betaN _ K
    have htoP : EvalNStar (.app (cpsV (.app P N)) K) (colonV P K_N) :=
      .head hstep (ihP K_N)
    cases P with
    | app P₁ P₂ => exact htoP
    | var n =>
      let innerK : Term := .lam (.app (.app (shift1 (.var n)) (.var 0)) (shift1 K))
      have hKstep : EvalNStep (colonV (.var n) K_N) (.app (cpsV N) innerK) := by
        have heq :
            subst0 (.var n)
              (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K)))) =
              .app (cpsV N) innerK := by
          simp only [innerK, subst0_app, subst0_shift1]
          congr 1
          simp only [subst0_lam, subst, liftSubst, consSubst, subst_liftSubst_consSubst_shift2]
        rw [← heq]
        exact EvalNStep.betaN _ (.var n)
      exact (htoP.tail hKstep).trans (ihN innerK)
    | lam M =>
      let fnVal : Term := .lam (cpsV M)
      let innerK : Term := .lam (.app (.app (shift1 fnVal) (.var 0)) (shift1 K))
      have hKstep : EvalNStep (colonV (.lam M) K_N) (.app (cpsV N) innerK) := by
        have heq :
            subst0 fnVal
              (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K)))) =
              .app (cpsV N) innerK := by
          simp only [innerK, subst0_app, subst0_shift1]
          congr 1
          simp only [subst0_lam, subst, liftSubst, consSubst, subst_liftSubst_consSubst_shift2]
        rw [← heq]
        exact EvalNStep.betaN _ fnVal
      exact (htoP.tail hKstep).trans (ihN innerK)

/-- Administrative bridge under full `λ_v` (`BetaVStar`) for any value continuation `K`. -/
theorem cpsV_app_to_colonV_betaV (M : Term) {K : Term} (hK : IsVal K) :
    BetaVStar (.app (cpsV M) K) (colonV M K) :=
  (cpsV_app_to_colonV_evalV M hK).toBetaVStar

/-- Administrative bridge under full `λ_β` (`BetaStar`) for any continuation `K`. -/
theorem cpsV_app_to_colonV_beta (M K : Term) :
    BetaStar (.app (cpsV M) K) (colonV M K) :=
  (cpsV_app_to_colonV_evalN M K).toBetaStar

/-- Administrative reduction inside the outer continuation binder (without `η`):
every `cpsV M` reduces under `BetaVStar` to `λk. colonV (shift1 M) (var 0)`. -/
theorem cpsV_to_lam_colonV_betaV (M : Term) :
    BetaVStar (cpsV M) (.lam (colonV (shift1 M) (.var 0))) := by
  cases M with
  | var _ => exact .refl _
  | lam M =>
    have heq : colonV (shift1 (.lam M)) (.var 0) =
        .app (.var 0) (.lam (ren (liftRen Nat.succ) (cpsV M))) := by
      simp only [shift1, ren, colonV, cpsV_ren]
    rw [heq]
    exact .refl _
  | app P N =>
    apply BetaVStar.lam
    let K_N : Term :=
      .lam (.app (shift1 (cpsV (shift1 N))) (.lam (.app (.app (.var 1) (.var 0)) (shift2 (.var 0)))))
    have hbodyEq :
        Term.app (shift1 (cpsV P))
          (.lam (.app (shift2 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (.var 2))))) =
          Term.app (cpsV (shift1 P)) K_N := by
      simp only [K_N, shift1, shift2, cpsV_ren, ren_comp]
      rfl
    rw [hbodyEq]
    have htoP : BetaVStar (.app (cpsV (shift1 P)) K_N) (colonV (shift1 P) K_N) :=
      cpsV_app_to_colonV_betaV (shift1 P) (isVal_lam _)
    cases P with
    | app P₁ P₂ => exact htoP
    | var n =>
      let innerK : Term := .lam (.app (.app (shift1 (.var (n + 1))) (.var 0)) (shift1 (.var 0)))
      have hKstep : BetaVStep (colonV (shift1 (.var n)) K_N) (.app (cpsV (shift1 N)) innerK) := by
        have heq :
            subst0 (.var (n + 1))
              (.app (shift1 (cpsV (shift1 N)))
                (.lam (.app (.app (.var 1) (.var 0)) (shift2 (.var 0))))) =
              .app (cpsV (shift1 N)) innerK := by
          simp only [innerK, subst0_app, subst0_shift1]
          rfl
        rw [← heq]
        exact BetaVStep.betaV _ (.var (n + 1)) (isVal_var _)
      exact (htoP.tail hKstep).trans (cpsV_app_to_colonV_betaV (shift1 N) (isVal_lam _))
    | lam M =>
      let fnVal : Term := .lam (cpsV (ren (liftRen Nat.succ) M))
      let innerK : Term := .lam (.app (.app (shift1 fnVal) (.var 0)) (shift1 (.var 0)))
      have hKstep : BetaVStep (colonV (shift1 (.lam M)) K_N) (.app (cpsV (shift1 N)) innerK) := by
        have heq :
            subst0 fnVal
              (.app (shift1 (cpsV (shift1 N)))
                (.lam (.app (.app (.var 1) (.var 0)) (shift2 (.var 0))))) =
              .app (cpsV (shift1 N)) innerK := by
          simp only [innerK, subst0_app, subst0_shift1]
          rfl
        rw [← heq]
        exact BetaVStep.betaV _ fnVal (isVal_lam _)
      exact (htoP.tail hKstep).trans (cpsV_app_to_colonV_betaV (shift1 N) (isVal_lam _))

/-- Helper: contracting a `β_v`-redex `(λ. body) V` inside `colonV` under `EvalVStar`. -/
theorem colonV_betaV_redex_evalV (body : Term) {V K : Term} (hV : IsVal V) (hK : IsVal K) :
    EvalVStar (colonV (.app (.lam body) V) K) (colonV (subst0 V body) K) := by
  let fnVal : Term := .lam (cpsV body)
  let innerK : Term := .lam (.app (.app (shift1 fnVal) (.var 0)) (shift1 K))
  have h1 : colonV (.app (.lam body) V) K = .app innerK (psiV V) := by
    rw [colonV_app_of_isVal (isVal_lam body), colonV_eq_of_isVal hV]
    rfl
  rw [h1]
  have h2 : EvalVStep (.app innerK (psiV V)) (.app (.app fnVal (psiV V)) K) := by
    have heq : subst0 (psiV V) (.app (.app (shift1 fnVal) (.var 0)) (shift1 K)) =
        .app (.app fnVal (psiV V)) K := by
      simp only [subst0_app, subst0_shift1]
      rfl
    rw [← heq]
    exact EvalVStep.betaV _ (psiV V) (isVal_psiV hV)
  have h3 : EvalVStep (.app (.app fnVal (psiV V)) K) (.app (cpsV (subst0 V body)) K) := by
    rw [← cpsV_subst0 hV body]
    exact .appL (.betaV (cpsV body) (psiV V) (isVal_psiV hV))
  exact (ReflTrans.head h2 (.single h3)).trans (cpsV_app_to_colonV_evalV (subst0 V body) hK)

/-- Helper: contracting a `β_v`-redex `(λ. body) V` inside `colonV` under `EvalNStar`. -/
theorem colonV_betaV_redex_evalN (body : Term) {V : Term} (hV : IsVal V) (K : Term) :
    EvalNStar (colonV (.app (.lam body) V) K) (colonV (subst0 V body) K) := by
  let fnVal : Term := .lam (cpsV body)
  let innerK : Term := .lam (.app (.app (shift1 fnVal) (.var 0)) (shift1 K))
  have h1 : colonV (.app (.lam body) V) K = .app innerK (psiV V) := by
    rw [colonV_app_of_isVal (isVal_lam body), colonV_eq_of_isVal hV]
    rfl
  rw [h1]
  have h2 : EvalNStep (.app innerK (psiV V)) (.app (.app fnVal (psiV V)) K) := by
    have heq : subst0 (psiV V) (.app (.app (shift1 fnVal) (.var 0)) (shift1 K)) =
        .app (.app fnVal (psiV V)) K := by
      simp only [subst0_app, subst0_shift1]
      rfl
    rw [← heq]
    exact EvalNStep.betaN _ (psiV V)
  have h3 : EvalNStep (.app (.app fnVal (psiV V)) K) (.app (cpsV (subst0 V body)) K) := by
    rw [← cpsV_subst0 hV body]
    exact .appL (.betaN (cpsV body) (psiV V))
  exact (ReflTrans.head h2 (.single h3)).trans (cpsV_app_to_colonV_evalN (subst0 V body) K)

/-- Helper: administrative transition from `colonV V K_N` (where `V` has just become a value) to
`colonV (.app V N) K` under `EvalVStar`. -/
theorem colonV_val_app_admin_evalV {V : Term} (hV : IsVal V) (N K : Term) :
    EvalVStar
      (colonV V (.lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K))))))
      (colonV (.app V N) K) := by
  rw [colonV_eq_of_isVal hV, colonV_app_of_isVal hV]
  let innerK : Term := .lam (.app (.app (shift1 (psiV V)) (.var 0)) (shift1 K))
  have hstep :
      EvalVStep
        (.app (.lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K)))))
          (psiV V))
        (.app (cpsV N) innerK) := by
    have heq :
        subst0 (psiV V)
          (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K)))) =
          .app (cpsV N) innerK := by
      simp only [innerK, subst0_app, subst0_shift1]
      congr 1
      simp only [subst0_lam, subst, liftSubst, consSubst, subst_liftSubst_consSubst_shift2]
    rw [← heq]
    exact EvalVStep.betaV _ (psiV V) (isVal_psiV hV)
  exact .head hstep (cpsV_app_to_colonV_evalV N (isVal_lam _))

/-- Same administrative transition under `EvalNStar`. -/
theorem colonV_val_app_admin_evalN {V : Term} (hV : IsVal V) (N K : Term) :
    EvalNStar
      (colonV V (.lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K))))))
      (colonV (.app V N) K) := by
  rw [colonV_eq_of_isVal hV, colonV_app_of_isVal hV]
  let innerK : Term := .lam (.app (.app (shift1 (psiV V)) (.var 0)) (shift1 K))
  have hstep :
      EvalNStep
        (.app (.lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K)))))
          (psiV V))
        (.app (cpsV N) innerK) := by
    have heq :
        subst0 (psiV V)
          (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K)))) =
          .app (cpsV N) innerK := by
      simp only [innerK, subst0_app, subst0_shift1]
      congr 1
      simp only [subst0_lam, subst, liftSubst, consSubst, subst_liftSubst_consSubst_shift2]
    rw [← heq]
    exact EvalNStep.betaN _ (psiV V)
  exact .head hstep (cpsV_app_to_colonV_evalN N innerK)

/-- **One-Step CBV Colon Simulation under `EvalVStar` (Plotkin 1975 Lemma 6.4):**
Every weak CBV step `EvalVStep M M'` simulates in `EvalVStar` via `colonV M K ↦*_evalV colonV M' K`. -/
theorem colonV_sim_evalVStep_evalV {M M' : Term} (h : EvalVStep M M')
    {K : Term} (hK : IsVal K) :
    EvalVStar (colonV M K) (colonV M' K) := by
  induction h generalizing K with
  | betaV body V hV =>
    exact colonV_betaV_redex_evalV body hV hK
  | @appL P P' N hP ih =>
    cases P with
    | var _ => exact False.elim (hP.not_of_isVal (isVal_var _))
    | lam _ => exact False.elim (hP.not_of_isVal (isVal_lam _))
    | app P₁ P₂ =>
      let K_N : Term :=
        .lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K))))
      have h1 : EvalVStar (colonV (.app P₁ P₂) K_N) (colonV P' K_N) := ih (isVal_lam _)
      cases P' with
      | app P₁' P₂' => exact h1
      | var n => exact h1.trans (colonV_val_app_admin_evalV (isVal_var n) N K)
      | lam body => exact h1.trans (colonV_val_app_admin_evalV (isVal_lam body) N K)
  | @appR V N N' hV _ ih =>
    rw [colonV_app_of_isVal hV, colonV_app_of_isVal hV]
    exact ih (isVal_lam _)

/-- **One-Step CBV Colon Simulation under `EvalNStar` (Plotkin 1975 Lemma 6.4):**
Every weak CBV step `EvalVStep M M'` simulates in `EvalNStar` via `colonV M K ↦*_evalN colonV M' K`. -/
theorem colonV_sim_evalVStep_evalN {M M' : Term} (h : EvalVStep M M') (K : Term) :
    EvalNStar (colonV M K) (colonV M' K) := by
  induction h generalizing K with
  | betaV body V hV =>
    exact colonV_betaV_redex_evalN body hV K
  | @appL P P' N hP ih =>
    cases P with
    | var _ => exact False.elim (hP.not_of_isVal (isVal_var _))
    | lam _ => exact False.elim (hP.not_of_isVal (isVal_lam _))
    | app P₁ P₂ =>
      let K_N : Term :=
        .lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K))))
      have h1 : EvalNStar (colonV (.app P₁ P₂) K_N) (colonV P' K_N) := ih K_N
      cases P' with
      | app P₁' P₂' => exact h1
      | var n => exact h1.trans (colonV_val_app_admin_evalN (isVal_var n) N K)
      | lam body => exact h1.trans (colonV_val_app_admin_evalN (isVal_lam body) N K)
  | @appR V N N' hV _ ih =>
    rw [colonV_app_of_isVal hV, colonV_app_of_isVal hV]
    exact ih _

/-- Multi-step weak CBV colon simulation under `EvalVStar`. -/
theorem colonV_sim_evalVStar_evalV {M M' : Term} (h : EvalVStar M M')
    {K : Term} (hK : IsVal K) :
    EvalVStar (colonV M K) (colonV M' K) := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact (colonV_sim_evalVStep_evalV hstep hK).trans ih

/-- Multi-step weak CBV colon simulation under `EvalNStar`. -/
theorem colonV_sim_evalVStar_evalN {M M' : Term} (h : EvalVStar M M') (K : Term) :
    EvalNStar (colonV M K) (colonV M' K) := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact (colonV_sim_evalVStep_evalN hstep K).trans ih

/-- Congruence of `colonV M` in its continuation argument `K` under `BetaVConv`. -/
theorem colonV_congr_K_betaVConv (M : Term) {K₁ K₂ : Term} (hK : BetaVConv K₁ K₂) :
    BetaVConv (colonV M K₁) (colonV M K₂) := by
  induction M generalizing K₁ K₂ with
  | var _ => exact hK.appL
  | lam _ => exact hK.appL
  | app P N ihP ihN =>
    cases P with
    | var _ => exact ihN ((betaVConv_ren hK Nat.succ).appR.lam)
    | lam _ => exact ihN ((betaVConv_ren hK Nat.succ).appR.lam)
    | app _ _ => exact ihP (((betaVConv_ren hK (fun n => n + 2)).appR.lam).appR.lam)

/-- Helper: lifting `colonV` conversion across all renamings to `cpsV` conversion via
`cpsV_to_lam_colonV_betaV`. -/
theorem cpsV_betaVConv_of_colonV {M M' : Term}
    (h : ∀ (ρ : Nat → Nat) (K : Term), IsVal K →
      BetaVConv (colonV (ren ρ M) K) (colonV (ren ρ M') K)) (ρ : Nat → Nat) :
    BetaVConv (cpsV (ren ρ M)) (cpsV (ren ρ M')) := by
  have h1 : BetaVConv (cpsV (ren ρ M)) (.lam (colonV (shift1 (ren ρ M)) (.var 0))) :=
    (cpsV_to_lam_colonV_betaV (ren ρ M)).toEquivClos
  have h2 : BetaVConv (cpsV (ren ρ M')) (.lam (colonV (shift1 (ren ρ M')) (.var 0))) :=
    (cpsV_to_lam_colonV_betaV (ren ρ M')).toEquivClos
  have h3 : BetaVConv (colonV (shift1 (ren ρ M)) (.var 0)) (colonV (shift1 (ren ρ M')) (.var 0)) := by
    simp only [shift1, ren_comp]
    exact h (Nat.succ ∘ ρ) (.var 0) (isVal_var 0)
  exact h1.trans ((h3.lam).trans h2.symm)

/-- **One-Step Full `λ_v` Colon & Value Simulation (Plotkin 1975 Theorem 6.1 helper):**
Every full `BetaVStep M M'` induces `BetaVConv (colonV (ren ρ M) K) (colonV (ren ρ M') K)` for
all renamings `ρ` and value continuations `K`, and `BetaVConv (psiV (ren ρ M)) (psiV (ren ρ M'))`
when `M` is a value. -/
theorem colonV_and_psiV_sim_betaVStep {M M' : Term} (h : BetaVStep M M') :
    (∀ (ρ : Nat → Nat) (K : Term), IsVal K →
      BetaVConv (colonV (ren ρ M) K) (colonV (ren ρ M') K)) ∧
    (IsVal M → ∀ (ρ : Nat → Nat), BetaVConv (psiV (ren ρ M)) (psiV (ren ρ M'))) := by
  induction h with
  | betaV body V hV =>
    refine ⟨fun ρ K hK => ?_, fun hVal => False.elim hVal⟩
    simp only [ren, ren_subst0]
    exact (colonV_betaV_redex_evalV (ren (liftRen ρ) body) (hV.ren ρ) hK).toBetaVStar.toEquivClos
  | @lam body body' _ ih =>
    have hcps : ∀ ρ, BetaVConv (cpsV (ren ρ body)) (cpsV (ren ρ body')) :=
      cpsV_betaVConv_of_colonV ih.1
    refine ⟨fun ρ K _ => ?_, fun _ ρ => ?_⟩
    · simp only [ren, colonV]
      exact (hcps (liftRen ρ)).lam.appR
    · simp only [ren, psiV]
      exact (hcps (liftRen ρ)).lam
  | @appL P P' N hP ih =>
    refine ⟨fun ρ K hK => ?_, fun hVal => False.elim hVal⟩
    cases P with
    | var _ => cases hP
    | lam body =>
      cases hP with
      | lam hbody =>
        have hpsi : BetaVConv (psiV (ren ρ (.lam body))) (psiV (ren ρ (.lam _))) :=
          ih.2 (isVal_lam body) ρ
        simp only [ren]
        rw [colonV_app_of_isVal (isVal_lam _), colonV_app_of_isVal (isVal_lam _)]
        apply colonV_congr_K_betaVConv
        exact ((betaVConv_ren hpsi Nat.succ).appL.appL).lam
    | app P₁ P₂ =>
      let K_N : Term :=
        .lam (.app (shift1 (cpsV (ren ρ N))) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K))))
      have h1 : BetaVConv (colonV (ren ρ (.app P₁ P₂)) K_N) (colonV (ren ρ P') K_N) :=
        ih.1 ρ K_N (isVal_lam _)
      cases P' with
      | app P₁' P₂' => exact h1
      | var n =>
        exact h1.trans (colonV_val_app_admin_evalV (isVal_var (ρ n)) (ren ρ N) K).toBetaVStar.toEquivClos
      | lam body =>
        exact h1.trans (colonV_val_app_admin_evalV (isVal_lam _) (ren ρ N) K).toBetaVStar.toEquivClos
  | @appR P N N' _ ih =>
    refine ⟨fun ρ K hK => ?_, fun hVal => False.elim hVal⟩
    cases P with
    | var n =>
      simp only [ren]
      rw [colonV_app_of_isVal (isVal_var _), colonV_app_of_isVal (isVal_var _)]
      exact ih.1 ρ _ (isVal_lam _)
    | lam body =>
      simp only [ren]
      rw [colonV_app_of_isVal (isVal_lam _), colonV_app_of_isVal (isVal_lam _)]
      exact ih.1 ρ _ (isVal_lam _)
    | app P₁ P₂ =>
      have hcps : BetaVConv (cpsV (ren ρ N)) (cpsV (ren ρ N')) :=
        cpsV_betaVConv_of_colonV ih.1 ρ
      simp only [ren, colonV]
      apply colonV_congr_K_betaVConv
      exact ((betaVConv_ren hcps Nat.succ).appL).lam

/-- **One-Step CBV CPS Conversion Simulation (`BetaVStep → BetaVConv`):**
Every full `λ_v`-step `BetaVStep M M'` is simulated by `BetaVConv (cpsV M) (cpsV M')`. -/
theorem cpsV_sim_betaVStep_betaVConv {M M' : Term} (h : BetaVStep M M') :
    BetaVConv (cpsV M) (cpsV M') := by
  have h0 := cpsV_betaVConv_of_colonV (colonV_and_psiV_sim_betaVStep h).1 id
  simpa [ren_id] using h0

/-- **One-Step CBV CPS Conversion Simulation (`BetaVStep → BetaConv`):**
Every full `λ_v`-step `BetaVStep M M'` is simulated by `BetaConv (cpsV M) (cpsV M')`. -/
theorem cpsV_sim_betaVStep_betaConv {M M' : Term} (h : BetaVStep M M') :
    BetaConv (cpsV M) (cpsV M') :=
  (cpsV_sim_betaVStep_betaVConv h).toBetaConv

/-! ## Section 4: Plotkin's Call-by-Name CPS Translation (`cpsN`, `psiN`) and Colon Invariant (`colonN`) -/

/-- Plotkin's call-by-name CPS translation `cpsN M` (`⟦M⟧_n`, Plotkin 1975 §6):
- `⟦x⟧_n = x`
- `⟦λx. M⟧_n = λk. k (λx. ⟦M⟧_n)`
- `⟦M N⟧_n = λk. ⟦M⟧_n (λm. m ⟦N⟧_n k)` -/
def cpsN : Term → Term
  | .var n => .var n
  | .lam M => .lam (.app (.var 0) (.lam (ren (liftRen Nat.succ) (cpsN M))))
  | .app M N =>
    .lam (.app (shift1 (cpsN M))
      (.lam (.app (.app (.var 0) (shift2 (cpsN N))) (.var 1))))

/-- Plotkin's call-by-name answer value translation `psiN V`:
maps an abstraction `λx. M` to `λx. ⟦M⟧_n` and variables to themselves. -/
def psiN : Term → Term
  | .var n => .var n
  | .lam M => .lam (cpsN M)
  | .app M N => cpsN (.app M N)

/-- Every `cpsN M` is a syntactic value (a variable or an abstraction). -/
theorem isVal_cpsN (M : Term) : IsVal (cpsN M) := by
  cases M <;> trivial

/-- Every `psiN V` of a value `V` is a value. -/
theorem isVal_psiN {V : Term} (hV : IsVal V) : IsVal (psiN V) := by
  cases V with
  | var _ => trivial
  | lam _ => trivial
  | app _ _ => exact False.elim hV

/-- Every `cpsN M` satisfies the `AllArgsVal` invariant. -/
theorem allArgsVal_cpsN (M : Term) : AllArgsVal (cpsN M) := by
  induction M with
  | var _ => trivial
  | lam M ih => exact ⟨trivial, ih.ren (liftRen Nat.succ), trivial⟩
  | app M N ihM ihN =>
    refine ⟨ihM.ren Nat.succ, ?_, trivial⟩
    exact ⟨⟨trivial, ihN.ren (fun n => n + 2), (isVal_cpsN N).ren (fun n => n + 2)⟩,
      trivial, trivial⟩

/-- Every `psiN M` satisfies the `AllArgsVal` invariant. -/
theorem allArgsVal_psiN (M : Term) : AllArgsVal (psiN M) := by
  cases M with
  | var _ => trivial
  | lam M => exact allArgsVal_cpsN M
  | app M N => exact allArgsVal_cpsN (.app M N)

/-- `cpsN` commutes with variable renaming: `ren ρ (cpsN M) = cpsN (ren ρ M)`. -/
theorem cpsN_ren (ρ : Nat → Nat) (M : Term) : ren ρ (cpsN M) = cpsN (ren ρ M) := by
  induction M generalizing ρ with
  | var _ => rfl
  | lam M ih =>
    simp only [cpsN, ren, liftRen]
    congr 3
    rw [ren_comp, ← ih (liftRen ρ), ren_comp]
    apply ren_ext
    intro n
    cases n <;> rfl
  | app M N ihM ihN =>
    simp only [cpsN, ren, liftRen]
    congr 1
    rw [← shift1_ren, ihM ρ]
    congr 2
    congr 1
    rw [← shift2_ren, ihN ρ]

/-- Arbitrary-term substitution commutation for `cpsN` (Plotkin 1975 §6):
unlike `cpsV_subst`, no `IsValSubst` assumption is needed because `cpsN` maps every term to a thunked
value (`isVal_cpsN`). -/
theorem cpsN_subst (σ : Nat → Term) (M : Term) :
    subst (fun n => cpsN (σ n)) (cpsN M) = cpsN (subst σ M) := by
  induction M generalizing σ with
  | var _ => rfl
  | lam M ih =>
    simp only [cpsN, subst, liftSubst]
    congr 3
    have hshift :
        subst (liftSubst (liftSubst (fun n => cpsN (σ n)))) (ren (liftRen Nat.succ) (cpsN M)) =
          ren (liftRen Nat.succ) (subst (fun n => cpsN (liftSubst σ n)) (cpsN M)) := by
      rw [subst_ren, ren_subst]
      apply subst_ext
      intro n
      cases n with
      | zero => rfl
      | succ k =>
        simp only [liftRen, liftSubst, shift1]
        rw [← cpsN_ren, ren_comp, ren_comp]
        apply ren_ext
        intro m
        rfl
    rw [hshift, ih (liftSubst σ)]
  | app M N ihM ihN =>
    simp only [cpsN, subst, ← shift1_subst, ← shift2_subst, ihM σ, ihN σ]
    rfl

/-- Single arbitrary-term substitution commutation for `cpsN`. -/
theorem cpsN_subst0 (N M : Term) : subst0 (cpsN N) (cpsN M) = cpsN (subst0 N M) := by
  unfold subst0
  have hEq : consSubst (cpsN N) = (fun n => cpsN (consSubst N n)) := by
    funext n
    cases n <;> rfl
  rw [hEq]
  exact cpsN_subst (consSubst N) M

/-- `cpsN` preserves scopedness `ClosedAt k`. -/
theorem closedAt_cpsN {k : Nat} {M : Term} (hc : ClosedAt k M) : ClosedAt k (cpsN M) := by
  induction M generalizing k with
  | var _ => exact hc
  | lam M ih =>
    refine ⟨Nat.zero_lt_succ k, ?_⟩
    exact (ih hc).ren (fun j hj => by
      cases j with
      | zero => exact Nat.zero_lt_succ (k + 1)
      | succ _ => exact Nat.succ_lt_succ hj)
  | app M N ihM ihN =>
    refine ⟨(ihM hc.1).ren (fun _ hj => Nat.succ_lt_succ hj), ?_⟩
    exact ⟨⟨Nat.zero_lt_succ (k + 1),
        (ihN hc.2).ren (fun _ hj => Nat.succ_lt_succ (Nat.succ_lt_succ hj))⟩,
      Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩

/-- `psiN` preserves scopedness `ClosedAt k`. -/
theorem closedAt_psiN {k : Nat} {M : Term} (hc : ClosedAt k M) : ClosedAt k (psiN M) := by
  cases M with
  | var _ => exact hc
  | lam _ => exact closedAt_cpsN hc
  | app _ _ => exact closedAt_cpsN hc

/-- Plotkin's call-by-name administrative-reduction colon translation `colonN M K` (Plotkin 1975 §6):
- `colonN x K = x K`
- `colonN (λ. M) K = K (λ. ⟦M⟧_n)`
- `colonN (M N) K = colonN M (λm. m (shift1 ⟦N⟧_n) (shift1 K))` -/
def colonN : Term → Term → Term
  | .var n, K => .app (.var n) K
  | .lam M, K => .app K (.lam (cpsN M))
  | .app M N, K =>
    colonN M (.lam (.app (.app (.var 0) (shift1 (cpsN N))) (shift1 K)))

/-- `colonN` preserves `AllArgsVal` whenever `K` is a value satisfying `AllArgsVal`. -/
theorem allArgsVal_colonN (M : Term) {K : Term} (hK : AllArgsVal K) (hKVal : IsVal K) :
    AllArgsVal (colonN M K) := by
  induction M generalizing K with
  | var _ => exact ⟨trivial, hK, hKVal⟩
  | lam M => exact ⟨hK, allArgsVal_cpsN M, trivial⟩
  | app M N ihM _ =>
    apply ihM
    · exact ⟨⟨trivial, (allArgsVal_cpsN N).ren Nat.succ, (isVal_cpsN N).ren Nat.succ⟩,
        hK.ren Nat.succ, hKVal.ren Nat.succ⟩
    · trivial

/-- `colonN` commutes with variable renaming. -/
theorem colonN_ren (ρ : Nat → Nat) (M K : Term) :
    ren ρ (colonN M K) = colonN (ren ρ M) (ren ρ K) := by
  induction M generalizing ρ K with
  | var _ => rfl
  | lam M _ => simp only [colonN, ren, cpsN_ren]
  | app M N ihM _ =>
    simp only [colonN, ren]
    rw [ihM ρ]
    simp only [ren, liftRen, ← shift1_ren, cpsN_ren]

/-- CBN administrative bridge under deterministic weak CBV (`EvalVStar`):
for every term `M` and every value continuation `K`, `app (cpsN M) K ↦*_evalV colonN M K`. -/
theorem cpsN_app_to_colonN_evalV (M : Term) {K : Term} (hK : IsVal K) :
    EvalVStar (.app (cpsN M) K) (colonN M K) := by
  induction M generalizing K with
  | var _ => exact .refl _
  | lam M _ =>
    have hstep : EvalVStep (.app (cpsN (.lam M)) K) (.app K (.lam (cpsN M))) := by
      have heq : subst0 K (.app (.var 0) (.lam (ren (liftRen Nat.succ) (cpsN M)))) =
          .app K (.lam (cpsN M)) := by
        simp only [subst0, subst, consSubst]
        congr 2
        exact subst_liftSubst_consSubst_liftRen_succ K (cpsN M)
      rw [← heq]
      exact EvalVStep.betaV _ K hK
    exact .single hstep
  | app M N ihM _ =>
    let K' : Term := .lam (.app (.app (.var 0) (shift1 (cpsN N))) (shift1 K))
    have hstep : EvalVStep (.app (cpsN (.app M N)) K) (.app (cpsN M) K') := by
      have heq :
          subst0 K
            (.app (shift1 (cpsN M))
              (.lam (.app (.app (.var 0) (shift2 (cpsN N))) (.var 1)))) =
            .app (cpsN M) K' := by
        simp only [K', subst0_app, subst0_shift1]
        congr 1
        simp only [subst0_lam, subst, liftSubst, consSubst, subst_liftSubst_consSubst_shift2]
      rw [← heq]
      exact EvalVStep.betaV _ K hK
    exact .head hstep (ihM (isVal_lam _))

/-- CBN administrative bridge under deterministic weak CBN (`EvalNStar`):
for every term `M` and arbitrary continuation `K`, `app (cpsN M) K ↦*_evalN colonN M K`. -/
theorem cpsN_app_to_colonN_evalN (M K : Term) :
    EvalNStar (.app (cpsN M) K) (colonN M K) := by
  induction M generalizing K with
  | var _ => exact .refl _
  | lam M _ =>
    have hstep : EvalNStep (.app (cpsN (.lam M)) K) (.app K (.lam (cpsN M))) := by
      have heq : subst0 K (.app (.var 0) (.lam (ren (liftRen Nat.succ) (cpsN M)))) =
          .app K (.lam (cpsN M)) := by
        simp only [subst0, subst, consSubst]
        congr 2
        exact subst_liftSubst_consSubst_liftRen_succ K (cpsN M)
      rw [← heq]
      exact EvalNStep.betaN _ K
    exact .single hstep
  | app M N ihM _ =>
    let K' : Term := .lam (.app (.app (.var 0) (shift1 (cpsN N))) (shift1 K))
    have hstep : EvalNStep (.app (cpsN (.app M N)) K) (.app (cpsN M) K') := by
      have heq :
          subst0 K
            (.app (shift1 (cpsN M))
              (.lam (.app (.app (.var 0) (shift2 (cpsN N))) (.var 1)))) =
            .app (cpsN M) K' := by
        simp only [K', subst0_app, subst0_shift1]
        congr 1
        simp only [subst0_lam, subst, liftSubst, consSubst, subst_liftSubst_consSubst_shift2]
      rw [← heq]
      exact EvalNStep.betaN _ K
    exact .head hstep (ihM K')

/-- **One-Step CBN Colon Simulation under `EvalVStar` (Plotkin 1975 §6):**
Every weak CBN step `EvalNStep M M'` simulates under call-by-value evaluation via
`colonN M K ↦*_evalV colonN M' K` for every value continuation `K`. -/
theorem colonN_sim_evalNStep_evalV {M M' : Term} (h : EvalNStep M M')
    {K : Term} (hK : IsVal K) :
    EvalVStar (colonN M K) (colonN M' K) := by
  induction h generalizing K with
  | betaN body N =>
    let fnVal : Term := .lam (cpsN body)
    have h1 :
        EvalVStep (colonN (.app (.lam body) N) K) (.app (.app fnVal (cpsN N)) K) := by
      have heq : subst0 fnVal (.app (.app (.var 0) (shift1 (cpsN N))) (shift1 K)) =
          .app (.app fnVal (cpsN N)) K := by
        simp only [subst0_app, subst0_shift1]
        rfl
      rw [← heq]
      exact EvalVStep.betaV _ fnVal (isVal_lam _)
    have h2 :
        EvalVStep (.app (.app fnVal (cpsN N)) K) (.app (cpsN (subst0 N body)) K) := by
      rw [← cpsN_subst0 N body]
      exact .appL (.betaV (cpsN body) (cpsN N) (isVal_cpsN N))
    exact (ReflTrans.head h1 (.single h2)).trans (cpsN_app_to_colonN_evalV (subst0 N body) hK)
  | appL _ ih =>
    exact ih (isVal_lam _)

/-- **One-Step CBN Colon Simulation under `EvalNStar` (Plotkin 1975 §6):**
Every weak CBN step `EvalNStep M M'` simulates under call-by-name evaluation via
`colonN M K ↦*_evalN colonN M' K`. -/
theorem colonN_sim_evalNStep_evalN {M M' : Term} (h : EvalNStep M M') (K : Term) :
    EvalNStar (colonN M K) (colonN M' K) := by
  induction h generalizing K with
  | betaN body N =>
    let fnVal : Term := .lam (cpsN body)
    have h1 :
        EvalNStep (colonN (.app (.lam body) N) K) (.app (.app fnVal (cpsN N)) K) := by
      have heq : subst0 fnVal (.app (.app (.var 0) (shift1 (cpsN N))) (shift1 K)) =
          .app (.app fnVal (cpsN N)) K := by
        simp only [subst0_app, subst0_shift1]
        rfl
      rw [← heq]
      exact EvalNStep.betaN _ fnVal
    have h2 :
        EvalNStep (.app (.app fnVal (cpsN N)) K) (.app (cpsN (subst0 N body)) K) := by
      rw [← cpsN_subst0 N body]
      exact .appL (.betaN (cpsN body) (cpsN N))
    exact (ReflTrans.head h1 (.single h2)).trans (cpsN_app_to_colonN_evalN (subst0 N body) K)
  | appL _ ih =>
    exact ih _

/-- Multi-step weak CBN colon simulation under `EvalVStar`. -/
theorem colonN_sim_evalNStar_evalV {M M' : Term} (h : EvalNStar M M')
    {K : Term} (hK : IsVal K) :
    EvalVStar (colonN M K) (colonN M' K) := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact (colonN_sim_evalNStep_evalV hstep hK).trans ih

/-- Multi-step weak CBN colon simulation under `EvalNStar`. -/
theorem colonN_sim_evalNStar_evalN {M M' : Term} (h : EvalNStar M M') (K : Term) :
    EvalNStar (colonN M K) (colonN M' K) := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact (colonN_sim_evalNStep_evalN hstep K).trans ih

end PNP.Plotkin75CPSTranslationCore

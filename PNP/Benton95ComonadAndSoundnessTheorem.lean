/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Benton95LNLTypeSystemCore
import PNP.Benton95MonoidalAdjunctionCore

/-!
# Benton (1995) ILL Recovery, Operational Soundness, & Linear Sharpness Theorems

This module establishes the three flagship syntactic, operational, and sharpness theorems for
P. N. Benton's Mixed Linear and Non-Linear (`LNL`) logic (*A mixed linear and non-linear logic:
Proofs, terms and models*, CSL '94, LNCS 933, pp. 121–135, 1995, `doi:10.1007/bfb0022251`):

## Flagship Theorems

1. **Flagship Theorem 1 — Full Syntactic Recovery of Girard's Intuitionistic Linear Logic (`ILL`)
   Inside `LNL` (`benton95_ill_recovery_theorem`):**
   Defining `!A := F (G A)`:
   - **Dereliction:** `⊢_L !A ⊸ A`,
   - **Digging (Comultiplication):** `⊢_L !A ⊸ !!A`,
   - **Weakening:** `⊢_L !A ⊸ I`,
   - **Contraction:** `⊢_L !A ⊸ !A ⊗ !A`,
   - **Monoidal Strength:** `⊢_L I ⊸ !I` and `⊢_L (!A ⊗ !B) ⊸ !(A ⊗ B)`,
   - **General Promotion Rule:** for any context `Γ : List LTy`,
     `[] ; bangCtx Γ ⊢_L E : A → ∃ E', [] ; bangCtx Γ ⊢_L E' : !A`,
   - **Syntactic Seely Isomorphism:** defining additive conjunction `A & B := F (G A × G B)`
     (via `G(A & B) ≅ G A × G B`) and intuitionistic product `F(X × Y) ≅ F(X) ⊗ F(Y)`, we
     construct explicit inverse `LNL` terms witnessing `!(A & B) ≅ !A ⊗ !B` (and
     `F(G A × G B) ≅ !A ⊗ !B`) proved mutually inverse in `EqvL`, alongside the general
     categorical Seely isomorphism `!(A & B) ≅ !A ⊗ !B` and `!⊤ ≅ I` from
     `PNP.Benton95MonoidalAdjunctionCore`.
2. **Flagship Theorem 2 — Operational Soundness & Exact Linear Resource Conservation
   (`benton95_operational_soundness_theorem`):**
   - Call-by-value small-step operational semantics (`ValI`, `ValL`, `StepI`, `StepL`, multi-step
     `StepsI`, `StepsL`),
   - **Subject Reduction (Type Preservation):** `DerI Θ M X → StepI M M' → HasTypeI Θ M' X` and
     `DerL Θ Δ E A → StepL E E' → HasTypeL Θ Δ E' A`, plus multi-step preservation,
   - **Progress:** every closed intuitionistic term `[] ⊢_I M : X` is either a value `ValI M` or
     steps (`∃ M', StepI M M'`); every closed linear term `[] ; [] ⊢_L E : A` is either a value
     `ValL E` or steps (`∃ E', StepL E E'`),
   - **Exact Linear Use-Once Conservation:** every available linear variable in `Δ` occurs with
     exact count `1` in every well-typed `Θ ; Δ ⊢_L E : A`, and this exact count is conserved
     across every small-step reduction `E →* E'`.
3. **Flagship Theorem 3 — Linear-vs.-Intuitionistic Sharpness & Kernel-Checked Witnesses
   (`benton95_linear_sharpness_theorem`):**
   - **No Linear Duplication:** for atomic linear type `A = LTy.atomL n`,
     `¬ ∃ E, HasTypeL [] [some A] E (LTy.tens A A)` (and `¬ ∃ E, HasTypeL [] [] E (LTy.lolli A (LTy.tens A A))`),
   - **No Linear Discarding:** for atomic linear type `A = LTy.atomL n`,
     `¬ ∃ E, HasTypeL [] [some A] E LTy.unitL` (and `¬ ∃ E, HasTypeL [] [] E (LTy.lolli A LTy.unitL)`),
   - **Direct Contrast:** `!A ⊸ !A ⊗ !A` and `!A ⊸ I` ARE explicitly inhabited in `LNL`,
   - **Executable `rfl` / `decide` Evaluation Witnesses:** computable CBV evaluator `evalLStep` /
     `evalLFuel` verified sound against `StepsL`, witnessing concrete multi-step reductions of
     dereliction, weakening, contraction, digging, and Seely round-trips by `rfl`/`decide`!

## Prior Art & Attribution

Linear logic (`ILL`) was introduced by J.-Y. Girard (1987); its decomposition into `LNL` via
`!A := F(G(A))` is due to P. N. Benton (CSL '94, LNCS 933, 1995, `doi:10.1007/bfb0022251`),
building on Benton–Bierman–de Paiva–Hyland (TLCA '93), and followed by Barber's DILL (1996) and
Krishnaswami–Pradic–Benton (POPL '15). Prior mechanizations of linear lambda calculi, subject
reduction, progress, and linear-logic proof systems exist in Coq, Agda, and Lean.
-/

set_option autoImplicit false

namespace PNP.Benton95ComonadAndSoundnessTheorem

open PNP.Benton95LNLTypeSystemCore
open PNP.Benton95MonoidalAdjunctionCore

/-! ## Section 1: Flagship Theorem 1 — Syntactic Recovery of Girard's `ILL` Inside `LNL` -/

/-- Explicit `LNL` term for **Dereliction** `!A ⊸ A`: `λx:!A. let F y = x in derelict(y)`. -/
def illDerelictTerm (A : LTy) : LTerm :=
  LTerm.lamL (bang A) (LTerm.letF (ITy.G A) (LTerm.lvar 0) (LTerm.derelictG (ITerm.ivar 0)))

/-- Derivation of **Dereliction**: `[] ; [] ⊢_L illDerelictTerm A : !A ⊸ A`. -/
def der_illDerelict (A : LTy) : DerL [] [] (illDerelictTerm A) (LTy.lolli (bang A) A) :=
  DerL.lamL
    (DerL.letF (Split.left Split.nil)
      (DerL.lvar (SingletonLin.here EmptyLin.nil))
      (DerL.derelictG (EmptyLin.cons EmptyLin.nil) (DerI.ivar rfl)))

/-- Explicit `LNL` term for **Digging / Comultiplication** `!A ⊸ !!A`:
`λx:!A. let F y = x in F (G (F y))`. -/
def illDigTerm (A : LTy) : LTerm :=
  LTerm.lamL (bang A)
    (LTerm.letF (ITy.G A) (LTerm.lvar 0)
      (LTerm.liftF (ITerm.boxG (LTerm.liftF (ITerm.ivar 0)))))

/-- Derivation of **Digging / Comultiplication**: `[] ; [] ⊢_L illDigTerm A : !A ⊸ !!A`. -/
def der_illDig (A : LTy) : DerL [] [] (illDigTerm A) (LTy.lolli (bang A) (bang (bang A))) :=
  DerL.lamL
    (DerL.letF (Split.left Split.nil)
      (DerL.lvar (SingletonLin.here EmptyLin.nil))
      (DerL.liftF (EmptyLin.cons EmptyLin.nil)
        (DerI.boxG (DerL.liftF EmptyLin.nil (DerI.ivar rfl)))))

/-- Explicit `LNL` term for **Weakening** `!A ⊸ I`: `λx:!A. let F y = x in *`. -/
def illWeakenTerm (A : LTy) : LTerm :=
  LTerm.lamL (bang A) (LTerm.letF (ITy.G A) (LTerm.lvar 0) LTerm.starL)

/-- Derivation of **Weakening**: `[] ; [] ⊢_L illWeakenTerm A : !A ⊸ I`. -/
def der_illWeaken (A : LTy) : DerL [] [] (illWeakenTerm A) (LTy.lolli (bang A) LTy.unitL) :=
  DerL.lamL
    (DerL.letF (Split.left Split.nil)
      (DerL.lvar (SingletonLin.here EmptyLin.nil))
      (DerL.starL (EmptyLin.cons EmptyLin.nil)))

/-- Explicit `LNL` term for **Contraction** `!A ⊸ !A ⊗ !A`:
`λx:!A. let F y = x in (F y) ⊗ (F y)`. -/
def illContractTerm (A : LTy) : LTerm :=
  LTerm.lamL (bang A)
    (LTerm.letF (ITy.G A) (LTerm.lvar 0)
      (LTerm.pairL (LTerm.liftF (ITerm.ivar 0)) (LTerm.liftF (ITerm.ivar 0))))

/-- Derivation of **Contraction**: `[] ; [] ⊢_L illContractTerm A : !A ⊸ !A ⊗ !A`. -/
def der_illContract (A : LTy) :
    DerL [] [] (illContractTerm A) (LTy.lolli (bang A) (LTy.tens (bang A) (bang A))) :=
  DerL.lamL
    (DerL.letF (Split.left Split.nil)
      (DerL.lvar (SingletonLin.here EmptyLin.nil))
      (DerL.pairL (Split.none Split.nil)
        (DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.ivar rfl))
        (DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.ivar rfl))))

/-- Explicit `LNL` term for **Monoidal Unit Strength** `I ⊸ !I`: `λx:I. let * = x in F (G *)`. -/
def illBangUnitTerm : LTerm :=
  LTerm.lamL LTy.unitL
    (LTerm.letUnitL (LTerm.lvar 0) (LTerm.liftF (ITerm.boxG LTerm.starL)))

/-- Derivation of **Monoidal Unit Strength**: `[] ; [] ⊢_L illBangUnitTerm : I ⊸ !I`. -/
def der_illBangUnit : DerL [] [] illBangUnitTerm (LTy.lolli LTy.unitL (bang LTy.unitL)) :=
  DerL.lamL
    (DerL.letUnitL (Split.left Split.nil)
      (DerL.lvar (SingletonLin.here EmptyLin.nil))
      (DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.boxG (DerL.starL EmptyLin.nil))))

/-- Explicit `LNL` term for **Monoidal Binary Strength** `(!A ⊗ !B) ⊸ !(A ⊗ B)`. -/
def illBangTensTerm (A B : LTy) : LTerm :=
  LTerm.lamL (LTy.tens (bang A) (bang B))
    (LTerm.letPairL (LTerm.lvar 0)
      (LTerm.letF (ITy.G A) (LTerm.lvar 0)
        (LTerm.letF (ITy.G B) (LTerm.lvar 1)
          (LTerm.liftF (ITerm.boxG
            (LTerm.pairL (LTerm.derelictG (ITerm.ivar 1)) (LTerm.derelictG (ITerm.ivar 0))))))))

/-- Derivation of **Monoidal Binary Strength**: `(!A ⊗ !B) ⊸ !(A ⊗ B)`. -/
def der_illBangTens (A B : LTy) :
    DerL [] [] (illBangTensTerm A B) (LTy.lolli (LTy.tens (bang A) (bang B)) (bang (LTy.tens A B))) :=
  DerL.lamL
    (DerL.letPairL (Split.left Split.nil)
      (DerL.lvar (SingletonLin.here EmptyLin.nil))
      (DerL.letF (Split.left (Split.right (Split.none Split.nil)))
        (DerL.lvar (SingletonLin.here (EmptyLin.cons (EmptyLin.cons EmptyLin.nil))))
        (DerL.letF (Split.none (Split.left (Split.none Split.nil)))
          (DerL.lvar (SingletonLin.there (SingletonLin.here (EmptyLin.cons EmptyLin.nil))))
          (DerL.liftF (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))
            (DerI.boxG
              (DerL.pairL Split.nil
                (DerL.derelictG EmptyLin.nil (DerI.ivar rfl))
                (DerL.derelictG EmptyLin.nil (DerI.ivar rfl))))))))

/-- Helper: constructing `SingletonLin` at index `k` inside `emptyCtx k ++ [some A] ++ emptyCtx m`. -/
theorem singletonLin_mid : ∀ (k : Nat) (A : LTy) (m : Nat),
    SingletonLin (emptyCtx k ++ some A :: emptyCtx m) k A
  | 0, _, m => SingletonLin.here (emptyLin_emptyCtx m)
  | k + 1, A, m => SingletonLin.there (singletonLin_mid k A m)

/-- Helper: splitting `emptyCtx k ++ some A :: Δ` into `emptyCtx k ++ [some A] ++ emptyCtx Δ.length`
and `emptyCtx (k + 1) ++ Δ`. -/
theorem split_extract_at : ∀ (k : Nat) (A : LTy) (Δ : LCtx),
    Split (emptyCtx k ++ some A :: Δ)
      (emptyCtx k ++ some A :: emptyCtx Δ.length)
      (emptyCtx (k + 1) ++ Δ)
  | 0, _, Δ => Split.left (split_empty_self Δ)
  | k + 1, A, Δ => by
      simpa [emptyCtx, List.replicate_succ] using Split.none (split_extract_at k A Δ)

/-- Helper: `emptyCtx m ++ emptyCtx n = emptyCtx (m + n)`. -/
theorem emptyCtx_append : ∀ m n : Nat, emptyCtx m ++ emptyCtx n = emptyCtx (m + n)
  | 0, n => by simp [emptyCtx]
  | m + 1, n => by
      have hsucc : m + 1 + n = (m + n) + 1 := by omega
      rw [hsucc, emptyCtx, emptyCtx, emptyCtx, List.replicate_succ, List.replicate_succ,
        List.cons_append]
      exact congrArg (none :: ·) (emptyCtx_append m n)

/-- Helper: replacing the linear context `emptyCtx k ++ bangCtx Γ` by moving all `!B` variables
into the intuitionistic context `Γ.reverse.map ITy.G ++ Θ` via nested `letF` bindings, then
re-boxing into `!A` (`F (G A)`). -/
def promoteAux : ∀ (Γ : List LTy) (k : Nat) (Θ : ICtx) (E : LTerm) (A : LTy),
    DerL Θ (emptyCtx k ++ bangCtx Γ) E A →
    Σ E' : LTerm, DerL Θ (emptyCtx k ++ bangCtx Γ) E' (bang A)
  | [], k, Θ, E, A, d => by
      have he : EmptyLin (emptyCtx k ++ bangCtx []) := by
        simpa [bangCtx] using emptyLin_emptyCtx k
      have stripNone : ∀ (n : Nat) {Θ' : ICtx} {E₀ : LTerm} {B : LTy},
          DerL Θ' (emptyCtx n) E₀ B → Σ E₁ : LTerm, DerL Θ' [] E₁ B := by
        intro n
        induction n with
        | zero => intro _ E₀ _ d₀; exact ⟨E₀, d₀⟩
        | succ n ih =>
            intro _ E₀ _ d₀
            have d₁ : DerL _ (emptyCtx n) (substL 0 LTerm.starL E₀) _ :=
              substLNoneDerL 0 LTerm.starL rfl d₀
            exact ih d₁
      have d₀ : DerL Θ (emptyCtx k) E A := by simpa [bangCtx] using d
      rcases stripNone k d₀ with ⟨E_closed, d_closed⟩
      exact ⟨LTerm.liftF (ITerm.boxG E_closed), DerL.liftF he (DerI.boxG d_closed)⟩
  | B :: Γ, k, Θ, E, A, d => by
      have hSplit : Split (emptyCtx k ++ some (bang B) :: bangCtx Γ)
          (emptyCtx k ++ some (bang B) :: emptyCtx (bangCtx Γ).length)
          (emptyCtx (k + 1) ++ bangCtx Γ) :=
        split_extract_at k (bang B) (bangCtx Γ)
      have dW : DerL (ITy.G B :: Θ) (emptyCtx k ++ some (bang B) :: bangCtx Γ)
          (ishiftL 0 E) A := weakenDerIL (ITy.G B) d
      have dArg : DerL (ITy.G B :: Θ) (emptyCtx (k + 1) ++ emptyCtx (bangCtx Γ).length)
          (LTerm.liftF (ITerm.ivar 0)) (bang B) :=
        DerL.liftF (by
          rw [emptyCtx_append]
          exact emptyLin_emptyCtx _) (DerI.ivar rfl)
      have dShifted : DerL (ITy.G B :: Θ)
          (emptyCtx (k + 1) ++ some (bang B) :: bangCtx Γ)
          (lshift 0 (ishiftL 0 E)) A := by
        simpa [insertNoneAt, emptyCtx, List.replicate_succ] using lshiftDerL 0 dW
      have hGet' : (emptyCtx (k + 1) ++ some (bang B) :: bangCtx Γ)[k + 1]? =
          some (some (bang B)) := by
        have hlen : (emptyCtx (k + 1)).length = k + 1 := List.length_replicate
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      have hErase' : eraseAt (k + 1) (emptyCtx (k + 1) ++ some (bang B) :: bangCtx Γ) =
          emptyCtx (k + 1) ++ bangCtx Γ := by
        have haux : ∀ n : Nat, eraseAt n (emptyCtx n ++ some (bang B) :: bangCtx Γ) =
            emptyCtx n ++ bangCtx Γ := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih => simpa [emptyCtx, List.replicate_succ, eraseAt] using ih
        exact haux (k + 1)
      have hSplitSub : Split (emptyCtx (k + 1) ++ bangCtx Γ)
          (emptyCtx (k + 1) ++ emptyCtx (bangCtx Γ).length)
          (eraseAt (k + 1) (emptyCtx (k + 1) ++ some (bang B) :: bangCtx Γ)) := by
        rw [hErase']
        have hlen : (emptyCtx (k + 1) ++ bangCtx Γ).length = (k + 1) + (bangCtx Γ).length := by
          simp [emptyCtx]
        have heq : emptyCtx (k + 1) ++ emptyCtx (bangCtx Γ).length =
            emptyCtx (emptyCtx (k + 1) ++ bangCtx Γ).length := by
          rw [hlen, emptyCtx_append]
        rw [heq]
        exact split_empty_self (emptyCtx (k + 1) ++ bangCtx Γ)
      have dBody : DerL (ITy.G B :: Θ) (emptyCtx (k + 1) ++ bangCtx Γ)
          (substL (k + 1) (LTerm.liftF (ITerm.ivar 0)) (lshift 0 (ishiftL 0 E))) A :=
        substLDerL (k + 1) hGet' hSplitSub dArg dShifted
      rcases promoteAux Γ (k + 1) (ITy.G B :: Θ) _ A dBody with ⟨E_rec, d_rec⟩
      exact ⟨LTerm.letF (ITy.G B) (LTerm.lvar k) E_rec,
        DerL.letF hSplit (DerL.lvar (singletonLin_mid k (bang B) (bangCtx Γ).length)) d_rec⟩

/-- **General Girard `ILL` Promotion Rule Derived Inside `LNL`:**
from any derivation `[] ; !Γ ⊢_L E : A`, constructs `E'` with `[] ; !Γ ⊢_L E' : !A`. -/
def der_illPromote {Γ : List LTy} {E : LTerm} {A : LTy}
    (d : DerL [] (bangCtx Γ) E A) :
    Σ E' : LTerm, DerL [] (bangCtx Γ) E' (bang A) :=
  promoteAux Γ 0 [] E A d

/-- **Syntactic Seely Isomorphism (`F (G A × G B) ≅ !A ⊗ !B`):**
using `synM2 (ITy.G A) (ITy.G B)` and `synM2Inv (ITy.G A) (ITy.G B)`, `!(A & B)` (represented via
`F (G A × G B)`, since `G` preserves additive products `G(A & B) ≅ G A × G B`) is syntactically
isomorphic in `EqvL` to `!A ⊗ !B`. -/
theorem syn_seely_isomorphism (A B : LTy) :
    let fwd := synM2Inv (ITy.G A) (ITy.G B)
    let bwd := synM2 (ITy.G A) (ITy.G B)
    HasTypeL [] [some (LTy.F (ITy.prodI (ITy.G A) (ITy.G B)))] fwd (LTy.tens (bang A) (bang B)) ∧
    HasTypeL [] [some (LTy.tens (bang A) (bang B))] bwd (LTy.F (ITy.prodI (ITy.G A) (ITy.G B))) ∧
    EqvL [] [some (LTy.F (ITy.prodI (ITy.G A) (ITy.G B)))]
      (LTy.F (ITy.prodI (ITy.G A) (ITy.G B))) (substL0 fwd bwd) (LTerm.lvar 0) ∧
    EqvL [] [some (LTy.tens (bang A) (bang B))]
      (LTy.tens (bang A) (bang B)) (substL0 bwd fwd) (LTerm.lvar 0) :=
  ⟨⟨der_synM2Inv (ITy.G A) (ITy.G B)⟩, ⟨der_synM2 (ITy.G A) (ITy.G B)⟩,
   synM2_comp_synM2Inv (ITy.G A) (ITy.G B), synM2Inv_comp_synM2 (ITy.G A) (ITy.G B)⟩

/-- **Flagship Theorem 1 — Complete Syntactic Recovery of Girard's `ILL` Inside `LNL`:**
with `!A := F(G(A))`, all Girard exponential rules (Dereliction, Digging, Promotion, Weakening,
Contraction, Monoidal Strength, and Syntactic + Categorical Seely Isomorphisms) are derived
purely inside `LNL`. -/
theorem benton95_ill_recovery_theorem :
    -- 1. Dereliction `!A ⊸ A`
    (∀ A : LTy, HasTypeL [] [] (illDerelictTerm A) (LTy.lolli (bang A) A)) ∧
    -- 2. Digging / Comultiplication `!A ⊸ !!A`
    (∀ A : LTy, HasTypeL [] [] (illDigTerm A) (LTy.lolli (bang A) (bang (bang A)))) ∧
    -- 3. Weakening `!A ⊸ I`
    (∀ A : LTy, HasTypeL [] [] (illWeakenTerm A) (LTy.lolli (bang A) LTy.unitL)) ∧
    -- 4. Contraction `!A ⊸ !A ⊗ !A`
    (∀ A : LTy, HasTypeL [] [] (illContractTerm A)
      (LTy.lolli (bang A) (LTy.tens (bang A) (bang A)))) ∧
    -- 5. Monoidal strength `I ⊸ !I` and `(!A ⊗ !B) ⊸ !(A ⊗ B)`
    (HasTypeL [] [] illBangUnitTerm (LTy.lolli LTy.unitL (bang LTy.unitL)) ∧
     ∀ A B : LTy, HasTypeL [] [] (illBangTensTerm A B)
       (LTy.lolli (LTy.tens (bang A) (bang B)) (bang (LTy.tens A B)))) ∧
    -- 6. General Promotion `!Γ ⊢_L A → !Γ ⊢_L !A`
    (∀ (Γ : List LTy) (E : LTerm) (A : LTy),
      HasTypeL [] (bangCtx Γ) E A → ∃ E' : LTerm, HasTypeL [] (bangCtx Γ) E' (bang A)) ∧
    -- 7. Syntactic Seely Isomorphism `F(G A × G B) ≅ !A ⊗ !B` in `EqvL`
    (∀ A B : LTy,
      EqvL [] [some (LTy.F (ITy.prodI (ITy.G A) (ITy.G B)))]
        (LTy.F (ITy.prodI (ITy.G A) (ITy.G B)))
        (substL0 (synM2Inv (ITy.G A) (ITy.G B)) (synM2 (ITy.G A) (ITy.G B))) (LTerm.lvar 0) ∧
      EqvL [] [some (LTy.tens (bang A) (bang B))]
        (LTy.tens (bang A) (bang B))
        (substL0 (synM2 (ITy.G A) (ITy.G B)) (synM2Inv (ITy.G A) (ITy.G B))) (LTerm.lvar 0)) :=
  ⟨fun A => ⟨der_illDerelict A⟩,
   fun A => ⟨der_illDig A⟩,
   fun A => ⟨der_illWeaken A⟩,
   fun A => ⟨der_illContract A⟩,
   ⟨⟨der_illBangUnit⟩, fun A B => ⟨der_illBangTens A B⟩⟩,
   fun _ _ _ h => h.elim fun d =>
     let ⟨E', d'⟩ := der_illPromote d
     ⟨E', ⟨d'⟩⟩,
   fun A B => ⟨(syn_seely_isomorphism A B).2.2.1, (syn_seely_isomorphism A B).2.2.2⟩⟩

/-! ## Section 2: Flagship Theorem 2 — CBV Small-Step Semantics, Subject Reduction, Progress, & Conservation -/

mutual
  /-- Call-by-value intuitionistic values (`ValI M`): `*`, pairs of values, `λ_I`, and suspended
  thunks `boxG E`. -/
  inductive ValI : ITerm → Prop where
    | starI : ValI ITerm.starI
    | pairI {M N : ITerm} : ValI M → ValI N → ValI (ITerm.pairI M N)
    | lamI {X : ITy} {M : ITerm} : ValI (ITerm.lamI X M)
    | boxG {E : LTerm} : ValI (ITerm.boxG E)

  /-- Call-by-value linear values (`ValL E`): `*`, pairs of linear values, `λ_L`, and lifted
  intuitionistic values `liftF V`. -/
  inductive ValL : LTerm → Prop where
    | starL : ValL LTerm.starL
    | pairL {E₁ E₂ : LTerm} : ValL E₁ → ValL E₂ → ValL (LTerm.pairL E₁ E₂)
    | lamL {A : LTy} {E : LTerm} : ValL (LTerm.lamL A E)
    | liftF {M : ITerm} : ValI M → ValL (LTerm.liftF M)
end

mutual
  /-- Small-step call-by-value reduction for intuitionistic terms (`M ⟶_I M'`). -/
  inductive StepI : ITerm → ITerm → Prop where
    | pairI₁ {M M' N : ITerm} : StepI M M' → StepI (ITerm.pairI M N) (ITerm.pairI M' N)
    | pairI₂ {M N N' : ITerm} : ValI M → StepI N N' → StepI (ITerm.pairI M N) (ITerm.pairI M N')
    | fstI_step {M M' : ITerm} : StepI M M' → StepI (ITerm.fstI M) (ITerm.fstI M')
    | fstI_beta {M N : ITerm} : ValI M → ValI N → StepI (ITerm.fstI (ITerm.pairI M N)) M
    | sndI_step {M M' : ITerm} : StepI M M' → StepI (ITerm.sndI M) (ITerm.sndI M')
    | sndI_beta {M N : ITerm} : ValI M → ValI N → StepI (ITerm.sndI (ITerm.pairI M N)) N
    | appI₁ {M M' N : ITerm} : StepI M M' → StepI (ITerm.appI M N) (ITerm.appI M' N)
    | appI₂ {M N N' : ITerm} : ValI M → StepI N N' → StepI (ITerm.appI M N) (ITerm.appI M N')
    | appI_beta {X : ITy} {M N : ITerm} :
        ValI N → StepI (ITerm.appI (ITerm.lamI X M) N) (substI0 N M)

  /-- Small-step call-by-value reduction for linear terms (`E ⟶_L E'`). -/
  inductive StepL : LTerm → LTerm → Prop where
    | letUnitL_step {E₁ E₁' E₂ : LTerm} :
        StepL E₁ E₁' → StepL (LTerm.letUnitL E₁ E₂) (LTerm.letUnitL E₁' E₂)
    | letUnitL_beta {E₂ : LTerm} :
        StepL (LTerm.letUnitL LTerm.starL E₂) E₂
    | pairL₁ {E₁ E₁' E₂ : LTerm} : StepL E₁ E₁' → StepL (LTerm.pairL E₁ E₂) (LTerm.pairL E₁' E₂)
    | pairL₂ {E₁ E₂ E₂' : LTerm} :
        ValL E₁ → StepL E₂ E₂' → StepL (LTerm.pairL E₁ E₂) (LTerm.pairL E₁ E₂')
    | letPairL_step {E₁ E₁' E₂ : LTerm} :
        StepL E₁ E₁' → StepL (LTerm.letPairL E₁ E₂) (LTerm.letPairL E₁' E₂)
    | letPairL_beta {V₁ V₂ E₂ : LTerm} :
        ValL V₁ → ValL V₂ →
        StepL (LTerm.letPairL (LTerm.pairL V₁ V₂) E₂)
          (substL0 V₁ (substL 1 (lshift 0 V₂) E₂))
    | appL₁ {E₁ E₁' E₂ : LTerm} : StepL E₁ E₁' → StepL (LTerm.appL E₁ E₂) (LTerm.appL E₁' E₂)
    | appL₂ {E₁ E₂ E₂' : LTerm} :
        ValL E₁ → StepL E₂ E₂' → StepL (LTerm.appL E₁ E₂) (LTerm.appL E₁ E₂')
    | appL_beta {A : LTy} {E₁ V₂ : LTerm} :
        ValL V₂ → StepL (LTerm.appL (LTerm.lamL A E₁) V₂) (substL0 V₂ E₁)
    | liftF_step {M M' : ITerm} : StepI M M' → StepL (LTerm.liftF M) (LTerm.liftF M')
    | letF_step {X : ITy} {E₁ E₁' E₂ : LTerm} :
        StepL E₁ E₁' → StepL (LTerm.letF X E₁ E₂) (LTerm.letF X E₁' E₂)
    | letF_beta {X : ITy} {V : ITerm} {E₂ : LTerm} :
        ValI V → StepL (LTerm.letF X (LTerm.liftF V) E₂) (substIL0 V E₂)
    | derelictG_step {M M' : ITerm} :
        StepI M M' → StepL (LTerm.derelictG M) (LTerm.derelictG M')
    | derelictG_beta {E : LTerm} :
        StepL (LTerm.derelictG (ITerm.boxG E)) E
end

/-- Multi-step reflexive-transitive closure of `StepI`. -/
inductive StepsI : ITerm → ITerm → Prop where
  | refl (M : ITerm) : StepsI M M
  | step {M N P : ITerm} : StepI M N → StepsI N P → StepsI M P

/-- Multi-step reflexive-transitive closure of `StepL`. -/
inductive StepsL : LTerm → LTerm → Prop where
  | refl (E : LTerm) : StepsL E E
  | step {E₁ E₂ E₃ : LTerm} : StepL E₁ E₂ → StepsL E₂ E₃ → StepsL E₁ E₃

/-- **Subject Reduction (Intuitionistic):** `StepI` preserves `HasTypeI`. -/
theorem subject_reduction_I : ∀ {Θ : ICtx} {M M' : ITerm} {X : ITy},
    HasTypeI Θ M X → StepI M M' → HasTypeI Θ M' X
  | _, _, _, _, h, StepI.pairI₁ hs => by
      rcases h with ⟨d⟩; cases d with
      | pairI d₁ d₂ =>
          rcases subject_reduction_I ⟨d₁⟩ hs with ⟨d₁'⟩
          exact ⟨DerI.pairI d₁' d₂⟩
  | _, _, _, _, h, StepI.pairI₂ _ hs => by
      rcases h with ⟨d⟩; cases d with
      | pairI d₁ d₂ =>
          rcases subject_reduction_I ⟨d₂⟩ hs with ⟨d₂'⟩
          exact ⟨DerI.pairI d₁ d₂'⟩
  | _, _, _, _, h, StepI.fstI_step hs => by
      rcases h with ⟨d⟩; cases d with
      | fstI d₁ =>
          rcases subject_reduction_I ⟨d₁⟩ hs with ⟨d₁'⟩
          exact ⟨DerI.fstI d₁'⟩
  | _, _, _, _, h, StepI.fstI_beta _ _ => by
      rcases h with ⟨d⟩; cases d with
      | fstI d₁ => cases d₁ with | pairI dm _ => exact ⟨dm⟩
  | _, _, _, _, h, StepI.sndI_step hs => by
      rcases h with ⟨d⟩; cases d with
      | sndI d₁ =>
          rcases subject_reduction_I ⟨d₁⟩ hs with ⟨d₁'⟩
          exact ⟨DerI.sndI d₁'⟩
  | _, _, _, _, h, StepI.sndI_beta _ _ => by
      rcases h with ⟨d⟩; cases d with
      | sndI d₁ => cases d₁ with | pairI _ dn => exact ⟨dn⟩
  | _, _, _, _, h, StepI.appI₁ hs => by
      rcases h with ⟨d⟩; cases d with
      | appI d₁ d₂ =>
          rcases subject_reduction_I ⟨d₁⟩ hs with ⟨d₁'⟩
          exact ⟨DerI.appI d₁' d₂⟩
  | _, _, _, _, h, StepI.appI₂ _ hs => by
      rcases h with ⟨d⟩; cases d with
      | appI d₁ d₂ =>
          rcases subject_reduction_I ⟨d₂⟩ hs with ⟨d₂'⟩
          exact ⟨DerI.appI d₁ d₂'⟩
  | _, _, _, _, h, StepI.appI_beta _ => by
      rcases h with ⟨d⟩; cases d with
      | appI d₁ d₂ => cases d₁ with | lamI db => exact ⟨cutI d₂ db⟩

/-- Helper: padding an empty linear context `[]` up to any `EmptyLin Δ` via repeated `lshiftDerL 0`. -/
def padEmptyLinDerL : ∀ {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy},
    EmptyLin Δ → DerL Θ [] E A → DerL Θ Δ E A
  | _, [], _, _, _, d => d
  | _, none :: Δ', E, _, he, d => by
      have he' : EmptyLin Δ' := by cases he; assumption
      have d' := padEmptyLinDerL he' d
      have dsh := lshiftDerL 0 d'
      have heq : lshift 0 E = E := lshift_of_derL_ge d (by simp)
      rw [heq] at dsh
      exact dsh
  | _, some _ :: _, _, _, he, _ => False.elim (by cases he)

/-- **Subject Reduction (Linear):** `StepL` preserves `HasTypeL`. -/
theorem subject_reduction_L : ∀ {Θ : ICtx} {Δ : LCtx} {E E' : LTerm} {A : LTy},
    HasTypeL Θ Δ E A → StepL E E' → HasTypeL Θ Δ E' A
  | _, _, _, _, _, h, StepL.letUnitL_step hs => by
      rcases h with ⟨d⟩; cases d with
      | letUnitL hsp d₁ d₂ =>
          rcases subject_reduction_L ⟨d₁⟩ hs with ⟨d₁'⟩
          exact ⟨DerL.letUnitL hsp d₁' d₂⟩
  | _, _, _, _, _, h, StepL.letUnitL_beta => by
      rcases h with ⟨d⟩; cases d with
      | letUnitL hsp d₁ d₂ =>
          cases d₁ with
          | starL he =>
              have hΔ := split_eq_right_of_emptyLeft hsp he
              subst hΔ; exact ⟨d₂⟩
  | _, _, _, _, _, h, StepL.pairL₁ hs => by
      rcases h with ⟨d⟩; cases d with
      | pairL hsp d₁ d₂ =>
          rcases subject_reduction_L ⟨d₁⟩ hs with ⟨d₁'⟩
          exact ⟨DerL.pairL hsp d₁' d₂⟩
  | _, _, _, _, _, h, StepL.pairL₂ _ hs => by
      rcases h with ⟨d⟩; cases d with
      | pairL hsp d₁ d₂ =>
          rcases subject_reduction_L ⟨d₂⟩ hs with ⟨d₂'⟩
          exact ⟨DerL.pairL hsp d₁ d₂'⟩
  | _, _, _, _, _, h, StepL.letPairL_step hs => by
      rcases h with ⟨d⟩; cases d with
      | letPairL hsp d₁ d₂ =>
          rcases subject_reduction_L ⟨d₁⟩ hs with ⟨d₁'⟩
          exact ⟨DerL.letPairL hsp d₁' d₂⟩
  | _, _, _, _, _, h, StepL.letPairL_beta _ _ => by
      rcases h with ⟨d⟩; cases d with
      | letPairL hsp d₁ d₂ =>
          cases d₁ with
          | pairL hsp₁ dv₁ dv₂ =>
              have ⟨hsp_out, hsp_in⟩ := split_assoc_right (split_symm hsp) hsp₁
              -- `hsp_out : Split Δ Δ₁₁ (mergeCtx Δ₂ Δ₁₂)` and `hsp_in : Split (mergeCtx Δ₂ Δ₁₂) Δ₂ Δ₁₂`
              have d₂' : DerL _ (some _ :: mergeCtx _ _) (substL 1 (lshift 0 _) _) _ :=
                substLDerL 1 rfl (Split.right (split_symm hsp_in)) (lshiftDerL 0 dv₂) d₂
              exact ⟨cutL hsp_out dv₁ d₂'⟩
  | _, _, _, _, _, h, StepL.appL₁ hs => by
      rcases h with ⟨d⟩; cases d with
      | appL hsp d₁ d₂ =>
          rcases subject_reduction_L ⟨d₁⟩ hs with ⟨d₁'⟩
          exact ⟨DerL.appL hsp d₁' d₂⟩
  | _, _, _, _, _, h, StepL.appL₂ _ hs => by
      rcases h with ⟨d⟩; cases d with
      | appL hsp d₁ d₂ =>
          rcases subject_reduction_L ⟨d₂⟩ hs with ⟨d₂'⟩
          exact ⟨DerL.appL hsp d₁ d₂'⟩
  | _, _, _, _, _, h, StepL.appL_beta _ => by
      rcases h with ⟨d⟩; cases d with
      | appL hsp d₁ d₂ =>
          cases d₁ with
          | lamL db => exact ⟨cutL (split_symm hsp) d₂ db⟩
  | _, _, _, _, _, h, StepL.liftF_step hs => by
      rcases h with ⟨d⟩; cases d with
      | liftF he dm =>
          rcases subject_reduction_I ⟨dm⟩ hs with ⟨dm'⟩
          exact ⟨DerL.liftF he dm'⟩
  | _, _, _, _, _, h, StepL.letF_step hs => by
      rcases h with ⟨d⟩; cases d with
      | letF hsp d₁ d₂ =>
          rcases subject_reduction_L ⟨d₁⟩ hs with ⟨d₁'⟩
          exact ⟨DerL.letF hsp d₁' d₂⟩
  | _, _, _, _, _, h, StepL.letF_beta _ => by
      rcases h with ⟨d⟩; cases d with
      | letF hsp d₁ d₂ =>
          cases d₁ with
          | liftF he dv =>
              have hΔ := split_eq_right_of_emptyLeft hsp he
              subst hΔ
              exact ⟨cutIL dv d₂⟩
  | _, _, _, _, _, h, StepL.derelictG_step hs => by
      rcases h with ⟨d⟩; cases d with
      | derelictG he dm =>
          rcases subject_reduction_I ⟨dm⟩ hs with ⟨dm'⟩
          exact ⟨DerL.derelictG he dm'⟩
  | _, _, _, _, _, h, StepL.derelictG_beta => by
      rcases h with ⟨d⟩; cases d with
      | derelictG he dm =>
          cases dm with
          | boxG de => exact ⟨padEmptyLinDerL he de⟩

/-- Multi-step Subject Reduction for `StepsI`. -/
theorem stepsI_preservation {Θ : ICtx} {M M' : ITerm} {X : ITy}
    (h : HasTypeI Θ M X) (hs : StepsI M M') : HasTypeI Θ M' X := by
  induction hs with
  | refl => exact h
  | step h1 _ ih => exact ih (subject_reduction_I h h1)

/-- Multi-step Subject Reduction for `StepsL`. -/
theorem stepsL_preservation {Θ : ICtx} {Δ : LCtx} {E E' : LTerm} {A : LTy}
    (h : HasTypeL Θ Δ E A) (hs : StepsL E E') : HasTypeL Θ Δ E' A := by
  induction hs with
  | refl => exact h
  | step h1 _ ih => exact ih (subject_reduction_L h h1)

/-- **Exact Linear Use-Once Conservation Across Reduction (`stepsL_conserves_use_once`):**
if `Θ ; Δ ⊢_L E : A` and `E ⟶_L* E'`, then every available linear variable `k` (`Δ[k]? = some (some B)`)
has exact occurrence count `1` in BOTH `E` and `E'`, and every `none` slot has count `0` in BOTH. -/
theorem stepsL_conserves_use_once {Θ : ICtx} {Δ : LCtx} {E E' : LTerm} {A : LTy}
    (h : HasTypeL Θ Δ E A) (hs : StepsL E E') :
    (∀ (k : Nat) (B : LTy), Δ[k]? = some (some B) → countLVar k E = 1 ∧ countLVar k E' = 1) ∧
    (∀ (k : Nat), Δ[k]? = some none → countLVar k E = 0 ∧ countLVar k E' = 0) :=
  have h' := stepsL_preservation h hs
  ⟨fun _ _ hk => ⟨countLVar_eq_one_of_hasTypeL h hk, countLVar_eq_one_of_hasTypeL h' hk⟩,
   fun _ hk => ⟨countLVar_eq_zero_of_hasTypeL h hk, countLVar_eq_zero_of_hasTypeL h' hk⟩⟩

/-- Canonical forms for closed intuitionistic values. -/
theorem canonical_forms_I {M : ITerm} {X : ITy} (d : DerI [] M X) (hv : ValI M) :
    (∀ X₁ X₂, X = ITy.prodI X₁ X₂ → ∃ V₁ V₂, M = ITerm.pairI V₁ V₂ ∧ ValI V₁ ∧ ValI V₂) ∧
    (∀ X₁ X₂, X = ITy.arrI X₁ X₂ → ∃ M₀, M = ITerm.lamI X₁ M₀) ∧
    (∀ A, X = ITy.G A → ∃ E₀, M = ITerm.boxG E₀) := by
  cases hv with
  | starI =>
      cases d
      exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | pairI hv₁ hv₂ =>
      cases d
      exact ⟨fun _ _ _ => ⟨_, _, rfl, hv₁, hv₂⟩, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | lamI =>
      cases d
      exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨_, rfl⟩),
             fun _ h => (by cases h)⟩
  | boxG =>
      cases d
      exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ => ⟨_, rfl⟩⟩

/-- Canonical forms for closed linear values (`EmptyLin Δ`). -/
theorem canonical_forms_L {Δ : LCtx} {E : LTerm} {A : LTy}
    (d : DerL [] Δ E A) (hv : ValL E) :
    (A = LTy.unitL → E = LTerm.starL) ∧
    (∀ A₁ A₂, A = LTy.tens A₁ A₂ → ∃ V₁ V₂, E = LTerm.pairL V₁ V₂ ∧ ValL V₁ ∧ ValL V₂) ∧
    (∀ A₁ A₂, A = LTy.lolli A₁ A₂ → ∃ E₀, E = LTerm.lamL A₁ E₀) ∧
    (∀ X, A = LTy.F X → ∃ V, E = LTerm.liftF V ∧ ValI V) := by
  cases hv with
  | starL =>
      cases d
      exact ⟨fun _ => rfl, fun _ _ h => (by cases h), fun _ _ h => (by cases h),
             fun _ h => (by cases h)⟩
  | pairL hv₁ hv₂ =>
      cases d
      exact ⟨fun h => (by cases h), fun _ _ _ => ⟨_, _, rfl, hv₁, hv₂⟩,
             fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | lamL =>
      cases d
      exact ⟨fun h => (by cases h), fun _ _ h => (by cases h),
             fun _ _ h => (by cases h; exact ⟨_, rfl⟩), fun _ h => (by cases h)⟩
  | liftF hvM =>
      cases d
      exact ⟨fun h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
             fun _ _ => ⟨_, rfl, hvM⟩⟩

/-- **Progress (Intuitionistic):** every closed intuitionistic term `[] ⊢_I M : X` is either
a value `ValI M` or can take a `StepI`. -/
theorem progress_I : ∀ {M : ITerm} {X : ITy}, DerI [] M X → ValI M ∨ ∃ M', StepI M M'
  | _, _, DerI.ivar hi => False.elim (by simp at hi)
  | _, _, DerI.starI => Or.inl ValI.starI
  | _, _, DerI.pairI d₁ d₂ =>
      match progress_I d₁ with
      | Or.inr ⟨M', hs⟩ => Or.inr ⟨ITerm.pairI M' _, StepI.pairI₁ hs⟩
      | Or.inl hv₁ =>
          match progress_I d₂ with
          | Or.inr ⟨N', hs⟩ => Or.inr ⟨ITerm.pairI _ N', StepI.pairI₂ hv₁ hs⟩
          | Or.inl hv₂ => Or.inl (ValI.pairI hv₁ hv₂)
  | _, _, DerI.fstI d =>
      match progress_I d with
      | Or.inr ⟨M', hs⟩ => Or.inr ⟨ITerm.fstI M', StepI.fstI_step hs⟩
      | Or.inl hv =>
          let ⟨V₁, _, hEq, hv₁, hv₂⟩ := (canonical_forms_I d hv).1 _ _ rfl
          Or.inr ⟨V₁, hEq ▸ StepI.fstI_beta hv₁ hv₂⟩
  | _, _, DerI.sndI d =>
      match progress_I d with
      | Or.inr ⟨M', hs⟩ => Or.inr ⟨ITerm.sndI M', StepI.sndI_step hs⟩
      | Or.inl hv =>
          let ⟨_, V₂, hEq, hv₁, hv₂⟩ := (canonical_forms_I d hv).1 _ _ rfl
          Or.inr ⟨V₂, hEq ▸ StepI.sndI_beta hv₁ hv₂⟩
  | _, _, DerI.lamI _ => Or.inl ValI.lamI
  | _, _, DerI.appI d₁ d₂ =>
      match progress_I d₁ with
      | Or.inr ⟨M', hs⟩ => Or.inr ⟨ITerm.appI M' _, StepI.appI₁ hs⟩
      | Or.inl hv₁ =>
          match progress_I d₂ with
          | Or.inr ⟨N', hs⟩ => Or.inr ⟨ITerm.appI _ N', StepI.appI₂ hv₁ hs⟩
          | Or.inl hv₂ =>
              let ⟨M₀, hEq⟩ := (canonical_forms_I d₁ hv₁).2.1 _ _ rfl
              Or.inr ⟨substI0 _ M₀, hEq ▸ StepI.appI_beta hv₂⟩
  | _, _, DerI.boxG _ => Or.inl ValI.boxG

/-- **Progress (Linear):** every closed linear term `[] ; Δ ⊢_L E : A` (with `EmptyLin Δ`)
is either a value `ValL E` or can take a `StepL`. -/
theorem progress_L : ∀ {Δ : LCtx} {E : LTerm} {A : LTy},
    EmptyLin Δ → DerL [] Δ E A → ValL E ∨ ∃ E', StepL E E'
  | _, _, _, he, DerL.lvar hs =>
      False.elim (emptyLin_getElem?_ne_some he _ _ (singletonLin_getElem?_eq hs))
  | _, _, _, _, DerL.starL _ => Or.inl ValL.starL
  | _, _, _, he, DerL.letUnitL hsp d₁ _ =>
      let ⟨he₁, _⟩ := split_empty_both hsp he
      match progress_L he₁ d₁ with
      | Or.inr ⟨E₁', hs⟩ => Or.inr ⟨LTerm.letUnitL E₁' _, StepL.letUnitL_step hs⟩
      | Or.inl hv₁ =>
          let hEq := (canonical_forms_L d₁ hv₁).1 rfl
          Or.inr ⟨_, hEq ▸ StepL.letUnitL_beta⟩
  | _, _, _, he, DerL.pairL hsp d₁ d₂ =>
      let ⟨he₁, he₂⟩ := split_empty_both hsp he
      match progress_L he₁ d₁ with
      | Or.inr ⟨E₁', hs⟩ => Or.inr ⟨LTerm.pairL E₁' _, StepL.pairL₁ hs⟩
      | Or.inl hv₁ =>
          match progress_L he₂ d₂ with
          | Or.inr ⟨E₂', hs⟩ => Or.inr ⟨LTerm.pairL _ E₂', StepL.pairL₂ hv₁ hs⟩
          | Or.inl hv₂ => Or.inl (ValL.pairL hv₁ hv₂)
  | _, _, _, he, DerL.letPairL hsp d₁ _ =>
      let ⟨he₁, _⟩ := split_empty_both hsp he
      match progress_L he₁ d₁ with
      | Or.inr ⟨E₁', hs⟩ => Or.inr ⟨LTerm.letPairL E₁' _, StepL.letPairL_step hs⟩
      | Or.inl hv₁ =>
          let ⟨_, _, hEq, hv₁', hv₂'⟩ := (canonical_forms_L d₁ hv₁).2.1 _ _ rfl
          Or.inr ⟨_, hEq ▸ StepL.letPairL_beta hv₁' hv₂'⟩
  | _, _, _, _, DerL.lamL _ => Or.inl ValL.lamL
  | _, _, _, he, DerL.appL hsp d₁ d₂ =>
      let ⟨he₁, he₂⟩ := split_empty_both hsp he
      match progress_L he₁ d₁ with
      | Or.inr ⟨E₁', hs⟩ => Or.inr ⟨LTerm.appL E₁' _, StepL.appL₁ hs⟩
      | Or.inl hv₁ =>
          match progress_L he₂ d₂ with
          | Or.inr ⟨E₂', hs⟩ => Or.inr ⟨LTerm.appL _ E₂', StepL.appL₂ hv₁ hs⟩
          | Or.inl hv₂ =>
              let ⟨_, hEq⟩ := (canonical_forms_L d₁ hv₁).2.2.1 _ _ rfl
              Or.inr ⟨_, hEq ▸ StepL.appL_beta hv₂⟩
  | _, _, _, _, DerL.liftF _ dm =>
      match progress_I dm with
      | Or.inr ⟨M', hs⟩ => Or.inr ⟨LTerm.liftF M', StepL.liftF_step hs⟩
      | Or.inl hv => Or.inl (ValL.liftF hv)
  | _, _, _, he, DerL.letF hsp d₁ _ =>
      let ⟨he₁, _⟩ := split_empty_both hsp he
      match progress_L he₁ d₁ with
      | Or.inr ⟨E₁', hs⟩ => Or.inr ⟨LTerm.letF _ E₁' _, StepL.letF_step hs⟩
      | Or.inl hv₁ =>
          let ⟨_, hEq, hv⟩ := (canonical_forms_L d₁ hv₁).2.2.2 _ rfl
          Or.inr ⟨_, hEq ▸ StepL.letF_beta hv⟩
  | _, _, _, _, DerL.derelictG _ dm =>
      match progress_I dm with
      | Or.inr ⟨M', hs⟩ => Or.inr ⟨LTerm.derelictG M', StepL.derelictG_step hs⟩
      | Or.inl hv =>
          let ⟨E₀, hEq⟩ := (canonical_forms_I dm hv).2.2 _ rfl
          Or.inr ⟨E₀, hEq ▸ StepL.derelictG_beta⟩

/-- **Flagship Theorem 2 — Operational Soundness & Linear Resource Conservation:**
unites Subject Reduction, Progress, and Exact Linear Use-Once Conservation across multi-step
execution for both intuitionistic and linear terms of Benton's `LNL` calculus. -/
theorem benton95_operational_soundness_theorem :
    -- 1. Subject Reduction (Intuitionistic & Linear, single & multi-step)
    ((∀ {Θ M M' X}, HasTypeI Θ M X → StepsI M M' → HasTypeI Θ M' X) ∧
     (∀ {Θ Δ E E' A}, HasTypeL Θ Δ E A → StepsL E E' → HasTypeL Θ Δ E' A)) ∧
    -- 2. Progress (closed Intuitionistic & Linear terms never get stuck)
    ((∀ {M X}, HasTypeI [] M X → ValI M ∨ ∃ M', StepI M M') ∧
     (∀ {E A}, HasTypeL [] [] E A → ValL E ∨ ∃ E', StepL E E')) ∧
    -- 3. Exact Linear Resource Use-Once Conservation across arbitrary reduction traces
    (∀ {Θ Δ E E' A}, HasTypeL Θ Δ E A → StepsL E E' →
      (∀ (k : Nat) (B : LTy), Δ[k]? = some (some B) → countLVar k E = 1 ∧ countLVar k E' = 1) ∧
      (∀ (k : Nat), Δ[k]? = some none → countLVar k E = 0 ∧ countLVar k E' = 0)) :=
  ⟨⟨fun h hs => stepsI_preservation h hs, fun h hs => stepsL_preservation h hs⟩,
   ⟨fun h => h.elim fun d => progress_I d, fun h => h.elim fun d => progress_L EmptyLin.nil d⟩,
   fun h hs => stepsL_conserves_use_once h hs⟩

/-! ## Section 3: Flagship Theorem 3 — Linear-vs.-Intuitionistic Sharpness & `rfl`/`decide` Witnesses -/

/-- **Integer-Charge Exact Resource-Conservation LNL Model (`chargeLNLModel`):**
- `𝒞 = Prop` (thin Cartesian closed category of truth values `PLift (P → Q)`),
- `ℒ = (Int → Prop)` (sets of integer linear resource charges, with `unitL := {0}`,
  `tensL A B := {x + y | x ∈ A, y ∈ B}`, `lolliL A B := {z | ∀ x ∈ A, z + x ∈ B}`, and
  charge-preserving inclusion morphisms `∀ z, A z → B z`),
- `F P := {z | P ∧ z = 0}` (intuitionistic truths carry exact linear charge `0`),
- `G A := A 0` (a linear type can be boxed into the intuitionistic world iff charge `0 ∈ A`).
By soundness (`benton95_lnl_denotational_soundness`), every well-typed linear derivation
`[] ; Δ ⊢_L E : A` strictly conserves net integer resource charge. -/
def chargeLNLModel : LNLModel.{0, 0} where
  CObj := Prop
  CHom P Q := PLift (P → Q)
  cid _ := ⟨id⟩
  ccomp g f := ⟨fun p => g.down (f.down p)⟩
  cid_comp _ := rfl
  ccomp_id _ := rfl
  ccomp_assoc _ _ _ := rfl
  unitC := True
  bangC _ := ⟨fun _ => trivial⟩
  bangC_uniq _ := rfl
  prodC P Q := P ∧ Q
  fstC := ⟨And.left⟩
  sndC := ⟨And.right⟩
  pairC f g := ⟨fun z => ⟨f.down z, g.down z⟩⟩
  fstC_pairC _ _ := rfl
  sndC_pairC _ _ := rfl
  pairC_eta _ := rfl
  arrC P Q := P → Q
  evalC := ⟨fun p => p.1 p.2⟩
  curryC f := ⟨fun z x => f.down ⟨z, x⟩⟩
  arrC_beta _ := rfl
  arrC_eta _ := rfl
  LObj := Int → Prop
  LHom A B := PLift (∀ z : Int, A z → B z)
  lid _ := ⟨fun _ h => h⟩
  lcomp g f := ⟨fun z h => g.down z (f.down z h)⟩
  lid_comp _ := rfl
  lcomp_id _ := rfl
  lcomp_assoc _ _ _ := rfl
  unitL := fun z => z = 0
  tensL A B := fun z => ∃ x y, A x ∧ B y ∧ x + y = z
  tensHom f g := ⟨fun _ ⟨x, y, hx, hy, hxy⟩ => ⟨x, y, f.down x hx, g.down y hy, hxy⟩⟩
  tensHom_id _ _ := rfl
  tensHom_comp _ _ _ _ := rfl
  assocL _ _ _ := ⟨fun _ ⟨_, c, ⟨a, b, ha, hb, hab⟩, hc, habc⟩ =>
    ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, by omega⟩⟩
  assocInvL _ _ _ := ⟨fun _ ⟨a, _, ha, ⟨b, c, hb, hc, hbc⟩, habc⟩ =>
    ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, by omega⟩⟩
  assocL_inv_l _ _ _ := rfl
  assocL_inv_r _ _ _ := rfl
  assocL_nat _ _ _ := rfl
  leftUnitorL _ := ⟨fun _ ⟨x, y, hx, hy, hxy⟩ => by subst hx; simpa [hxy.symm] using hy⟩
  leftUnitorInvL _ := ⟨fun z hz => ⟨0, z, rfl, hz, Int.zero_add z⟩⟩
  leftUnitorL_inv_l _ := rfl
  leftUnitorL_inv_r _ := rfl
  leftUnitorL_nat _ := rfl
  rightUnitorL _ := ⟨fun _ ⟨x, y, hx, hy, hxy⟩ => by subst hy; simpa [hxy.symm] using hx⟩
  rightUnitorInvL _ := ⟨fun z hz => ⟨z, 0, hz, rfl, Int.add_zero z⟩⟩
  rightUnitorL_inv_l _ := rfl
  rightUnitorL_inv_r _ := rfl
  rightUnitorL_nat _ := rfl
  braidL _ _ := ⟨fun _ ⟨x, y, hx, hy, hxy⟩ => ⟨y, x, hy, hx, by omega⟩⟩
  braidL_inv _ _ := rfl
  braidL_nat _ _ := rfl
  triangleL _ _ := rfl
  pentagonL _ _ _ _ := rfl
  unitor_braidL _ := rfl
  hexagonL _ _ _ := rfl
  lolliL A B := fun z => ∀ x, A x → B (z + x)
  evalL := ⟨fun _ ⟨z, x, hf, hx, hzx⟩ => hzx ▸ hf x hx⟩
  curryL f := ⟨fun z hz x hx => f.down (z + x) ⟨z, x, hz, hx, rfl⟩⟩
  lolliL_beta _ := rfl
  lolliL_eta _ := rfl
  FObj P := fun z => P ∧ z = 0
  FMap f := ⟨fun _ ⟨hp, hz⟩ => ⟨f.down hp, hz⟩⟩
  FMap_id _ := rfl
  FMap_comp _ _ := rfl
  GObj A := A 0
  GMap f := ⟨fun h0 => f.down 0 h0⟩
  GMap_id _ := rfl
  GMap_comp _ _ := rfl
  m0 := ⟨fun _ hz => ⟨trivial, hz⟩⟩
  m0Inv := ⟨fun _ ⟨_, hz⟩ => hz⟩
  m0_inv_l := rfl
  m0_inv_r := rfl
  m2 _ _ := ⟨fun _ ⟨x, y, ⟨hp, hx⟩, ⟨hq, hy⟩, hxy⟩ => ⟨⟨hp, hq⟩, by omega⟩⟩
  m2Inv _ _ := ⟨fun _ ⟨⟨hp, hq⟩, hz⟩ => ⟨0, 0, ⟨hp, rfl⟩, ⟨hq, rfl⟩, by omega⟩⟩
  m2_inv_l _ _ := rfl
  m2_inv_r _ _ := rfl
  m2_nat _ _ := rfl
  m_leftUnit _ := rfl
  m_rightUnit _ := rfl
  m_assoc _ _ _ := rfl
  m_symm _ _ := rfl
  adjTo f := ⟨fun hp => f.down 0 ⟨hp, rfl⟩⟩
  adjFrom g := ⟨fun _ ⟨hp, hz⟩ => hz ▸ g.down hp⟩
  adj_left_inv _ := rfl
  adj_right_inv _ := rfl
  adjTo_nat_left _ _ := rfl
  adjTo_nat_right _ _ := rfl

/-- **No Linear Duplication (`benton95_no_linear_duplication`):**
for any atomic linear type `A = LTy.atomL n`, no `LNL` term inhabits `[] ; [some A] ⊢_L E : A ⊗ A`
(nor the closed implication `[] ; [] ⊢_L E : A ⊸ A ⊗ A`), proved via `chargeLNLModel` assigning
exact charge `1` to `atomL n` (so `A ⊗ A` carries charge `2 ≠ 1`). -/
theorem benton95_no_linear_duplication (n : Nat) :
    (¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E (LTy.tens (LTy.atomL n) (LTy.atomL n))) ∧
    (¬ ∃ E : LTerm, HasTypeL [] [] E
      (LTy.lolli (LTy.atomL n) (LTy.tens (LTy.atomL n) (LTy.atomL n)))) := by
  let envI : Nat → chargeLNLModel.CObj := fun _ => True
  let envL : Nat → chargeLNLModel.LObj := fun _ z => z = 1
  have hNo : ¬ ∃ E : LTerm,
      HasTypeL [] [some (LTy.atomL n)] E (LTy.tens (LTy.atomL n) (LTy.atomL n)) := by
    rintro ⟨E, ⟨d⟩⟩
    have hm := chargeLNLModel.interpDerL envI envL d
    have hIn : chargeLNLModel.tensL
        (chargeLNLModel.FObj (chargeLNLModel.interpICtx envI envL []))
        (chargeLNLModel.interpLCtx envI envL [some (LTy.atomL n)]) 1 :=
      ⟨0, 1, ⟨trivial, rfl⟩, ⟨1, 0, rfl, rfl, rfl⟩, rfl⟩
    have hOut := hm.down 1 hIn
    rcases hOut with ⟨x, y, hx, hy, hxy⟩
    change x = 1 at hx
    change y = 1 at hy
    omega
  refine ⟨hNo, ?_⟩
  rintro ⟨E, ⟨d⟩⟩
  have dApp : DerL [] [some (LTy.atomL n)] (LTerm.appL (lshift 0 E) (LTerm.lvar 0))
      (LTy.tens (LTy.atomL n) (LTy.atomL n)) :=
    DerL.appL (Split.right Split.nil) (lshiftDerL 0 d) (DerL.lvar (SingletonLin.here EmptyLin.nil))
  exact hNo ⟨_, ⟨dApp⟩⟩

/-- **No Linear Discarding (`benton95_no_linear_discarding`):**
for any atomic linear type `A = LTy.atomL n`, no `LNL` term inhabits `[] ; [some A] ⊢_L E : I`
(nor the closed implication `[] ; [] ⊢_L E : A ⊸ I`), proved via `chargeLNLModel` assigning
exact charge `1` to `atomL n` (so `I` carries charge `0 ≠ 1`). -/
theorem benton95_no_linear_discarding (n : Nat) :
    (¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E LTy.unitL) ∧
    (¬ ∃ E : LTerm, HasTypeL [] [] E (LTy.lolli (LTy.atomL n) LTy.unitL)) := by
  let envI : Nat → chargeLNLModel.CObj := fun _ => True
  let envL : Nat → chargeLNLModel.LObj := fun _ z => z = 1
  have hNo : ¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E LTy.unitL := by
    rintro ⟨E, ⟨d⟩⟩
    have hm := chargeLNLModel.interpDerL envI envL d
    have hIn : chargeLNLModel.tensL
        (chargeLNLModel.FObj (chargeLNLModel.interpICtx envI envL []))
        (chargeLNLModel.interpLCtx envI envL [some (LTy.atomL n)]) 1 :=
      ⟨0, 1, ⟨trivial, rfl⟩, ⟨1, 0, rfl, rfl, rfl⟩, rfl⟩
    have hOut : (1 : Int) = 0 := hm.down 1 hIn
    omega
  refine ⟨hNo, ?_⟩
  rintro ⟨E, ⟨d⟩⟩
  have dApp : DerL [] [some (LTy.atomL n)] (LTerm.appL (lshift 0 E) (LTerm.lvar 0)) LTy.unitL :=
    DerL.appL (Split.right Split.nil) (lshiftDerL 0 d) (DerL.lvar (SingletonLin.here EmptyLin.nil))
  exact hNo ⟨_, ⟨dApp⟩⟩

/-! ### Computable CBV Evaluator & Kernel-Checked (`rfl` / `decide`) Reduction Witnesses -/

mutual
  /-- Computable Boolean check for intuitionistic CBV values. -/
  def isValI : ITerm → Bool
    | ITerm.starI => true
    | ITerm.pairI M N => isValI M && isValI N
    | ITerm.lamI _ _ => true
    | ITerm.boxG _ => true
    | _ => false

  /-- Computable Boolean check for linear CBV values. -/
  def isValL : LTerm → Bool
    | LTerm.starL => true
    | LTerm.pairL E₁ E₂ => isValL E₁ && isValL E₂
    | LTerm.lamL _ _ => true
    | LTerm.liftF M => isValI M
    | _ => false
end

mutual
  /-- Soundness of `isValI` against `ValI`. -/
  theorem valI_of_isValI : ∀ {M : ITerm}, isValI M = true → ValI M
    | ITerm.starI, _ => ValI.starI
    | ITerm.pairI M N, h => by
        simp only [isValI, Bool.and_eq_true] at h
        exact ValI.pairI (valI_of_isValI h.1) (valI_of_isValI h.2)
    | ITerm.lamI _ _, _ => ValI.lamI
    | ITerm.boxG _, _ => ValI.boxG
    | ITerm.ivar _, h => by simp [isValI] at h
    | ITerm.fstI _, h => by simp [isValI] at h
    | ITerm.sndI _, h => by simp [isValI] at h
    | ITerm.appI _ _, h => by simp [isValI] at h

  /-- Soundness of `isValL` against `ValL`. -/
  theorem valL_of_isValL : ∀ {E : LTerm}, isValL E = true → ValL E
    | LTerm.starL, _ => ValL.starL
    | LTerm.pairL E₁ E₂, h => by
        simp only [isValL, Bool.and_eq_true] at h
        exact ValL.pairL (valL_of_isValL h.1) (valL_of_isValL h.2)
    | LTerm.lamL _ _, _ => ValL.lamL
    | LTerm.liftF M, h => ValL.liftF (valI_of_isValI h)
    | LTerm.lvar _, h => by simp [isValL] at h
    | LTerm.letUnitL _ _, h => by simp [isValL] at h
    | LTerm.letPairL _ _, h => by simp [isValL] at h
    | LTerm.appL _ _, h => by simp [isValL] at h
    | LTerm.letF _ _ _, h => by simp [isValL] at h
    | LTerm.derelictG _, h => by simp [isValL] at h
end

mutual
  /-- Computable single-step CBV evaluator for intuitionistic terms. -/
  def evalIStep : ITerm → Option ITerm
    | ITerm.pairI M N =>
        match evalIStep M with
        | some M' => some (ITerm.pairI M' N)
        | none =>
            if isValI M then
              match evalIStep N with
              | some N' => some (ITerm.pairI M N')
              | none => none
            else none
    | ITerm.fstI M =>
        match evalIStep M with
        | some M' => some (ITerm.fstI M')
        | none =>
            match M with
            | ITerm.pairI V₁ V₂ => if isValI V₁ && isValI V₂ then some V₁ else none
            | _ => none
    | ITerm.sndI M =>
        match evalIStep M with
        | some M' => some (ITerm.sndI M')
        | none =>
            match M with
            | ITerm.pairI V₁ V₂ => if isValI V₁ && isValI V₂ then some V₂ else none
            | _ => none
    | ITerm.appI M N =>
        match evalIStep M with
        | some M' => some (ITerm.appI M' N)
        | none =>
            if isValI M then
              match evalIStep N with
              | some N' => some (ITerm.appI M N')
              | none =>
                  match M with
                  | ITerm.lamI _ body => if isValI N then some (substI0 N body) else none
                  | _ => none
            else none
    | _ => none

  /-- Computable single-step CBV evaluator for linear terms. -/
  def evalLStep : LTerm → Option LTerm
    | LTerm.letUnitL E₁ E₂ =>
        match evalLStep E₁ with
        | some E₁' => some (LTerm.letUnitL E₁' E₂)
        | none =>
            match E₁ with
            | LTerm.starL => some E₂
            | _ => none
    | LTerm.pairL E₁ E₂ =>
        match evalLStep E₁ with
        | some E₁' => some (LTerm.pairL E₁' E₂)
        | none =>
            if isValL E₁ then
              match evalLStep E₂ with
              | some E₂' => some (LTerm.pairL E₁ E₂')
              | none => none
            else none
    | LTerm.letPairL E₁ E₂ =>
        match evalLStep E₁ with
        | some E₁' => some (LTerm.letPairL E₁' E₂)
        | none =>
            match E₁ with
            | LTerm.pairL V₁ V₂ =>
                if isValL V₁ && isValL V₂ then
                  some (substL0 V₁ (substL 1 (lshift 0 V₂) E₂))
                else none
            | _ => none
    | LTerm.appL E₁ E₂ =>
        match evalLStep E₁ with
        | some E₁' => some (LTerm.appL E₁' E₂)
        | none =>
            if isValL E₁ then
              match evalLStep E₂ with
              | some E₂' => some (LTerm.appL E₁ E₂')
              | none =>
                  match E₁ with
                  | LTerm.lamL _ body => if isValL E₂ then some (substL0 E₂ body) else none
                  | _ => none
            else none
    | LTerm.liftF M =>
        match evalIStep M with
        | some M' => some (LTerm.liftF M')
        | none => none
    | LTerm.letF X E₁ E₂ =>
        match evalLStep E₁ with
        | some E₁' => some (LTerm.letF X E₁' E₂)
        | none =>
            match E₁ with
            | LTerm.liftF V => if isValI V then some (substIL0 V E₂) else none
            | _ => none
    | LTerm.derelictG M =>
        match evalIStep M with
        | some M' => some (LTerm.derelictG M')
        | none =>
            match M with
            | ITerm.boxG E => some E
            | _ => none
    | _ => none
end

/-- Fuel-bounded computable multi-step CBV evaluator for linear terms. -/
def evalLFuel : Nat → LTerm → LTerm
  | 0, E => E
  | n + 1, E =>
      match evalLStep E with
      | some E' => evalLFuel n E'
      | none => E

mutual
  /-- Soundness of `evalIStep`: every computed step is a valid `StepI` derivation. -/
  theorem stepI_of_evalIStep : ∀ {M M' : ITerm}, evalIStep M = some M' → StepI M M'
    | ITerm.pairI M N, _, h => by
        simp only [evalIStep] at h
        cases hm : evalIStep M with
        | some M₁ =>
            rw [hm] at h; cases h; exact StepI.pairI₁ (stepI_of_evalIStep hm)
        | none =>
            rw [hm] at h
            by_cases hv : isValI M = true
            · simp only [hv, ↓reduceIte] at h
              cases hn : evalIStep N with
              | some N₁ =>
                  rw [hn] at h; cases h
                  exact StepI.pairI₂ (valI_of_isValI hv) (stepI_of_evalIStep hn)
              | none => rw [hn] at h; cases h
            · simp only [hv] at h; cases h
    | ITerm.fstI M, _, h => by
        simp only [evalIStep] at h
        cases hm : evalIStep M with
        | some M₁ => rw [hm] at h; cases h; exact StepI.fstI_step (stepI_of_evalIStep hm)
        | none =>
            rw [hm] at h
            cases M with
            | pairI V₁ V₂ =>
                by_cases hv : (isValI V₁ && isValI V₂) = true
                · simp only [hv, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp only [Bool.and_eq_true] at hv
                  exact StepI.fstI_beta (valI_of_isValI hv.1) (valI_of_isValI hv.2)
                · simp only [hv] at h; cases h
            | _ => cases h
    | ITerm.sndI M, _, h => by
        simp only [evalIStep] at h
        cases hm : evalIStep M with
        | some M₁ => rw [hm] at h; cases h; exact StepI.sndI_step (stepI_of_evalIStep hm)
        | none =>
            rw [hm] at h
            cases M with
            | pairI V₁ V₂ =>
                by_cases hv : (isValI V₁ && isValI V₂) = true
                · simp only [hv, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp only [Bool.and_eq_true] at hv
                  exact StepI.sndI_beta (valI_of_isValI hv.1) (valI_of_isValI hv.2)
                · simp only [hv] at h; cases h
            | _ => cases h
    | ITerm.appI M N, _, h => by
        simp only [evalIStep] at h
        cases hm : evalIStep M with
        | some M₁ => rw [hm] at h; cases h; exact StepI.appI₁ (stepI_of_evalIStep hm)
        | none =>
            rw [hm] at h
            by_cases hvm : isValI M = true
            · simp only [hvm, ↓reduceIte] at h
              cases hn : evalIStep N with
              | some N₁ =>
                  rw [hn] at h; cases h
                  exact StepI.appI₂ (valI_of_isValI hvm) (stepI_of_evalIStep hn)
              | none =>
                  rw [hn] at h
                  cases M with
                  | lamI _ body =>
                      by_cases hvn : isValI N = true
                      · simp only [hvn, ↓reduceIte, Option.some.injEq] at h
                        subst h
                        exact StepI.appI_beta (valI_of_isValI hvn)
                      · simp only [hvn] at h; cases h
                  | _ => cases h
            · simp only [hvm] at h; cases h
    | ITerm.ivar _, _, h => by cases h
    | ITerm.starI, _, h => by cases h
    | ITerm.lamI _ _, _, h => by cases h
    | ITerm.boxG _, _, h => by cases h

  /-- Soundness of `evalLStep`: every computed step is a valid `StepL` derivation. -/
  theorem stepL_of_evalLStep : ∀ {E E' : LTerm}, evalLStep E = some E' → StepL E E'
    | LTerm.letUnitL E₁ E₂, _, h => by
        simp only [evalLStep] at h
        cases h1 : evalLStep E₁ with
        | some E₁' => rw [h1] at h; cases h; exact StepL.letUnitL_step (stepL_of_evalLStep h1)
        | none =>
            rw [h1] at h
            cases E₁ with
            | starL => cases h; exact StepL.letUnitL_beta
            | _ => cases h
    | LTerm.pairL E₁ E₂, _, h => by
        simp only [evalLStep] at h
        cases h1 : evalLStep E₁ with
        | some E₁' => rw [h1] at h; cases h; exact StepL.pairL₁ (stepL_of_evalLStep h1)
        | none =>
            rw [h1] at h
            by_cases hv : isValL E₁ = true
            · simp only [hv, ↓reduceIte] at h
              cases h2 : evalLStep E₂ with
              | some E₂' =>
                  rw [h2] at h; cases h
                  exact StepL.pairL₂ (valL_of_isValL hv) (stepL_of_evalLStep h2)
              | none => rw [h2] at h; cases h
            · simp only [hv] at h; cases h
    | LTerm.letPairL E₁ E₂, _, h => by
        simp only [evalLStep] at h
        cases h1 : evalLStep E₁ with
        | some E₁' => rw [h1] at h; cases h; exact StepL.letPairL_step (stepL_of_evalLStep h1)
        | none =>
            rw [h1] at h
            cases E₁ with
            | pairL V₁ V₂ =>
                by_cases hv : (isValL V₁ && isValL V₂) = true
                · simp only [hv, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp only [Bool.and_eq_true] at hv
                  exact StepL.letPairL_beta (valL_of_isValL hv.1) (valL_of_isValL hv.2)
                · simp only [hv] at h; cases h
            | _ => cases h
    | LTerm.appL E₁ E₂, _, h => by
        simp only [evalLStep] at h
        cases h1 : evalLStep E₁ with
        | some E₁' => rw [h1] at h; cases h; exact StepL.appL₁ (stepL_of_evalLStep h1)
        | none =>
            rw [h1] at h
            by_cases hv1 : isValL E₁ = true
            · simp only [hv1, ↓reduceIte] at h
              cases h2 : evalLStep E₂ with
              | some E₂' =>
                  rw [h2] at h; cases h
                  exact StepL.appL₂ (valL_of_isValL hv1) (stepL_of_evalLStep h2)
              | none =>
                  rw [h2] at h
                  cases E₁ with
                  | lamL _ body =>
                      by_cases hv2 : isValL E₂ = true
                      · simp only [hv2, ↓reduceIte, Option.some.injEq] at h
                        subst h
                        exact StepL.appL_beta (valL_of_isValL hv2)
                      · simp only [hv2] at h; cases h
                  | _ => cases h
            · simp only [hv1] at h; cases h
    | LTerm.liftF M, _, h => by
        simp only [evalLStep] at h
        cases hm : evalIStep M with
        | some M' => rw [hm] at h; cases h; exact StepL.liftF_step (stepI_of_evalIStep hm)
        | none => rw [hm] at h; cases h
    | LTerm.letF X E₁ E₂, _, h => by
        simp only [evalLStep] at h
        cases h1 : evalLStep E₁ with
        | some E₁' => rw [h1] at h; cases h; exact StepL.letF_step (stepL_of_evalLStep h1)
        | none =>
            rw [h1] at h
            cases E₁ with
            | liftF V =>
                by_cases hv : isValI V = true
                · simp only [hv, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  exact StepL.letF_beta (valI_of_isValI hv)
                · simp only [hv] at h; cases h
            | _ => cases h
    | LTerm.derelictG M, _, h => by
        simp only [evalLStep] at h
        cases hm : evalIStep M with
        | some M' => rw [hm] at h; cases h; exact StepL.derelictG_step (stepI_of_evalIStep hm)
        | none =>
            rw [hm] at h
            cases M with
            | boxG E => cases h; exact StepL.derelictG_beta
            | _ => cases h
    | LTerm.lvar _, _, h => by cases h
    | LTerm.starL, _, h => by cases h
    | LTerm.lamL _ _, _, h => by cases h
end

/-- Soundness of fuel-bounded evaluation `evalLFuel` against `StepsL`. -/
theorem stepsL_evalLFuel : ∀ (n : Nat) (E : LTerm), StepsL E (evalLFuel n E)
  | 0, E => StepsL.refl E
  | n + 1, E => by
      simp only [evalLFuel]
      cases h : evalLStep E with
      | none => exact StepsL.refl E
      | some E' => exact StepsL.step (stepL_of_evalLStep h) (stepsL_evalLFuel n E')

/-- Concrete `!I` value witness `F (G *)` used for executable `rfl`/`decide` reduction traces. -/
def bangStarVal : LTerm := LTerm.liftF (ITerm.boxG LTerm.starL)

/-- Concrete executable `rfl`/`decide` witnesses exercising Dereliction, Weakening, Contraction,
Digging, and exact linear variable counting in CBV `LNL`. -/
theorem benton95_concrete_reduction_witnesses :
    (evalLFuel 5 (LTerm.appL (illDerelictTerm LTy.unitL) bangStarVal) = LTerm.starL) ∧
    (evalLFuel 5 (LTerm.appL (illWeakenTerm LTy.unitL) bangStarVal) = LTerm.starL) ∧
    (evalLFuel 5 (LTerm.appL (illContractTerm LTy.unitL) bangStarVal) =
      LTerm.pairL bangStarVal bangStarVal) ∧
    (evalLFuel 5 (LTerm.appL (illDigTerm LTy.unitL) bangStarVal) =
      LTerm.liftF (ITerm.boxG bangStarVal)) ∧
    (countLVar 0 (LTerm.letF (ITy.G LTy.unitL) (LTerm.lvar 0)
      (LTerm.pairL (LTerm.liftF (ITerm.ivar 0)) (LTerm.liftF (ITerm.ivar 0)))) = 1 ∧
     countLVar 0 (LTerm.pairL (LTerm.lvar 0) (LTerm.lvar 0)) = 2 ∧
     countLVar 0 LTerm.starL = 0) ∧
    (StepsL (LTerm.appL (illDerelictTerm LTy.unitL) bangStarVal) LTerm.starL ∧
     StepsL (LTerm.appL (illContractTerm LTy.unitL) bangStarVal)
       (LTerm.pairL bangStarVal bangStarVal)) := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · exact stepsL_evalLFuel 5 (LTerm.appL (illDerelictTerm LTy.unitL) bangStarVal)
  · exact stepsL_evalLFuel 5 (LTerm.appL (illContractTerm LTy.unitL) bangStarVal)

/-- **Flagship Theorem 3 — Linear-vs.-Intuitionistic Sharpness & Kernel-Checked Witnesses:**
contrasts the exact unprovability of linear duplication (`A ⊸ A ⊗ A`) and linear discarding
(`A ⊸ I`) for atomic linear `A` against the explicit inhabitability of `!A ⊸ !A ⊗ !A` and
`!A ⊸ I` via `!A := F(G(A))`, paired with concrete `rfl`/`decide`-verified CBV traces. -/
theorem benton95_linear_sharpness_theorem (n : Nat) :
    (¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E (LTy.tens (LTy.atomL n) (LTy.atomL n))) ∧
    (¬ ∃ E : LTerm, HasTypeL [] [] E
      (LTy.lolli (LTy.atomL n) (LTy.tens (LTy.atomL n) (LTy.atomL n)))) ∧
    (¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E LTy.unitL) ∧
    (¬ ∃ E : LTerm, HasTypeL [] [] E (LTy.lolli (LTy.atomL n) LTy.unitL)) ∧
    HasTypeL [] [] (illContractTerm (LTy.atomL n))
      (LTy.lolli (bang (LTy.atomL n)) (LTy.tens (bang (LTy.atomL n)) (bang (LTy.atomL n)))) ∧
    HasTypeL [] [] (illWeakenTerm (LTy.atomL n)) (LTy.lolli (bang (LTy.atomL n)) LTy.unitL) ∧
    (evalLFuel 5 (LTerm.appL (illDerelictTerm LTy.unitL) bangStarVal) = LTerm.starL ∧
     evalLFuel 5 (LTerm.appL (illContractTerm LTy.unitL) bangStarVal) =
       LTerm.pairL bangStarVal bangStarVal ∧
     evalLFuel 5 (LTerm.appL (illWeakenTerm LTy.unitL) bangStarVal) = LTerm.starL ∧
     evalLFuel 5 (LTerm.appL (illDigTerm LTy.unitL) bangStarVal) =
       LTerm.liftF (ITerm.boxG bangStarVal)) :=
  ⟨(benton95_no_linear_duplication n).1,
   (benton95_no_linear_duplication n).2,
   (benton95_no_linear_discarding n).1,
   (benton95_no_linear_discarding n).2,
   ⟨der_illContract (LTy.atomL n)⟩,
   ⟨der_illWeaken (LTy.atomL n)⟩,
   ⟨benton95_concrete_reduction_witnesses.1,
    benton95_concrete_reduction_witnesses.2.2.1,
    benton95_concrete_reduction_witnesses.2.1,
    benton95_concrete_reduction_witnesses.2.2.2.1⟩⟩

end PNP.Benton95ComonadAndSoundnessTheorem

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PD01DualContextModalCore
import PNP.PD01PossibilityAndLaxCore

/-!
# Kripke Soundness, Sharpness Separations, & `λ^{□}` Strong Normalization (Pfenning & Davies 2001)

This module proves the two flagship metatheorems for Frank Pfenning and Rowan Davies's
judgmental reconstruction of intuitionistic modal logic (*A judgmental reconstruction of modal
logic*, *Mathematical Structures in Computer Science* **11**(4):511–540, August 2001,
`doi:10.1017/s0960129501003322`):

## Flagship Theorem 1 — Birelational Kripke Soundness & Non-Provability Separations

1. **Birelational Kripke Models (`KripkeModel`):**
   - Worlds `W`, intuitionistic information preorder `le` (`≤`, reflexive and transitive), modal
     accessibility `acc` (`R`, reflexive and transitive), hereditary lax accessibility `laxAcc`
     (`L ⊆ ≤`, reflexive and transitive), persistent atomic valuation `val`, and the standard
     birelational compatibility conditions `(F1)` (`R ; ≤ ⊆ ≤ ; R`), `(F2)` (`≤ ; R ⊆ R ; ≤`),
     and `(F3)` (`≤ ; L ⊆ L ; ≤`).
   - Persistence (`forces_mono`) and full **Soundness (`kripke_soundness_T`, `kripke_soundness_P`,
     `kripke_soundness_L`)**: every derivable judgment `Δ ; Γ ⊢ M : A` is forced at every world
     where `Δ` holds at all `R`-accessible worlds (from any `≤`-extension) and `Γ` holds locally.
   - Immediate corollary: **Full-System Consistency (`full_system_consistent`)**
     (`¬ ∃ M, HasTy [] [] M .bot`).
2. **Six Explicit Two-World Sharpness Separations (`kripke_non_provability_separations`):**
   - `⊬ A → □A`: local truth does not imply global validity (2-world reflexive-transitive model).
   - `⊬ ◇A → □◇A`: the `S5` negative introspection axiom fails in `IS4` (2-world non-symmetric
     model).
   - `⊬ A ∨ ¬A` and `⊬ ¬¬A → A`: classical excluded middle and double-negation elimination fail
     (2-world intuitionistic `≤`-chain model).
   - `⊬ ◯A → A`: lax truth does not collapse to truth (2-world hereditary lax model).
   - `⊬ A × ◇B → ◇(A × B)`: possibility `◇` lacks tensorial strength, formally separating `◇`
     from the strong monad `◯`.

## Flagship Theorem 2 — Strong Normalization, Canonical Forms, & Staged Computation for `λ^{□}`

1. **Staged `λ^{□}` Fragment (`HasTyBox`):**
   - Exact dual-context typing judgment over `→, ×, ⊥, □` embedding faithfully into `HasTy`
     (`hasTyBox_to_hasTy`) and preserved by small-step reduction (`hasTyBox_step`).
2. **Dual-Context Tait / Girard Reducibility Candidates (`SN`, `Neutral`, `CR`, `Red`):**
   - Constructive strong normalization (`SN M := Acc (fun M' M => StepT M M') M`), Girard
     candidate axioms `CR` coupled with truth well-scopedness `HasWellScoped`, and the dual-context
     Fundamental Theorem (`fundamental_reducibility`).
   - **Strong Normalization Theorem (`lambdaBox_strong_normalization`):** every well-typed `λ^{□}`
     term is strongly normalizing (`HasTyBox Δ Γ M A → SN M`).
   - **Constructive Normalization to Canonical Normal Forms (`lambdaBox_exists_normal`,
     `lambdaBox_canonical_forms`):** via a verified leftmost-outermost step function `stepOnce?`,
     every closed `λ^{□}` term of type `A → B`, `□A`, or `A × B` reduces to a canonical normal
     `lam`, `box`, or `pair` value, and `· ; · ⊢_{λ^{□}} M : ⊥` is impossible purely syntactically.
3. **Kernel-Checked Staged Computation Traces (`rfl` / `decide` + `MultiStepT`):**
   - Verified evaluation traces for `S4` axioms `K`, `T`, `4`, and a typed staged power /
     iterated-composition generator `stagedPow n : □(A → A) → □(A → A)` specializing exponents
     `n = 0, 1, 2, 3` into residual boxed code (following Davies & Pfenning 2001 JACM).

## Prior Art & Citations

- F. Pfenning and R. Davies, *A judgmental reconstruction of modal logic*, MSCS 11(4):511–540,
  2001, `doi:10.1017/s0960129501003322`.
- R. Davies and F. Pfenning, *A modal analysis of staged computation*, J. ACM 48(3):555–604,
  2001, `doi:10.1145/382780.382785`.
- G. Plotkin and C. Stirling, *A framework for intuitionistic modal logics*, TARK 1986; A. K.
  Simpson, *The Proof Theory and Semantics of Intuitionistic Modal Logic*, PhD thesis,
  Edinburgh, 1994; G. M. Bierman and V. de Paiva, *On an intuitionistic modal logic*, Studia
  Logica 65:383–416, 2000; M. Fairtlough and M. Mendler, *Propositional lax logic*, Information
  and Computation 137(1):1–33, 1997.
- W. W. Tait, *Intensional interpretations of functionals of finite type I*, JSL 32:198–212,
  1967; J.-Y. Girard, Y. Lafont, and P. Taylor, *Proofs and Types*, Cambridge, 1989.
- Prior mechanizations of modal Kripke semantics and normalization include developments by G. A.
  Kavvos, D. Gratzer, and J. Hu & B. Pientka.
-/

namespace PNP.PD01NormalizationKripkeSoundnessTheorem

open PNP.PD01DualContextModalCore
open PNP.PD01PossibilityAndLaxCore

/-! ## Part I: Birelational Kripke Semantics, Soundness, & Sharpness Separations -/

/-- A birelational Kripke model for intuitionistic `S4` extended with possibility `◇` and
hereditary lax truth `◯` (Plotkin–Stirling / Simpson / Bierman–de Paiva / Fairtlough–Mendler). -/
structure KripkeModel : Type 1 where
  -- Set of possible worlds.
  W : Type
  -- Intuitionistic information preorder `≤`.
  le : W → W → Prop
  -- Reflexivity of `≤`.
  le_refl : ∀ w, le w w
  -- Transitivity of `≤`.
  le_trans : ∀ {u v w}, le u v → le v w → le u w
  -- Modal accessibility relation `R` (`S4`: reflexive and transitive).
  acc : W → W → Prop
  -- Reflexivity of `R`.
  acc_refl : ∀ w, acc w w
  -- Transitivity of `R`.
  acc_trans : ∀ {u v w}, acc u v → acc v w → acc u w
  -- Hereditary lax accessibility relation `L` (reflexive, transitive, and `L ⊆ ≤`).
  laxAcc : W → W → Prop
  -- Reflexivity of `L`.
  laxAcc_refl : ∀ w, laxAcc w w
  -- Transitivity of `L`.
  laxAcc_trans : ∀ {u v w}, laxAcc u v → laxAcc v w → laxAcc u w
  -- Every `L`-accessible world extends the current world in the intuitionistic preorder `≤`.
  laxAcc_sub_le : ∀ {u v}, laxAcc u v → le u v
  -- Birelational frame condition `(F1)`: `R ; ≤ ⊆ ≤ ; R`.
  f1 : ∀ {x y z}, acc x y → le y z → ∃ u, le x u ∧ acc u z
  -- Birelational frame condition `(F2)`: `≤ ; R ⊆ R ; ≤`.
  f2 : ∀ {x y z}, le x y → acc x z → ∃ u, acc y u ∧ le z u
  -- Hereditary lax frame condition `(F3)`: `≤ ; L ⊆ L ; ≤`.
  f3 : ∀ {x y z}, le x y → laxAcc x z → ∃ u, laxAcc y u ∧ le z u
  -- Atomic valuation `val n w` for `P_n` at world `w`.
  val : Nat → W → Prop
  -- Intuitionistic persistence (monotonicity) of atomic valuations along `≤`.
  val_mono : ∀ {n u v}, le u v → val n u → val n v

/-- Birelational Kripke forcing `w ⊩ A` in model `M`. -/
def KripkeModel.forces (M : KripkeModel) : M.W → Ty → Prop
  | w, .atom n => M.val n w
  | _, .bot => False
  | w, .prod A B => M.forces w A ∧ M.forces w B
  | w, .sum A B => M.forces w A ∨ M.forces w B
  | w, .arr A B => ∀ w', M.le w w' → M.forces w' A → M.forces w' B
  | w, .box A => ∀ w₁ w₂, M.le w w₁ → M.acc w₁ w₂ → M.forces w₂ A
  | w, .dia A => ∃ w', M.acc w w' ∧ M.forces w' A
  | w, .lax A => ∃ w', M.laxAcc w w' ∧ M.forces w' A

/-- **Kripke Persistence (Monotonicity):** forcing of every modal formula is monotone along `≤`. -/
theorem KripkeModel.forces_mono (M : KripkeModel) {A : Ty} {w w' : M.W}
    (hle : M.le w w') (hf : M.forces w A) : M.forces w' A := by
  induction A generalizing w w' with
  | atom n => exact M.val_mono hle hf
  | bot => exact hf
  | prod _ _ ih1 ih2 => exact ⟨ih1 hle hf.1, ih2 hle hf.2⟩
  | sum _ _ ih1 ih2 =>
      cases hf with
      | inl h => exact Or.inl (ih1 hle h)
      | inr h => exact Or.inr (ih2 hle h)
  | arr _ _ _ _ =>
      intro w₂ hle₂ hA
      exact hf w₂ (M.le_trans hle hle₂) hA
  | box _ _ =>
      intro w₁ w₂ hle₁ hacc
      exact hf w₁ w₂ (M.le_trans hle hle₁) hacc
  | dia _ ih =>
      rcases hf with ⟨v, hacc, hv⟩
      rcases M.f2 hle hacc with ⟨u, hacc', hle'⟩
      exact ⟨u, hacc', ih hle' hv⟩
  | lax _ ih =>
      rcases hf with ⟨v, hlax, hv⟩
      rcases M.f3 hle hlax with ⟨u, hlax', hle'⟩
      exact ⟨u, hlax', ih hle' hv⟩

/-- A validity context `Δ` is forced at world `w` when every `A ∈ Δ` is necessarily forced
(`w ⊩ □A`), i.e., holds at all `R`-accessible worlds from any `≤`-extension of `w`. -/
def KripkeModel.vCtxForces (M : KripkeModel) (Δ : Ctx) (w : M.W) : Prop :=
  ∀ (u : Nat) (A : Ty), Δ[u]? = some A → M.forces w (.box A)

/-- A truth context `Γ` is forced at world `w` when every `A ∈ Γ` is locally forced (`w ⊩ A`). -/
def KripkeModel.tCtxForces (M : KripkeModel) (Γ : Ctx) (w : M.W) : Prop :=
  ∀ (x : Nat) (A : Ty), Γ[x]? = some A → M.forces w A

/-- `vCtxForces` is monotone along `≤`. -/
theorem KripkeModel.vCtxForces_mono (M : KripkeModel) {Δ : Ctx} {w w' : M.W}
    (hle : M.le w w') (hΔ : M.vCtxForces Δ w) : M.vCtxForces Δ w' :=
  fun u A hu => M.forces_mono hle (hΔ u A hu)

/-- `tCtxForces` is monotone along `≤`. -/
theorem KripkeModel.tCtxForces_mono (M : KripkeModel) {Γ : Ctx} {w w' : M.W}
    (hle : M.le w w') (hΓ : M.tCtxForces Γ w) : M.tCtxForces Γ w' :=
  fun x A hx => M.forces_mono hle (hΓ x A hx)

/-- `vCtxForces` transfers across modal accessibility `R` via `(F1)` and `R`-transitivity. -/
theorem KripkeModel.vCtxForces_acc (M : KripkeModel) {Δ : Ctx} {w w₁ : M.W}
    (hacc : M.acc w w₁) (hΔ : M.vCtxForces Δ w) : M.vCtxForces Δ w₁ := by
  intro u A hu v₁ v₂ hle₁ hacc₂
  rcases M.f1 hacc hle₁ with ⟨v, hle_v, hacc_v⟩
  exact hΔ u A hu v v₂ hle_v (M.acc_trans hacc_v hacc₂)

/-- Extending a forced validity context with a forced `□A` hypothesis. -/
theorem KripkeModel.vCtxForces_cons (M : KripkeModel) {Δ : Ctx} {A : Ty} {w : M.W}
    (hA : M.forces w (.box A)) (hΔ : M.vCtxForces Δ w) : M.vCtxForces (A :: Δ) w := by
  intro u B hu
  cases u with
  | zero => cases hu; exact hA
  | succ u => exact hΔ u B hu

/-- Extending a forced truth context with a forced `A` hypothesis. -/
theorem KripkeModel.tCtxForces_cons (M : KripkeModel) {Γ : Ctx} {A : Ty} {w : M.W}
    (hA : M.forces w A) (hΓ : M.tCtxForces Γ w) : M.tCtxForces (A :: Γ) w := by
  intro x B hx
  cases x with
  | zero => cases hx; exact hA
  | succ x => exact hΓ x B hx

mutual
  /-- **Flagship Theorem 1a — Birelational Kripke Soundness (Truth Judgment):**
  every derivable judgment `Δ ; Γ ⊢ M : A` is forced at every world `w` of every birelational
  Kripke model satisfying `Δ` globally (`vCtxForces`) and `Γ` locally (`tCtxForces`). -/
  theorem kripke_soundness_T (K : KripkeModel) {Δ Γ : Ctx} {M : Term} {A : Ty}
      (h : HasTy Δ Γ M A) {w : K.W} (hΔ : K.vCtxForces Δ w) (hΓ : K.tCtxForces Γ w) :
      K.forces w A := by
    cases h with
    | tvar hx => exact hΓ _ _ hx
    | vvar hu => exact hΔ _ _ hu w w (K.le_refl w) (K.acc_refl w)
    | lam hb =>
        intro w' hle hA
        exact kripke_soundness_T K hb (K.vCtxForces_mono hle hΔ)
          (K.tCtxForces_cons hA (K.tCtxForces_mono hle hΓ))
    | app hf ha =>
        exact kripke_soundness_T K hf hΔ hΓ w (K.le_refl w) (kripke_soundness_T K ha hΔ hΓ)
    | pair ha hb => exact ⟨kripke_soundness_T K ha hΔ hΓ, kripke_soundness_T K hb hΔ hΓ⟩
    | fst hp => exact (kripke_soundness_T K hp hΔ hΓ).1
    | snd hp => exact (kripke_soundness_T K hp hΔ hΓ).2
    | inl hm => exact Or.inl (kripke_soundness_T K hm hΔ hΓ)
    | inr hm => exact Or.inr (kripke_soundness_T K hm hΔ hΓ)
    | case hs hl hr =>
        cases kripke_soundness_T K hs hΔ hΓ with
        | inl hA => exact kripke_soundness_T K hl hΔ (K.tCtxForces_cons hA hΓ)
        | inr hB => exact kripke_soundness_T K hr hΔ (K.tCtxForces_cons hB hΓ)
    | abort hm => exact (kripke_soundness_T K hm hΔ hΓ).elim
    | box hm =>
        intro w₁ w₂ hle hacc
        have hΔ₁ := K.vCtxForces_mono hle hΔ
        have hΔ₂ := K.vCtxForces_acc hacc hΔ₁
        exact kripke_soundness_T K hm hΔ₂ (fun _ _ hx => by simp at hx)
    | letbox hs hb =>
        have hbox := kripke_soundness_T K hs hΔ hΓ
        exact kripke_soundness_T K hb (K.vCtxForces_cons hbox hΔ) hΓ
    | dia he => exact kripke_soundness_P K he hΔ hΓ
    | val hl => exact kripke_soundness_L K hl hΔ hΓ

  /-- **Flagship Theorem 1b — Birelational Kripke Soundness (Possibility Judgment):**
  `Δ ; Γ ⊢ E ÷ A` implies `w ⊩ ◇A`. -/
  theorem kripke_soundness_P (K : KripkeModel) {Δ Γ : Ctx} {E : PossTerm} {A : Ty}
      (h : HasPoss Δ Γ E A) {w : K.W} (hΔ : K.vCtxForces Δ w) (hΓ : K.tCtxForces Γ w) :
      K.forces w (.dia A) := by
    cases h with
    | poss hm => exact ⟨w, K.acc_refl w, kripke_soundness_T K hm hΔ hΓ⟩
    | letdia hs he =>
        rcases kripke_soundness_T K hs hΔ hΓ with ⟨w₁, hacc₁, hA₁⟩
        have hΔ₁ := K.vCtxForces_acc hacc₁ hΔ
        have hΓ₁ : K.tCtxForces [_] w₁ := K.tCtxForces_cons hA₁ (fun _ _ hx => by simp at hx)
        rcases kripke_soundness_P K he hΔ₁ hΓ₁ with ⟨w₂, hacc₂, hC₂⟩
        exact ⟨w₂, K.acc_trans hacc₁ hacc₂, hC₂⟩
    | letboxP hs he =>
        have hbox := kripke_soundness_T K hs hΔ hΓ
        exact kripke_soundness_P K he (K.vCtxForces_cons hbox hΔ) hΓ

  /-- **Flagship Theorem 1c — Birelational Kripke Soundness (Lax Truth Judgment):**
  `Δ ; Γ ⊢ L : A lax` implies `w ⊩ ◯A`. -/
  theorem kripke_soundness_L (K : KripkeModel) {Δ Γ : Ctx} {L : LaxTerm} {A : Ty}
      (h : HasLax Δ Γ L A) {w : K.W} (hΔ : K.vCtxForces Δ w) (hΓ : K.tCtxForces Γ w) :
      K.forces w (.lax A) := by
    cases h with
    | ret hm => exact ⟨w, K.laxAcc_refl w, kripke_soundness_T K hm hΔ hΓ⟩
    | letval hs hl =>
        rcases kripke_soundness_T K hs hΔ hΓ with ⟨w₁, hlax₁, hA₁⟩
        have hle₁ := K.laxAcc_sub_le hlax₁
        have hΔ₁ := K.vCtxForces_mono hle₁ hΔ
        have hΓ₁ := K.tCtxForces_cons hA₁ (K.tCtxForces_mono hle₁ hΓ)
        rcases kripke_soundness_L K hl hΔ₁ hΓ₁ with ⟨w₂, hlax₂, hC₂⟩
        exact ⟨w₂, K.laxAcc_trans hlax₁ hlax₂, hC₂⟩
    | letboxL hs hl =>
        have hbox := kripke_soundness_T K hs hΔ hΓ
        exact kripke_soundness_L K hl (K.vCtxForces_cons hbox hΔ) hΓ
end

/-- Closed-term soundness helper: any closed derivation `· ; · ⊢ M : A` is forced at every world
of every birelational Kripke model. -/
theorem kripke_soundness_closed (K : KripkeModel) {M : Term} {A : Ty}
    (h : HasTy [] [] M A) (w : K.W) : K.forces w A :=
  kripke_soundness_T K h (fun _ _ hu => by simp at hu) (fun _ _ hx => by simp at hx)

/-- One-world trivial Kripke model witnessing consistency of the full modal + lax system. -/
def trivialKripkeModel : KripkeModel where
  W := Unit
  le := fun _ _ => True
  le_refl := fun _ => trivial
  le_trans := fun _ _ => trivial
  acc := fun _ _ => True
  acc_refl := fun _ => trivial
  acc_trans := fun _ _ => trivial
  laxAcc := fun _ _ => True
  laxAcc_refl := fun _ => trivial
  laxAcc_trans := fun _ _ => trivial
  laxAcc_sub_le := fun _ => trivial
  f1 := fun _ _ => ⟨(), trivial, trivial⟩
  f2 := fun _ _ => ⟨(), trivial, trivial⟩
  f3 := fun _ _ => ⟨(), trivial, trivial⟩
  val := fun _ _ => False
  val_mono := fun _ h => h

/-- **Full-System Consistency:** falsity `⊥` is not provable in the empty dual context `· ; ·`
of the full dual-context intuitionistic `S4` + possibility + lax system. -/
theorem full_system_consistent : ¬ ∃ M : Term, HasTy [] [] M .bot := by
  rintro ⟨M, hM⟩
  exact kripke_soundness_closed trivialKripkeModel hM ()

/-! ### Explicit Two-World Countermodels & Non-Provability Separations -/

/-- Two-world reflexive-transitive non-symmetric modal countermodel (`false R true`, `≤ = (=)`,
`P_0` true only at `false`, `P_1` true only at `true`). Refutes `A → □A`, `◇A → □◇A` (`S5`),
and `A × ◇B → ◇(A × B)`. -/
def modalTwoWorldModel : KripkeModel where
  W := Bool
  le := Eq
  le_refl := fun _ => rfl
  le_trans := Eq.trans
  acc := fun a b => a = b ∨ (a = false ∧ b = true)
  acc_refl := fun _ => Or.inl rfl
  acc_trans := by
    intro u v w h1 h2
    cases h1 with
    | inl h => subst h; exact h2
    | inr h =>
        rcases h with ⟨rfl, rfl⟩
        cases h2 with
        | inl h => subst h; exact Or.inr ⟨rfl, rfl⟩
        | inr h => cases h.1
  laxAcc := Eq
  laxAcc_refl := fun _ => rfl
  laxAcc_trans := Eq.trans
  laxAcc_sub_le := fun h => h
  f1 := by
    intro x y z hacc hle; subst hle; exact ⟨x, rfl, hacc⟩
  f2 := by
    intro x y z hle hacc; subst hle; exact ⟨z, hacc, rfl⟩
  f3 := by
    intro x y z hle hlax; subst hle; subst hlax; exact ⟨x, rfl, rfl⟩
  val := fun n w => if n = 0 then w = false else w = true
  val_mono := by intro n u v hle hv; subst hle; exact hv

/-- Two-world intuitionistic information chain (`false ≤ true`, `R = (=)`, `L = (≤)`, `P_0` true
only at `true`). Refutes `A ∨ ¬A`, `¬¬A → A`, and `◯A → A`. -/
def intuitTwoWorldModel : KripkeModel where
  W := Bool
  le := fun a b => a = b ∨ (a = false ∧ b = true)
  le_refl := fun _ => Or.inl rfl
  le_trans := by
    intro u v w h1 h2
    cases h1 with
    | inl h => subst h; exact h2
    | inr h =>
        rcases h with ⟨rfl, rfl⟩
        cases h2 with
        | inl h => subst h; exact Or.inr ⟨rfl, rfl⟩
        | inr h => cases h.1
  acc := Eq
  acc_refl := fun _ => rfl
  acc_trans := Eq.trans
  laxAcc := fun a b => a = b ∨ (a = false ∧ b = true)
  laxAcc_refl := fun _ => Or.inl rfl
  laxAcc_trans := by
    intro u v w h1 h2
    cases h1 with
    | inl h => subst h; exact h2
    | inr h =>
        rcases h with ⟨rfl, rfl⟩
        cases h2 with
        | inl h => subst h; exact Or.inr ⟨rfl, rfl⟩
        | inr h => cases h.1
  laxAcc_sub_le := fun h => h
  f1 := by
    intro x y z hacc hle; subst hacc; exact ⟨z, hle, rfl⟩
  f2 := by
    intro x y z hle hacc; subst hacc; exact ⟨y, rfl, hle⟩
  f3 := by
    intro x y z hle hlax
    cases y with
    | true =>
        refine ⟨true, Or.inl rfl, ?_⟩
        cases z with
        | true => exact Or.inl rfl
        | false => exact Or.inr ⟨rfl, rfl⟩
    | false =>
        cases hle with
        | inl h => subst h; exact ⟨z, hlax, Or.inl rfl⟩
        | inr h => cases h.2
  val := fun _ w => w = true
  val_mono := by
    intro n u v hle hv
    subst hv
    cases hle with
    | inl h => exact h.symm
    | inr h => cases h.1

/-- **Separation 1 (`⊬ A → □A`):** local truth does not imply global validity. -/
theorem not_provable_truth_to_box :
    ¬ ∃ M : Term, HasTy [] [] M (.arr (.atom 0) (.box (.atom 0))) := by
  rintro ⟨M, hM⟩
  have hf := kripke_soundness_closed modalTwoWorldModel hM false
  have hbox := hf false rfl (by simp [KripkeModel.forces, modalTwoWorldModel])
  have htrue := hbox false true rfl (Or.inr ⟨rfl, rfl⟩)
  simp [KripkeModel.forces, modalTwoWorldModel] at htrue

/-- **Separation 2 (`⊬ ◇A → □◇A`):** the `S5` axiom fails in intuitionistic `S4`. -/
theorem not_provable_s5_axiom :
    ¬ ∃ M : Term, HasTy [] [] M (.arr (.dia (.atom 0)) (.box (.dia (.atom 0)))) := by
  rintro ⟨M, hM⟩
  have hf := kripke_soundness_closed modalTwoWorldModel hM false
  have hdia : modalTwoWorldModel.forces false (.dia (.atom 0)) :=
    ⟨false, Or.inl rfl, by simp [KripkeModel.forces, modalTwoWorldModel]⟩
  have hbox := hf false rfl hdia
  rcases hbox false true rfl (Or.inr ⟨rfl, rfl⟩) with ⟨w, hacc, hw⟩
  cases hacc with
  | inl heq =>
      subst heq
      simp [KripkeModel.forces, modalTwoWorldModel] at hw
  | inr hpair => cases hpair.1

/-- **Separation 3 (`⊬ A ∨ ¬A`):** law of excluded middle fails (intuitionistic non-classicality). -/
theorem not_provable_lem :
    ¬ ∃ M : Term, HasTy [] [] M (.sum (.atom 0) (.neg (.atom 0))) := by
  rintro ⟨M, hM⟩
  cases kripke_soundness_closed intuitTwoWorldModel hM false with
  | inl hA => simp [KripkeModel.forces, intuitTwoWorldModel] at hA
  | inr hneg =>
      exact hneg true (Or.inr ⟨rfl, rfl⟩) (by simp [KripkeModel.forces, intuitTwoWorldModel])

/-- **Separation 4 (`⊬ ¬¬A → A`):** double-negation elimination fails (intuitionistic
non-classicality). -/
theorem not_provable_dne :
    ¬ ∃ M : Term, HasTy [] [] M (.arr (.neg (.neg (.atom 0))) (.atom 0)) := by
  rintro ⟨M, hM⟩
  have hf := kripke_soundness_closed intuitTwoWorldModel hM false
  have hdne : intuitTwoWorldModel.forces false (.neg (.neg (.atom 0))) := by
    intro w _ hneg
    have hle_true : intuitTwoWorldModel.le w true := by
      cases w with
      | false => exact Or.inr ⟨rfl, rfl⟩
      | true => exact Or.inl rfl
    exact hneg true hle_true (by simp [KripkeModel.forces, intuitTwoWorldModel])
  have hA := hf false (Or.inl rfl) hdne
  simp [KripkeModel.forces, intuitTwoWorldModel] at hA

/-- **Separation 5 (`⊬ ◯A → A`):** lax truth does not collapse to truth. -/
theorem not_provable_lax_to_truth :
    ¬ ∃ M : Term, HasTy [] [] M (.arr (.lax (.atom 0)) (.atom 0)) := by
  rintro ⟨M, hM⟩
  have hf := kripke_soundness_closed intuitTwoWorldModel hM false
  have hlax : intuitTwoWorldModel.forces false (.lax (.atom 0)) :=
    ⟨true, Or.inr ⟨rfl, rfl⟩, by simp [KripkeModel.forces, intuitTwoWorldModel]⟩
  have hA := hf false (Or.inl rfl) hlax
  simp [KripkeModel.forces, intuitTwoWorldModel] at hA

/-- **Separation 6 (`⊬ A × ◇B → ◇(A × B)`):** possibility `◇` lacks tensorial strength,
formally separating `◇` from the strong monad `◯`. -/
theorem not_provable_dia_strength :
    ¬ ∃ M : Term, HasTy [] [] M
      (.arr (.prod (.atom 0) (.dia (.atom 1))) (.dia (.prod (.atom 0) (.atom 1)))) := by
  rintro ⟨M, hM⟩
  have hf := kripke_soundness_closed modalTwoWorldModel hM false
  have harg : modalTwoWorldModel.forces false (.prod (.atom 0) (.dia (.atom 1))) :=
    ⟨by simp [KripkeModel.forces, modalTwoWorldModel],
     ⟨true, Or.inr ⟨rfl, rfl⟩, by simp [KripkeModel.forces, modalTwoWorldModel]⟩⟩
  rcases hf false rfl harg with ⟨w, _, hw0, hw1⟩
  cases w with
  | false => simp [KripkeModel.forces, modalTwoWorldModel] at hw1
  | true => simp [KripkeModel.forces, modalTwoWorldModel] at hw0

/-- **Flagship Theorem 1 Summary (`kripke_non_provability_separations`):**
packages consistency and all six sharp two-world Kripke non-provability separations. -/
theorem kripke_non_provability_separations :
    (¬ ∃ M : Term, HasTy [] [] M .bot) ∧
    (¬ ∃ M : Term, HasTy [] [] M (.arr (.atom 0) (.box (.atom 0)))) ∧
    (¬ ∃ M : Term, HasTy [] [] M (.arr (.dia (.atom 0)) (.box (.dia (.atom 0))))) ∧
    (¬ ∃ M : Term, HasTy [] [] M (.sum (.atom 0) (.neg (.atom 0)))) ∧
    (¬ ∃ M : Term, HasTy [] [] M (.arr (.neg (.neg (.atom 0))) (.atom 0))) ∧
    (¬ ∃ M : Term, HasTy [] [] M (.arr (.lax (.atom 0)) (.atom 0))) ∧
    (¬ ∃ M : Term, HasTy [] [] M
      (.arr (.prod (.atom 0) (.dia (.atom 1))) (.dia (.prod (.atom 0) (.atom 1))))) :=
  ⟨full_system_consistent, not_provable_truth_to_box, not_provable_s5_axiom,
   not_provable_lem, not_provable_dne, not_provable_lax_to_truth, not_provable_dia_strength⟩

/-! ## Part II: Strong Normalization & Canonical Normal Forms for `λ^{□}` -/

/-- Dual-context typing judgment `Δ ; Γ ⊢_{λ^{□}} M : A` for the staged intuitionistic `S4`
calculus `λ^{□}` (functions, products, falsity, and necessity `□`). -/
inductive HasTyBox : Ctx → Ctx → Term → Ty → Prop where
  -- Truth variable.
  | tvar {Δ Γ : Ctx} {x : Nat} {A : Ty} :
      Γ[x]? = some A → HasTyBox Δ Γ (.tvar x) A
  -- Validity variable.
  | vvar {Δ Γ : Ctx} {u : Nat} {A : Ty} :
      Δ[u]? = some A → HasTyBox Δ Γ (.vvar u) A
  -- Implication introduction.
  | lam {Δ Γ : Ctx} {A B : Ty} {b : Term} :
      HasTyBox Δ (A :: Γ) b B → HasTyBox Δ Γ (.lam A b) (.arr A B)
  -- Implication elimination.
  | app {Δ Γ : Ctx} {A B : Ty} {f a : Term} :
      HasTyBox Δ Γ f (.arr A B) → HasTyBox Δ Γ a A → HasTyBox Δ Γ (.app f a) B
  -- Product introduction.
  | pair {Δ Γ : Ctx} {A B : Ty} {a b : Term} :
      HasTyBox Δ Γ a A → HasTyBox Δ Γ b B → HasTyBox Δ Γ (.pair a b) (.prod A B)
  -- Left projection.
  | fst {Δ Γ : Ctx} {A B : Ty} {p : Term} :
      HasTyBox Δ Γ p (.prod A B) → HasTyBox Δ Γ (.fst p) A
  -- Right projection.
  | snd {Δ Γ : Ctx} {A B : Ty} {p : Term} :
      HasTyBox Δ Γ p (.prod A B) → HasTyBox Δ Γ (.snd p) B
  -- Falsity elimination.
  | abort {Δ Γ : Ctx} {C : Ty} {m : Term} :
      HasTyBox Δ Γ m .bot → HasTyBox Δ Γ (.abort C m) C
  -- Necessity introduction (`□I`): clears local truth context `Γ`.
  | box {Δ Γ : Ctx} {A : Ty} {m : Term} :
      HasTyBox Δ [] m A → HasTyBox Δ Γ (.box m) (.box A)
  -- Necessity elimination (`□E`).
  | letbox {Δ Γ : Ctx} {A C : Ty} {s b : Term} :
      HasTyBox Δ Γ s (.box A) →
      HasTyBox (A :: Δ) Γ b C →
      HasTyBox Δ Γ (.letbox s b) C

/-- Faithful inclusion of `λ^{□}` derivations into the full dual-context judgment `HasTy`. -/
theorem hasTyBox_to_hasTy {Δ Γ : Ctx} {M : Term} {A : Ty} (h : HasTyBox Δ Γ M A) :
    HasTy Δ Γ M A := by
  induction h with
  | tvar hx => exact .tvar hx
  | vvar hu => exact .vvar hu
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | abort _ ih => exact .abort ih
  | box _ ih => exact .box ih
  | letbox _ _ ihs ihb => exact .letbox ihs ihb

/-- Simultaneous renaming preserves `HasTyBox`. -/
theorem hasTyBox_ren {Δ Δ' Γ Γ' : Ctx} {ρv ρt : Nat → Nat} {M : Term} {A : Ty}
    (h : HasTyBox Δ Γ M A) (hρv : RenTyped ρv Δ Δ') (hρt : RenTyped ρt Γ Γ') :
    HasTyBox Δ' Γ' (renT ρv ρt M) A := by
  induction h generalizing Δ' Γ' ρv ρt with
  | tvar hx => exact .tvar (hρt _ _ hx)
  | vvar hu => exact .vvar (hρv _ _ hu)
  | lam _ ih => exact .lam (ih hρv (renTyped_lift hρt _))
  | app _ _ ihf iha => exact .app (ihf hρv hρt) (iha hρv hρt)
  | pair _ _ iha ihb => exact .pair (iha hρv hρt) (ihb hρv hρt)
  | fst _ ih => exact .fst (ih hρv hρt)
  | snd _ ih => exact .snd (ih hρv hρt)
  | abort _ ih => exact .abort (ih hρv hρt)
  | box _ ih => exact .box (ih hρv (renTyped_id []))
  | letbox _ _ ihs ihb => exact .letbox (ihs hρv hρt) (ihb (renTyped_lift hρv _) hρt)

/-- Simultaneous substitution preserves `HasTyBox`. -/
theorem hasTyBox_sub {Δ Δ' Γ Γ' : Ctx} {σv σt : Nat → Term} {M : Term} {A : Ty}
    (h : HasTyBox Δ Γ M A)
    (hσv : ∀ u B, Δ[u]? = some B → HasTyBox Δ' [] (σv u) B)
    (hσt : ∀ x B, Γ[x]? = some B → HasTyBox Δ' Γ' (σt x) B) :
    HasTyBox Δ' Γ' (subT σv σt M) A := by
  induction h generalizing Δ' Γ' σv σt with
  | tvar hx => exact hσt _ _ hx
  | vvar hu =>
      have h' := hasTyBox_ren (hσv _ _ hu) (renTyped_id Δ') (renTyped_nil id Γ')
      simpa [subT, renT_id] using h'
  | lam _ ih =>
      refine .lam (ih hσv ?_)
      intro x B hx
      cases x with
      | zero => exact .tvar hx
      | succ x => exact hasTyBox_ren (hσt x B hx) (renTyped_id Δ') (renTyped_shift _ Γ')
  | app _ _ ihf iha => exact .app (ihf hσv hσt) (iha hσv hσt)
  | pair _ _ iha ihb => exact .pair (iha hσv hσt) (ihb hσv hσt)
  | fst _ ih => exact .fst (ih hσv hσt)
  | snd _ ih => exact .snd (ih hσv hσt)
  | abort _ ih => exact .abort (ih hσv hσt)
  | box _ ih => exact .box (ih hσv (fun _ _ hx => by simp at hx))
  | letbox _ _ ihs ihb =>
      refine .letbox (ihs hσv hσt) (ihb ?_ ?_)
      · intro u B hu
        cases u with
        | zero => exact .vvar hu
        | succ u => exact hasTyBox_ren (hσv u B hu) (renTyped_shift _ Δ') (renTyped_id [])
      · intro x B hx
        exact hasTyBox_ren (hσt x B hx) (renTyped_shift _ Δ') (renTyped_id Γ')

/-- Subject reduction for the `λ^{□}` fragment (`StepT` preserves `HasTyBox`). -/
theorem hasTyBox_step {Δ Γ : Ctx} {M M' : Term} {A : Ty}
    (h : HasTyBox Δ Γ M A) (hs : StepT M M') : HasTyBox Δ Γ M' A := by
  induction h generalizing M' with
  | tvar _ => cases hs
  | vvar _ => cases hs
  | lam _ ih =>
      cases hs with
      | lam_cong hb => exact .lam (ih hb)
  | app hf ha ihf iha =>
      cases hs with
      | app_lam _ _ _ =>
          cases hf with
          | lam hb =>
              refine hasTyBox_sub hb (fun _ _ hu => .vvar hu) ?_
              intro x B hx
              cases x with
              | zero => cases hx; exact ha
              | succ x => exact .tvar hx
      | app_l hstep => exact .app (ihf hstep) ha
      | app_r hstep => exact .app hf (iha hstep)
  | pair ha hb iha ihb =>
      cases hs with
      | pair_l hstep => exact .pair (iha hstep) hb
      | pair_r hstep => exact .pair ha (ihb hstep)
  | fst hp ih =>
      cases hs with
      | fst_pair _ _ => cases hp with | pair ha _ => exact ha
      | fst_cong hstep => exact .fst (ih hstep)
  | snd hp ih =>
      cases hs with
      | snd_pair _ _ => cases hp with | pair _ hb => exact hb
      | snd_cong hstep => exact .snd (ih hstep)
  | abort _ ih =>
      cases hs with
      | abort_cong hstep => exact .abort (ih hstep)
  | box _ ih =>
      cases hs with
      | box_cong hstep => exact .box (ih hstep)
  | letbox hs₀ hb ihs ihb =>
      cases hs with
      | letbox_box _ _ =>
          cases hs₀ with
          | box hm =>
              refine hasTyBox_sub hb ?_ (fun _ _ hx => .tvar hx)
              intro u B hu
              cases u with
              | zero => cases hu; exact hm
              | succ u => exact .vvar hu
      | letbox_s hstep => exact .letbox (ihs hstep) hb
      | letbox_b hstep => exact .letbox hs₀ (ihb hstep)

/-- Multi-step subject reduction for `λ^{□}`. -/
theorem hasTyBox_multiStep {Δ Γ : Ctx} {M M' : Term} {A : Ty}
    (h : HasTyBox Δ Γ M A) (hm : MultiStepT M M') : HasTyBox Δ Γ M' A := by
  induction hm with
  | refl => exact h
  | step hs _ ih => exact ih (hasTyBox_step h hs)

/-! ### Strong Normalization (`SN`), `HasWellScoped`, `Neutral`, & Girard Candidates (`CR`) -/

/-- Strong normalization predicate: `M` has no infinite `StepT`-reduction sequence. -/
def SN (M : Term) : Prop :=
  Acc (fun M' M => StepT M M') M

/-- Normal form predicate: `M` admits no outgoing `StepT` reduction. -/
def Normal (M : Term) : Prop :=
  ∀ M', ¬ StepT M M'

/-- Existential truth well-scopedness `HasWellScoped M`: `M` is well-scoped at some finite truth
context depth `k` (in particular, every `box` body inside `M` has zero free truth variables). -/
def HasWellScoped (M : Term) : Prop :=
  ∃ k, WellScopedT k M

/-- `HasWellScoped` is preserved by `StepT`. -/
theorem hasWellScoped_step {M M' : Term} (h : HasWellScoped M) (hs : StepT M M') :
    HasWellScoped M' :=
  let ⟨k, hk⟩ := h
  ⟨k, stepT_wellScoped hk hs⟩

/-- `HasWellScoped` is preserved by `MultiStepT`. -/
theorem hasWellScoped_multiStep {M M' : Term} (h : HasWellScoped M) (hm : MultiStepT M M') :
    HasWellScoped M' := by
  induction hm with
  | refl => exact h
  | step hs _ ih => exact ih (hasWellScoped_step h hs)

/-- `HasWellScoped` for `tvar`. -/
theorem hasWellScoped_tvar (x : Nat) : HasWellScoped (.tvar x) :=
  ⟨x + 1, Nat.lt_succ_self x⟩

/-- `HasWellScoped` for `vvar`. -/
theorem hasWellScoped_vvar (u : Nat) : HasWellScoped (.vvar u) :=
  ⟨0, trivial⟩

/-- `HasWellScoped` for `app`. -/
theorem hasWellScoped_app {f a : Term} (hf : HasWellScoped f) (ha : HasWellScoped a) :
    HasWellScoped (.app f a) := by
  rcases hf with ⟨k₁, hk₁⟩
  rcases ha with ⟨k₂, hk₂⟩
  exact ⟨Nat.max k₁ k₂, wellScopedT_mono hk₁ (Nat.le_max_left _ _),
    wellScopedT_mono hk₂ (Nat.le_max_right _ _)⟩

/-- `HasWellScoped` for `pair`. -/
theorem hasWellScoped_pair {a b : Term} (ha : HasWellScoped a) (hb : HasWellScoped b) :
    HasWellScoped (.pair a b) := by
  rcases ha with ⟨k₁, hk₁⟩
  rcases hb with ⟨k₂, hk₂⟩
  exact ⟨Nat.max k₁ k₂, wellScopedT_mono hk₁ (Nat.le_max_left _ _),
    wellScopedT_mono hk₂ (Nat.le_max_right _ _)⟩

/-- `HasWellScoped` for `letbox`. -/
theorem hasWellScoped_letbox {s b : Term} (hs : HasWellScoped s) (hb : HasWellScoped b) :
    HasWellScoped (.letbox s b) := by
  rcases hs with ⟨k₁, hk₁⟩
  rcases hb with ⟨k₂, hk₂⟩
  exact ⟨Nat.max k₁ k₂, wellScopedT_mono hk₁ (Nat.le_max_left _ _),
    wellScopedT_mono hk₂ (Nat.le_max_right _ _)⟩

/-- Parallel substitution preserves `StepT` on any well-scoped term for truth-closed `σv`. -/
theorem stepT_sub {k : Nat} {σv σt : Nat → Term} {M M' : Term}
    (hws : WellScopedT k M) (hσv : ValidSubClosed σv) (hs : StepT M M') :
    StepT (subT σv σt M) (subT σv σt M') := by
  cases hs with
  | app_lam A b a =>
      rw [subT_substTT hσv]
      exact .app_lam A _ _
  | fst_pair a b => exact .fst_pair _ _
  | snd_pair a b => exact .snd_pair _ _
  | case_inl B m l r =>
      rw [subT_substTT hσv]
      exact .case_inl B _ _ _
  | case_inr A m l r =>
      rw [subT_substTT hσv]
      exact .case_inr A _ _ _
  | letbox_box m b =>
      dsimp only [WellScopedT] at hws
      rw [subT_substVT hσv hws.1]
      exact .letbox_box _ _
  | lam_cong hstep => exact .lam_cong (stepT_sub hws hσv hstep)
  | app_l hstep => exact .app_l (stepT_sub hws.1 hσv hstep)
  | app_r hstep => exact .app_r (stepT_sub hws.2 hσv hstep)
  | pair_l hstep => exact .pair_l (stepT_sub hws.1 hσv hstep)
  | pair_r hstep => exact .pair_r (stepT_sub hws.2 hσv hstep)
  | fst_cong hstep => exact .fst_cong (stepT_sub hws hσv hstep)
  | snd_cong hstep => exact .snd_cong (stepT_sub hws hσv hstep)
  | inl_cong hstep => exact .inl_cong (stepT_sub hws hσv hstep)
  | inr_cong hstep => exact .inr_cong (stepT_sub hws hσv hstep)
  | case_s hstep => exact .case_s (stepT_sub hws.1 hσv hstep)
  | case_l hstep => exact .case_l (stepT_sub hws.2.1 hσv hstep)
  | case_r hstep => exact .case_r (stepT_sub hws.2.2 hσv hstep)
  | abort_cong hstep => exact .abort_cong (stepT_sub hws hσv hstep)
  | box_cong hstep => exact .box_cong (stepT_sub hws hσv hstep)
  | letbox_s hstep => exact .letbox_s (stepT_sub hws.1 hσv hstep)
  | letbox_b hstep => exact .letbox_b (stepT_sub hws.2 (validSubClosed_lift hσv) hstep)
  | dia_cong hstep =>
      exact .dia_cong (stepP_sub hws hσv hstep)
  | val_cong hstep =>
      exact .val_cong (stepL_sub hws hσv hstep)
where
  stepP_sub {k : Nat} {σv σt : Nat → Term} {E E' : PossTerm}
      (hws : WellScopedP k E) (hσv : ValidSubClosed σv) (hs : StepP E E') :
      StepP (subP σv σt E) (subP σv σt E') := by
    cases hs with
    | letdia_dia e f =>
        dsimp only [WellScopedP, WellScopedT] at hws
        rw [subP_substPoss hσv hws.2]
        exact .letdia_dia _ _
    | letboxP_box m e =>
        dsimp only [WellScopedP, WellScopedT] at hws
        rw [subP_substVP hσv hws.1]
        exact .letboxP_box _ _
    | poss_cong hstep => exact .poss_cong (stepT_sub hws hσv hstep)
    | letdia_s hstep => exact .letdia_s (stepT_sub hws.1 hσv hstep)
    | letdia_e hstep => exact .letdia_e (stepP_sub hws.2 hσv hstep)
    | letboxP_s hstep => exact .letboxP_s (stepT_sub hws.1 hσv hstep)
    | letboxP_e hstep => exact .letboxP_e (stepP_sub hws.2 (validSubClosed_lift hσv) hstep)
  stepL_sub {k : Nat} {σv σt : Nat → Term} {L L' : LaxTerm}
      (hws : WellScopedL k L) (hσv : ValidSubClosed σv) (hs : StepL L L') :
      StepL (subL σv σt L) (subL σv σt L') := by
    cases hs with
    | letval_val l₁ l₂ =>
        rw [subL_substLax hσv]
        exact .letval_val _ _
    | letboxL_box m l =>
        dsimp only [WellScopedL, WellScopedT] at hws
        rw [subL_substVL hσv hws.1]
        exact .letboxL_box _ _
    | ret_cong hstep => exact .ret_cong (stepT_sub hws hσv hstep)
    | letval_s hstep => exact .letval_s (stepT_sub hws.1 hσv hstep)
    | letval_l hstep => exact .letval_l (stepL_sub hws.2 hσv hstep)
    | letboxL_s hstep => exact .letboxL_s (stepT_sub hws.1 hσv hstep)
    | letboxL_l hstep => exact .letboxL_l (stepL_sub hws.2 (validSubClosed_lift hσv) hstep)

/-- Backward reflection of `SN` along any step-preserving map on well-scoped terms. -/
theorem sn_reflect (f : Term → Term)
    (hf : ∀ {M M'}, HasWellScoped M → StepT M M' → StepT (f M) (f M'))
    {M : Term} (hws : HasWellScoped M) (hsn : SN (f M)) : SN M := by
  generalize heq : f M = T at hsn
  induction hsn generalizing M with
  | intro T _ ih =>
      subst heq
      refine Acc.intro M (fun M' hstep => ?_)
      exact ih (f M') (hf hws hstep) (hasWellScoped_step hws hstep) rfl

/-- Strong normalization of `app M N` implies strong normalization of `M`. -/
theorem sn_of_sn_app_left {M N : Term} (hws : HasWellScoped M) (hsn : SN (.app M N)) : SN M :=
  sn_reflect (fun X => .app X N) (fun _ h => .app_l h) hws hsn

/-- Strong normalization of `fst M` implies strong normalization of `M`. -/
theorem sn_of_sn_fst {M : Term} (hws : HasWellScoped M) (hsn : SN (.fst M)) : SN M :=
  sn_reflect Term.fst (fun _ h => .fst_cong h) hws hsn

/-- Strong normalization of `substTT a M` implies strong normalization of `M`. -/
theorem sn_of_sn_substTT {a M : Term} (hws : HasWellScoped M) (hsn : SN (substTT a M)) : SN M :=
  sn_reflect (substTT a)
    (fun ⟨_, hk⟩ h => stepT_sub hk validSubClosed_vvar h) hws hsn

/-- Strong normalization of `substVT m M` (for truth-closed `m`) implies strong normalization of
`M`. -/
theorem sn_of_sn_substVT {m M : Term} (hm : WellScopedT 0 m) (hws : HasWellScoped M)
    (hsn : SN (substVT m M)) : SN M :=
  sn_reflect (substVT m)
    (fun ⟨_, hk⟩ h => stepT_sub hk (validSubClosed_cons hm validSubClosed_vvar) h) hws hsn

/-- Neutral terms in `λ^{□}`: terms that are not introduction forms (`lam`, `pair`, `box`), so
wrapping them in an eliminator cannot create a new top-level `β`-redex. -/
def Neutral : Term → Prop
  | .tvar _ => True
  | .vvar _ => True
  | .app _ _ => True
  | .fst _ => True
  | .snd _ => True
  | .abort _ _ => True
  | .letbox _ _ => True
  | _ => False

/-- Girard's three Reducibility Candidate axioms (`CR1`, `CR2`, `CR3`) paired with truth
well-scopedness. -/
structure CR (S : Term → Prop) : Prop where
  -- `CR1`: every reducible term is strongly normalizing and truth-well-scoped.
  cr1 : ∀ {M}, S M → SN M ∧ HasWellScoped M
  -- `CR2`: reducibility is preserved under forward `StepT` reduction.
  cr2 : ∀ {M M'}, S M → StepT M M' → S M'
  -- `CR3`: a well-scoped neutral term whose one-step reducts are all reducible is reducible.
  cr3 : ∀ {M}, HasWellScoped M → Neutral M → (∀ M', StepT M M' → S M') → S M

/-- Multi-step preservation of reducibility (`CR2` iterated along `MultiStepT`). -/
theorem CR.multi {S : Term → Prop} (hcr : CR S) {M M' : Term}
    (hM : S M) (hm : MultiStepT M M') : S M' := by
  induction hm with
  | refl => exact hM
  | step hs _ ih => exact ih (hcr.cr2 hM hs)

/-- Any truth variable `.tvar x` belongs to every reducibility candidate. -/
theorem CR.tvar {S : Term → Prop} (hcr : CR S) (x : Nat) : S (.tvar x) :=
  hcr.cr3 (hasWellScoped_tvar x) trivial (fun _ hs => by cases hs)

/-- Any validity variable `.vvar u` belongs to every reducibility candidate. -/
theorem CR.vvar {S : Term → Prop} (hcr : CR S) (u : Nat) : S (.vvar u) :=
  hcr.cr3 (hasWellScoped_vvar u) trivial (fun _ hs => by cases hs)

/-- The base candidate `SN ∧ HasWellScoped` satisfies `CR`. -/
theorem cr_snws : CR (fun M => SN M ∧ HasWellScoped M) where
  cr1 := fun h => h
  cr2 := fun ⟨hsn, hws⟩ hs => ⟨Acc.inv hsn hs, hasWellScoped_step hws hs⟩
  cr3 := fun hws _ hstep => ⟨Acc.intro _ (fun M' hs => (hstep M' hs).1), hws⟩

/-- Dual-context Tait/Girard logical reducibility predicate `Red A M` for `λ^{□}`. -/
def Red : Ty → Term → Prop
  | .atom _, M => SN M ∧ HasWellScoped M
  | .bot, M => SN M ∧ HasWellScoped M
  | .prod A B, M => Red A (.fst M) ∧ Red B (.snd M)
  | .arr A B, M => HasWellScoped M ∧ ∀ N, Red A N → Red B (.app M N)
  | .box A, M => SN M ∧ HasWellScoped M ∧ ∀ M₀, MultiStepT M (.box M₀) → Red A M₀
  | .sum _ _, M => SN M ∧ HasWellScoped M
  | .dia _, M => SN M ∧ HasWellScoped M
  | .lax _, M => SN M ∧ HasWellScoped M

/-- Every type's reducibility predicate `Red A` is a Girard Reducibility Candidate (`CR`). -/
theorem red_cr (A : Ty) : CR (Red A) := by
  induction A with
  | atom _ => exact cr_snws
  | bot => exact cr_snws
  | sum _ _ => exact cr_snws
  | dia _ => exact cr_snws
  | lax _ => exact cr_snws
  | prod A B ihA ihB =>
      refine ⟨?_, ?_, ?_⟩
      · intro M ⟨h1, _⟩
        rcases ihA.cr1 h1 with ⟨hsn, hws⟩
        exact ⟨sn_of_sn_fst hws hsn, hws⟩
      · intro M M' ⟨h1, h2⟩ hs
        exact ⟨ihA.cr2 h1 (.fst_cong hs), ihB.cr2 h2 (.snd_cong hs)⟩
      · intro M hws hneut hstep
        refine ⟨ihA.cr3 hws trivial ?_, ihB.cr3 hws trivial ?_⟩
        · intro T hst
          cases hst with
          | fst_pair _ _ => cases hneut
          | fst_cong hs => exact (hstep _ hs).1
        · intro T hst
          cases hst with
          | snd_pair _ _ => cases hneut
          | snd_cong hs => exact (hstep _ hs).2
  | arr A B ihA ihB =>
      refine ⟨?_, ?_, ?_⟩
      · intro M ⟨hws, hf⟩
        have h0 : Red A (.tvar 0) := ihA.tvar 0
        exact ⟨sn_of_sn_app_left hws (ihB.cr1 (hf _ h0)).1, hws⟩
      · intro M M' ⟨hws, hf⟩ hs
        exact ⟨hasWellScoped_step hws hs, fun N hN => ihB.cr2 (hf N hN) (.app_l hs)⟩
      · intro M hws hneut hstep
        refine ⟨hws, fun N hN => ?_⟩
        rcases ihA.cr1 hN with ⟨hsnN, hwsN⟩
        induction hsnN with
        | intro N _ ihN =>
            refine ihB.cr3 (hasWellScoped_app hws hwsN) trivial ?_
            intro T hst
            cases hst with
            | app_lam _ _ _ => cases hneut
            | app_l hs => exact (hstep _ hs).2 N hN
            | app_r hs => exact ihN _ hs (ihA.cr2 hN hs) (hasWellScoped_step hwsN hs)
  | box A ihA =>
      refine ⟨?_, ?_, ?_⟩
      · intro M ⟨hsn, hws, _⟩; exact ⟨hsn, hws⟩
      · intro M M' ⟨hsn, hws, hbox⟩ hs
        exact ⟨Acc.inv hsn hs, hasWellScoped_step hws hs,
          fun M₀ hm => hbox M₀ (.step hs hm)⟩
      · intro M hws hneut hstep
        refine ⟨Acc.intro M (fun M' hs => (hstep M' hs).1), hws, fun M₀ hm => ?_⟩
        cases hm with
        | refl => cases hneut
        | step hs hm' => exact (hstep _ hs).2.2 M₀ hm'

/-- Reducibility introduction rule for `pair`: `Red A a → Red B b → Red (A × B) (pair a b)`. -/
theorem red_pair_intro {A B : Ty} {a b : Term} (ha : Red A a) (hb : Red B b) :
    Red (.prod A B) (.pair a b) := by
  have hcrA := red_cr A
  have hcrB := red_cr B
  rcases hcrA.cr1 ha with ⟨hsna, hwsa⟩
  rcases hcrB.cr1 hb with ⟨hsnb, hwsb⟩
  have hfst : ∀ {a b}, SN a → SN b → Red A a → Red B b → Red A (.fst (.pair a b)) := by
    intro a b hsa hsb ha hb
    induction hsa generalizing b with
    | intro a _ iha =>
        induction hsb with
        | intro b _ ihb =>
            have hws := hasWellScoped_pair (hcrA.cr1 ha).2 (hcrB.cr1 hb).2
            refine hcrA.cr3 hws trivial ?_
            intro T hs
            cases hs with
            | fst_pair _ _ => exact ha
            | fst_cong hsp =>
                cases hsp with
                | pair_l h =>
                    exact iha _ h (Acc.intro b (fun _ hb' => (hcrB.cr1 (hcrB.cr2 hb hb')).1))
                      (hcrA.cr2 ha h) hb
                | pair_r h => exact ihb _ h (hcrB.cr2 hb h)
  have hsnd : ∀ {a b}, SN a → SN b → Red A a → Red B b → Red B (.snd (.pair a b)) := by
    intro a b hsa hsb ha hb
    induction hsa generalizing b with
    | intro a _ iha =>
        induction hsb with
        | intro b _ ihb =>
            have hws := hasWellScoped_pair (hcrA.cr1 ha).2 (hcrB.cr1 hb).2
            refine hcrB.cr3 hws trivial ?_
            intro T hs
            cases hs with
            | snd_pair _ _ => exact hb
            | snd_cong hsp =>
                cases hsp with
                | pair_l h =>
                    exact iha _ h (Acc.intro b (fun _ hb' => (hcrB.cr1 (hcrB.cr2 hb hb')).1))
                      (hcrA.cr2 ha h) hb
                | pair_r h => exact ihb _ h (hcrB.cr2 hb h)
  exact ⟨hfst hsna hsnb ha hb, hsnd hsna hsnb ha hb⟩

/-- Reducibility introduction rule for `lam`: if `substTT N body` is reducible at `B` for every
`Red A N`, then `.lam A body` is reducible at `A → B`. -/
theorem red_lam_intro {A B : Ty} {body : Term} (hws_b : HasWellScoped body)
    (hbody : ∀ N, Red A N → Red B (substTT N body)) :
    Red (.arr A B) (.lam A body) := by
  have hcrA := red_cr A
  have hcrB := red_cr B
  have hws_lam : HasWellScoped (.lam A body) := by
    rcases hws_b with ⟨k, hk⟩
    exact ⟨k, show WellScopedT (k + 1) body from wellScopedT_mono hk (Nat.le_succ k)⟩
  have hsn_b : SN body :=
    sn_of_sn_substTT hws_b (hcrB.cr1 (hbody (.tvar 0) (hcrA.tvar 0))).1
  refine ⟨hws_lam, fun N hN => ?_⟩
  have hsnN : SN N := (hcrA.cr1 hN).1
  have hmain : ∀ {body N}, SN body → SN N → HasWellScoped body →
      (∀ N', Red A N' → Red B (substTT N' body)) → Red A N →
      Red B (.app (.lam A body) N) := by
    intro body N hsnb hsnN hwsb hsub hN
    induction hsnb generalizing N with
    | intro body _ ihb =>
        induction hsnN with
        | intro N _ ihN =>
            have hws_l : HasWellScoped (.lam A body) := by
              rcases hwsb with ⟨k, hk⟩
              exact ⟨k, show WellScopedT (k + 1) body from wellScopedT_mono hk (Nat.le_succ k)⟩
            refine hcrB.cr3 (hasWellScoped_app hws_l (hcrA.cr1 hN).2) trivial ?_
            intro T hs
            cases hs with
            | app_lam _ _ _ => exact hsub N hN
            | app_l hlam =>
                cases hlam with
                | lam_cong hb' =>
                    refine ihb _ hb' (hcrA.cr1 hN).1 (hasWellScoped_step hwsb hb') ?_ hN
                    intro N' hN'
                    rcases hwsb with ⟨k, hk⟩
                    exact hcrB.cr2 (hsub N' hN') (stepT_sub hk validSubClosed_vvar hb')
            | app_r hN' => exact ihN _ hN' (hcrA.cr2 hN hN')
  exact hmain hsn_b hsnN hws_b hbody hN

/-- Reducibility elimination rule for `abort`: `Red .bot m → Red C (abort C m)`. -/
theorem red_abort_elim {C : Ty} {m : Term} (hm : Red .bot m) : Red C (.abort C m) := by
  have hcrC := red_cr C
  rcases hm with ⟨hsn, hws⟩
  induction hsn with
  | intro m _ ih =>
      refine hcrC.cr3 hws trivial ?_
      intro T hs
      cases hs with
      | abort_cong hm' => exact ih _ hm' (hasWellScoped_step hws hm')

/-- Every multi-step reduction from `.box m` stays boxed and reduces `m` inside. -/
theorem multiStepT_box_inv {m m₁ : Term} (hm : MultiStepT (.box m) (.box m₁)) :
    MultiStepT m m₁ := by
  generalize h1 : Term.box m = X at hm
  generalize h2 : Term.box m₁ = Y at hm
  induction hm generalizing m m₁ with
  | refl =>
      subst h1
      cases h2
      exact .refl _
  | step hs _ ih =>
      subst h1
      cases hs with
      | box_cong hsm => exact .step hsm (ih rfl h2)

/-- Reducibility introduction rule for `box`: `WellScopedT 0 m → Red A m → Red (□A) (box m)`. -/
theorem red_box_intro {A : Ty} {m : Term} (hws0 : WellScopedT 0 m) (hm : Red A m) :
    Red (.box A) (.box m) := by
  have hcrA := red_cr A
  have hsn_box : SN (.box m) := by
    have hsn := (hcrA.cr1 hm).1
    clear hws0 hm
    induction hsn with
    | intro m _ ih =>
        refine Acc.intro (Term.box m) (fun T hs => ?_)
        cases hs with
        | box_cong hm' => exact ih _ hm'
  refine ⟨hsn_box, ⟨0, hws0⟩, fun m₁ hmulti => ?_⟩
  exact hcrA.multi hm (multiStepT_box_inv hmulti)

/-- Reducibility elimination rule for `letbox`: if `Red (□A) s` and `substVT V body` is reducible
at `C` for every truth-closed `V` with `Red A V`, then `Red C (letbox s body)`. -/
theorem red_letbox_elim {A C : Ty} {s body : Term}
    (hs : Red (.box A) s) (hws_b : HasWellScoped body)
    (hbody : ∀ V, WellScopedT 0 V → Red A V → Red C (substVT V body)) :
    Red C (.letbox s body) := by
  have hcrBox := red_cr (.box A)
  have hcrC := red_cr C
  have hcrA := red_cr A
  have hsn_s : SN s := hs.1
  have hsn_b : SN body :=
    sn_of_sn_substVT (m := .vvar 0) trivial hws_b
      (hcrC.cr1 (hbody (.vvar 0) trivial (hcrA.vvar 0))).1
  have hmain : ∀ {s body}, SN s → SN body → Red (.box A) s → HasWellScoped body →
      (∀ V, WellScopedT 0 V → Red A V → Red C (substVT V body)) →
      Red C (.letbox s body) := by
    intro s body hsns hsnb hs hwsb hsub
    induction hsns generalizing body with
    | intro s _ ihs =>
        induction hsnb with
        | intro body _ ihb =>
            refine hcrC.cr3 (hasWellScoped_letbox hs.2.1 hwsb) trivial ?_
            intro T hst
            cases hst with
            | letbox_box m _ =>
                rcases hs.2.1 with ⟨k, hk⟩
                have hm0 : WellScopedT 0 m := hk
                have hmA : Red A m := hs.2.2 m (.refl _)
                exact hsub m hm0 hmA
            | letbox_s hs' =>
                exact ihs _ hs' (Acc.intro body (fun b' hb' =>
                  sn_of_sn_substVT (m := .vvar 0) trivial (hasWellScoped_step hwsb hb')
                    (hcrC.cr1 (hcrC.cr2 (hsub (.vvar 0) trivial (hcrA.vvar 0))
                      (let ⟨_, hk⟩ := hwsb
                       stepT_sub hk (validSubClosed_cons trivial validSubClosed_vvar) hb'))).1))
                  (hcrBox.cr2 hs hs') hwsb hsub
            | letbox_b hb' =>
                refine ihb _ hb' (hasWellScoped_step hwsb hb') ?_
                intro V hV0 hVA
                rcases hwsb with ⟨k, hk⟩
                exact hcrC.cr2 (hsub V hV0 hVA)
                  (stepT_sub hk (validSubClosed_cons hV0 validSubClosed_vvar) hb')
  exact hmain hsn_s hsn_b hs hws_b hbody

/-- Reducible validity environment: every `u : A ∈ Δ` maps to a truth-closed term in `Red A`,
and every index `u` is truth-closed (`ValidSubClosed σv`). -/
def ValidRedEnv (σv : Nat → Term) (Δ : Ctx) : Prop :=
  ValidSubClosed σv ∧ ∀ u A, Δ[u]? = some A → Red A (σv u)

/-- Reducible truth environment: every `x : A ∈ Γ` maps to a term in `Red A`. -/
def TruthRedEnv (σt : Nat → Term) (Γ : Ctx) : Prop :=
  ∀ x A, Γ[x]? = some A → Red A (σt x)

/-- Parallel substitution preserves `HasWellScoped` for any well-typed `HasTyBox` term under
reducible environments. -/
theorem hasWellScoped_sub_of_hasTyBox {Δ Γ : Ctx} {σv σt : Nat → Term} {M : Term} {A : Ty}
    (h : HasTyBox Δ Γ M A) (hσv : ValidRedEnv σv Δ) (hσt : TruthRedEnv σt Γ) :
    HasWellScoped (subT σv σt M) := by
  have hws := hasTy_wellScoped (hasTyBox_to_hasTy h)
  -- Find a uniform depth bound for `σt x` across `x < Γ.length`.
  have hbound : ∀ n : Nat, (∀ x, x < n → HasWellScoped (σt x)) →
      ∃ k', ∀ x, x < n → WellScopedT k' (σt x) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨0, fun _ hx => (Nat.not_lt_zero _ hx).elim⟩
    | succ n ih =>
        intro hall
        obtain ⟨k₁, hk₁⟩ := ih (fun x hx => hall x (Nat.lt_succ_of_lt hx))
        obtain ⟨k₂, hk₂⟩ := hall n (Nat.lt_succ_self n)
        refine ⟨Nat.max k₁ k₂, fun x hx => ?_⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
        | inl hlt => exact wellScopedT_mono (hk₁ x hlt) (Nat.le_max_left _ _)
        | inr heq => subst heq; exact wellScopedT_mono hk₂ (Nat.le_max_right _ _)
  obtain ⟨k', hk'⟩ := hbound Γ.length (fun x hx => by
    have hget : ∃ B, Γ[x]? = some B := by
      cases hgx : Γ[x]? with
      | none =>
          have hge : Γ.length ≤ x := List.getElem?_eq_none_iff.mp hgx
          exact (Nat.not_lt_of_ge hge hx).elim
      | some B => exact ⟨B, rfl⟩
    rcases hget with ⟨B, hB⟩
    exact ((red_cr B).cr1 (hσt x B hB)).2)
  exact ⟨k', wellScopedT_sub hws hσv.1 hk'⟩

/-- **Fundamental Theorem of Dual-Context Reducibility (`fundamental_reducibility`):**
every well-typed `λ^{□}` term `Δ ; Γ ⊢_{λ^{□}} M : A` is reducible at `A` under every pair of
reducible validity and truth substitutions. -/
theorem fundamental_reducibility {Δ Γ : Ctx} {M : Term} {A : Ty}
    (h : HasTyBox Δ Γ M A) {σv σt : Nat → Term}
    (hσv : ValidRedEnv σv Δ) (hσt : TruthRedEnv σt Γ) :
    Red A (subT σv σt M) := by
  induction h generalizing σv σt with
  | tvar hx => exact hσt _ _ hx
  | vvar hu => exact hσv.2 _ _ hu
  | @lam Δ Γ A B b hb ih =>
      have hws_b : HasWellScoped (subT σv (liftSubTT σt) b) := by
        have hws := hasTy_wellScoped (hasTyBox_to_hasTy hb)
        have hbound : ∀ n : Nat, (∀ x, x < n → HasWellScoped (σt x)) →
            ∃ k', ∀ x, x < n → WellScopedT k' (σt x) := by
          intro n
          induction n with
          | zero => intro _; exact ⟨0, fun _ hx => (Nat.not_lt_zero _ hx).elim⟩
          | succ n ihn =>
              intro hall
              obtain ⟨k₁, hk₁⟩ := ihn (fun x hx => hall x (Nat.lt_succ_of_lt hx))
              obtain ⟨k₂, hk₂⟩ := hall n (Nat.lt_succ_self n)
              refine ⟨Nat.max k₁ k₂, fun x hx => ?_⟩
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
              | inl hlt => exact wellScopedT_mono (hk₁ x hlt) (Nat.le_max_left _ _)
              | inr heq => subst heq; exact wellScopedT_mono hk₂ (Nat.le_max_right _ _)
        obtain ⟨k', hk'⟩ := hbound Γ.length (fun x hx => by
          cases hgx : Γ[x]? with
          | none => exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp hgx) hx).elim
          | some T => exact ((red_cr T).cr1 (hσt x T hgx)).2)
        refine ⟨k' + 1, wellScopedT_sub hws hσv.1 ?_⟩
        intro x hx
        cases x with
        | zero => exact Nat.zero_lt_succ _
        | succ x =>
            exact wellScopedT_ren (hk' x (Nat.lt_of_succ_lt_succ hx))
              (fun _ hy => Nat.succ_lt_succ hy)
      refine red_lam_intro hws_b (fun N hN => ?_)
      have hrew : substTT N (subT σv (liftSubTT σt) b) = subT σv (consSub N σt) b := by
        simp only [substTT, subT_comp validSubClosed_vvar hσv.1]
        have hv : (fun u => subT Term.vvar Term.tvar (σv u)) = σv := by
          funext u; exact subT_id (σv u)
        have ht : (fun x => subT Term.vvar (consSub N Term.tvar) (liftSubTT σt x)) =
            consSub N σt := by
          funext x
          cases x with
          | zero => rfl
          | succ x => exact substTT_shiftTT N (σt x)
        rw [hv, ht]
      rw [hrew]
      refine ih hσv ?_
      intro x T hx
      cases x with
      | zero => cases hx; exact hN
      | succ x => exact hσt x T hx
  | app _ _ ihf iha => exact (ihf hσv hσt).2 _ (iha hσv hσt)
  | pair _ _ iha ihb => exact red_pair_intro (iha hσv hσt) (ihb hσv hσt)
  | fst _ ih => exact (ih hσv hσt).1
  | snd _ ih => exact (ih hσv hσt).2
  | abort _ ih => exact red_abort_elim (ih hσv hσt)
  | @box Δ Γ A m hm ih =>
      have hws0 : WellScopedT 0 (subT σv Term.tvar m) :=
        wellScopedT_sub (hasTy_wellScoped (hasTyBox_to_hasTy hm)) hσv.1
          (fun _ hx => (Nat.not_lt_zero _ hx).elim)
      exact red_box_intro hws0 (ih hσv (fun _ _ hx => by simp at hx))
  | @letbox Δ Γ A C s b hs hb ihs ihb =>
      have hws_b : HasWellScoped (subT (liftSubVV σv) (liftSubVT σt) b) := by
        have hws := hasTy_wellScoped (hasTyBox_to_hasTy hb)
        have hbound : ∀ n : Nat, (∀ x, x < n → HasWellScoped (σt x)) →
            ∃ k', ∀ x, x < n → WellScopedT k' (σt x) := by
          intro n
          induction n with
          | zero => intro _; exact ⟨0, fun _ hx => (Nat.not_lt_zero _ hx).elim⟩
          | succ n ihn =>
              intro hall
              obtain ⟨k₁, hk₁⟩ := ihn (fun x hx => hall x (Nat.lt_succ_of_lt hx))
              obtain ⟨k₂, hk₂⟩ := hall n (Nat.lt_succ_self n)
              refine ⟨Nat.max k₁ k₂, fun x hx => ?_⟩
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
              | inl hlt => exact wellScopedT_mono (hk₁ x hlt) (Nat.le_max_left _ _)
              | inr heq => subst heq; exact wellScopedT_mono hk₂ (Nat.le_max_right _ _)
        obtain ⟨k', hk'⟩ := hbound Γ.length (fun x hx => by
          cases hgx : Γ[x]? with
          | none => exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp hgx) hx).elim
          | some T => exact ((red_cr T).cr1 (hσt x T hgx)).2)
        refine ⟨k', wellScopedT_sub hws (validSubClosed_lift hσv.1) ?_⟩
        intro x hx
        exact wellScopedT_ren (hk' x hx) (fun _ hy => hy)
      refine red_letbox_elim (ihs hσv hσt) hws_b (fun V hV0 hVA => ?_)
      have hrew : substVT V (subT (liftSubVV σv) (liftSubVT σt) b) =
          subT (consSub V σv) σt b := by
        simp only [substVT,
          subT_comp (validSubClosed_cons hV0 validSubClosed_vvar) (validSubClosed_lift hσv.1)]
        have hv : (fun u => subT (consSub V Term.vvar) Term.tvar (liftSubVV σv u)) =
            consSub V σv := by
          funext u
          cases u with
          | zero => rfl
          | succ u => exact substVT_shiftVT V (σv u)
        have ht : (fun x => subT (consSub V Term.vvar) Term.tvar (liftSubVT σt x)) = σt := by
          funext x; exact substVT_shiftVT V (σt x)
        rw [hv, ht]
      rw [hrew]
      refine ihb ⟨validSubClosed_cons hV0 hσv.1, ?_⟩ hσt
      intro u T hu
      cases u with
      | zero => cases hu; exact hVA
      | succ u => exact hσv.2 u T hu

/-- **Flagship Theorem 2a — Strong Normalization for `λ^{□}` (`lambdaBox_strong_normalization`):**
every well-typed term in the dual-context staged `S4` calculus `λ^{□}` is strongly normalizing
under `StepT`. -/
theorem lambdaBox_strong_normalization {Δ Γ : Ctx} {M : Term} {A : Ty}
    (h : HasTyBox Δ Γ M A) : SN M := by
  have hred := fundamental_reducibility h
    ⟨validSubClosed_vvar, fun u B _ => (red_cr B).vvar u⟩
    (fun x B _ => (red_cr B).tvar x)
  rw [subT_id] at hred
  exact ((red_cr A).cr1 hred).1

/-! ### Computable Leftmost-Outermost Evaluator, Normal Forms, & Canonical Forms -/

/-- Computable single-step leftmost-outermost reducer on `λ^{□}` terms (`stepOnce? M = some M'`
iff `M` contains a `λ^{□}` `β`-redex). -/
def stepOnce? : Term → Option Term
  | .tvar _ => none
  | .vvar _ => none
  | .lam A b => (stepOnce? b).map (.lam A)
  | .app f a =>
      match f with
      | .lam _ b => some (substTT a b)
      | _ =>
          match stepOnce? f with
          | some f' => some (.app f' a)
          | none => (stepOnce? a).map (.app f)
  | .pair a b =>
      match stepOnce? a with
      | some a' => some (.pair a' b)
      | none => (stepOnce? b).map (.pair a)
  | .fst p =>
      match p with
      | .pair a _ => some a
      | _ => (stepOnce? p).map .fst
  | .snd p =>
      match p with
      | .pair _ b => some b
      | _ => (stepOnce? p).map .snd
  | .inl B m => (stepOnce? m).map (.inl B)
  | .inr A m => (stepOnce? m).map (.inr A)
  | .case s l r =>
      match s with
      | .inl _ m => some (substTT m l)
      | .inr _ m => some (substTT m r)
      | _ =>
          match stepOnce? s with
          | some s' => some (.case s' l r)
          | none =>
              match stepOnce? l with
              | some l' => some (.case s l' r)
              | none => (stepOnce? r).map (.case s l)
  | .abort C m => (stepOnce? m).map (.abort C)
  | .box m => (stepOnce? m).map .box
  | .letbox s b =>
      match s with
      | .box m => some (substVT m b)
      | _ =>
          match stepOnce? s with
          | some s' => some (.letbox s' b)
          | none => (stepOnce? b).map (.letbox s)
  | .dia _ => none
  | .val _ => none

/-- Soundness of `stepOnce?`: whenever `stepOnce? M = some M'`, `StepT M M'` holds. -/
theorem stepOnce?_sound {M M' : Term} (h : stepOnce? M = some M') : StepT M M' := by
  cases M with
  | tvar _ => simp [stepOnce?] at h
  | vvar _ => simp [stepOnce?] at h
  | lam A b =>
      simp only [stepOnce?, Option.map_eq_some_iff] at h
      rcases h with ⟨b', hb, rfl⟩
      exact .lam_cong (stepOnce?_sound hb)
  | app f a =>
      unfold stepOnce? at h
      split at h
      · cases h; exact .app_lam _ _ _
      · split at h
        · rename_i f' hf
          cases h; exact .app_l (stepOnce?_sound hf)
        · simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨a', ha, rfl⟩
          exact .app_r (stepOnce?_sound ha)
  | pair a b =>
      unfold stepOnce? at h
      split at h
      · rename_i a' ha
        cases h; exact .pair_l (stepOnce?_sound ha)
      · simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨b', hb, rfl⟩
        exact .pair_r (stepOnce?_sound hb)
  | fst p =>
      unfold stepOnce? at h
      split at h
      · cases h; exact .fst_pair _ _
      · simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨p', hp, rfl⟩
        exact .fst_cong (stepOnce?_sound hp)
  | snd p =>
      unfold stepOnce? at h
      split at h
      · cases h; exact .snd_pair _ _
      · simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨p', hp, rfl⟩
        exact .snd_cong (stepOnce?_sound hp)
  | inl B m =>
      simp only [stepOnce?, Option.map_eq_some_iff] at h
      rcases h with ⟨m', hm, rfl⟩
      exact .inl_cong (stepOnce?_sound hm)
  | inr A m =>
      simp only [stepOnce?, Option.map_eq_some_iff] at h
      rcases h with ⟨m', hm, rfl⟩
      exact .inr_cong (stepOnce?_sound hm)
  | case s l r =>
      unfold stepOnce? at h
      split at h
      · cases h; exact .case_inl _ _ _ _
      · cases h; exact .case_inr _ _ _ _
      · split at h
        · rename_i s' hs
          cases h; exact .case_s (stepOnce?_sound hs)
        · split at h
          · rename_i l' hl
            cases h; exact .case_l (stepOnce?_sound hl)
          · simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨r', hr, rfl⟩
            exact .case_r (stepOnce?_sound hr)
  | abort C m =>
      simp only [stepOnce?, Option.map_eq_some_iff] at h
      rcases h with ⟨m', hm, rfl⟩
      exact .abort_cong (stepOnce?_sound hm)
  | box m =>
      simp only [stepOnce?, Option.map_eq_some_iff] at h
      rcases h with ⟨m', hm, rfl⟩
      exact .box_cong (stepOnce?_sound hm)
  | letbox s b =>
      unfold stepOnce? at h
      split at h
      · cases h; exact .letbox_box _ _
      · split at h
        · rename_i s' hs
          cases h; exact .letbox_s (stepOnce?_sound hs)
        · simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨b', hb, rfl⟩
          exact .letbox_b (stepOnce?_sound hb)
  | dia _ => simp [stepOnce?] at h
  | val _ => simp [stepOnce?] at h

/-- Completeness of `stepOnce?` on `λ^{□}` terms: if `stepOnce? M = none`, then `M` is in
`StepT`-normal form (`Normal M`). -/
theorem stepOnce?_none_normal {Δ Γ : Ctx} {M : Term} {A : Ty}
    (h : HasTyBox Δ Γ M A) (hnone : stepOnce? M = none) : Normal M := by
  induction h with
  | tvar _ => intro _ hs; cases hs
  | vvar _ => intro _ hs; cases hs
  | lam _ ih =>
      simp only [stepOnce?, Option.map_eq_none_iff] at hnone
      intro _ hs
      cases hs with
      | lam_cong hb => exact ih hnone _ hb
  | app _ _ ihf iha =>
      unfold stepOnce? at hnone
      split at hnone
      · cases hnone
      · rename_i hne
        split at hnone
        · cases hnone
        · rename_i hsf
          simp only [Option.map_eq_none_iff] at hnone
          intro _ hs
          cases hs with
          | app_lam _ _ _ => exact hne _ _ rfl
          | app_l h1 => exact ihf hsf _ h1
          | app_r h2 => exact iha hnone _ h2
  | pair _ _ iha ihb =>
      unfold stepOnce? at hnone
      split at hnone
      · cases hnone
      · rename_i hsa
        simp only [Option.map_eq_none_iff] at hnone
        intro _ hs
        cases hs with
        | pair_l h1 => exact iha hsa _ h1
        | pair_r h2 => exact ihb hnone _ h2
  | fst _ ih =>
      unfold stepOnce? at hnone
      split at hnone
      · cases hnone
      · rename_i hne
        simp only [Option.map_eq_none_iff] at hnone
        intro _ hs
        cases hs with
        | fst_pair _ _ => exact hne _ _ rfl
        | fst_cong h1 => exact ih hnone _ h1
  | snd _ ih =>
      unfold stepOnce? at hnone
      split at hnone
      · cases hnone
      · rename_i hne
        simp only [Option.map_eq_none_iff] at hnone
        intro _ hs
        cases hs with
        | snd_pair _ _ => exact hne _ _ rfl
        | snd_cong h1 => exact ih hnone _ h1
  | abort _ ih =>
      simp only [stepOnce?, Option.map_eq_none_iff] at hnone
      intro _ hs
      cases hs with
      | abort_cong h1 => exact ih hnone _ h1
  | box _ ih =>
      simp only [stepOnce?, Option.map_eq_none_iff] at hnone
      intro _ hs
      cases hs with
      | box_cong h1 => exact ih hnone _ h1
  | letbox _ _ ihs ihb =>
      unfold stepOnce? at hnone
      split at hnone
      · cases hnone
      · rename_i hne
        split at hnone
        · cases hnone
        · rename_i hss
          simp only [Option.map_eq_none_iff] at hnone
          intro _ hs
          cases hs with
          | letbox_box _ _ => exact hne _ rfl
          | letbox_s h1 => exact ihs hss _ h1
          | letbox_b h2 => exact ihb hnone _ h2

/-- **Constructive Existence of Normal Forms for `λ^{□}` (`lambdaBox_exists_normal`):**
every well-typed `λ^{□}` term reduces in finitely many steps to a well-typed normal form. -/
theorem lambdaBox_exists_normal {Δ Γ : Ctx} {M : Term} {A : Ty}
    (h : HasTyBox Δ Γ M A) :
    ∃ N, MultiStepT M N ∧ Normal N ∧ HasTyBox Δ Γ N A := by
  have hsn := lambdaBox_strong_normalization h
  induction hsn with
  | intro M _ ih =>
      cases hstep : stepOnce? M with
      | none => exact ⟨M, .refl M, stepOnce?_none_normal h hstep, h⟩
      | some M' =>
          have hs : StepT M M' := stepOnce?_sound hstep
          have h' : HasTyBox Δ Γ M' A := hasTyBox_step h hs
          obtain ⟨N, hmulti, hnorm, htyN⟩ := ih M' hs h'
          exact ⟨N, .step hs hmulti, hnorm, htyN⟩

/-- Helper for `closed_normal_not_neutral` parameterized by arbitrary `Δ, Γ` with `Δ = []`,
`Γ = []`. -/
theorem closed_normal_not_neutral_aux {Δ Γ : Ctx} {M : Term} {A : Ty}
    (h : HasTyBox Δ Γ M A) (hΔ : Δ = []) (hΓ : Γ = [])
    (hnorm : Normal M) (hneut : Neutral M) : False := by
  induction h with
  | tvar hx => subst hΓ; simp at hx
  | vvar hu => subst hΔ; simp at hu
  | lam _ _ => cases hneut
  | pair _ _ _ _ => cases hneut
  | box _ _ => cases hneut
  | app hf _ ihf _ =>
      cases hf with
      | lam _ => exact hnorm _ (.app_lam _ _ _)
      | tvar hx => subst hΓ; simp at hx
      | vvar hu => subst hΔ; simp at hu
      | app _ _ => exact ihf hΔ hΓ (fun _ hs => hnorm _ (.app_l hs)) trivial
      | fst _ => exact ihf hΔ hΓ (fun _ hs => hnorm _ (.app_l hs)) trivial
      | snd _ => exact ihf hΔ hΓ (fun _ hs => hnorm _ (.app_l hs)) trivial
      | abort _ => exact ihf hΔ hΓ (fun _ hs => hnorm _ (.app_l hs)) trivial
      | letbox _ _ => exact ihf hΔ hΓ (fun _ hs => hnorm _ (.app_l hs)) trivial
  | fst hp ih =>
      cases hp with
      | pair _ _ => exact hnorm _ (.fst_pair _ _)
      | tvar hx => subst hΓ; simp at hx
      | vvar hu => subst hΔ; simp at hu
      | app _ _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.fst_cong hs)) trivial
      | fst _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.fst_cong hs)) trivial
      | snd _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.fst_cong hs)) trivial
      | abort _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.fst_cong hs)) trivial
      | letbox _ _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.fst_cong hs)) trivial
  | snd hp ih =>
      cases hp with
      | pair _ _ => exact hnorm _ (.snd_pair _ _)
      | tvar hx => subst hΓ; simp at hx
      | vvar hu => subst hΔ; simp at hu
      | app _ _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.snd_cong hs)) trivial
      | fst _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.snd_cong hs)) trivial
      | snd _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.snd_cong hs)) trivial
      | abort _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.snd_cong hs)) trivial
      | letbox _ _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.snd_cong hs)) trivial
  | abort hm ih =>
      cases hm with
      | tvar hx => subst hΓ; simp at hx
      | vvar hu => subst hΔ; simp at hu
      | app _ _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.abort_cong hs)) trivial
      | fst _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.abort_cong hs)) trivial
      | snd _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.abort_cong hs)) trivial
      | abort _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.abort_cong hs)) trivial
      | letbox _ _ => exact ih hΔ hΓ (fun _ hs => hnorm _ (.abort_cong hs)) trivial
  | letbox hs₀ _ ihs _ =>
      cases hs₀ with
      | box _ => exact hnorm _ (.letbox_box _ _)
      | tvar hx => subst hΓ; simp at hx
      | vvar hu => subst hΔ; simp at hu
      | app _ _ => exact ihs hΔ hΓ (fun _ hs => hnorm _ (.letbox_s hs)) trivial
      | fst _ => exact ihs hΔ hΓ (fun _ hs => hnorm _ (.letbox_s hs)) trivial
      | snd _ => exact ihs hΔ hΓ (fun _ hs => hnorm _ (.letbox_s hs)) trivial
      | abort _ => exact ihs hΔ hΓ (fun _ hs => hnorm _ (.letbox_s hs)) trivial
      | letbox _ _ => exact ihs hΔ hΓ (fun _ hs => hnorm _ (.letbox_s hs)) trivial

/-- Every closed normal neutral `λ^{□}` term is impossible (no closed normal eliminator can be
stuck in `· ; ·`). -/
theorem closed_normal_not_neutral {M : Term} {A : Ty}
    (h : HasTyBox [] [] M A) (hnorm : Normal M) (hneut : Neutral M) : False :=
  closed_normal_not_neutral_aux h rfl rfl hnorm hneut

/-- **Flagship Theorem 2b — Canonical Normal Forms & Purely Syntactic Consistency for `λ^{□}`
(`lambdaBox_canonical_forms`):**
1. Every closed `λ^{□}` term of type `A → B` normalizes to a canonical `.lam A body`.
2. Every closed `λ^{□}` term of type `□A` normalizes to a canonical `.box body`.
3. Every closed `λ^{□}` term of type `A × B` normalizes to a canonical `.pair a b`.
4. No closed `λ^{□}` term has type `⊥` (purely syntactic consistency via strong normalization). -/
theorem lambdaBox_canonical_forms :
    (∀ {M : Term} {A B : Ty}, HasTyBox [] [] M (.arr A B) →
      ∃ body, MultiStepT M (.lam A body) ∧ Normal (.lam A body)) ∧
    (∀ {M : Term} {A : Ty}, HasTyBox [] [] M (.box A) →
      ∃ body, MultiStepT M (.box body) ∧ Normal (.box body)) ∧
    (∀ {M : Term} {A B : Ty}, HasTyBox [] [] M (.prod A B) →
      ∃ a b, MultiStepT M (.pair a b) ∧ Normal (.pair a b)) ∧
    (¬ ∃ M : Term, HasTyBox [] [] M .bot) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M A B hM
    obtain ⟨N, hmulti, hnorm, htyN⟩ := lambdaBox_exists_normal hM
    cases htyN with
    | lam _ => exact ⟨_, hmulti, hnorm⟩
    | tvar hx => simp at hx
    | vvar hu => simp at hu
    | app hf ha => exact (closed_normal_not_neutral (.app hf ha) hnorm trivial).elim
    | fst hp => exact (closed_normal_not_neutral (.fst hp) hnorm trivial).elim
    | snd hp => exact (closed_normal_not_neutral (.snd hp) hnorm trivial).elim
    | abort hm => exact (closed_normal_not_neutral (.abort hm) hnorm trivial).elim
    | letbox hs hb => exact (closed_normal_not_neutral (.letbox hs hb) hnorm trivial).elim
  · intro M A hM
    obtain ⟨N, hmulti, hnorm, htyN⟩ := lambdaBox_exists_normal hM
    cases htyN with
    | box _ => exact ⟨_, hmulti, hnorm⟩
    | tvar hx => simp at hx
    | vvar hu => simp at hu
    | app hf ha => exact (closed_normal_not_neutral (.app hf ha) hnorm trivial).elim
    | fst hp => exact (closed_normal_not_neutral (.fst hp) hnorm trivial).elim
    | snd hp => exact (closed_normal_not_neutral (.snd hp) hnorm trivial).elim
    | abort hm => exact (closed_normal_not_neutral (.abort hm) hnorm trivial).elim
    | letbox hs hb => exact (closed_normal_not_neutral (.letbox hs hb) hnorm trivial).elim
  · intro M A B hM
    obtain ⟨N, hmulti, hnorm, htyN⟩ := lambdaBox_exists_normal hM
    cases htyN with
    | pair _ _ => exact ⟨_, _, hmulti, hnorm⟩
    | tvar hx => simp at hx
    | vvar hu => simp at hu
    | app hf ha => exact (closed_normal_not_neutral (.app hf ha) hnorm trivial).elim
    | fst hp => exact (closed_normal_not_neutral (.fst hp) hnorm trivial).elim
    | snd hp => exact (closed_normal_not_neutral (.snd hp) hnorm trivial).elim
    | abort hm => exact (closed_normal_not_neutral (.abort hm) hnorm trivial).elim
    | letbox hs hb => exact (closed_normal_not_neutral (.letbox hs hb) hnorm trivial).elim
  · rintro ⟨M, hM⟩
    obtain ⟨N, _, hnorm, htyN⟩ := lambdaBox_exists_normal hM
    cases htyN with
    | tvar hx => simp at hx
    | vvar hu => simp at hu
    | app hf ha => exact closed_normal_not_neutral (.app hf ha) hnorm trivial
    | fst hp => exact closed_normal_not_neutral (.fst hp) hnorm trivial
    | snd hp => exact closed_normal_not_neutral (.snd hp) hnorm trivial
    | abort hm => exact closed_normal_not_neutral (.abort hm) hnorm trivial
    | letbox hs hb => exact closed_normal_not_neutral (.letbox hs hb) hnorm trivial

/-! ## Part III: Kernel-Checked Staged Computation (`evalFuel`, `K`/`T`/`4`, & `stagedPow`) -/

/-- Fuel-bounded computable evaluator iterating `stepOnce?`. -/
def evalFuel : Nat → Term → Term
  | 0, M => M
  | n + 1, M =>
      match stepOnce? M with
      | some M' => evalFuel n M'
      | none => M

/-- Soundness of `evalFuel`: `evalFuel fuel M` is always reachable from `M` via `MultiStepT`. -/
theorem evalFuel_sound (fuel : Nat) (M : Term) : MultiStepT M (evalFuel fuel M) := by
  induction fuel generalizing M with
  | zero => exact .refl M
  | succ n ih =>
      simp only [evalFuel]
      cases h : stepOnce? M with
      | none => exact .refl M
      | some M' => exact .step (stepOnce?_sound h) (ih M')

/-- Build an `n`-fold iterated application `f (f (... (f x)))` of validity variable `0` to truth
variable `0` (residual staged code body for Davies & Pfenning's staged `power`). -/
def iterVVar0 : Nat → Term
  | 0 => .tvar 0
  | n + 1 => .app (.vvar 0) (iterVVar0 n)

/-- Typing of the `n`-fold residual body `iterVVar0 n` under `A → A ; A`. -/
theorem iterVVar0_ty (A : Ty) (n : Nat) :
    HasTyBox [.arr A A] [A] (iterVVar0 n) A := by
  induction n with
  | zero => exact .tvar rfl
  | succ n ih => exact .app (.vvar rfl) ih

/-- Davies–Pfenning staged power / iterated-composition generator `stagedPow A n`:
given a statically known stage-0 code block `□(A → A)`, unboxes it once and emits residual boxed
code `□(A → A)` applying the function `n` times with zero runtime loop overhead. -/
def stagedPow (A : Ty) (n : Nat) : Term :=
  .lam (.box (.arr A A))
    (.letbox (.tvar 0)
      (.box (.lam A (iterVVar0 n))))

/-- Every `stagedPow A n` is a closed well-typed `λ^{□}` program of type `□(A → A) → □(A → A)`. -/
theorem stagedPow_ty (A : Ty) (n : Nat) :
    HasTyBox [] [] (stagedPow A n) (.arr (.box (.arr A A)) (.box (.arr A A))) :=
  .lam (.letbox (.tvar rfl) (.box (.lam (iterVVar0_ty A n))))

/-- Concrete closed identity function `λ (x : P_0). x` used in kernel-checked reduction traces. -/
def idAtom0 : Term := .lam (.atom 0) (.tvar 0)

/-- Concrete residual code `λ x. f (f (f x))` specialized to `f := idAtom0` (before inner `β`
reductions) and its final canonical normal form `box (λ x. x)`. -/
theorem staged_computation_traces_rfl :
    -- 1. Axiom K applied to `box idAtom0` and `box idAtom0` normalizes to `box idAtom0`
    evalFuel 10 (.app (.app (axiomKTerm (.atom 0) (.atom 0)) (.box idAtom0))
      (.box (.vvar 0))) = .box (.vvar 0) ∧
    -- 2. Axiom T applied to `box idAtom0` unboxes to `idAtom0`
    evalFuel 10 (.app (axiomTTerm (.arr (.atom 0) (.atom 0))) (.box idAtom0)) = idAtom0 ∧
    -- 3. Axiom 4 applied to `box idAtom0` duplicates the stage to `box (box idAtom0)`
    evalFuel 10 (.app (axiom4Term (.arr (.atom 0) (.atom 0))) (.box idAtom0)) =
      .box (.box idAtom0) ∧
    -- 4. Staged power `n = 0`: `stagedPow 0 (box f)` specializes to `box (λ x. x)`
    evalFuel 10 (.app (stagedPow (.atom 0) 0) (.box (.vvar 0))) =
      .box (.lam (.atom 0) (.tvar 0)) ∧
    -- 5. Staged power `n = 2`: `stagedPow 2 (box u)` specializes to `box (λ x. u (u x))`
    evalFuel 10 (.app (stagedPow (.atom 0) 2) (.box (.vvar 0))) =
      .box (.lam (.atom 0) (.app (.vvar 0) (.app (.vvar 0) (.tvar 0)))) ∧
    -- 6. Staged power `n = 3`: `stagedPow 3 (box u)` specializes to `box (λ x. u (u (u x)))`
    evalFuel 10 (.app (stagedPow (.atom 0) 3) (.box (.vvar 0))) =
      .box (.lam (.atom 0) (.app (.vvar 0) (.app (.vvar 0) (.app (.vvar 0) (.tvar 0))))) := by
  decide

/-- Lifted `MultiStepT` witness theorem for the `K`, `T`, `4`, and `stagedPow` specialization
traces. -/
theorem staged_computation_traces_multistep :
    MultiStepT (.app (.app (axiomKTerm (.atom 0) (.atom 0)) (.box idAtom0)) (.box (.vvar 0)))
      (.box (.vvar 0)) ∧
    MultiStepT (.app (axiomTTerm (.arr (.atom 0) (.atom 0))) (.box idAtom0)) idAtom0 ∧
    MultiStepT (.app (axiom4Term (.arr (.atom 0) (.atom 0))) (.box idAtom0)) (.box (.box idAtom0)) ∧
    MultiStepT (.app (stagedPow (.atom 0) 2) (.box (.vvar 0)))
      (.box (.lam (.atom 0) (.app (.vvar 0) (.app (.vvar 0) (.tvar 0))))) ∧
    MultiStepT (.app (stagedPow (.atom 0) 3) (.box (.vvar 0)))
      (.box (.lam (.atom 0) (.app (.vvar 0) (.app (.vvar 0) (.app (.vvar 0) (.tvar 0)))))) := by
  have h := staged_computation_traces_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.1]; exact evalFuel_sound 10 _
  · rw [← h.2.1]; exact evalFuel_sound 10 _
  · rw [← h.2.2.1]; exact evalFuel_sound 10 _
  · rw [← h.2.2.2.2.1]; exact evalFuel_sound 10 _
  · rw [← h.2.2.2.2.2]; exact evalFuel_sound 10 _

end PNP.PD01NormalizationKripkeSoundnessTheorem

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0AndVNC1MultiCompilers

/-!
# Second-Order KPT Witnessing (`V⁰`, `VTC⁰`, `VNC¹`, `V¹`) & `AC⁰`/`TC⁰` Circuit Compilation

This module builds on `PNP.VTC0AndVNC1MultiCompilers` to establish:

1. **Second-Order KPT Sequent Calculus (`SecondOrderKPTProof T`) & Witnessing (`Section 1`):**
   Defines prenex `Σ^B_2` second-order formulas `SOKPTForm`, the sequent calculus
   `SecondOrderKPTProof T` extending `SecondOrderProof T`, standard-model soundness
   (`secondOrderKPTProof_sound`), static-slot operational KPT evaluation (`kptEval`), prefix
   causality (`kptEval_prefix_causal`), constructive choice-free KPT witnessing
   **`so_kpt_witnessing`**, and the interactive Student–Teacher corollary
   **`so_kpt_witnessing_s2_singleton`**.
2. **`AC⁰` and `TC⁰` Multi-Round KPT Compilers (`Section 2`):**
   Compiles every `V⁰` (resp. `VTC⁰`) KPT proof into constant-depth, polynomial-size, XOR-free
   `AC⁰` (`compileKPT_AC0`, `compileKPT_AC0_spec`) or unit-weight `TC⁰` (`compileKPT_TC0`,
   `compileKPT_TC0_spec`) round-candidate and fallback circuits matching `kptEval`.
   The `NC¹` compiler, operational Student–Teacher wrappers, and Pich (2015, §3) truth-table
   naturalization bridge continue in `PNP.VTC0AndVNC1KPTStudents`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.VTC0AndVNC1KPTWitnessing

open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.NaturalProofsBarrier hiding Word

/-! ## Section 1: `SOKPTForm`, `SecondOrderKPTProof T`, Soundness, & `so_kpt_witnessing` -/

/-- Formulas admissible in the succedent of `SecondOrderKPTProof T`:
- `s1 δ`: any `Σ^B_1` formula (including `Σ^B_0` via `.s1 (.s0 φ)`),
- `bAllStr Z u φ`: bounded universal string formula `∀ Z (|Z| = u), φ` (`φ ∈ Σ^B_0`),
- `s2 Y t Z u φ`: prenex `Σ^B_2` string formula `∃ Y (|Y| = t), ∀ Z (|Z| = u), φ` (`φ ∈ Σ^B_0`). -/
inductive SOKPTForm : Type where
  | s1 (δ : SigmaB1Form) : SOKPTForm
  | bAllStr (Z : Nat) (u : NumTerm) (φ : SigmaB0Form) : SOKPTForm
  | s2 (Y : Nat) (t : NumTerm) (Z : Nat) (u : NumTerm) (φ : SigmaB0Form) : SOKPTForm
  deriving DecidableEq, Repr

/-- Translates any `SOKPTForm` into the general `SOForm` syntax of `PichCircuitLBFormulasCore`. -/
def SOKPTForm.toSOForm : SOKPTForm → SOForm
  | .s1 (.s0 φ) => .s0 φ
  | .s1 (.bExStr Y t φ) => .bExStr Y t (.s0 φ)
  | .bAllStr Z u φ => .bAllStr Z u (.s0 φ)
  | .s2 Y t Z u φ => .bExStr Y t (.bAllStr Z u (.s0 φ))

/-- Syntactic string-variable occurrence check for `SOKPTForm`. -/
def SOKPTForm.hasStrVar (V : Nat) : SOKPTForm → Bool
  | .s1 δ => δ.hasStrVar V
  | .bAllStr Z u φ => decide (V = Z) || u.hasStrVar V || φ.hasStrVar V
  | .s2 Y t Z u φ =>
      decide (V = Y) || t.hasStrVar V || decide (V = Z) || u.hasStrVar V || φ.hasStrVar V

/-- Standard two-sorted semantics of a `SOKPTForm`. -/
def satSOKPTForm (ρ : Nat → Nat) (σ : Nat → Word) : SOKPTForm → Prop
  | .s1 δ => satSigmaB1 ρ σ δ
  | .bAllStr Z u φ => ∀ z : Word, z.length = u.eval ρ σ → satSigmaB0 ρ (updateEnv σ Z z) φ = true
  | .s2 Y t Z u φ =>
      ∃ y : Word, y.length = t.eval ρ σ ∧
        ∀ z : Word, z.length = u.eval ρ (updateEnv σ Y y) →
          satSigmaB0 ρ (updateEnv (updateEnv σ Y y) Z z) φ = true

/-- Exact agreement between `satSOKPTForm` and `SOSat` on `SOKPTForm.toSOForm`. -/
theorem satSOKPTForm_iff_toSOForm (ρ : Nat → Nat) (σ : Nat → Word) (F : SOKPTForm) :
    satSOKPTForm ρ σ F ↔ SOSat ρ σ F.toSOForm := by
  cases F with
  | s1 δ => cases δ <;> rfl
  | bAllStr Z u φ => rfl
  | s2 Y t Z u φ => rfl

/-- Standard two-sorted validity of a `SOKPTForm` sequent `L, Γ ⊢ Δ`. -/
def satSOKPTSequent (ρ : Nat → Nat) (σ : Nat → Word)
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SOKPTForm) : Prop :=
  (∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) →
  (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
  ∃ δ ∈ Δ, satSOKPTForm ρ σ δ

private theorem numTerm_eval_updateStr_unused_kpt (V : Nat) (w : Word) (ρ : Nat → Nat)
    (σ : Nat → Word) (t : NumTerm) (ht : t.hasStrVar V = false) :
    t.eval ρ (updateEnv σ V w) = t.eval ρ σ := by
  dsimp only [NumTerm.eval]
  have hfun : (fun X => (updateEnv σ V w X).length) =
      updateEnv (fun X => (σ X).length) V w.length := by
    funext X; by_cases hX : X = V <;> simp [updateEnv, hX]
  rw [hfun]
  exact evalLen_updateStr_unused V w.length ρ (fun X => (σ X).length) t ht

private theorem updateEnv_comm_kpt (σ : Nat → Word) {A B : Nat} (hAB : A ≠ B) (u v : Word) :
    updateEnv (updateEnv σ A u) B v = updateEnv (updateEnv σ B v) A u := by
  funext X
  by_cases hXB : X = B
  · subst hXB; rw [updateEnv_same, updateEnv_ne _ _ hAB.symm, updateEnv_same]
  · by_cases hXA : X = A
    · subst hXA; rw [updateEnv_ne _ _ hAB, updateEnv_same, updateEnv_same]
    · rw [updateEnv_ne _ _ hXB, updateEnv_ne _ _ hXA, updateEnv_ne _ _ hXA, updateEnv_ne _ _ hXB]

private theorem updateEnv_same_twice_kpt (σ : Nat → Word) (A : Nat) (u v : Word) :
    updateEnv (updateEnv σ A u) A v = updateEnv σ A v := by
  funext X; by_cases hX : X = A <;> simp [updateEnv, hX]

/-- Updating an unused string variable `V` preserves `satSOKPTForm`. -/
theorem satSOKPTForm_updateStr_unused (V : Nat) (w : Word) (ρ : Nat → Nat) (σ : Nat → Word)
    (F : SOKPTForm) (hF : F.hasStrVar V = false) :
    satSOKPTForm ρ (updateEnv σ V w) F ↔ satSOKPTForm ρ σ F := by
  cases F with
  | s1 δ =>
      cases δ with
      | s0 φ =>
          dsimp only [satSOKPTForm, satSigmaB1]
          rw [satSigmaB0_updateStr_unused V w σ φ ρ hF]
      | bExStr Y t φ =>
          simp only [SOKPTForm.hasStrVar, SigmaB1Form.hasStrVar, Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hF
          rcases hF with ⟨⟨hVY, hVt⟩, hVφ⟩
          dsimp only [satSOKPTForm, satSigmaB1]
          rw [numTerm_eval_updateStr_unused_kpt V w ρ σ t hVt]
          refine exists_congr fun y => and_congr_right fun _ => ?_
          rw [updateEnv_comm_kpt σ (fun h => hVY h.symm) w y, satSigmaB0_updateStr_unused V w _ φ ρ hVφ]
  | bAllStr Z u φ =>
      simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hF
      rcases hF with ⟨⟨hVZ, hVu⟩, hVφ⟩
      dsimp only [satSOKPTForm]
      rw [numTerm_eval_updateStr_unused_kpt V w ρ σ u hVu]
      refine forall_congr' fun z => imp_congr_right fun _ => ?_
      rw [updateEnv_comm_kpt σ hVZ w z, satSigmaB0_updateStr_unused V w _ φ ρ hVφ]
  | s2 Y t Z u φ =>
      simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hF
      rcases hF with ⟨⟨⟨⟨hVY, hVt⟩, hVZ⟩, hVu⟩, hVφ⟩
      dsimp only [satSOKPTForm]
      rw [numTerm_eval_updateStr_unused_kpt V w ρ σ t hVt]
      refine exists_congr fun y => and_congr_right fun _ => ?_
      rw [updateEnv_comm_kpt σ hVY w y, numTerm_eval_updateStr_unused_kpt V w ρ _ u hVu]
      refine forall_congr' fun z => imp_congr_right fun _ => ?_
      rw [updateEnv_comm_kpt (updateEnv σ Y y) hVZ w z,
        satSigmaB0_updateStr_unused V w _ φ ρ hVφ]

/-- Second-order prenex `Σ^B_2` sequent calculus `SecondOrderKPTProof T` extending
`SecondOrderProof T` (`T ∈ {V⁰, VTC⁰, VNC¹, V¹}`) with `Σ^B_0`/`Σ^B_1`-cuts over `SOKPTForm`
succedents, bounded universal string right introduction (`allStrR`), and `Σ^B_2` existential
string right introduction (`exAllStrR`, `exAllStrRename`). -/
inductive SecondOrderKPTProof (T : BoundArithTheory) :
    List (Nat × NumTerm) → List SigmaB0Form → List SOKPTForm → Type where
  | ofSO {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
      SecondOrderProof T L Γ Δ → SecondOrderKPTProof T L Γ (Δ.map .s1)
  | weakLen {L Γ Δ} (p : Nat × NumTerm) :
      SecondOrderKPTProof T L Γ Δ → SecondOrderKPTProof T (p :: L) Γ Δ
  | weakL {L Γ Δ} (φ : SigmaB0Form) :
      SecondOrderKPTProof T L Γ Δ → SecondOrderKPTProof T L (φ :: Γ) Δ
  | weakR {L Γ Δ} (F : SOKPTForm) :
      SecondOrderKPTProof T L Γ Δ → SecondOrderKPTProof T L Γ (F :: Δ)
  | contrL {L Γ Δ} (φ : SigmaB0Form) :
      SecondOrderKPTProof T L (φ :: φ :: Γ) Δ → SecondOrderKPTProof T L (φ :: Γ) Δ
  | contrR {L Γ Δ} (F : SOKPTForm) :
      SecondOrderKPTProof T L Γ (F :: F :: Δ) → SecondOrderKPTProof T L Γ (F :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SigmaB0Form) :
      SecondOrderKPTProof T L (Γ₁ ++ φ :: ψ :: Γ₂) Δ →
      SecondOrderKPTProof T L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (F₁ F₂ : SOKPTForm) :
      SecondOrderKPTProof T L Γ (Δ₁ ++ F₁ :: F₂ :: Δ₂) →
      SecondOrderKPTProof T L Γ (Δ₁ ++ F₂ :: F₁ :: Δ₂)
  | cutSigmaB0 {L Γ Δ} (φ : SigmaB0Form) :
      SecondOrderKPTProof T L Γ (.s1 (.s0 φ) :: Δ) →
      SecondOrderKPTProof T L (φ :: Γ) Δ →
      SecondOrderKPTProof T L Γ Δ
  | cutSigmaB1 {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZ_t : t.hasStrVar Z = false)
      (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
      (hZ_Δ : ∀ F ∈ Δ, F.hasStrVar Z = false)
      (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false) :
      SecondOrderKPTProof T L Γ (.s1 (.bExStr Y t φ) :: Δ) →
      SecondOrderKPTProof T ((Z, t) :: L) (sigmaB0RenameStr Y Z φ :: Γ) Δ →
      SecondOrderKPTProof T L Γ Δ
  | allStrR {L Γ Δ} (Z : Nat) (u : NumTerm) (φ : SigmaB0Form)
      (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZ_u : u.hasStrVar Z = false)
      (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
      (hZ_Δ : ∀ F ∈ Δ, F.hasStrVar Z = false) :
      SecondOrderKPTProof T ((Z, u) :: L) Γ (.s1 (.s0 φ) :: Δ) →
      SecondOrderKPTProof T L Γ (.bAllStr Z u φ :: Δ)
  | exAllStrR {L Γ Δ} (Y Z : Nat) (t u : NumTerm) (φ : SigmaB0Form) (F : SigmaB0StrDef)
      (hlen : F.lenTerm = t) (hYu : u.hasStrVar Y = false) (hZY : Z ≠ Y)
      (hZF : F.lenTerm.hasStrVar Z = false ∧ F.bitForm.hasStrVar Z = false) :
      SecondOrderKPTProof T L Γ (.bAllStr Z u (φ.substStr Y F) :: Δ) →
      SecondOrderKPTProof T L Γ (.s2 Y t Z u φ :: Δ)
  | exAllStrRename {L Γ Δ} (Y W Z : Nat) (t u : NumTerm) (φ : SigmaB0Form)
      (hL : (W, t) ∈ L) (hYu : u.hasStrVar Y = false) (hZY : Z ≠ Y) (hZW : Z ≠ W) :
      SecondOrderKPTProof T L Γ (.bAllStr Z u (sigmaB0RenameStr Y W φ) :: Δ) →
      SecondOrderKPTProof T L Γ (.s2 Y t Z u φ :: Δ)

/-- Standard two-sorted soundness of `SecondOrderKPTProof T` for all theories `T`. -/
theorem secondOrderKPTProof_sound {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SOKPTForm} (π : SecondOrderKPTProof T L Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSOKPTSequent ρ σ L Γ Δ := by
  induction π with
  | ofSO π₀ =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := secondOrderProof_sound π₀ ρ σ hLen hΓ
      exact ⟨.s1 δ, List.mem_map_of_mem hδ, hsat⟩
  | weakLen _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ (fun p hp => hLen p (List.mem_cons_of_mem _ hp)) hΓ
  | weakL _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
  | weakR _ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨F, hF, hsat⟩ := ih ρ σ hLen hΓ
      exact ⟨F, List.mem_cons_of_mem _ hF, hsat⟩
  | contrL _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ hLen fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact hΓ γ List.mem_cons_self
        · exact hΓ γ h1
  | contrR _ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨F, hF, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hF with rfl | h1
      · exact ⟨F, List.mem_cons_self, hsat⟩
      · exact ⟨F, h1, hsat⟩
  | exchL _ _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ hLen fun γ hγ => hΓ γ (by
        simp only [List.mem_append, List.mem_cons] at hγ ⊢
        exact hγ.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
          fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr))
  | exchR _ _ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨F, hF, hsat⟩ := ih ρ σ hLen hΓ
      refine ⟨F, ?_, hsat⟩
      simp only [List.mem_append, List.mem_cons] at hF ⊢
      exact hF.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
        fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr)
  | cutSigmaB0 φ _ _ ih₁ ih₂ =>
      intro ρ σ hLen hΓ
      obtain ⟨F, hF, hsat⟩ := ih₁ ρ σ hLen hΓ
      rcases List.mem_cons.mp hF with rfl | hrest
      · exact ih₂ ρ σ hLen fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hr; exact hsat; exact hΓ γ hr
      · exact ⟨F, hrest, hsat⟩
  | @cutSigmaB1 Lc Γc Δc Y Z t φ hZ_L hZ_t hZ_Γ hZ_Δ hZ_φ _ _ ih₁ ih₂ =>
      intro ρ σ hLen hΓ
      obtain ⟨F, hF, hsat⟩ := ih₁ ρ σ hLen hΓ
      rcases List.mem_cons.mp hF with rfl | hrest
      · obtain ⟨w, hwlen, hw⟩ := hsat
        let σ' := updateEnv σ Z w
        have hLen' : ∀ p ∈ (Z, t) :: Lc, (σ' p.1).length = p.2.eval ρ σ' := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp only [σ']
            rw [updateEnv_same, hwlen, numTerm_eval_updateStr_unused_kpt Z w ρ σ t hZ_t]
          · obtain ⟨hne, hnu⟩ := hZ_L p hp'
            dsimp only [σ']
            rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused_kpt Z w ρ σ p.2 hnu]
            exact hLen p hp'
        have hΓ' : ∀ γ ∈ sigmaB0RenameStr Y Z φ :: Γc, satSigmaB0 ρ σ' γ = true := by
          intro γ hγ
          rcases List.mem_cons.mp hγ with rfl | hγ'
          · rw [satSigmaB0_renameStr]
            dsimp only [σ']
            rw [updateEnv_same]
            rcases hZ_φ with rfl | hφZ
            · rw [updateEnv_same_twice_kpt]; exact hw
            · by_cases hZY : Z = Y
              · subst hZY; rw [updateEnv_same_twice_kpt]; exact hw
              · rw [updateEnv_comm_kpt σ hZY w w, satSigmaB0_updateStr_unused Z w _ φ ρ hφZ]
                exact hw
          · dsimp only [σ']
            rw [satSigmaB0_updateStr_unused Z w σ γ ρ (hZ_Γ γ hγ')]
            exact hΓ γ hγ'
        obtain ⟨G, hG, hGsat⟩ := ih₂ ρ σ' hLen' hΓ'
        exact ⟨G, hG, (satSOKPTForm_updateStr_unused Z w ρ σ G (hZ_Δ G hG)).mp hGsat⟩
      · exact ⟨F, hrest, hsat⟩
  | @allStrR Lc Γc Δc Z u φ hZ_L hZ_u hZ_Γ hZ_Δ _ ih =>
      intro ρ σ hLen hΓ
      by_cases hall : ∀ z : Word, z.length = u.eval ρ σ → satSigmaB0 ρ (updateEnv σ Z z) φ = true
      · exact ⟨.bAllStr Z u φ, List.mem_cons_self, hall⟩
      · have hnot : ∃ z : Word, z.length = u.eval ρ σ ∧ satSigmaB0 ρ (updateEnv σ Z z) φ = false := by
          by_contra hno
          apply hall; intro z hz
          cases hsat : satSigmaB0 ρ (updateEnv σ Z z) φ with
          | true => rfl
          | false => exact False.elim (hno ⟨z, hz, hsat⟩)
        obtain ⟨z, hzlen, hzfalse⟩ := hnot
        let σ' := updateEnv σ Z z
        have hLen' : ∀ p ∈ (Z, u) :: Lc, (σ' p.1).length = p.2.eval ρ σ' := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp only [σ']
            rw [updateEnv_same, hzlen, numTerm_eval_updateStr_unused_kpt Z z ρ σ u hZ_u]
          · obtain ⟨hne, hnu⟩ := hZ_L p hp'
            dsimp only [σ']
            rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused_kpt Z z ρ σ p.2 hnu]
            exact hLen p hp'
        have hΓ' : ∀ γ ∈ Γc, satSigmaB0 ρ σ' γ = true := fun γ hγ => by
          dsimp only [σ']; rw [satSigmaB0_updateStr_unused Z z σ γ ρ (hZ_Γ γ hγ)]; exact hΓ γ hγ
        obtain ⟨G, hG, hGsat⟩ := ih ρ σ' hLen' hΓ'
        rcases List.mem_cons.mp hG with rfl | hrest
        · dsimp only [satSOKPTForm, satSigmaB1, σ'] at hGsat
          rw [hzfalse] at hGsat; cases hGsat
        · exact ⟨G, List.mem_cons_of_mem _ hrest,
            (satSOKPTForm_updateStr_unused Z z ρ σ G (hZ_Δ G hrest)).mp hGsat⟩
  | exAllStrR Y Z t u φ F hlen hYu hZY hZF _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨G, hG, hGsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hG with rfl | hrest
      · refine ⟨.s2 Y t Z u φ, List.mem_cons_self, F.eval ρ σ, by rw [SigmaB0StrDef.eval_length, hlen], ?_⟩
        intro z hz
        rw [numTerm_eval_updateStr_unused_kpt Y _ ρ σ u hYu] at hz
        have h1 := hGsat z hz
        rw [satSigmaB0_substStr] at h1
        have hFeq : F.eval ρ (updateEnv σ Z z) = F.eval ρ σ := by
          dsimp only [SigmaB0StrDef.eval]
          rw [numTerm_eval_updateStr_unused_kpt Z z ρ σ F.lenTerm hZF.1]
          apply List.map_congr_left; intro i _
          exact satSigmaB0_updateStr_unused Z z σ F.bitForm _ hZF.2
        rw [hFeq, updateEnv_comm_kpt σ hZY z (F.eval ρ σ)] at h1
        exact h1
      · exact ⟨G, List.mem_cons_of_mem _ hrest, hGsat⟩
  | exAllStrRename Y W Z t u φ hL hYu hZY hZW _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨G, hG, hGsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hG with rfl | hrest
      · refine ⟨.s2 Y t Z u φ, List.mem_cons_self, σ W, hLen (W, t) hL, ?_⟩
        intro z hz
        rw [numTerm_eval_updateStr_unused_kpt Y _ ρ σ u hYu] at hz
        have h1 := hGsat z hz
        rw [satSigmaB0_renameStr, updateEnv_ne _ _ hZW.symm,
          updateEnv_comm_kpt σ hZY z (σ W)] at h1
        exact h1
      · exact ⟨G, List.mem_cons_of_mem _ hrest, hGsat⟩

/-- Returns `true` iff a `SOKPTForm` is a universal/prenex query formula (`.bAllStr` or `.s2`). -/
def SOKPTForm.isQuery : SOKPTForm → Bool
  | .s1 _ => false
  | .bAllStr _ _ _ => true
  | .s2 _ _ _ _ _ => true

/-- Extracts the `j`-th existential witness `SOWit T` from a `SOWitList T Δ`. -/
def soWitListGetSlot {T : BoundArithTheory} :
    (Δ : List SigmaB1Form) → SOWitList T Δ → Nat → SOWit T
  | [], _, _ => .constFalse .zero
  | .s0 _ :: _, _, 0 => .constFalse .zero
  | .s0 _ :: Δ, W, j + 1 => soWitListGetSlot Δ W j
  | .bExStr _ _ _ :: _, (w, _), 0 => w.1
  | .bExStr _ _ _ :: Δ, (_, W), j + 1 => soWitListGetSlot Δ W j

/-- Length-term agreement of `soWitListGetSlot` on existential slots. -/
theorem soWitListGetSlot_lenTerm {T : BoundArithTheory} :
    ∀ (Δ : List SigmaB1Form) (W : SOWitList T Δ) (j : Nat) (Y : Nat) (t : NumTerm)
      (φ : SigmaB0Form),
      Δ[j]? = some (.bExStr Y t φ) → (soWitListGetSlot Δ W j).lenTerm = t
  | [], _, _, _, _, _, h => by cases h
  | .s0 _ :: _, _, 0, _, _, _, h => by simp at h
  | .s0 _ :: Δ, W, j + 1, Y, t, φ, h => soWitListGetSlot_lenTerm Δ W j Y t φ h
  | .bExStr _ _ _ :: _, (w, _), 0, _, _, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, SigmaB1Form.bExStr.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact w.2
  | .bExStr _ _ _ :: Δ, (_, W), j + 1, Y, t, φ, h => soWitListGetSlot_lenTerm Δ W j Y t φ h

/-- Index swap permutation for `exchR` at prefix length `m`. -/
def kptSwapSlot (m i : Nat) : Nat :=
  if i = m then m + 1 else if i = m + 1 then m else i

private theorem kptSwapSlot_involutive (m i : Nat) : kptSwapSlot m (kptSwapSlot m i) = i := by
  dsimp only [kptSwapSlot]
  split_ifs <;> omega

private theorem getElem?_exch {α : Type} (Δ₁ Δ₂ : List α) (F₁ F₂ : α) (i : Nat) :
    GetElem?.getElem? (Δ₁ ++ F₁ :: F₂ :: Δ₂) (kptSwapSlot Δ₁.length i) =
      GetElem?.getElem? (Δ₁ ++ F₂ :: F₁ :: Δ₂) i := by
  dsimp only [kptSwapSlot]
  by_cases h1 : i = Δ₁.length
  · subst h1
    simp only [↓reduceIte]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (le_refl _)]
    have hsub : Δ₁.length + 1 - Δ₁.length = 1 := by omega
    rw [hsub, Nat.sub_self]; rfl
  · by_cases h2 : i = Δ₁.length + 1
    · subst h2
      simp only [show Δ₁.length + 1 ≠ Δ₁.length by omega, ↓reduceIte]
      rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (by omega)]
      have hsub : Δ₁.length + 1 - Δ₁.length = 1 := by omega
      rw [Nat.sub_self, hsub]; rfl
    · simp only [h1, h2, ↓reduceIte]
      by_cases hlt : i < Δ₁.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · have hge : Δ₁.length + 2 ≤ i := by omega
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        obtain ⟨k, hk⟩ : ∃ k, i - Δ₁.length = k + 2 := ⟨i - Δ₁.length - 2, by omega⟩
        rw [hk]; rfl

/-- Static KPT round budget `π.kptRounds : Nat` of a `SecondOrderKPTProof T`. -/
def SecondOrderKPTProof.kptRounds {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SOKPTForm} : SecondOrderKPTProof T L Γ Δ → Nat
  | .ofSO _ => 0
  | .weakLen _ p => p.kptRounds
  | .weakL _ p => p.kptRounds
  | .weakR _ p => p.kptRounds
  | .contrL _ p => p.kptRounds
  | .contrR _ p => p.kptRounds
  | .exchL _ _ p => p.kptRounds
  | .exchR _ _ p => p.kptRounds
  | .cutSigmaB0 _ p₁ p₂ => p₁.kptRounds + p₂.kptRounds
  | .cutSigmaB1 _ _ _ _ _ _ _ _ _ p₁ p₂ => p₁.kptRounds + p₂.kptRounds
  | .allStrR _ _ _ _ _ _ _ p₁ => 1 + p₁.kptRounds
  | .exAllStrR _ _ _ _ _ _ _ _ _ _ p => p.kptRounds
  | .exAllStrRename _ _ _ _ _ _ _ _ _ _ p => p.kptRounds

/-- Static succedent query slot index `π.kptSlot r` for round `r < π.kptRounds`. -/
def SecondOrderKPTProof.kptSlot {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SOKPTForm} :
    (π : SecondOrderKPTProof T L Γ Δ) → Fin π.kptRounds → Nat
  | .ofSO _ => Fin.elim0
  | .weakLen _ p => p.kptSlot
  | .weakL _ p => p.kptSlot
  | .weakR _ p => fun r => p.kptSlot r + 1
  | .contrL _ p => p.kptSlot
  | .contrR _ p => fun r => if p.kptSlot r = 0 then 0 else p.kptSlot r - 1
  | .exchL _ _ p => p.kptSlot
  | .exchR (Δ₁ := Δ₁) _ _ p => fun r => kptSwapSlot Δ₁.length (p.kptSlot r)
  | .cutSigmaB0 _ p₁ p₂ => fun r =>
      if h : r.val < p₁.kptRounds then p₁.kptSlot ⟨r.val, h⟩ - 1
      else p₂.kptSlot ⟨r.val - p₁.kptRounds, by have := r.isLt; simp [kptRounds] at this; omega⟩
  | .cutSigmaB1 _ _ _ _ _ _ _ _ _ p₁ p₂ => fun r =>
      if h : r.val < p₁.kptRounds then p₁.kptSlot ⟨r.val, h⟩ - 1
      else p₂.kptSlot ⟨r.val - p₁.kptRounds, by have := r.isLt; simp [kptRounds] at this; omega⟩
  | .allStrR _ _ _ _ _ _ _ p₁ => fun r =>
      if h : r.val = 0 then 0
      else p₁.kptSlot ⟨r.val - 1, by have := r.isLt; simp [kptRounds] at this; omega⟩
  | .exAllStrR _ _ _ _ _ _ _ _ _ _ p => p.kptSlot
  | .exAllStrRename _ _ _ _ _ _ _ _ _ _ p => p.kptSlot

/-- Every static query round `r < π.kptRounds` targets a `.bAllStr` or `.s2` formula in `Δ`. -/
theorem SecondOrderKPTProof.kptSlot_isQuery {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SOKPTForm} (π : SecondOrderKPTProof T L Γ Δ) :
    ∀ r : Fin π.kptRounds, ∃ F, Δ[π.kptSlot r]? = some F ∧ F.isQuery = true := by
  induction π with
  | ofSO _ => intro r; exact Fin.elim0 r
  | weakLen _ _ ih => exact ih
  | weakL _ _ ih => exact ih
  | contrL _ _ ih => exact ih
  | exchL _ _ _ ih => exact ih
  | weakR _ _ ih => intro r; exact ih r
  | contrR F p₁ ih =>
      intro r
      obtain ⟨G, hG, hq⟩ := ih r
      dsimp only [kptSlot]
      split_ifs with h0
      · rw [h0] at hG
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hG
        subst hG
        exact ⟨F, rfl, hq⟩
      · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
        rw [hk] at hG ⊢
        exact ⟨G, hG, hq⟩
  | @exchR _ _ Δ₁ Δ₂ F₁ F₂ p₁ ih =>
      intro r
      obtain ⟨G, hG, hq⟩ := ih r
      refine ⟨G, ?_, hq⟩
      dsimp only [kptSlot]
      rw [← getElem?_exch Δ₁ Δ₂ F₁ F₂ (kptSwapSlot Δ₁.length (p₁.kptSlot r)),
        kptSwapSlot_involutive]
      exact hG
  | cutSigmaB0 _ p₁ p₂ ih₁ ih₂ =>
      intro r
      dsimp only [kptSlot]
      split_ifs with hlt
      · obtain ⟨G, hG, hq⟩ := ih₁ ⟨r.val, hlt⟩
        have hne : p₁.kptSlot ⟨r.val, hlt⟩ ≠ 0 := by
          intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
        obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot ⟨r.val, hlt⟩ = k + 1 :=
          ⟨p₁.kptSlot ⟨r.val, hlt⟩ - 1, by omega⟩
        rw [hk] at hG ⊢
        exact ⟨G, hG, hq⟩
      · exact ih₂ ⟨r.val - p₁.kptRounds, by have := r.isLt; simp [kptRounds] at this; omega⟩
  | cutSigmaB1 _ _ _ _ _ _ _ _ _ p₁ p₂ ih₁ ih₂ =>
      intro r
      dsimp only [kptSlot]
      split_ifs with hlt
      · obtain ⟨G, hG, hq⟩ := ih₁ ⟨r.val, hlt⟩
        have hne : p₁.kptSlot ⟨r.val, hlt⟩ ≠ 0 := by
          intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
        obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot ⟨r.val, hlt⟩ = k + 1 :=
          ⟨p₁.kptSlot ⟨r.val, hlt⟩ - 1, by omega⟩
        rw [hk] at hG ⊢
        exact ⟨G, hG, hq⟩
      · exact ih₂ ⟨r.val - p₁.kptRounds, by have := r.isLt; simp [kptRounds] at this; omega⟩
  | allStrR Z u φ _ _ _ _ p₁ ih =>
      intro r
      dsimp only [kptSlot]
      split_ifs with h0
      · exact ⟨.bAllStr Z u φ, rfl, rfl⟩
      · let r₁ : Fin p₁.kptRounds := ⟨r.val - 1, by have := r.isLt; simp [kptRounds] at this; omega⟩
        obtain ⟨G, hG, hq⟩ := ih r₁
        have hne : p₁.kptSlot r₁ ≠ 0 := by
          intro hz; rw [hz] at hG; simp at hG; subst hG; cases hq
        obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r₁ = k + 1 := ⟨p₁.kptSlot r₁ - 1, by omega⟩
        rw [hk] at hG ⊢
        exact ⟨G, hG, hq⟩
  | exAllStrR Y Z t u φ _ _ _ _ _ p₁ ih =>
      intro r
      obtain ⟨G, hG, hq⟩ := ih r
      dsimp only [kptSlot]
      cases hs : p₁.kptSlot r with
      | zero => exact ⟨.s2 Y t Z u φ, rfl, rfl⟩
      | succ k => rw [hs] at hG; exact ⟨G, hG, hq⟩
  | exAllStrRename Y _ Z t u φ _ _ _ _ p₁ ih =>
      intro r
      obtain ⟨G, hG, hq⟩ := ih r
      dsimp only [kptSlot]
      cases hs : p₁.kptSlot r with
      | zero => exact ⟨.s2 Y t Z u φ, rfl, rfl⟩
      | succ k => rw [hs] at hG; exact ⟨G, hG, hq⟩

/-- Output of evaluating a `K`-round KPT strategy on a sequence of Teacher answers:
`cands r` is the Student's round-`r` candidate word, and `finals j` is the fallback `.s1` witness
for succedent slot `j`. -/
structure KPTOutcome (K : Nat) where
  -- Round-`r` Student candidate word (`r < K`).
  cands : Fin K → Word
  -- Fallback witness word for `.s1` succedent slot `j`.
  finals : Nat → Word

/-- Choice-free operational KPT evaluation of `π : SecondOrderKPTProof T L Γ Δ` at `(ρ, σ)`
against Teacher-answer transcript `zs : List Word`. -/
def kptEval {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SOKPTForm} :
    (π : SecondOrderKPTProof T L Γ Δ) → (Nat → Nat) → (Nat → Word) → List Word →
      KPTOutcome π.kptRounds
  | .ofSO (Δ := Δ₀) π₀, ρ, σ, _ =>
      let W := (extractSOWitness π₀).1
      { cands := Fin.elim0
        finals := fun j => (soWitListGetSlot Δ₀ W j).eval ρ σ }
  | .weakLen _ p, ρ, σ, zs => kptEval p ρ σ zs
  | .weakL _ p, ρ, σ, zs => kptEval p ρ σ zs
  | .contrL _ p, ρ, σ, zs => kptEval p ρ σ zs
  | .exchL _ _ p, ρ, σ, zs => kptEval p ρ σ zs
  | .weakR F p, ρ, σ, zs =>
      let res := kptEval p ρ σ zs
      { cands := res.cands
        finals := fun j =>
          if j = 0 then
            match F with
            | .s1 (.bExStr _ t _) => List.replicate (t.eval ρ σ) false
            | _ => []
          else res.finals (j - 1) }
  | .contrR F π, ρ, σ, zs =>
      let res := kptEval π ρ σ zs
      { cands := res.cands
        finals := fun j =>
          if j = 0 then
            match F with
            | .s1 (.bExStr Y _ φ) =>
                if satSigmaB0 ρ (updateEnv σ Y (res.finals 0)) φ then res.finals 0
                else res.finals 1
            | _ => []
          else res.finals (j + 1) }
  | .exchR (Δ₁ := Δ₁) _ _ π, ρ, σ, zs =>
      let res := kptEval π ρ σ zs
      { cands := res.cands
        finals := fun j => res.finals (kptSwapSlot Δ₁.length j) }
  | .cutSigmaB0 φ p₁ p₂, ρ, σ, zs =>
      let res₁ := kptEval p₁ ρ σ zs
      let res₂ := kptEval p₂ ρ σ (zs.drop p₁.kptRounds)
      { cands := fun r =>
          if h : r.val < p₁.kptRounds then res₁.cands ⟨r.val, h⟩
          else res₂.cands ⟨r.val - p₁.kptRounds,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => if satSigmaB0 ρ σ φ then res₂.finals j else res₁.finals (j + 1) }
  | .cutSigmaB1 Y Z _ φ _ _ _ _ _ p₁ p₂, ρ, σ, zs =>
      let res₁ := kptEval p₁ ρ σ zs
      let w := res₁.finals 0
      let res₂ := kptEval p₂ ρ (updateEnv σ Z w) (zs.drop p₁.kptRounds)
      { cands := fun r =>
          if h : r.val < p₁.kptRounds then res₁.cands ⟨r.val, h⟩
          else res₂.cands ⟨r.val - p₁.kptRounds,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j =>
          if satSigmaB0 ρ (updateEnv σ Y w) φ then res₂.finals j else res₁.finals (j + 1) }
  | .allStrR Z _ _ _ _ _ _ p₁, ρ, σ, zs =>
      let z0 := zs.getD 0 []
      let res₁ := kptEval p₁ ρ (updateEnv σ Z z0) (zs.drop 1)
      { cands := fun r =>
          if h : r.val = 0 then []
          else res₁.cands ⟨r.val - 1,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => if j = 0 then [] else res₁.finals j }
  | .exAllStrR _ _ _ _ _ F _ _ _ _ p₁, ρ, σ, zs =>
      let res₁ := kptEval p₁ ρ σ zs
      let y0 := F.eval ρ σ
      { cands := fun r => if p₁.kptSlot r = 0 then y0 else res₁.cands r
        finals := res₁.finals }
  | .exAllStrRename _ W _ t _ _ _ _ _ _ p₁, ρ, σ, zs =>
      let res₁ := kptEval p₁ ρ σ zs
      let y0 := padToLen (σ W) (t.eval ρ σ)
      { cands := fun r => if p₁.kptSlot r = 0 then y0 else res₁.cands r
        finals := res₁.finals }

private theorem take_drop_congr {α : Type} {xs ys : List α} {a b : Nat}
    (h : xs.take (a + b) = ys.take (a + b)) :
    (xs.drop a).take b = (ys.drop a).take b := by
  have h1 := congrArg (List.drop a) h
  simpa [List.drop_take] using h1

private theorem take_le_congr {α : Type} {xs ys : List α} {a b : Nat}
    (hab : a ≤ b) (h : xs.take b = ys.take b) : xs.take a = ys.take a := by
  have h1 := congrArg (List.take a) h
  simpa [List.take_take, Nat.min_eq_left hab] using h1

private theorem getD_zero_of_take_pos {α : Type} {xs ys : List α} {k : Nat}
    (hk : 1 ≤ k) (h : xs.take k = ys.take k) (d : α) :
    xs.getD 0 d = ys.getD 0 d := by
  have h1 := take_le_congr hk h
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at h1
  | cons a _ =>
      cases ys with
      | nil => simp at h1
      | cons b _ => simp at h1; subst h1; rfl

/-- Causality of `kptEval`: round-`r` candidate depends ONLY on the strict prefix `zs.take r`,
and final witnesses depend ONLY on `zs.take π.kptRounds`. -/
theorem kptEval_prefix_causal {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SOKPTForm} (π : SecondOrderKPTProof T L Γ Δ) :
    (∀ (ρ : Nat → Nat) (σ : Nat → Word) (zs₁ zs₂ : List Word) (r : Fin π.kptRounds),
      zs₁.take r.val = zs₂.take r.val →
      (kptEval π ρ σ zs₁).cands r = (kptEval π ρ σ zs₂).cands r) ∧
    (∀ (ρ : Nat → Nat) (σ : Nat → Word) (zs₁ zs₂ : List Word) (j : Nat),
      zs₁.take π.kptRounds = zs₂.take π.kptRounds →
      (kptEval π ρ σ zs₁).finals j = (kptEval π ρ σ zs₂).finals j) := by
  induction π with
  | ofSO _ =>
      exact ⟨fun _ _ _ _ r _ => Fin.elim0 r, fun _ _ _ _ _ _ => rfl⟩
  | weakLen _ _ ih => exact ih
  | weakL _ _ ih => exact ih
  | contrL _ _ ih => exact ih
  | exchL _ _ _ ih => exact ih
  | weakR _ _ ih =>
      refine ⟨ih.1, fun ρ σ zs₁ zs₂ j h => ?_⟩
      dsimp only [kptEval]; split_ifs with hj
      · rfl
      · exact ih.2 ρ σ zs₁ zs₂ (j - 1) h
  | contrR F _ ih =>
      refine ⟨ih.1, fun ρ σ zs₁ zs₂ j h => ?_⟩
      dsimp only [kptEval]; split_ifs with hj
      · cases F with
        | s1 δ =>
            cases δ with
            | s0 _ => rfl
            | bExStr Y _ φ =>
                rw [ih.2 ρ σ zs₁ zs₂ 0 h, ih.2 ρ σ zs₁ zs₂ 1 h]
        | bAllStr _ _ _ | s2 _ _ _ _ _ => rfl
      · exact ih.2 ρ σ zs₁ zs₂ (j + 1) h
  | exchR _ _ _ ih =>
      exact ⟨ih.1, fun ρ σ zs₁ zs₂ j h => ih.2 ρ σ zs₁ zs₂ _ h⟩
  | cutSigmaB0 φ p₁ p₂ ih₁ ih₂ =>
      constructor
      · intro ρ σ zs₁ zs₂ r h
        dsimp only [kptEval]
        split_ifs with hlt
        · exact ih₁.1 ρ σ zs₁ zs₂ ⟨r.val, hlt⟩ h
        · have hdrop : (zs₁.drop p₁.kptRounds).take (r.val - p₁.kptRounds) =
              (zs₂.drop p₁.kptRounds).take (r.val - p₁.kptRounds) :=
            take_drop_congr (by rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]; exact h)
          exact ih₂.1 ρ σ _ _ _ hdrop
      · intro ρ σ zs₁ zs₂ j h
        dsimp only [kptEval]
        have h1 : zs₁.take p₁.kptRounds = zs₂.take p₁.kptRounds :=
          take_le_congr (Nat.le_add_right _ _) h
        have h2 : (zs₁.drop p₁.kptRounds).take p₂.kptRounds =
            (zs₂.drop p₁.kptRounds).take p₂.kptRounds := take_drop_congr h
        rw [ih₁.2 ρ σ zs₁ zs₂ (j + 1) h1, ih₂.2 ρ σ _ _ j h2]
  | cutSigmaB1 Y Z _ φ _ _ _ _ _ p₁ p₂ ih₁ ih₂ =>
      constructor
      · intro ρ σ zs₁ zs₂ r h
        dsimp only [kptEval]
        split_ifs with hlt
        · exact ih₁.1 ρ σ zs₁ zs₂ ⟨r.val, hlt⟩ h
        · have h1 : zs₁.take p₁.kptRounds = zs₂.take p₁.kptRounds :=
            take_le_congr (Nat.le_of_not_lt hlt) h
          have hw : (kptEval p₁ ρ σ zs₁).finals 0 = (kptEval p₁ ρ σ zs₂).finals 0 :=
            ih₁.2 ρ σ zs₁ zs₂ 0 h1
          have hdrop : (zs₁.drop p₁.kptRounds).take (r.val - p₁.kptRounds) =
              (zs₂.drop p₁.kptRounds).take (r.val - p₁.kptRounds) :=
            take_drop_congr (by rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]; exact h)
          rw [hw]
          exact ih₂.1 ρ _ _ _ _ hdrop
      · intro ρ σ zs₁ zs₂ j h
        dsimp only [kptEval]
        have h1 : zs₁.take p₁.kptRounds = zs₂.take p₁.kptRounds :=
          take_le_congr (Nat.le_add_right _ _) h
        have hw : (kptEval p₁ ρ σ zs₁).finals 0 = (kptEval p₁ ρ σ zs₂).finals 0 :=
          ih₁.2 ρ σ zs₁ zs₂ 0 h1
        have h2 : (zs₁.drop p₁.kptRounds).take p₂.kptRounds =
            (zs₂.drop p₁.kptRounds).take p₂.kptRounds := take_drop_congr h
        rw [hw, ih₁.2 ρ σ zs₁ zs₂ (j + 1) h1, ih₂.2 ρ _ _ _ j h2]
  | allStrR Z _ _ _ _ _ _ p₁ ih =>
      constructor
      · intro ρ σ zs₁ zs₂ r h
        dsimp only [kptEval]
        split_ifs with h0
        · rfl
        · have hz0 : zs₁.getD 0 [] = zs₂.getD 0 [] := getD_zero_of_take_pos (by omega) h []
          have hdrop : (zs₁.drop 1).take (r.val - 1) = (zs₂.drop 1).take (r.val - 1) :=
            take_drop_congr (by rw [show 1 + (r.val - 1) = r.val by omega]; exact h)
          rw [hz0]
          exact ih.1 ρ _ _ _ _ hdrop
      · intro ρ σ zs₁ zs₂ j h
        dsimp only [kptEval]
        split_ifs with hj
        · rfl
        · have hz0 : zs₁.getD 0 [] = zs₂.getD 0 [] :=
            getD_zero_of_take_pos (by simp [SecondOrderKPTProof.kptRounds]) h []
          have hdrop : (zs₁.drop 1).take p₁.kptRounds = (zs₂.drop 1).take p₁.kptRounds :=
            take_drop_congr h
          rw [hz0]
          exact ih.2 ρ _ _ _ j hdrop
  | exAllStrR _ _ _ _ _ _ _ _ _ _ p₁ ih =>
      refine ⟨fun ρ σ zs₁ zs₂ r h => ?_, ih.2⟩
      dsimp only [kptEval]; split_ifs with h0
      · rfl
      · exact ih.1 ρ σ zs₁ zs₂ r h
  | exAllStrRename _ _ _ _ _ _ _ _ _ _ p₁ ih =>
      refine ⟨fun ρ σ zs₁ zs₂ r h => ?_, ih.2⟩
      dsimp only [kptEval]; split_ifs with h0
      · rfl
      · exact ih.1 ρ σ zs₁ zs₂ r h

/-- Length exactness of `kptEval` for every `.s2` query round and every `.s1` existential slot. -/
theorem kptEval_lengths {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SOKPTForm} (π : SecondOrderKPTProof T L Γ Δ) :
    (∀ (ρ : Nat → Nat) (σ : Nat → Word) (zs : List Word) (r : Fin π.kptRounds)
      (Y : Nat) (t : NumTerm) (Z : Nat) (u : NumTerm) (φ : SigmaB0Form),
      Δ[π.kptSlot r]? = some (.s2 Y t Z u φ) →
      ((kptEval π ρ σ zs).cands r).length = t.eval ρ σ) ∧
    (∀ (ρ : Nat → Nat) (σ : Nat → Word) (zs : List Word) (j : Nat)
      (Y : Nat) (t : NumTerm) (φ : SigmaB0Form),
      Δ[j]? = some (.s1 (.bExStr Y t φ)) →
      ((kptEval π ρ σ zs).finals j).length = t.eval ρ σ) := by
  induction π with
  | @ofSO _ _ Δ₀ π₀ =>
      refine ⟨fun _ _ _ r _ _ _ _ _ _ => Fin.elim0 r, fun ρ σ _ j Y t φ h => ?_⟩
      dsimp only [kptEval]
      rw [List.getElem?_map] at h
      cases h0 : Δ₀[j]? with
      | none => rw [h0] at h; cases h
      | some δ =>
          rw [h0] at h
          simp only [Option.map_some, Option.some.injEq, SOKPTForm.s1.injEq] at h
          subst h
          rw [SOWit.eval_length, soWitListGetSlot_lenTerm Δ₀ _ j Y t φ h0]
  | weakLen _ _ ih => exact ih
  | weakL _ _ ih => exact ih
  | contrL _ _ ih => exact ih
  | exchL _ _ _ ih => exact ih
  | weakR F _ ih =>
      refine ⟨ih.1, fun ρ σ zs j Y t φ h => ?_⟩
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          simp [kptEval]
      | succ j' => exact ih.2 ρ σ zs j' Y t φ h
  | contrR F p₁ ih =>
      constructor
      · intro ρ σ zs r Y t Z u φ h
        dsimp only [SecondOrderKPTProof.kptSlot] at h
        split_ifs at h with h0
        · rw [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ih.1 ρ σ zs r Y t Z u φ (by rw [h0]; rfl)
        · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
          rw [hk] at h
          exact ih.1 ρ σ zs r Y t Z u φ (by rw [hk]; exact h)
      · intro ρ σ zs j Y t φ h
        dsimp only [kptEval]
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            simp only [↓reduceIte]
            split_ifs
            · exact ih.2 ρ σ zs 0 Y t φ rfl
            · exact ih.2 ρ σ zs 1 Y t φ rfl
        | succ j' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            exact ih.2 ρ σ zs (j' + 2) Y t φ h
  | @exchR _ _ Δ₁ Δ₂ F₁ F₂ p₁ ih =>
      constructor
      · intro ρ σ zs r Y t Z u φ h
        dsimp only [SecondOrderKPTProof.kptSlot] at h
        rw [← getElem?_exch Δ₁ Δ₂ F₁ F₂ (kptSwapSlot Δ₁.length (p₁.kptSlot r)),
          kptSwapSlot_involutive] at h
        exact ih.1 ρ σ zs r Y t Z u φ h
      · intro ρ σ zs j Y t φ h
        dsimp only [kptEval]
        rw [← getElem?_exch Δ₁ Δ₂ F₁ F₂ j] at h
        exact ih.2 ρ σ zs (kptSwapSlot Δ₁.length j) Y t φ h
  | cutSigmaB0 φ p₁ p₂ ih₁ ih₂ =>
      constructor
      · intro ρ σ zs r Y t Z u ψ h
        dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [kptEval]
        split_ifs with hlt
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery ⟨r.val, hlt⟩
          have hne : p₁.kptSlot ⟨r.val, hlt⟩ ≠ 0 := by
            intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot ⟨r.val, hlt⟩ = k + 1 :=
            ⟨p₁.kptSlot ⟨r.val, hlt⟩ - 1, by omega⟩
          rw [hk] at h
          exact ih₁.1 ρ σ zs ⟨r.val, hlt⟩ Y t Z u ψ (by rw [hk]; exact h)
        · simp only [hlt, ↓reduceDIte] at h
          exact ih₂.1 ρ σ _ _ Y t Z u ψ h
      · intro ρ σ zs j Y t ψ h
        dsimp only [kptEval]
        split_ifs
        · exact ih₂.2 ρ σ _ j Y t ψ h
        · exact ih₁.2 ρ σ zs (j + 1) Y t ψ h
  | cutSigmaB1 Yc Zc tc φc _ _ _ hZ_Δ _ p₁ p₂ ih₁ ih₂ =>
      constructor
      · intro ρ σ zs r Y t Z u ψ h
        dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [kptEval]
        split_ifs with hlt
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery ⟨r.val, hlt⟩
          have hne : p₁.kptSlot ⟨r.val, hlt⟩ ≠ 0 := by
            intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot ⟨r.val, hlt⟩ = k + 1 :=
            ⟨p₁.kptSlot ⟨r.val, hlt⟩ - 1, by omega⟩
          rw [hk] at h
          exact ih₁.1 ρ σ zs ⟨r.val, hlt⟩ Y t Z u ψ (by rw [hk]; exact h)
        · simp only [hlt, ↓reduceDIte] at h
          have hmem : SOKPTForm.s2 Y t Z u ψ ∈ _ := List.mem_of_getElem? h
          have htZ : t.hasStrVar Zc = false := by
            have hz := hZ_Δ _ hmem
            simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff] at hz
            exact hz.1.1.1.2
          rw [ih₂.1 ρ _ _ _ Y t Z u ψ h, numTerm_eval_updateStr_unused_kpt Zc _ ρ σ t htZ]
      · intro ρ σ zs j Y t ψ h
        dsimp only [kptEval]
        split_ifs
        · have hmem : SOKPTForm.s1 (.bExStr Y t ψ) ∈ _ := List.mem_of_getElem? h
          have htZ : t.hasStrVar Zc = false := by
            have hz := hZ_Δ _ hmem
            simp only [SOKPTForm.hasStrVar, SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at hz
            exact hz.1.2
          rw [ih₂.2 ρ _ _ j Y t ψ h, numTerm_eval_updateStr_unused_kpt Zc _ ρ σ t htZ]
        · exact ih₁.2 ρ σ zs (j + 1) Y t ψ h
  | @allStrR _ _ Δc Za ua φa _ _ _ hZ_Δ p₁ ih =>
      constructor
      · intro ρ σ zs r Y t Z u ψ h
        dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [kptEval]
        split_ifs with h0
        · simp only [h0, ↓reduceDIte] at h; simp at h
        · simp only [h0, ↓reduceDIte] at h
          let r₁ : Fin p₁.kptRounds :=
            ⟨r.val - 1, by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery r₁
          have hne : p₁.kptSlot r₁ ≠ 0 := by
            intro hz; rw [hz] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r₁ = k + 1 := ⟨p₁.kptSlot r₁ - 1, by omega⟩
          have h1 : GetElem?.getElem? (.bAllStr Za ua φa :: Δc) (p₁.kptSlot r₁) =
              some (.s2 Y t Z u ψ) := h
          rw [hk] at h1
          have hmem : SOKPTForm.s2 Y t Z u ψ ∈ Δc := List.mem_of_getElem? h1
          have htZ : t.hasStrVar Za = false := by
            have hz := hZ_Δ _ hmem
            simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff] at hz
            exact hz.1.1.1.2
          rw [ih.1 ρ _ _ r₁ Y t Z u ψ (by rw [hk]; exact h1),
            numTerm_eval_updateStr_unused_kpt Za _ ρ σ t htZ]
      · intro ρ σ zs j Y t ψ h
        cases j with
        | zero => simp at h
        | succ j' =>
            dsimp only [kptEval]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            have hmem : SOKPTForm.s1 (.bExStr Y t ψ) ∈ Δc := List.mem_of_getElem? h
            have htZ : t.hasStrVar Za = false := by
              have hz := hZ_Δ _ hmem
              simp only [SOKPTForm.hasStrVar, SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at hz
              exact hz.1.2
            rw [ih.2 ρ _ _ (j' + 1) Y t ψ h, numTerm_eval_updateStr_unused_kpt Za _ ρ σ t htZ]
  | exAllStrR Ye Ze te ue φe F hlen _ _ _ p₁ ih =>
      constructor
      · intro ρ σ zs r Y t Z u ψ h
        dsimp only [kptEval]
        split_ifs with h0
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          rw [h0] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          rw [SigmaB0StrDef.eval_length, hlen]
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
          rw [hk] at h
          exact ih.1 ρ σ zs r Y t Z u ψ (by rw [hk]; exact h)
      · intro ρ σ zs j Y t ψ h
        cases j with
        | zero => simp at h
        | succ j' => exact ih.2 ρ σ zs (j' + 1) Y t ψ h
  | exAllStrRename Ye We Ze te ue φe _ _ _ _ p₁ ih =>
      constructor
      · intro ρ σ zs r Y t Z u ψ h
        dsimp only [kptEval]
        split_ifs with h0
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          rw [h0] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          exact padToLen_length _ _
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
          rw [hk] at h
          exact ih.1 ρ σ zs r Y t Z u ψ (by rw [hk]; exact h)
      · intro ρ σ zs j Y t ψ h
        cases j with
        | zero => simp at h
        | succ j' => exact ih.2 ρ σ zs (j' + 1) Y t ψ h

/-- Valid Teacher counterexample predicate for a query slot `optF`, Student candidate `y`,
and Teacher answer `z`. -/
def isKPTCounterexample (ρ : Nat → Nat) (σ : Nat → Word)
    (optF : Option SOKPTForm) (y z : Word) : Prop :=
  match optF with
  | some (.bAllStr Z u φ) =>
      z.length = u.eval ρ σ ∧ satSigmaB0 ρ (updateEnv σ Z z) φ = false
  | some (.s2 Y _ Z u φ) =>
      z.length = u.eval ρ (updateEnv σ Y y) ∧
      satSigmaB0 ρ (updateEnv (updateEnv σ Y y) Z z) φ = false
  | _ => False

/-- Satisfaction of a fallback `.s1` succedent slot `optF` by witness word `w`. -/
def satKPTFinal (ρ : Nat → Nat) (σ : Nat → Word) (optF : Option SOKPTForm) (w : Word) : Prop :=
  match optF with
  | some (.s1 (.s0 φ)) => satSigmaB0 ρ σ φ = true
  | some (.s1 (.bExStr Y _ φ)) => satSigmaB0 ρ (updateEnv σ Y w) φ = true
  | _ => False

private theorem isKPTCounterexample_updateStr_unused (V : Nat) (w : Word)
    (ρ : Nat → Nat) (σ : Nat → Word) (F : SOKPTForm) (hF : F.hasStrVar V = false) (y z : Word) :
    isKPTCounterexample ρ (updateEnv σ V w) (some F) y z ↔
      isKPTCounterexample ρ σ (some F) y z := by
  cases F with
  | s1 _ => exact Iff.rfl
  | bAllStr Z u φ =>
      simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hF
      rcases hF with ⟨⟨hVZ, hVu⟩, hVφ⟩
      dsimp only [isKPTCounterexample]
      rw [numTerm_eval_updateStr_unused_kpt V w ρ σ u hVu,
        updateEnv_comm_kpt σ hVZ w z, satSigmaB0_updateStr_unused V w _ φ ρ hVφ]
  | s2 Y t Z u φ =>
      simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hF
      rcases hF with ⟨⟨⟨⟨hVY, _⟩, hVZ⟩, hVu⟩, hVφ⟩
      dsimp only [isKPTCounterexample]
      rw [updateEnv_comm_kpt σ hVY w y, numTerm_eval_updateStr_unused_kpt V w ρ _ u hVu,
        updateEnv_comm_kpt (updateEnv σ Y y) hVZ w z,
        satSigmaB0_updateStr_unused V w _ φ ρ hVφ]

private theorem satKPTFinal_updateStr_unused (V : Nat) (w : Word)
    (ρ : Nat → Nat) (σ : Nat → Word) (F : SOKPTForm) (hF : F.hasStrVar V = false) (y : Word) :
    satKPTFinal ρ (updateEnv σ V w) (some F) y ↔ satKPTFinal ρ σ (some F) y := by
  cases F with
  | s1 δ =>
      cases δ with
      | s0 φ =>
          dsimp only [satKPTFinal]
          rw [satSigmaB0_updateStr_unused V w σ φ ρ hF]
      | bExStr Y t φ =>
          simp only [SOKPTForm.hasStrVar, SigmaB1Form.hasStrVar, Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hF
          rcases hF with ⟨⟨hVY, _⟩, hVφ⟩
          dsimp only [satKPTFinal]
          rw [updateEnv_comm_kpt σ (fun h => hVY h.symm) w y, satSigmaB0_updateStr_unused V w _ φ ρ hVφ]
  | bAllStr _ _ _ | s2 _ _ _ _ _ => exact Iff.rfl

private theorem satSOWitList_to_satKPTFinal {T : BoundArithTheory} (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ₀ : List SigmaB1Form) (W : SOWitList T Δ₀),
      satSOWitList ρ σ Δ₀ W →
      ∃ j < Δ₀.length, satKPTFinal ρ σ (GetElem?.getElem? (Δ₀.map SOKPTForm.s1) j)
        ((soWitListGetSlot Δ₀ W j).eval ρ σ)
  | [], _, h => False.elim h
  | .s0 φ :: Δ₀, W, h => by
      rcases h with hφ | hr
      · exact ⟨0, Nat.zero_lt_succ _, hφ⟩
      · obtain ⟨j, hj, hsat⟩ := satSOWitList_to_satKPTFinal ρ σ Δ₀ W hr
        exact ⟨j + 1, Nat.succ_lt_succ hj, hsat⟩
  | .bExStr Y t φ :: Δ₀, (w, W), h => by
      rcases h with hφ | hr
      · exact ⟨0, Nat.zero_lt_succ _, hφ⟩
      · obtain ⟨j, hj, hsat⟩ := satSOWitList_to_satKPTFinal ρ σ Δ₀ W hr
        exact ⟨j + 1, Nat.succ_lt_succ hj, hsat⟩

/-- Choice-free second-order KPT Witnessing Theorem (`so_kpt_witnessing`):
for every proof `π : SecondOrderKPTProof T L Γ Δ` (`T ∈ {V⁰, VTC⁰, VNC¹, V¹}`), whenever `(ρ, σ)`
satisfies `(L, Γ)` and a Teacher transcript `zs` refutes every query round `r < π.kptRounds` of
`kptEval π ρ σ zs`, one of the fallback `.s1` succedent slots of `Δ` is witnessed by `finals`. -/
theorem so_kpt_witnessing {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SOKPTForm} (π : SecondOrderKPTProof T L Γ Δ)
    (ρ : Nat → Nat) (σ : Nat → Word) (zs : List Word)
    (hLen : ∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ)
    (hΓ : ∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true)
    (hce : ∀ r : Fin π.kptRounds,
      isKPTCounterexample ρ σ (Δ[π.kptSlot r]?) ((kptEval π ρ σ zs).cands r) (zs.getD r.val [])) :
    ∃ j < Δ.length, satKPTFinal ρ σ (Δ[j]?) ((kptEval π ρ σ zs).finals j) := by
  induction π generalizing σ zs with
  | @ofSO _ _ Δ₀ π₀ =>
      have hsat := (extractSOWitness π₀).2 ρ σ hLen hΓ
      obtain ⟨j, hj, hwin⟩ := satSOWitList_to_satKPTFinal ρ σ Δ₀ (extractSOWitness π₀).1 hsat
      exact ⟨j, by simpa using hj, hwin⟩
  | weakLen _ _ ih =>
      exact ih σ zs (fun p hp => hLen p (List.mem_cons_of_mem _ hp)) hΓ hce
  | weakL _ _ ih =>
      exact ih σ zs hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)) hce
  | weakR _ _ ih =>
      obtain ⟨j, hj, hwin⟩ := ih σ zs hLen hΓ hce
      exact ⟨j + 1, Nat.succ_lt_succ hj, hwin⟩
  | contrL _ _ ih =>
      exact ih σ zs hLen (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hr
        · exact hΓ γ List.mem_cons_self
        · exact hΓ γ hr) hce
  | @contrR _ _ Δc F p₁ ih =>
      have hce₁ : ∀ r : Fin p₁.kptRounds,
          isKPTCounterexample ρ σ (GetElem?.getElem? (F :: F :: Δc) (p₁.kptSlot r))
            ((kptEval p₁ ρ σ zs).cands r) (zs.getD r.val []) := by
        intro r
        have hr := hce r
        dsimp only [SecondOrderKPTProof.kptSlot, kptEval] at hr
        cases hs : p₁.kptSlot r with
        | zero => simp [hs] at hr; exact hr
        | succ k => simp [hs] at hr; exact hr
      obtain ⟨j, hj, hwin⟩ := ih σ zs hLen hΓ hce₁
      cases j with
      | zero =>
          refine ⟨0, Nat.zero_lt_succ _, ?_⟩
          dsimp only [kptEval]
          cases F with
          | s1 δ =>
              cases δ with
              | s0 φ => exact hwin
              | bExStr Y t φ =>
                  simp only [↓reduceIte]
                  dsimp only [satKPTFinal] at hwin ⊢
                  rw [hwin]; simp only [↓reduceIte]; exact hwin
          | bAllStr _ _ _ | s2 _ _ _ _ _ => cases hwin
      | succ j' =>
          cases j' with
          | zero =>
              refine ⟨0, Nat.zero_lt_succ _, ?_⟩
              dsimp only [kptEval]
              cases F with
              | s1 δ =>
                  cases δ with
                  | s0 φ => exact hwin
                  | bExStr Y t φ =>
                      simp only [↓reduceIte]
                      dsimp only [satKPTFinal] at hwin ⊢
                      cases h0 : satSigmaB0 ρ (updateEnv σ Y ((kptEval p₁ ρ σ zs).finals 0)) φ with
                      | true => simp [h0]
                      | false => simp [h0]; exact hwin
              | bAllStr _ _ _ | s2 _ _ _ _ _ => cases hwin
          | succ j'' =>
              exact ⟨j'' + 1, by simp at hj ⊢; omega, hwin⟩
  | exchL _ _ _ ih =>
      exact ih σ zs hLen (fun γ hγ => hΓ γ (by
        simp only [List.mem_append, List.mem_cons] at hγ ⊢
        exact hγ.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
          fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr))) hce
  | @exchR _ _ Δ₁ Δ₂ F₁ F₂ p₁ ih =>
      have hce₁ : ∀ r : Fin p₁.kptRounds,
          isKPTCounterexample ρ σ (GetElem?.getElem? (Δ₁ ++ F₁ :: F₂ :: Δ₂) (p₁.kptSlot r))
            ((kptEval p₁ ρ σ zs).cands r) (zs.getD r.val []) := by
        intro r
        have hr := hce r
        dsimp only [SecondOrderKPTProof.kptSlot, kptEval] at hr
        rwa [← getElem?_exch Δ₁ Δ₂ F₁ F₂ (kptSwapSlot Δ₁.length (p₁.kptSlot r)),
          kptSwapSlot_involutive] at hr
      obtain ⟨j, hj, hwin⟩ := ih σ zs hLen hΓ hce₁
      let j' := kptSwapSlot Δ₁.length j
      have hj' : j' < (Δ₁ ++ F₂ :: F₁ :: Δ₂).length := by
        dsimp only [j', kptSwapSlot]; simp only [List.length_append, List.length_cons] at hj ⊢
        split_ifs <;> omega
      refine ⟨j', hj', ?_⟩
      dsimp only [kptEval]
      rw [← getElem?_exch Δ₁ Δ₂ F₁ F₂ j', kptSwapSlot_involutive]
      exact hwin
  | @cutSigmaB0 _ _ Δc φ p₁ p₂ ih₁ ih₂ =>
      cases hφ : satSigmaB0 ρ σ φ with
      | true =>
          have hce₂ : ∀ r : Fin p₂.kptRounds,
              isKPTCounterexample ρ σ (Δc[p₂.kptSlot r]?)
                ((kptEval p₂ ρ σ (zs.drop p₁.kptRounds)).cands r)
                ((zs.drop p₁.kptRounds).getD r.val []) := by
            intro r
            let r' : Fin (p₁.kptRounds + p₂.kptRounds) :=
              ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩
            have hr := hce r'
            dsimp only [SecondOrderKPTProof.kptSlot, kptEval, r'] at hr
            have hnot : ¬ (p₁.kptRounds + r.val < p₁.kptRounds) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hr
            simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at hr ⊢
            exact hr
          obtain ⟨j, hj, hwin⟩ := ih₂ σ (zs.drop p₁.kptRounds) hLen (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hr; exact hφ; exact hΓ γ hr) hce₂
          refine ⟨j, hj, ?_⟩
          dsimp only [kptEval]; rw [hφ]; simp only [↓reduceIte]; exact hwin
      | false =>
          have hce₁ : ∀ r : Fin p₁.kptRounds,
              isKPTCounterexample ρ σ (GetElem?.getElem? (.s1 (.s0 φ) :: Δc) (p₁.kptSlot r))
                ((kptEval p₁ ρ σ zs).cands r) (zs.getD r.val []) := by
            intro r
            let r' : Fin (p₁.kptRounds + p₂.kptRounds) := ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩
            have hr := hce r'
            dsimp only [SecondOrderKPTProof.kptSlot, kptEval, r'] at hr
            simp only [r.isLt, ↓reduceDIte] at hr
            obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery r
            have hne : p₁.kptSlot r ≠ 0 := by
              intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
            obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
            rw [hk] at hr ⊢
            exact hr
          obtain ⟨j, hj, hwin⟩ := ih₁ σ zs hLen hΓ hce₁
          cases j with
          | zero =>
              rw [List.getElem?_cons_zero] at hwin
              dsimp only [satKPTFinal] at hwin
              rw [hφ] at hwin; cases hwin
          | succ j' =>
              refine ⟨j', Nat.lt_of_succ_lt_succ hj, ?_⟩
              dsimp only [kptEval]; rw [hφ]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hwin
  | @cutSigmaB1 Lc Γc Δc Y Z t φ hZ_L hZ_t hZ_Γ hZ_Δ hZ_φ p₁ p₂ ih₁ ih₂ =>
      have hce₁ : ∀ r : Fin p₁.kptRounds,
          isKPTCounterexample ρ σ (GetElem?.getElem? (.s1 (.bExStr Y t φ) :: Δc) (p₁.kptSlot r))
            ((kptEval p₁ ρ σ zs).cands r) (zs.getD r.val []) := by
        intro r
        let r' : Fin (p₁.kptRounds + p₂.kptRounds) := ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩
        have hr := hce r'
        dsimp only [SecondOrderKPTProof.kptSlot, kptEval, r'] at hr
        simp only [r.isLt, ↓reduceDIte] at hr
        obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery r
        have hne : p₁.kptSlot r ≠ 0 := by
          intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
        obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
        rw [hk] at hr ⊢
        exact hr
      let w := (kptEval p₁ ρ σ zs).finals 0
      cases hwSat : satSigmaB0 ρ (updateEnv σ Y w) φ with
      | true =>
          let σ' := updateEnv σ Z w
          have hwlen : w.length = t.eval ρ σ := (kptEval_lengths p₁).2 ρ σ zs 0 Y t φ rfl
          have hLen' : ∀ p ∈ (Z, t) :: Lc, (σ' p.1).length = p.2.eval ρ σ' := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · dsimp only [σ']
              rw [updateEnv_same, hwlen, numTerm_eval_updateStr_unused_kpt Z w ρ σ t hZ_t]
            · obtain ⟨hne, hnu⟩ := hZ_L p hp'
              dsimp only [σ']
              rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused_kpt Z w ρ σ p.2 hnu]
              exact hLen p hp'
          have hΓ' : ∀ γ ∈ sigmaB0RenameStr Y Z φ :: Γc, satSigmaB0 ρ σ' γ = true := by
            intro γ hγ
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · rw [satSigmaB0_renameStr]
              dsimp only [σ']; rw [updateEnv_same]
              rcases hZ_φ with rfl | hφZ
              · rw [updateEnv_same_twice_kpt]; exact hwSat
              · by_cases hZY : Z = Y
                · subst hZY; rw [updateEnv_same_twice_kpt]; exact hwSat
                · rw [updateEnv_comm_kpt σ hZY w w, satSigmaB0_updateStr_unused Z w _ φ ρ hφZ]
                  exact hwSat
            · dsimp only [σ']
              rw [satSigmaB0_updateStr_unused Z w σ γ ρ (hZ_Γ γ hγ')]; exact hΓ γ hγ'
          have hce₂ : ∀ r : Fin p₂.kptRounds,
              isKPTCounterexample ρ σ' (Δc[p₂.kptSlot r]?)
                ((kptEval p₂ ρ σ' (zs.drop p₁.kptRounds)).cands r)
                ((zs.drop p₁.kptRounds).getD r.val []) := by
            intro r
            let r' : Fin (p₁.kptRounds + p₂.kptRounds) :=
              ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩
            have hr := hce r'
            dsimp only [SecondOrderKPTProof.kptSlot, kptEval, r'] at hr
            have hnot : ¬ (p₁.kptRounds + r.val < p₁.kptRounds) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hr
            simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at hr ⊢
            obtain ⟨G, hG, _⟩ := p₂.kptSlot_isQuery r
            rw [hG] at hr ⊢
            exact (isKPTCounterexample_updateStr_unused Z w ρ σ G
              (hZ_Δ G (List.mem_of_getElem? hG)) _ _).mpr hr
          obtain ⟨j, hj, hwin⟩ := ih₂ σ' (zs.drop p₁.kptRounds) hLen' hΓ' hce₂
          refine ⟨j, hj, ?_⟩
          dsimp only [kptEval]; change satKPTFinal ρ σ (Δc[j]?) (if satSigmaB0 ρ (updateEnv σ Y w) φ then _ else _)
          rw [hwSat]; simp only [↓reduceIte]
          have hmem : Δc[j] ∈ Δc := List.getElem_mem hj
          rw [List.getElem?_eq_getElem hj] at hwin ⊢
          exact (satKPTFinal_updateStr_unused Z w ρ σ (Δc[j]) (hZ_Δ _ hmem) _).mp hwin
      | false =>
          obtain ⟨j, hj, hwin⟩ := ih₁ σ zs hLen hΓ hce₁
          cases j with
          | zero =>
              rw [List.getElem?_cons_zero] at hwin
              dsimp only [satKPTFinal] at hwin
              change satSigmaB0 ρ (updateEnv σ Y w) φ = true at hwin
              rw [hwSat] at hwin; cases hwin
          | succ j' =>
              refine ⟨j', Nat.lt_of_succ_lt_succ hj, ?_⟩
              dsimp only [kptEval]
              change satKPTFinal ρ σ (Δc[j']?) (if satSigmaB0 ρ (updateEnv σ Y w) φ then _ else _)
              rw [hwSat]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact hwin
  | @allStrR Lc Γc Δc Z u φ hZ_L hZ_u hZ_Γ hZ_Δ p₁ ih =>
      let z0 := zs.getD 0 []
      have hz0 : z0.length = u.eval ρ σ ∧ satSigmaB0 ρ (updateEnv σ Z z0) φ = false := by
        have h0 := hce ⟨0, by simp [SecondOrderKPTProof.kptRounds]⟩
        exact h0
      let σ' := updateEnv σ Z z0
      have hLen' : ∀ p ∈ (Z, u) :: Lc, (σ' p.1).length = p.2.eval ρ σ' := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · dsimp only [σ']
          rw [updateEnv_same, hz0.1, numTerm_eval_updateStr_unused_kpt Z z0 ρ σ u hZ_u]
        · obtain ⟨hne, hnu⟩ := hZ_L p hp'
          dsimp only [σ']
          rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused_kpt Z z0 ρ σ p.2 hnu]
          exact hLen p hp'
      have hΓ' : ∀ γ ∈ Γc, satSigmaB0 ρ σ' γ = true := fun γ hγ => by
        dsimp only [σ']; rw [satSigmaB0_updateStr_unused Z z0 σ γ ρ (hZ_Γ γ hγ)]; exact hΓ γ hγ
      have hce₁ : ∀ r : Fin p₁.kptRounds,
          isKPTCounterexample ρ σ' (GetElem?.getElem? (.s1 (.s0 φ) :: Δc) (p₁.kptSlot r))
            ((kptEval p₁ ρ σ' (zs.drop 1)).cands r) ((zs.drop 1).getD r.val []) := by
        intro r
        let r' : Fin (1 + p₁.kptRounds) := ⟨r.val + 1, by omega⟩
        have hr := hce r'
        dsimp only [SecondOrderKPTProof.kptSlot, kptEval, r'] at hr
        have hne0 : r.val + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel] at hr
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at hr ⊢
        obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery r
        have hne : p₁.kptSlot r ≠ 0 := by
          intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
        obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
        rw [hk] at hr hG ⊢
        change isKPTCounterexample ρ σ (Δc[k]?) _ _ at hr
        change isKPTCounterexample ρ σ' (Δc[k]?) _ _
        change Δc[k]? = some G at hG
        rw [hG] at hr ⊢
        have hget : zs[1 + r.val]?.getD [] = zs[r.val + 1]?.getD [] := by
          rw [Nat.add_comm]
        rw [hget]
        exact (isKPTCounterexample_updateStr_unused Z z0 ρ σ G
          (hZ_Δ G (List.mem_of_getElem? hG)) _ _).mpr hr
      obtain ⟨j, hj, hwin⟩ := ih σ' (zs.drop 1) hLen' hΓ' hce₁
      cases j with
      | zero =>
          dsimp only [satKPTFinal, σ'] at hwin
          rw [List.getElem?_cons_zero] at hwin
          dsimp only [satKPTFinal] at hwin
          rw [hz0.2] at hwin; cases hwin
      | succ j' =>
          refine ⟨j' + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hj), ?_⟩
          have hj' : j' < Δc.length := Nat.lt_of_succ_lt_succ hj
          have hmem : Δc[j'] ∈ Δc := List.getElem_mem hj'
          dsimp only [kptEval]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hj']
          rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hj'] at hwin
          exact (satKPTFinal_updateStr_unused Z z0 ρ σ (Δc[j']) (hZ_Δ _ hmem) _).mp hwin
  | @exAllStrR _ _ Δc Y Z t u φ F hlen hYu hZY hZF p₁ ih =>
      have hce₁ : ∀ r : Fin p₁.kptRounds,
          isKPTCounterexample ρ σ
            (GetElem?.getElem? (.bAllStr Z u (φ.substStr Y F) :: Δc) (p₁.kptSlot r))
            ((kptEval p₁ ρ σ zs).cands r) (zs.getD r.val []) := by
        intro r
        have hr := hce r
        dsimp only [SecondOrderKPTProof.kptSlot, kptEval] at hr
        cases hs : p₁.kptSlot r with
        | zero =>
            simp only [hs, ↓reduceIte, List.getElem?_cons_zero, isKPTCounterexample] at hr ⊢
            rw [numTerm_eval_updateStr_unused_kpt Y _ ρ σ u hYu] at hr
            refine ⟨hr.1, ?_⟩
            rw [satSigmaB0_substStr]
            have hFeq : F.eval ρ (updateEnv σ Z (zs.getD r.val [])) = F.eval ρ σ := by
              dsimp only [SigmaB0StrDef.eval]
              rw [numTerm_eval_updateStr_unused_kpt Z _ ρ σ F.lenTerm hZF.1]
              apply List.map_congr_left; intro i _
              exact satSigmaB0_updateStr_unused Z _ σ F.bitForm _ hZF.2
            rw [hFeq, updateEnv_comm_kpt σ hZY _ (F.eval ρ σ)]
            exact hr.2
        | succ k =>
            simp only [hs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              List.getElem?_cons_succ] at hr ⊢
            exact hr
      obtain ⟨j, hj, hwin⟩ := ih σ zs hLen hΓ hce₁
      cases j with
      | zero => cases hwin
      | succ j' => exact ⟨j' + 1, hj, hwin⟩
  | @exAllStrRename _ _ Δc Y W Z t u φ hL hYu hZY hZW p₁ ih =>
      have hce₁ : ∀ r : Fin p₁.kptRounds,
          isKPTCounterexample ρ σ
            (GetElem?.getElem? (.bAllStr Z u (sigmaB0RenameStr Y W φ) :: Δc) (p₁.kptSlot r))
            ((kptEval p₁ ρ σ zs).cands r) (zs.getD r.val []) := by
        intro r
        have hr := hce r
        dsimp only [SecondOrderKPTProof.kptSlot, kptEval] at hr
        cases hs : p₁.kptSlot r with
        | zero =>
            simp only [hs, ↓reduceIte, List.getElem?_cons_zero, isKPTCounterexample] at hr ⊢
            rw [padToLen_of_eq (hLen (W, t) hL),
              numTerm_eval_updateStr_unused_kpt Y _ ρ σ u hYu] at hr
            refine ⟨hr.1, ?_⟩
            rw [satSigmaB0_renameStr, updateEnv_ne _ _ hZW.symm,
              updateEnv_comm_kpt σ hZY _ (σ W)]
            exact hr.2
        | succ k =>
            simp only [hs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              List.getElem?_cons_succ] at hr ⊢
            exact hr
      obtain ⟨j, hj, hwin⟩ := ih σ zs hLen hΓ hce₁
      cases j with
      | zero => cases hwin
      | succ j' => exact ⟨j' + 1, hj, hwin⟩

/-- A Teacher `τ : Word → Option Word` is honest for `∀ Z (|Z| = u), φ(Y, Z)` at `(ρ, σ)` if
whenever `τ y = some z`, `z` is a genuine length-`u` counterexample falsifying `φ(y, z)`, and
whenever `τ y = none`, every length-`u` word `z` satisfies `φ(y, z)`. -/
def IsHonestSOTeacher (ρ : Nat → Nat) (σ : Nat → Word)
    (Y Z : Nat) (u : NumTerm) (φ : SigmaB0Form) (τ : Word → Option Word) : Prop :=
  ∀ y : Word,
    match τ y with
    | some z =>
        z.length = u.eval ρ (updateEnv σ Y y) ∧
        satSigmaB0 ρ (updateEnv (updateEnv σ Y y) Z z) φ = false
    | none =>
        ∀ z : Word, z.length = u.eval ρ (updateEnv σ Y y) →
          satSigmaB0 ρ (updateEnv (updateEnv σ Y y) Z z) φ = true

/-- Runs a `K`-round adaptive KPT Student `(roundFn r hist)` against a Teacher `τ`, returning
the first candidate `y` accepted by `τ` (`τ y = none`), or `none` if all `K` rounds are refuted. -/
def runAdaptiveKPT (K : Nat) (roundFn : Fin K → List Word → Word) (τ : Word → Option Word) :
    Option Word :=
  go 0 []
where
  go : (r : Nat) → List Word → Option Word
    | r, hist =>
        if h : r < K then
          let y := roundFn ⟨r, h⟩ hist
          match τ y with
          | none => some y
          | some z => go (r + 1) (hist ++ [z])
        else none
  termination_by r _ => K - r

private theorem runAdaptiveKPT_go_spec (K : Nat) (roundFn : Fin K → List Word → Word)
    (τ : Word → Option Word) :
    ∀ (rem r : Nat) (_hsum : r + rem = K) (hist : List Word) (_hlen : hist.length = r)
      (_hprev : ∀ i (hi : i < r),
        ∃ z, τ (roundFn ⟨i, by omega⟩ (hist.take i)) = some z ∧ hist.getD i [] = z),
      (∃ y, runAdaptiveKPT.go K roundFn τ r hist = some y ∧
        ∃ (k : Fin K) (zs : List Word), zs.length = k.val ∧ y = roundFn k zs ∧ τ y = none) ∨
      (runAdaptiveKPT.go K roundFn τ r hist = none ∧
        ∃ zs : List Word, zs.length = K ∧
          ∀ k : Fin K, ∃ z, τ (roundFn k (zs.take k.val)) = some z ∧ zs.getD k.val [] = z)
  | 0, r, hsum, hist, hlen, hprev => by
      have hrK : r = K := by omega
      subst hrK
      right
      refine ⟨?_, hist, hlen, fun k => hprev k.val k.isLt⟩
      unfold runAdaptiveKPT.go
      simp [Nat.lt_irrefl]
  | rem + 1, r, hsum, hist, hlen, hprev => by
      have hlt : r < K := by omega
      let y := roundFn ⟨r, hlt⟩ hist
      cases hτ : τ y with
      | none =>
          left
          refine ⟨y, ?_, ⟨r, hlt⟩, hist, hlen, rfl, hτ⟩
          unfold runAdaptiveKPT.go
          simp [hlt, y, hτ]
      | some z =>
          have hstep : runAdaptiveKPT.go K roundFn τ r hist =
              runAdaptiveKPT.go K roundFn τ (r + 1) (hist ++ [z]) := by
            conv_lhs => unfold runAdaptiveKPT.go
            simp [hlt, y, hτ]
          rw [hstep]
          have hlen' : (hist ++ [z]).length = r + 1 := by simp [hlen]
          have hprev' : ∀ i (hi : i < r + 1),
              ∃ z', τ (roundFn ⟨i, by omega⟩ ((hist ++ [z]).take i)) = some z' ∧
                (hist ++ [z]).getD i [] = z' := by
            intro i hi
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
            · obtain ⟨z', hz'1, hz'2⟩ := hprev i hilt
              refine ⟨z', ?_, ?_⟩
              · rw [List.take_append_of_le_length (by omega)]; exact hz'1
              · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
                simpa [List.getD_eq_getElem?_getD] using hz'2
            · refine ⟨z, ?_, ?_⟩
              · have htk : (hist ++ [z]).take i = hist := by
                  rw [← hlen, List.take_append_of_le_length (le_refl _), List.take_length]
                rw [htk]; exact hτ
              · simp [List.getD_eq_getElem?_getD, hlen]
          exact runAdaptiveKPT_go_spec K roundFn τ rem (r + 1) (by omega) (hist ++ [z]) hlen' hprev'

/-- Singleton `Σ^B_2` KPT Witnessing Corollary: for any `SecondOrderKPTProof T L Γ [.s2 Y t Z u φ]`
and any honest Teacher `τ`, running `kptEval` interactively for `π.kptRounds` rounds returns a
winning witness `y` of length `t.eval ρ σ` satisfying `∀ z (|z| = u), φ(y, z) = true`. -/
theorem so_kpt_witnessing_s2_singleton {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Y Z : Nat} {t u : NumTerm} {φ : SigmaB0Form}
    (π : SecondOrderKPTProof T L Γ [.s2 Y t Z u φ])
    (ρ : Nat → Nat) (σ : Nat → Word) (τ : Word → Option Word)
    (hLen : ∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ)
    (hΓ : ∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true)
    (hτ : IsHonestSOTeacher ρ σ Y Z u φ τ) :
    ∃ y : Word,
      runAdaptiveKPT π.kptRounds (fun r hist => (kptEval π ρ σ hist).cands r) τ = some y ∧
      y.length = t.eval ρ σ ∧
      ∀ z : Word, z.length = u.eval ρ (updateEnv σ Y y) →
        satSigmaB0 ρ (updateEnv (updateEnv σ Y y) Z z) φ = true := by
  have hgo := runAdaptiveKPT_go_spec π.kptRounds
    (fun r hist => (kptEval π ρ σ hist).cands r) τ π.kptRounds 0 (Nat.zero_add _) [] rfl
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
  rcases hgo with ⟨y, hrun, k, zs, _, hy, hnone⟩ | ⟨_, zs, _, hall⟩
  · refine ⟨y, hrun, ?_, ?_⟩
    · subst hy
      have hslot0 : π.kptSlot k = 0 := by
        obtain ⟨F, hF, _⟩ := π.kptSlot_isQuery k
        cases hs : π.kptSlot k with
        | zero => rfl
        | succ _ => rw [hs] at hF; simp at hF
      exact (kptEval_lengths π).1 ρ σ zs k Y t Z u φ (by rw [hslot0]; rfl)
    · have hh := hτ y
      rw [hnone] at hh
      exact hh
  · exfalso
    let Δs : List SOKPTForm := [.s2 Y t Z u φ]
    have hce : ∀ r : Fin π.kptRounds,
        isKPTCounterexample ρ σ Δs[π.kptSlot r]?
          ((kptEval π ρ σ zs).cands r) (zs.getD r.val []) := by
      intro r
      have hslot0 : π.kptSlot r = 0 := by
        obtain ⟨F, hF, _⟩ := π.kptSlot_isQuery r
        cases hs : π.kptSlot r with
        | zero => rfl
        | succ _ => rw [hs] at hF; simp at hF
      obtain ⟨z, hzτ, hzget⟩ := hall r
      have hpre := (kptEval_prefix_causal π).1 ρ σ (zs.take r.val) zs r (by simp)
      rw [hslot0]
      dsimp only [Δs]
      rw [List.getElem?_cons_zero, hzget, ← hpre]
      have hh := hτ ((kptEval π ρ σ (zs.take r.val)).cands r)
      rw [hzτ] at hh
      exact hh
    obtain ⟨j, hj, hwin⟩ := so_kpt_witnessing π ρ σ zs hLen hΓ hce
    cases j with
    | zero => cases hwin
    | succ j' => simp at hj

/-! ## Section 2: Operational `AC⁰`, `TC⁰`, & `NC¹` `K`-Round KPT Student Compilation -/

/-- Compiled `K`-round KPT circuit output: round-`r` candidate bit-circuits (`cands r`) and
fallback `.s1` witness bit-circuits (`finals j`). -/
structure KPTCircuitOut (α : Type) (K : Nat) where
  -- Round-`r` candidate bit-circuits (`r < K`).
  cands : Fin K → List α
  -- Fallback `.s1` witness bit-circuits for succedent slot `j`.
  finals : Nat → List α

private theorem list_zipWith_length_eq {α β γ : Type} (f : α → β → γ)
    {xs : List α} {ys : List β} (h : xs.length = ys.length) :
    (List.zipWith f xs ys).length = xs.length := by
  rw [List.length_zipWith, h, Nat.min_self]

private theorem list_mem_zipWith {α β γ : Type} {f : α → β → γ}
    {xs : List α} {ys : List β} {z : γ} (hz : z ∈ List.zipWith f xs ys) :
    ∃ x ∈ xs, ∃ y ∈ ys, z = f x y := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons a as ih =>
      cases ys with
      | nil => simp at hz
      | cons b bs =>
          simp only [List.zipWith_cons_cons, List.mem_cons] at hz
          rcases hz with rfl | hrest
          · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
          · obtain ⟨x, hx, y, hy, rfl⟩ := ih hrest
            exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, rfl⟩

private theorem list_map_zipWith_mux {α : Type} (eval : α → Bool) (mux : α → α → α)
    (b : Bool) (hmux : ∀ u v, eval (mux u v) = if b then eval u else eval v)
    {xs ys : List α} (hlen : xs.length = ys.length) :
    (List.zipWith mux xs ys).map eval = if b then xs.map eval else ys.map eval := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => cases b <;> rfl
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases ys with
      | nil => simp at hlen
      | cons c cs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.zipWith_cons_cons, List.map_cons, hmux, ih hlen]
          cases b <;> rfl

private theorem pow_le_pow_max_one {B e : Nat} (hB : 2 ≤ B) : B ≤ B ^ max 1 e :=
  Nat.le_trans (by simp) (Nat.pow_le_pow_right (by omega) (le_max_left 1 e))

private theorem pow_le_pow_of_le_exp {B a b : Nat} (hB : 2 ≤ B) (hab : a ≤ b) : B ^ a ≤ B ^ b :=
  Nat.pow_le_pow_right (by omega) hab

private theorem numTerm_evalLen_le_pow_kpt (t : NumTerm) (B : Nat) (hB : 2 ≤ B)
    (ρ L : Nat → Nat) (hρ : ∀ y, ρ y ≤ B) (hL : ∀ U, L U ≤ B) :
    t.evalLen ρ L ≤ B ^ t.polyExp :=
  numTerm_evalLen_le_pow_bound t B hB ρ L hρ hL

private theorem eight_le_pow3 {B : Nat} (hB : 2 ≤ B) : 8 ≤ B ^ 3 :=
  Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hB 3)

private theorem ac0_mux_bound {n B D S d1 d2 k1 k2 : Nat} (hB : 2 ≤ B) (_hS : 1 ≤ S)
    {c u v : AC02Formula n}
    (hc : c.hasNoXor = true ∧ c.depth ≤ D + d1 ∧ c.size ≤ B ^ k1 * S)
    (hu : u.hasNoXor = true ∧ u.depth ≤ D + d2 ∧ u.size ≤ B ^ k2 * S)
    (hv : v.hasNoXor = true ∧ v.depth ≤ D + d2 ∧ v.size ≤ B ^ k2 * S) :
    let m := ac02Mux c u v
    m.hasNoXor = true ∧ m.depth ≤ D + (max d1 d2 + 2) ∧ m.size ≤ B ^ (max k1 k2 + 3) * S := by
  refine ⟨by rw [ac02Mux_hasNoXor, hc.1, hu.1, hv.1]; rfl, ?_, ?_⟩
  · have hd := ac02Mux_depth_le c u v; omega
  · rw [ac02Mux_size]
    have h1 : B ^ k1 * S ≤ B ^ max k1 k2 * S :=
      Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _))
    have h2 : B ^ k2 * S ≤ B ^ max k1 k2 * S :=
      Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _))
    have hpos : 1 ≤ B ^ max k1 k2 * S :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hsum : 2 * c.size + u.size + v.size + 4 ≤ 8 * (B ^ max k1 k2 * S) := by omega
    calc 2 * c.size + u.size + v.size + 4
        ≤ 8 * (B ^ max k1 k2 * S) := hsum
      _ ≤ B ^ 3 * (B ^ max k1 k2 * S) := Nat.mul_le_mul_right _ (eight_le_pow3 hB)
      _ = B ^ (max k1 k2 + 3) * S := by rw [Nat.pow_add]; ac_rfl

private theorem tc0_mux_bound {n B D S d1 d2 k1 k2 : Nat} (hB : 2 ≤ B) (_hS : 1 ≤ S)
    {c u v : TC0Circuit}
    (hc : c.WellFormed ∧ c.varCount = n ∧ c.depth ≤ D + d1 ∧ c.gates.length ≤ B ^ k1 * S ∧ c.maxAbsWeight ≤ 1)
    (hu : u.WellFormed ∧ u.varCount = n ∧ u.depth ≤ D + d2 ∧ u.gates.length ≤ B ^ k2 * S ∧ u.maxAbsWeight ≤ 1)
    (hv : v.WellFormed ∧ v.varCount = n ∧ v.depth ≤ D + d2 ∧ v.gates.length ≤ B ^ k2 * S ∧ v.maxAbsWeight ≤ 1) :
    let m := tc0Mux n c u v
    m.WellFormed ∧ m.varCount = n ∧ m.depth ≤ D + (max d1 d2 + 2) ∧
      m.gates.length ≤ B ^ (max k1 k2 + 3) * S ∧ m.maxAbsWeight ≤ 1 := by
  have h1 : B ^ k1 * S ≤ B ^ max k1 k2 * S :=
    Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _))
  have h2 : B ^ k2 * S ≤ B ^ max k1 k2 * S :=
    Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _))
  have hm := tc0Mux_spec n c u v (D + max d1 d2) 1 (B ^ max k1 k2 * S)
    hc.1 hu.1 hv.1 hc.2.1 hu.2.1 hv.2.1
    ⟨by omega, by omega, by omega⟩
    ⟨le_trans hc.2.2.2.1 h1, le_trans hu.2.2.2.1 h2, le_trans hv.2.2.2.1 h2⟩
    ⟨hc.2.2.2.2, hu.2.2.2.2, hv.2.2.2.2⟩
  refine ⟨hm.1, hm.2.1, by have := hm.2.2.1; omega, ?_, hm.2.2.2.2.1⟩
  have hpos : 1 ≤ B ^ max k1 k2 * S :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hsum : 3 * (B ^ max k1 k2 * S) + 4 ≤ 8 * (B ^ max k1 k2 * S) := by omega
  calc (tc0Mux n c u v).gates.length
      ≤ 3 * (B ^ max k1 k2 * S) + 4 := hm.2.2.2.1
    _ ≤ 8 * (B ^ max k1 k2 * S) := hsum
    _ ≤ B ^ 3 * (B ^ max k1 k2 * S) := Nat.mul_le_mul_right _ (eight_le_pow3 hB)
    _ = B ^ (max k1 k2 + 3) * S := by rw [Nat.pow_add]; ac_rfl

/-- Compiles a `V⁰` KPT proof `π : SecondOrderKPTProof .v0 L Γ Δ` into constant-depth,
polynomial-size, XOR-free `AC⁰` round-candidate and final-witness circuits. -/
def compileKPT_AC0 {n : Nat} {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SOKPTForm} :
    (π : SecondOrderKPTProof .v0 L Γ Δ) → (Nat → Nat) → (Nat → List (AC02Formula n)) →
    (Fin π.kptRounds → List (AC02Formula n)) → KPTCircuitOut (AC02Formula n) π.kptRounds
  | .ofSO (Δ := Δ₀) π₀, ρ, senv, _ =>
      let W := (extractSOWitness π₀).1
      { cands := Fin.elim0
        finals := fun j => multiAC0CompileSOWit ρ senv (soWitListGetSlot Δ₀ W j) }
  | .weakLen _ p, ρ, senv, zEnv => compileKPT_AC0 p ρ senv zEnv
  | .weakL _ p, ρ, senv, zEnv => compileKPT_AC0 p ρ senv zEnv
  | .weakR F p, ρ, senv, zEnv =>
      let res := compileKPT_AC0 p ρ senv zEnv
      { cands := res.cands
        finals := fun j =>
          if j = 0 then
            match F with
            | .s1 (.bExStr _ t _) =>
                List.replicate (t.evalLen ρ fun U => (senv U).length) (.const false)
            | _ => []
          else res.finals (j - 1) }
  | .contrL _ p, ρ, senv, zEnv => compileKPT_AC0 p ρ senv zEnv
  | .contrR F p, ρ, senv, zEnv =>
      let res := compileKPT_AC0 p ρ senv zEnv
      { cands := res.cands
        finals := fun j =>
          if j = 0 then
            match F with
            | .s1 (.bExStr Y _ φ) =>
                let cond := multiAC0CompileForm ρ (updateEnv senv Y (res.finals 0)) φ
                List.zipWith (ac02Mux cond) (res.finals 0) (res.finals 1)
            | _ => []
          else res.finals (j + 1) }
  | .exchL _ _ p, ρ, senv, zEnv => compileKPT_AC0 p ρ senv zEnv
  | .exchR (Δ₁ := Δ₁) _ _ p, ρ, senv, zEnv =>
      let res := compileKPT_AC0 p ρ senv zEnv
      { cands := res.cands
        finals := fun j => res.finals (kptSwapSlot Δ₁.length j) }
  | .cutSigmaB0 φ p₁ p₂, ρ, senv, zEnv =>
      let cond := multiAC0CompileForm ρ senv φ
      let res₁ := compileKPT_AC0 p₁ ρ senv (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)
      let res₂ := compileKPT_AC0 p₂ ρ senv (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      { cands := fun r =>
          if h : r.val < p₁.kptRounds then res₁.cands ⟨r.val, h⟩
          else res₂.cands ⟨r.val - p₁.kptRounds,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => List.zipWith (ac02Mux cond) (res₂.finals j) (res₁.finals (j + 1)) }
  | .cutSigmaB1 Y Z _ φ _ _ _ _ _ p₁ p₂, ρ, senv, zEnv =>
      let res₁ := compileKPT_AC0 p₁ ρ senv (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)
      let w := res₁.finals 0
      let cond := multiAC0CompileForm ρ (updateEnv senv Y w) φ
      let res₂ := compileKPT_AC0 p₂ ρ (updateEnv senv Z w)
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      { cands := fun r =>
          if h : r.val < p₁.kptRounds then res₁.cands ⟨r.val, h⟩
          else res₂.cands ⟨r.val - p₁.kptRounds,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => List.zipWith (ac02Mux cond) (res₂.finals j) (res₁.finals (j + 1)) }
  | .allStrR Z _ _ _ _ _ _ p₁, ρ, senv, zEnv =>
      let z0 := zEnv ⟨0, by simp [SecondOrderKPTProof.kptRounds]⟩
      let res₁ := compileKPT_AC0 p₁ ρ (updateEnv senv Z z0)
        (fun r => zEnv ⟨r.val + 1, by simp [SecondOrderKPTProof.kptRounds]; omega⟩)
      { cands := fun r =>
          if h : r.val = 0 then []
          else res₁.cands ⟨r.val - 1,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => if j = 0 then [] else res₁.finals j }
  | .exAllStrR _ _ _ _ _ F _ _ _ _ p₁, ρ, senv, zEnv =>
      let res₁ := compileKPT_AC0 p₁ ρ senv zEnv
      let y0 := multiAC0CompileSOWit ρ senv (.strDef F)
      { cands := fun r => if p₁.kptSlot r = 0 then y0 else res₁.cands r
        finals := res₁.finals }
  | .exAllStrRename _ W _ t _ _ _ _ _ _ p₁, ρ, senv, zEnv =>
      let res₁ := compileKPT_AC0 p₁ ρ senv zEnv
      let y0 := multiAC0CompileSOWit ρ senv (.strVarClamp W t)
      { cands := fun r => if p₁.kptSlot r = 0 then y0 else res₁.cands r
        finals := res₁.finals }

private theorem multiAC0_soWitListGetSlot_uniform :
    ∀ (Δ₀ : List SigmaB1Form) (W : SOWitList .v0 Δ₀),
      ∃ (dW lW kW : Nat), ∀ (j : Nat) (n B D S : Nat) (_hB : 2 ≤ B) (_hS : 1 ≤ S)
        (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n)) (σFn : Word → Nat → Word),
        (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) → AC0EnvOk n D S senv σFn →
        let w := soWitListGetSlot Δ₀ W j
        let outs := multiAC0CompileSOWit ρ senv w
        outs.length = w.lenTerm.evalLen ρ (fun U => (senv U).length) ∧
        outs.length ≤ B ^ lW ∧
        (∀ f ∈ outs, f.hasNoXor = true ∧ f.depth ≤ D + dW ∧ f.size ≤ B ^ kW * S) ∧
        ∀ x : Word, x.length = n → outs.map (·.eval (wordAssignment x)) = w.eval ρ (σFn x)
  | [], _ => by
      obtain ⟨d0, l0, k0, h0⟩ := multiAC0CompileSOWit_spec (.constFalse .zero)
      exact ⟨d0, l0, k0, fun _ => h0⟩
  | .s0 _ :: Δ₀, W => by
      obtain ⟨d0, l0, k0, h0⟩ := multiAC0CompileSOWit_spec (.constFalse .zero)
      obtain ⟨dr, lr, kr, hr⟩ := multiAC0_soWitListGetSlot_uniform Δ₀ W
      refine ⟨max d0 dr, max l0 lr, max k0 kr, fun j n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      cases j with
      | zero =>
          obtain ⟨a1, a2, a3, a4⟩ := h0 n B D S hB hS ρ senv σFn hρ hL hEnv
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun f hf => ⟨(a3 f hf).1, le_trans (a3 f hf).2.1 (by omega),
              le_trans (a3 f hf).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _)))⟩, a4⟩
      | succ j' =>
          obtain ⟨a1, a2, a3, a4⟩ := hr j' n B D S hB hS ρ senv σFn hρ hL hEnv
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun f hf => ⟨(a3 f hf).1, le_trans (a3 f hf).2.1 (by omega),
              le_trans (a3 f hf).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _)))⟩, a4⟩
  | .bExStr _ _ _ :: Δ₀, (w, W) => by
      obtain ⟨d0, l0, k0, h0⟩ := multiAC0CompileSOWit_spec w.1
      obtain ⟨dr, lr, kr, hr⟩ := multiAC0_soWitListGetSlot_uniform Δ₀ W
      refine ⟨max d0 dr, max l0 lr, max k0 kr, fun j n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      cases j with
      | zero =>
          obtain ⟨a1, a2, a3, a4⟩ := h0 n B D S hB hS ρ senv σFn hρ hL hEnv
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun f hf => ⟨(a3 f hf).1, le_trans (a3 f hf).2.1 (by omega),
              le_trans (a3 f hf).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _)))⟩, a4⟩
      | succ j' =>
          obtain ⟨a1, a2, a3, a4⟩ := hr j' n B D S hB hS ρ senv σFn hρ hL hEnv
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun f hf => ⟨(a3 f hf).1, le_trans (a3 f hf).2.1 (by omega),
              le_trans (a3 f hf).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _)))⟩, a4⟩

private theorem ac0EnvOk_update {n D S : Nat} {senv : Nat → List (AC02Formula n)}
    {σFn : Word → Nat → Word} (hEnv : AC0EnvOk n D S senv σFn)
    (Z : Nat) (outs : List (AC02Formula n)) (wFn : Word → Word)
    (hBnd : ∀ f ∈ outs, f.hasNoXor = true ∧ f.depth ≤ D ∧ f.size ≤ S)
    (hEval : ∀ x, x.length = n → outs.map (·.eval (wordAssignment x)) = wFn x) :
    AC0EnvOk n D S (updateEnv senv Z outs) (fun x => updateEnv (σFn x) Z (wFn x)) := by
  refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
  · by_cases hU : U = Z
    · subst hU; rw [updateEnv_same] at hf; exact hBnd f hf
    · rw [updateEnv_ne _ _ hU] at hf; exact hEnv.1 U f hf
  · by_cases hU : U = Z
    · subst hU; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hEval x hx
    · dsimp only; rw [updateEnv_ne _ _ hU, updateEnv_ne _ _ hU]; exact hEnv.2 x hx U

private theorem ac0EnvOk_mono {n D D' S S' : Nat} {senv : Nat → List (AC02Formula n)}
    {σFn : Word → Nat → Word} (hEnv : AC0EnvOk n D S senv σFn)
    (hD : D ≤ D') (hS : S ≤ S') : AC0EnvOk n D' S' senv σFn :=
  ⟨fun U f hf => ⟨(hEnv.1 U f hf).1, le_trans (hEnv.1 U f hf).2.1 hD, le_trans (hEnv.1 U f hf).2.2 hS⟩,
    hEnv.2⟩

/-- Exact specification of `compileKPT_AC0`: every `V⁰` KPT proof compiles to constant-depth,
polynomial-size, XOR-free `AC⁰` round-candidate and fallback circuits matching `kptEval`. -/
theorem compileKPT_AC0_spec {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SOKPTForm}
    (π : SecondOrderKPTProof .v0 L Γ Δ) :
    ∃ (dP lP kP : Nat), ∀ (n B D S : Nat) (_hB : 2 ≤ B) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n)) (σFn : Word → Nat → Word)
      (zEnv : Fin π.kptRounds → List (AC02Formula n)) (zFn : Word → List Word),
      (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) → (∀ r, (zEnv r).length ≤ B) →
      AC0EnvOk n D S senv σFn →
      (∀ r, ∀ f ∈ zEnv r, f.hasNoXor = true ∧ f.depth ≤ D ∧ f.size ≤ S) →
      (∀ x : Word, x.length = n → ∀ r : Fin π.kptRounds,
        (zEnv r).map (·.eval (wordAssignment x)) = (zFn x).getD r.val []) →
      let out := compileKPT_AC0 π ρ senv zEnv
      (∀ r Y t Z u φ, Δ[π.kptSlot r]? = some (.s2 Y t Z u φ) →
        (out.cands r).length = t.evalLen ρ (fun U => (senv U).length) ∧
        (out.cands r).length ≤ B ^ lP ∧
        (∀ f ∈ out.cands r, f.hasNoXor = true ∧ f.depth ≤ D + dP ∧ f.size ≤ B ^ kP * S) ∧
        ∀ x, x.length = n →
          (out.cands r).map (·.eval (wordAssignment x)) = (kptEval π ρ (σFn x) (zFn x)).cands r) ∧
      (∀ j Y t φ, Δ[j]? = some (.s1 (.bExStr Y t φ)) →
        (out.finals j).length = t.evalLen ρ (fun U => (senv U).length) ∧
        (out.finals j).length ≤ B ^ lP ∧
        (∀ f ∈ out.finals j, f.hasNoXor = true ∧ f.depth ≤ D + dP ∧ f.size ≤ B ^ kP * S) ∧
        ∀ x, x.length = n →
          (out.finals j).map (·.eval (wordAssignment x)) = (kptEval π ρ (σFn x) (zFn x)).finals j) := by
  induction π with
  | @ofSO _ _ Δ₀ π₀ =>
      obtain ⟨dW, lW, kW, hW⟩ := multiAC0_soWitListGetSlot_uniform Δ₀ (extractSOWitness π₀).1
      refine ⟨dW, lW, kW, fun n B D S hB hS ρ senv σFn _ _ hρ hL _ hEnv _ _ => ?_⟩
      refine ⟨fun r => Fin.elim0 r, fun j Y t φ h => ?_⟩
      rw [List.getElem?_map] at h
      cases h0 : Δ₀[j]? with
      | none => rw [h0] at h; cases h
      | some δ =>
          rw [h0] at h
          simp only [Option.map_some, Option.some.injEq, SOKPTForm.s1.injEq] at h
          subst h
          have hlt := soWitListGetSlot_lenTerm Δ₀ (extractSOWitness π₀).1 j Y t φ h0
          obtain ⟨a1, a2, a3, a4⟩ := hW j n B D S hB hS ρ senv σFn hρ hL hEnv
          rw [hlt] at a1
          exact ⟨a1, a2, a3, a4⟩
  | weakLen _ _ ih => exact ih
  | weakL _ _ ih => exact ih
  | contrL _ _ ih => exact ih
  | exchL _ _ _ ih => exact ih
  | weakR F p ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      let lF := match F with | .s1 (.bExStr _ t _) => t.polyExp | _ => 0
      refine ⟨d1, max l1 lF, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      refine ⟨fun r Y t Z u φ h => ?_, fun j Y t φ h => ?_⟩
      · obtain ⟨a1, a2, a3, a4⟩ := hc r Y t Z u φ h
        exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)), a3, a4⟩
      · cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            dsimp only [compileKPT_AC0, kptEval]
            simp only [↓reduceIte]
            refine ⟨List.length_replicate,
              by rw [List.length_replicate]
                 exact le_trans (numTerm_evalLen_le_pow_kpt t B hB ρ _ hρ hL)
                   (pow_le_pow_of_le_exp hB (le_max_right _ _)),
              fun f hf' => by
                obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf'
                exact ⟨rfl, Nat.zero_le _, by
                  simp [AC02Formula.size]; exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)⟩,
              fun x hx => by
                rw [List.map_replicate]
                have hlen_eq : (fun U => (senv U).length) = (fun U => (σFn x U).length) := by
                  funext U; rw [← hEnv.2 x hx U, List.length_map]
                dsimp only [NumTerm.eval]; rw [← hlen_eq]; rfl⟩
        | succ j' =>
            obtain ⟨a1, a2, a3, a4⟩ := hf j' Y t φ h
            exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)), a3, a4⟩
  | contrR F p₁ ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      cases F with
      | s1 δ =>
          cases δ with
          | s0 φ =>
              refine ⟨d1, l1, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
              obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
              refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
              · dsimp only [SecondOrderKPTProof.kptSlot] at h
                split_ifs at h with h0
                · simp at h
                · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
                  rw [hk] at h; exact hc r Y t Z u ψ (by rw [hk]; exact h)
              · cases j with
                | zero => simp at h
                | succ j' => exact hf (j' + 2) Y t ψ h
          | bExStr Yf tf φf =>
              obtain ⟨dφ, kφ, hφ⟩ := multiAC0CompileForm_spec φf
              refine ⟨d1 + dφ + 2, l1, max 1 l1 * kφ + k1 + 3,
                fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
              obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
              have hk1le : k1 ≤ max 1 l1 * kφ + k1 + 3 := by omega
              refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
              · dsimp only [SecondOrderKPTProof.kptSlot] at h
                split_ifs at h with h0
                · simp at h
                · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
                  rw [hk] at h
                  obtain ⟨a1, a2, a3, a4⟩ := hc r Y t Z u ψ (by rw [hk]; exact h)
                  exact ⟨a1, a2, fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
                    le_trans (a3 f hf').2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB hk1le))⟩, a4⟩
              · cases j with
                | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s1.injEq,
                      SigmaB1Form.bExStr.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    obtain ⟨u1, u2, u3, u4⟩ := hf 0 Yf tf φf rfl
                    obtain ⟨v1, v2, v3, v4⟩ := hf 1 Yf tf φf rfl
                    let B' := B ^ max 1 l1
                    have hB' : 2 ≤ B' := le_trans hB (pow_le_pow_max_one hB)
                    have hS' : 1 ≤ B ^ k1 * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
                    have hEnv' : AC0EnvOk n (D + d1) (B ^ k1 * S)
                        (updateEnv senv Yf ((compileKPT_AC0 p₁ ρ senv zEnv).finals 0))
                        (fun x => updateEnv (σFn x) Yf ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) :=
                      ac0EnvOk_update (ac0EnvOk_mono hEnv (Nat.le_add_right _ _)
                        (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) _ _ _ u3 u4
                    have hL' : ∀ U, (updateEnv senv Yf ((compileKPT_AC0 p₁ ρ senv zEnv).finals 0) U).length ≤ B' := by
                      intro U; by_cases hU : U = Yf
                      · subst hU; rw [updateEnv_same]
                        exact le_trans u2 (pow_le_pow_of_le_exp hB (le_max_right 1 l1))
                      · rw [updateEnv_ne _ _ hU]; exact le_trans (hL U) (pow_le_pow_max_one hB)
                    obtain ⟨c1, c2, c3, c4⟩ := hφ n B' (D + d1) (B ^ k1 * S) hB' hS' ρ _ _
                      (fun y => le_trans (hρ y) (pow_le_pow_max_one hB)) hL' hEnv'
                    have hc3' : (multiAC0CompileForm ρ
                        (updateEnv senv Yf ((compileKPT_AC0 p₁ ρ senv zEnv).finals 0)) φf).size ≤
                        B ^ (max 1 l1 * kφ + k1) * S := by
                      calc (multiAC0CompileForm ρ
                            (updateEnv senv Yf ((compileKPT_AC0 p₁ ρ senv zEnv).finals 0)) φf).size
                          ≤ B' ^ kφ * (B ^ k1 * S) := c3
                        _ = B ^ (max 1 l1 * kφ + k1) * S := by
                            dsimp only [B']; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
                    dsimp only [compileKPT_AC0, kptEval]
                    simp only [↓reduceIte]
                    have hlenEq : ((compileKPT_AC0 p₁ ρ senv zEnv).finals 0).length =
                        ((compileKPT_AC0 p₁ ρ senv zEnv).finals 1).length := u1.trans v1.symm
                    refine ⟨by rw [list_zipWith_length_eq _ hlenEq]; exact u1,
                      by rw [list_zipWith_length_eq _ hlenEq]; exact u2,
                      fun f hf' => ?_, fun x hx => ?_⟩
                    · obtain ⟨a, ha, b, hb, rfl⟩ := list_mem_zipWith hf'
                      have hmb := ac0_mux_bound (d1 := d1 + dφ) (d2 := d1)
                        (k1 := max 1 l1 * kφ + k1) (k2 := k1) hB hS
                        ⟨c1, by omega, hc3'⟩ (u3 a ha) (v3 b hb)
                      refine ⟨hmb.1, by have := hmb.2.1; omega, ?_⟩
                      have hmx : max (max 1 l1 * kφ + k1) k1 = max 1 l1 * kφ + k1 :=
                        Nat.max_eq_left (Nat.le_add_left _ _)
                      rw [hmx] at hmb; exact hmb.2.2
                    · rw [list_map_zipWith_mux (fun g => g.eval (wordAssignment x)) _
                        (satSigmaB0 ρ (updateEnv (σFn x) Yf ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) φf)
                        (fun a b => by rw [ac02Mux_eval, c4 x hx]) hlenEq, u4 x hx, v4 x hx]
                | succ j' =>
                    obtain ⟨a1, a2, a3, a4⟩ := hf (j' + 2) Y t ψ h
                    exact ⟨a1, a2, fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
                      le_trans (a3 f hf').2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB hk1le))⟩, a4⟩
      | bAllStr _ _ _ =>
          refine ⟨d1, l1, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
          obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
          refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
          · dsimp only [SecondOrderKPTProof.kptSlot] at h
            split_ifs at h with h0
            · simp at h
            · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
              rw [hk] at h; exact hc r Y t Z u ψ (by rw [hk]; exact h)
          · cases j with
            | zero => simp at h
            | succ j' => exact hf (j' + 2) Y t ψ h
      | s2 Yf tf Zf uf φf =>
          refine ⟨d1, l1, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
          obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
          refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
          · dsimp only [SecondOrderKPTProof.kptSlot] at h
            split_ifs at h with h0
            · simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              exact hc r Yf tf Zf uf φf (by rw [h0]; rfl)
            · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
              rw [hk] at h; exact hc r Y t Z u ψ (by rw [hk]; exact h)
          · cases j with
            | zero => simp at h
            | succ j' => exact hf (j' + 2) Y t ψ h
  | @exchR _ _ Δ₁ Δ₂ F₁ F₂ p₁ ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      refine ⟨d1, l1, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        rw [← getElem?_exch Δ₁ Δ₂ F₁ F₂ (kptSwapSlot Δ₁.length (p₁.kptSlot r)),
          kptSwapSlot_involutive] at h
        exact hc r Y t Z u ψ h
      · rw [← getElem?_exch Δ₁ Δ₂ F₁ F₂ j] at h
        exact hf (kptSwapSlot Δ₁.length j) Y t ψ h
  | cutSigmaB0 φ p₁ p₂ ih₁ ih₂ =>
      obtain ⟨d1, l1, k1, h1⟩ := ih₁
      obtain ⟨d2, l2, k2, h2⟩ := ih₂
      obtain ⟨dφ, kφ, hφ⟩ := multiAC0CompileForm_spec φ
      refine ⟨max dφ (max d1 d2) + 2, max l1 l2, max kφ (max k1 k2) + 3,
        fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n B D S hB hS ρ senv σFn
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩) zFn
        hρ hL (fun r => hzL _) hEnv (fun r => hzB _) (fun x hx r => hzE x hx _)
      obtain ⟨hc2, hf2⟩ := h2 n B D S hB hS ρ senv σFn
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
        (fun x => (zFn x).drop p₁.kptRounds)
        hρ hL (fun r => hzL _) hEnv (fun r => hzB _)
        (fun x hx r => by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using
            hzE x hx ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      obtain ⟨c1, c2, c3, c4⟩ := hφ n B D S hB hS ρ senv σFn hρ hL hEnv
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [compileKPT_AC0, kptEval]
        split_ifs with hlt
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery ⟨r.val, hlt⟩
          have hne : p₁.kptSlot ⟨r.val, hlt⟩ ≠ 0 := by
            intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot ⟨r.val, hlt⟩ = k + 1 :=
            ⟨p₁.kptSlot ⟨r.val, hlt⟩ - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 ⟨r.val, hlt⟩ Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
              le_trans (a3 f hf').2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by omega)))⟩, a4⟩
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc2 _ Y t Z u ψ h
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
              le_trans (a3 f hf').2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by omega)))⟩, a4⟩
      · obtain ⟨u1, u2, u3, u4⟩ := hf2 j Y t ψ h
        obtain ⟨v1, v2, v3, v4⟩ := hf1 (j + 1) Y t ψ h
        have hlenEq := u1.trans v1.symm
        dsimp only [compileKPT_AC0, kptEval]
        refine ⟨by rw [list_zipWith_length_eq _ hlenEq]; exact u1,
          by rw [list_zipWith_length_eq _ hlenEq]; exact le_trans u2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
          fun f hf' => ?_, fun x hx => ?_⟩
        · obtain ⟨a, ha, b, hb, rfl⟩ := list_mem_zipWith hf'
          have hmb := ac0_mux_bound (d1 := dφ) (d2 := max d1 d2) (k1 := kφ) (k2 := max k1 k2) hB hS
            ⟨c1, c2, c3⟩
            ⟨(u3 a ha).1, by have := (u3 a ha).2.1; omega,
              le_trans (u3 a ha).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _)))⟩
            ⟨(v3 b hb).1, by have := (v3 b hb).2.1; omega,
              le_trans (v3 b hb).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _)))⟩
          exact hmb
        · rw [list_map_zipWith_mux (fun g => g.eval (wordAssignment x)) _ (satSigmaB0 ρ (σFn x) φ)
            (fun a b => by rw [ac02Mux_eval, c4 x hx]) hlenEq, u4 x hx, v4 x hx]
  | @cutSigmaB1 _ _ Δc Yc Zc tc φc _ _ _ hZ_Δ _ p₁ p₂ ih₁ ih₂ =>
      obtain ⟨d1, l1, k1, h1⟩ := ih₁
      obtain ⟨d2, l2, k2, h2⟩ := ih₂
      obtain ⟨dφ, kφ, hφ⟩ := multiAC0CompileForm_spec φc
      refine ⟨d1 + max dφ d2 + 2, max l1 (max 1 l1 * l2), max 1 l1 * max kφ k2 + k1 + 3,
        fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n B D S hB hS ρ senv σFn
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩) zFn
        hρ hL (fun r => hzL _) hEnv (fun r => hzB _) (fun x hx r => hzE x hx _)
      obtain ⟨w1, w2, w3, w4⟩ := hf1 0 Yc tc φc rfl
      let w := (compileKPT_AC0 p₁ ρ senv
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)).finals 0
      let B' := B ^ max 1 l1
      have hB' : 2 ≤ B' := le_trans hB (pow_le_pow_max_one hB)
      have hS' : 1 ≤ B ^ k1 * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hEnvY : AC0EnvOk n (D + d1) (B ^ k1 * S) (updateEnv senv Yc w)
          (fun x => updateEnv (σFn x) Yc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) :=
        ac0EnvOk_update (ac0EnvOk_mono hEnv (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) _ _ _ w3 w4
      have hEnvZ : AC0EnvOk n (D + d1) (B ^ k1 * S) (updateEnv senv Zc w)
          (fun x => updateEnv (σFn x) Zc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) :=
        ac0EnvOk_update (ac0EnvOk_mono hEnv (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) _ _ _ w3 w4
      have hLY : ∀ U, (updateEnv senv Yc w U).length ≤ B' := fun U => by
        by_cases hU : U = Yc
        · subst hU; rw [updateEnv_same]; exact le_trans w2 (pow_le_pow_of_le_exp hB (le_max_right 1 l1))
        · rw [updateEnv_ne _ _ hU]; exact le_trans (hL U) (pow_le_pow_max_one hB)
      have hLZ : ∀ U, (updateEnv senv Zc w U).length ≤ B' := fun U => by
        by_cases hU : U = Zc
        · subst hU; rw [updateEnv_same]; exact le_trans w2 (pow_le_pow_of_le_exp hB (le_max_right 1 l1))
        · rw [updateEnv_ne _ _ hU]; exact le_trans (hL U) (pow_le_pow_max_one hB)
      obtain ⟨c1, c2, c3, c4⟩ := hφ n B' (D + d1) (B ^ k1 * S) hB' hS' ρ _ _
        (fun y => le_trans (hρ y) (pow_le_pow_max_one hB)) hLY hEnvY
      obtain ⟨hc2, hf2⟩ := h2 n B' (D + d1) (B ^ k1 * S) hB' hS' ρ (updateEnv senv Zc w)
        (fun x => updateEnv (σFn x) Zc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0))
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
        (fun x => (zFn x).drop p₁.kptRounds)
        (fun y => le_trans (hρ y) (pow_le_pow_max_one hB)) hLZ
        (fun r => le_trans (hzL _) (pow_le_pow_max_one hB)) hEnvZ
        (fun r f hf' => ⟨(hzB _ f hf').1, le_trans (hzB _ f hf').2.1 (Nat.le_add_right _ _),
          le_trans (hzB _ f hf').2.2 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))⟩)
        (fun x hx r => by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using
            hzE x hx ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      have hB'mul : ∀ e, B' ^ e * (B ^ k1 * S) = B ^ (max 1 l1 * e + k1) * S := fun e => by
        dsimp only [B']; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [compileKPT_AC0, kptEval]
        split_ifs with hlt
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery ⟨r.val, hlt⟩
          have hne : p₁.kptSlot ⟨r.val, hlt⟩ ≠ 0 := by
            intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot ⟨r.val, hlt⟩ = k + 1 :=
            ⟨p₁.kptSlot ⟨r.val, hlt⟩ - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 ⟨r.val, hlt⟩ Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
              le_trans (a3 f hf').2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by omega)))⟩, a4⟩
        · simp only [hlt, ↓reduceDIte] at h
          have hmem : SOKPTForm.s2 Y t Z u ψ ∈ Δc := List.mem_of_getElem? h
          have htZ : t.hasStrVar Zc = false := by
            have hz := hZ_Δ _ hmem
            simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1.1.1.2
          obtain ⟨a1, a2, a3, a4⟩ := hc2 _ Y t Z u ψ h
          have hfun : (fun U => (updateEnv senv Zc w U).length) =
              updateEnv (fun U => (senv U).length) Zc w.length := by
            funext U; by_cases hU : U = Zc <;> simp [updateEnv, hU]
          rw [hfun, evalLen_updateStr_unused Zc w.length ρ _ t htZ] at a1
          refine ⟨a1, le_trans a2 (by
              dsimp only [B']; rw [← Nat.pow_mul]; exact pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
              le_trans (a3 f hf').2.2 (by rw [hB'mul]; exact Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by
                have : max 1 l1 * k2 ≤ max 1 l1 * max kφ k2 := Nat.mul_le_mul_left _ (le_max_right _ _)
                omega)))⟩, a4⟩
      · have hmem : SOKPTForm.s1 (.bExStr Y t ψ) ∈ Δc := List.mem_of_getElem? h
        have htZ : t.hasStrVar Zc = false := by
          have hz := hZ_Δ _ hmem
          simp only [SOKPTForm.hasStrVar, SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1.2
        obtain ⟨u1, u2, u3, u4⟩ := hf2 j Y t ψ h
        have hfun : (fun U => (updateEnv senv Zc w U).length) =
            updateEnv (fun U => (senv U).length) Zc w.length := by
          funext U; by_cases hU : U = Zc <;> simp [updateEnv, hU]
        rw [hfun, evalLen_updateStr_unused Zc w.length ρ _ t htZ] at u1
        obtain ⟨v1, v2, v3, v4⟩ := hf1 (j + 1) Y t ψ h
        have hlenEq := u1.trans v1.symm
        dsimp only [compileKPT_AC0, kptEval]
        refine ⟨by rw [list_zipWith_length_eq _ hlenEq]; exact u1,
          by rw [list_zipWith_length_eq _ hlenEq]
             exact le_trans u2 (by
               dsimp only [B']; rw [← Nat.pow_mul]; exact pow_le_pow_of_le_exp hB (le_max_right _ _)),
          fun f hf' => ?_, fun x hx => ?_⟩
        · obtain ⟨a, ha, b, hb, rfl⟩ := list_mem_zipWith hf'
          have hmb := ac0_mux_bound (D := D) (S := S) (d1 := d1 + dφ) (d2 := d1 + d2)
            (k1 := max 1 l1 * kφ + k1) (k2 := max 1 l1 * k2 + k1) hB hS
            ⟨c1, by have := c2; omega, by rw [← hB'mul]; exact c3⟩
            ⟨(u3 a ha).1, by have := (u3 a ha).2.1; omega, by rw [← hB'mul]; exact (u3 a ha).2.2⟩
            ⟨(v3 b hb).1, by have := (v3 b hb).2.1; omega,
              le_trans (v3 b hb).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (Nat.le_add_left _ _)))⟩
          dsimp only [w] at hmb
          refine ⟨hmb.1, by have := hmb.2.1; omega, le_trans hmb.2.2 ?_⟩
          exact Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by
            have hmk : max (max 1 l1 * kφ + k1) (max 1 l1 * k2 + k1) ≤ max 1 l1 * max kφ k2 + k1 := by
              have h1' : max 1 l1 * kφ ≤ max 1 l1 * max kφ k2 := Nat.mul_le_mul_left _ (le_max_left _ _)
              have h2' : max 1 l1 * k2 ≤ max 1 l1 * max kφ k2 := Nat.mul_le_mul_left _ (le_max_right _ _)
              omega
            omega))
        · rw [list_map_zipWith_mux (fun g => g.eval (wordAssignment x)) _
            (satSigmaB0 ρ (updateEnv (σFn x) Yc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) φc)
            (fun a b => by rw [ac02Mux_eval, c4 x hx]) hlenEq, u4 x hx, v4 x hx]
  | @allStrR _ _ Δc Za ua φa _ _ _ hZ_Δ p₁ ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      refine ⟨d1, l1, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      let z0 := zEnv ⟨0, by simp [SecondOrderKPTProof.kptRounds]⟩
      have hEnv' : AC0EnvOk n D S (updateEnv senv Za z0)
          (fun x => updateEnv (σFn x) Za ((zFn x).getD 0 [])) :=
        ac0EnvOk_update hEnv Za z0 (fun x => (zFn x).getD 0 []) (hzB _) (fun x hx => hzE x hx _)
      have hL' : ∀ U, (updateEnv senv Za z0 U).length ≤ B := fun U => by
        by_cases hU : U = Za
        · subst hU; rw [updateEnv_same]; exact hzL _
        · rw [updateEnv_ne _ _ hU]; exact hL U
      obtain ⟨hc1, hf1⟩ := h1 n B D S hB hS ρ (updateEnv senv Za z0)
        (fun x => updateEnv (σFn x) Za ((zFn x).getD 0 []))
        (fun r => zEnv ⟨r.val + 1, by simp [SecondOrderKPTProof.kptRounds]; omega⟩)
        (fun x => (zFn x).drop 1)
        hρ hL' (fun r => hzL _) hEnv' (fun r => hzB _)
        (fun x hx r => by
          have h := hzE x hx ⟨r.val + 1, by simp [SecondOrderKPTProof.kptRounds]; omega⟩
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm] using h)
      have hfun : (fun U => (updateEnv senv Za z0 U).length) =
          updateEnv (fun U => (senv U).length) Za z0.length := by
        funext U; by_cases hU : U = Za <;> simp [updateEnv, hU]
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [compileKPT_AC0, kptEval]
        split_ifs with h0
        · simp only [h0, ↓reduceDIte] at h; simp at h
        · simp only [h0, ↓reduceDIte] at h
          let r₁ : Fin p₁.kptRounds :=
            ⟨r.val - 1, by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery r₁
          have hne : p₁.kptSlot r₁ ≠ 0 := by
            intro hz; rw [hz] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r₁ = k + 1 := ⟨p₁.kptSlot r₁ - 1, by omega⟩
          have h' : GetElem?.getElem? (.bAllStr Za ua φa :: Δc) (p₁.kptSlot r₁) =
              some (.s2 Y t Z u ψ) := h
          rw [hk] at h'
          have hmem : SOKPTForm.s2 Y t Z u ψ ∈ Δc := List.mem_of_getElem? h'
          have htZ : t.hasStrVar Za = false := by
            have hz := hZ_Δ _ hmem
            simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1.1.1.2
          obtain ⟨a1, a2, a3, a4⟩ := hc1 r₁ Y t Z u ψ (by rw [hk]; exact h')
          rw [hfun, evalLen_updateStr_unused Za z0.length ρ _ t htZ] at a1
          exact ⟨a1, a2, a3, a4⟩
      · cases j with
        | zero => simp at h
        | succ j' =>
            dsimp only [compileKPT_AC0, kptEval]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            have hmem : SOKPTForm.s1 (.bExStr Y t ψ) ∈ Δc := List.mem_of_getElem? h
            have htZ : t.hasStrVar Za = false := by
              have hz := hZ_Δ _ hmem
              simp only [SOKPTForm.hasStrVar, SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1.2
            obtain ⟨a1, a2, a3, a4⟩ := hf1 (j' + 1) Y t ψ h
            rw [hfun, evalLen_updateStr_unused Za z0.length ρ _ t htZ] at a1
            exact ⟨a1, a2, a3, a4⟩
  | exAllStrR Ye Ze te ue φe F hlen _ _ _ p₁ ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      obtain ⟨dF, lF, kF, hF⟩ := multiAC0CompileSOWit_spec (.strDef F)
      refine ⟨max d1 dF, max l1 lF, max k1 kF,
        fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      obtain ⟨f1, f2, f3, f4⟩ := hF n B D S hB hS ρ senv σFn hρ hL hEnv
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [compileKPT_AC0, kptEval]
        split_ifs with h0
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          rw [h0] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          dsimp only [SOWit.lenTerm] at f1; rw [hlen] at f1
          exact ⟨f1, le_trans f2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun g hg => ⟨(f3 g hg).1, by have := (f3 g hg).2.1; omega,
              le_trans (f3 g hg).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _)))⟩, f4⟩
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 r Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun g hg => ⟨(a3 g hg).1, by have := (a3 g hg).2.1; omega,
              le_trans (a3 g hg).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _)))⟩, a4⟩
      · cases j with
        | zero => simp at h
        | succ j' =>
            obtain ⟨a1, a2, a3, a4⟩ := hf1 (j' + 1) Y t ψ h
            exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
              fun g hg => ⟨(a3 g hg).1, by have := (a3 g hg).2.1; omega,
                le_trans (a3 g hg).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _)))⟩, a4⟩
  | exAllStrRename Ye We Ze te ue φe _ _ _ _ p₁ ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      obtain ⟨dF, lF, kF, hF⟩ := multiAC0CompileSOWit_spec (.strVarClamp We te)
      refine ⟨max d1 dF, max l1 lF, max k1 kF,
        fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      obtain ⟨f1, f2, f3, f4⟩ := hF n B D S hB hS ρ senv σFn hρ hL hEnv
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [compileKPT_AC0, kptEval]
        split_ifs with h0
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          rw [h0] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨f1, le_trans f2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun g hg => ⟨(f3 g hg).1, by have := (f3 g hg).2.1; omega,
              le_trans (f3 g hg).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _)))⟩, f4⟩
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 r Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun g hg => ⟨(a3 g hg).1, by have := (a3 g hg).2.1; omega,
              le_trans (a3 g hg).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _)))⟩, a4⟩
      · cases j with
        | zero => simp at h
        | succ j' =>
            obtain ⟨a1, a2, a3, a4⟩ := hf1 (j' + 1) Y t ψ h
            exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
              fun g hg => ⟨(a3 g hg).1, by have := (a3 g hg).2.1; omega,
                le_trans (a3 g hg).2.2 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _)))⟩, a4⟩

/-- Compiles a `VTC⁰` KPT proof `π : SecondOrderKPTProof .vtc0 L Γ Δ` into constant-depth,
polynomial-size, unit-weight `TC⁰` round-candidate and final-witness circuits. -/
def compileKPT_TC0 (n : Nat) {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SOKPTForm} :
    (π : SecondOrderKPTProof .vtc0 L Γ Δ) → (Nat → Nat) → (Nat → List TC0Circuit) →
    (Fin π.kptRounds → List TC0Circuit) → KPTCircuitOut TC0Circuit π.kptRounds
  | .ofSO (Δ := Δ₀) π₀, ρ, senv, _ =>
      let W := (extractSOWitness π₀).1
      { cands := Fin.elim0
        finals := fun j => multiTC0CompileSOWit n ρ senv (soWitListGetSlot Δ₀ W j) }
  | .weakLen _ p, ρ, senv, zEnv => compileKPT_TC0 n p ρ senv zEnv
  | .weakL _ p, ρ, senv, zEnv => compileKPT_TC0 n p ρ senv zEnv
  | .weakR F p, ρ, senv, zEnv =>
      let res := compileKPT_TC0 n p ρ senv zEnv
      { cands := res.cands
        finals := fun j =>
          if j = 0 then
            match F with
            | .s1 (.bExStr _ t _) =>
                List.replicate (t.evalLen ρ fun U => (senv U).length) (tc0ConstCircuit n false)
            | _ => []
          else res.finals (j - 1) }
  | .contrL _ p, ρ, senv, zEnv => compileKPT_TC0 n p ρ senv zEnv
  | .contrR F p, ρ, senv, zEnv =>
      let res := compileKPT_TC0 n p ρ senv zEnv
      { cands := res.cands
        finals := fun j =>
          if j = 0 then
            match F with
            | .s1 (.bExStr Y _ φ) =>
                let cond := multiTC0CompileForm n ρ (updateEnv senv Y (res.finals 0)) φ
                List.zipWith (tc0Mux n cond) (res.finals 0) (res.finals 1)
            | _ => []
          else res.finals (j + 1) }
  | .exchL _ _ p, ρ, senv, zEnv => compileKPT_TC0 n p ρ senv zEnv
  | .exchR (Δ₁ := Δ₁) _ _ p, ρ, senv, zEnv =>
      let res := compileKPT_TC0 n p ρ senv zEnv
      { cands := res.cands
        finals := fun j => res.finals (kptSwapSlot Δ₁.length j) }
  | .cutSigmaB0 φ p₁ p₂, ρ, senv, zEnv =>
      let cond := multiTC0CompileForm n ρ senv φ
      let res₁ := compileKPT_TC0 n p₁ ρ senv
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)
      let res₂ := compileKPT_TC0 n p₂ ρ senv
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      { cands := fun r =>
          if h : r.val < p₁.kptRounds then res₁.cands ⟨r.val, h⟩
          else res₂.cands ⟨r.val - p₁.kptRounds,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => List.zipWith (tc0Mux n cond) (res₂.finals j) (res₁.finals (j + 1)) }
  | .cutSigmaB1 Y Z _ φ _ _ _ _ _ p₁ p₂, ρ, senv, zEnv =>
      let res₁ := compileKPT_TC0 n p₁ ρ senv
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)
      let w := res₁.finals 0
      let cond := multiTC0CompileForm n ρ (updateEnv senv Y w) φ
      let res₂ := compileKPT_TC0 n p₂ ρ (updateEnv senv Z w)
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      { cands := fun r =>
          if h : r.val < p₁.kptRounds then res₁.cands ⟨r.val, h⟩
          else res₂.cands ⟨r.val - p₁.kptRounds,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => List.zipWith (tc0Mux n cond) (res₂.finals j) (res₁.finals (j + 1)) }
  | .allStrR Z _ _ _ _ _ _ p₁, ρ, senv, zEnv =>
      let z0 := zEnv ⟨0, by simp [SecondOrderKPTProof.kptRounds]⟩
      let res₁ := compileKPT_TC0 n p₁ ρ (updateEnv senv Z z0)
        (fun r => zEnv ⟨r.val + 1, by simp [SecondOrderKPTProof.kptRounds]; omega⟩)
      { cands := fun r =>
          if h : r.val = 0 then []
          else res₁.cands ⟨r.val - 1,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => if j = 0 then [] else res₁.finals j }
  | .exAllStrR _ _ _ _ _ F _ _ _ _ p₁, ρ, senv, zEnv =>
      let res₁ := compileKPT_TC0 n p₁ ρ senv zEnv
      let y0 := multiTC0CompileSOWit n ρ senv (.strDef F)
      { cands := fun r => if p₁.kptSlot r = 0 then y0 else res₁.cands r
        finals := res₁.finals }
  | .exAllStrRename _ W _ t _ _ _ _ _ _ p₁, ρ, senv, zEnv =>
      let res₁ := compileKPT_TC0 n p₁ ρ senv zEnv
      let y0 := multiTC0CompileSOWit n ρ senv (.strVarClamp W t)
      { cands := fun r => if p₁.kptSlot r = 0 then y0 else res₁.cands r
        finals := res₁.finals }

private theorem tc0ConstCircuit_spec_kpt (n : Nat) (b : Bool) :
    (tc0ConstCircuit n b).WellFormed ∧ (tc0ConstCircuit n b).varCount = n ∧
    (tc0ConstCircuit n b).depth ≤ 0 ∧ (tc0ConstCircuit n b).gates.length ≤ 1 ∧
    (tc0ConstCircuit n b).maxAbsWeight ≤ 1 ∧ ∀ x : Word, (tc0ConstCircuit n b).eval x = b := by
  refine ⟨⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => by
      have hi0 : i = 0 := by simp [tc0ConstCircuit] at hi; omega
      subst hi0; rfl⟩,
    rfl, by simp [tc0ConstCircuit, TC0Circuit.depth, tc0Depths, tc0GateDepth],
    by simp [tc0ConstCircuit], by simp [tc0ConstCircuit, TC0Circuit.maxAbsWeight],
    fun _ => rfl⟩

private theorem multiTC0_soWitListGetSlot_uniform :
    ∀ (Δ₀ : List SigmaB1Form) (W : SOWitList .vtc0 Δ₀),
      ∃ (dW lW kW : Nat), ∀ (j : Nat) (n B D S : Nat) (_hB : 2 ≤ B) (_hS : 1 ≤ S)
        (ρ : Nat → Nat) (senv : Nat → List TC0Circuit) (σFn : Word → Nat → Word),
        (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) → TC0MultiEnvOk n D S senv σFn →
        let w := soWitListGetSlot Δ₀ W j
        let outs := multiTC0CompileSOWit n ρ senv w
        outs.length = w.lenTerm.evalLen ρ (fun U => (senv U).length) ∧
        outs.length ≤ B ^ lW ∧
        (∀ C ∈ outs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + dW ∧
          C.gates.length ≤ B ^ kW * S ∧ C.maxAbsWeight ≤ 1) ∧
        ∀ x : Word, x.length = n → outs.map (·.eval x) = w.eval ρ (σFn x)
  | [], _ => by
      obtain ⟨d0, l0, k0, h0⟩ := multiTC0CompileSOWit_spec (.constFalse .zero)
      exact ⟨d0, l0, k0, fun _ => h0⟩
  | .s0 _ :: Δ₀, W => by
      obtain ⟨d0, l0, k0, h0⟩ := multiTC0CompileSOWit_spec (.constFalse .zero)
      obtain ⟨dr, lr, kr, hr⟩ := multiTC0_soWitListGetSlot_uniform Δ₀ W
      refine ⟨max d0 dr, max l0 lr, max k0 kr, fun j n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      cases j with
      | zero =>
          obtain ⟨a1, a2, a3, a4⟩ := h0 n B D S hB hS ρ senv σFn hρ hL hEnv
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, le_trans (a3 C hC).2.2.1 (by omega),
              le_trans (a3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _))),
              (a3 C hC).2.2.2.2⟩, a4⟩
      | succ j' =>
          obtain ⟨a1, a2, a3, a4⟩ := hr j' n B D S hB hS ρ senv σFn hρ hL hEnv
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, le_trans (a3 C hC).2.2.1 (by omega),
              le_trans (a3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _))),
              (a3 C hC).2.2.2.2⟩, a4⟩
  | .bExStr _ _ _ :: Δ₀, (w, W) => by
      obtain ⟨d0, l0, k0, h0⟩ := multiTC0CompileSOWit_spec w.1
      obtain ⟨dr, lr, kr, hr⟩ := multiTC0_soWitListGetSlot_uniform Δ₀ W
      refine ⟨max d0 dr, max l0 lr, max k0 kr, fun j n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      cases j with
      | zero =>
          obtain ⟨a1, a2, a3, a4⟩ := h0 n B D S hB hS ρ senv σFn hρ hL hEnv
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, le_trans (a3 C hC).2.2.1 (by omega),
              le_trans (a3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _))),
              (a3 C hC).2.2.2.2⟩, a4⟩
      | succ j' =>
          obtain ⟨a1, a2, a3, a4⟩ := hr j' n B D S hB hS ρ senv σFn hρ hL hEnv
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, le_trans (a3 C hC).2.2.1 (by omega),
              le_trans (a3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _))),
              (a3 C hC).2.2.2.2⟩, a4⟩

private theorem tc0MultiEnvOk_update {n D S : Nat} {senv : Nat → List TC0Circuit}
    {σFn : Word → Nat → Word} (hEnv : TC0MultiEnvOk n D S senv σFn)
    (Z : Nat) (outs : List TC0Circuit) (wFn : Word → Word)
    (hBnd : ∀ C ∈ outs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D ∧ C.gates.length ≤ S ∧
      C.maxAbsWeight ≤ 1)
    (hEval : ∀ x, x.length = n → outs.map (·.eval x) = wFn x) :
    TC0MultiEnvOk n D S (updateEnv senv Z outs) (fun x => updateEnv (σFn x) Z (wFn x)) := by
  refine ⟨fun U C hC => ?_, fun x hx U => ?_⟩
  · by_cases hU : U = Z
    · subst hU; rw [updateEnv_same] at hC; exact hBnd C hC
    · rw [updateEnv_ne _ _ hU] at hC; exact hEnv.1 U C hC
  · by_cases hU : U = Z
    · subst hU; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hEval x hx
    · dsimp only; rw [updateEnv_ne _ _ hU, updateEnv_ne _ _ hU]; exact hEnv.2 x hx U

private theorem tc0MultiEnvOk_mono {n D D' S S' : Nat} {senv : Nat → List TC0Circuit}
    {σFn : Word → Nat → Word} (hEnv : TC0MultiEnvOk n D S senv σFn)
    (hD : D ≤ D') (hS : S ≤ S') : TC0MultiEnvOk n D' S' senv σFn :=
  ⟨fun U C hC => ⟨(hEnv.1 U C hC).1, (hEnv.1 U C hC).2.1, le_trans (hEnv.1 U C hC).2.2.1 hD,
    le_trans (hEnv.1 U C hC).2.2.2.1 hS, (hEnv.1 U C hC).2.2.2.2⟩, hEnv.2⟩

/-- Exact specification of `compileKPT_TC0`: every `VTC⁰` KPT proof compiles to constant-depth,
polynomial-size, unit-weight `TC⁰` round-candidate and fallback circuits matching `kptEval`. -/
theorem compileKPT_TC0_spec {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SOKPTForm}
    (π : SecondOrderKPTProof .vtc0 L Γ Δ) :
    ∃ (dP lP kP : Nat), ∀ (n B D S : Nat) (_hB : 2 ≤ B) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (senv : Nat → List TC0Circuit) (σFn : Word → Nat → Word)
      (zEnv : Fin π.kptRounds → List TC0Circuit) (zFn : Word → List Word),
      (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) → (∀ r, (zEnv r).length ≤ B) →
      TC0MultiEnvOk n D S senv σFn →
      (∀ r, ∀ C ∈ zEnv r, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D ∧ C.gates.length ≤ S ∧
        C.maxAbsWeight ≤ 1) →
      (∀ x : Word, x.length = n → ∀ r : Fin π.kptRounds,
        (zEnv r).map (·.eval x) = (zFn x).getD r.val []) →
      let out := compileKPT_TC0 n π ρ senv zEnv
      (∀ r Y t Z u φ, Δ[π.kptSlot r]? = some (.s2 Y t Z u φ) →
        (out.cands r).length = t.evalLen ρ (fun U => (senv U).length) ∧
        (out.cands r).length ≤ B ^ lP ∧
        (∀ C ∈ out.cands r, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + dP ∧
          C.gates.length ≤ B ^ kP * S ∧ C.maxAbsWeight ≤ 1) ∧
        ∀ x, x.length = n →
          (out.cands r).map (·.eval x) = (kptEval π ρ (σFn x) (zFn x)).cands r) ∧
      (∀ j Y t φ, Δ[j]? = some (.s1 (.bExStr Y t φ)) →
        (out.finals j).length = t.evalLen ρ (fun U => (senv U).length) ∧
        (out.finals j).length ≤ B ^ lP ∧
        (∀ C ∈ out.finals j, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + dP ∧
          C.gates.length ≤ B ^ kP * S ∧ C.maxAbsWeight ≤ 1) ∧
        ∀ x, x.length = n →
          (out.finals j).map (·.eval x) = (kptEval π ρ (σFn x) (zFn x)).finals j) := by
  induction π with
  | @ofSO _ _ Δ₀ π₀ =>
      obtain ⟨dW, lW, kW, hW⟩ := multiTC0_soWitListGetSlot_uniform Δ₀ (extractSOWitness π₀).1
      refine ⟨dW, lW, kW, fun n B D S hB hS ρ senv σFn _ _ hρ hL _ hEnv _ _ => ?_⟩
      refine ⟨fun r => Fin.elim0 r, fun j Y t φ h => ?_⟩
      rw [List.getElem?_map] at h
      cases h0 : Δ₀[j]? with
      | none => rw [h0] at h; cases h
      | some δ =>
          rw [h0] at h
          simp only [Option.map_some, Option.some.injEq, SOKPTForm.s1.injEq] at h
          subst h
          have hlt := soWitListGetSlot_lenTerm Δ₀ (extractSOWitness π₀).1 j Y t φ h0
          obtain ⟨a1, a2, a3, a4⟩ := hW j n B D S hB hS ρ senv σFn hρ hL hEnv
          rw [hlt] at a1
          exact ⟨a1, a2, a3, a4⟩
  | weakLen _ _ ih => exact ih
  | weakL _ _ ih => exact ih
  | contrL _ _ ih => exact ih
  | exchL _ _ _ ih => exact ih
  | weakR F p ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      let lF := match F with | .s1 (.bExStr _ t _) => t.polyExp | _ => 0
      refine ⟨d1, max l1 lF, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      refine ⟨fun r Y t Z u φ h => ?_, fun j Y t φ h => ?_⟩
      · obtain ⟨a1, a2, a3, a4⟩ := hc r Y t Z u φ h
        exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)), a3, a4⟩
      · cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            obtain ⟨c1, c2, c3, c4, c5, c6⟩ := tc0ConstCircuit_spec_kpt n false
            dsimp only [compileKPT_TC0, kptEval]
            simp only [↓reduceIte]
            refine ⟨List.length_replicate,
              by rw [List.length_replicate]
                 exact le_trans (numTerm_evalLen_le_pow_kpt t B hB ρ _ hρ hL)
                   (pow_le_pow_of_le_exp hB (le_max_right _ _)),
              fun C hC => by
                obtain ⟨_, rfl⟩ := List.mem_replicate.mp hC
                exact ⟨c1, c2, by omega,
                  le_trans c4 (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)), c5⟩,
              fun x hx => by
                rw [List.map_replicate, c6 x]
                have hlen_eq : (fun U => (senv U).length) = (fun U => (σFn x U).length) := by
                  funext U; rw [← hEnv.2 x hx U, List.length_map]
                dsimp only [NumTerm.eval]; rw [← hlen_eq]⟩
        | succ j' =>
            obtain ⟨a1, a2, a3, a4⟩ := hf j' Y t φ h
            exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)), a3, a4⟩
  | contrR F p₁ ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      cases F with
      | s1 δ =>
          cases δ with
          | s0 φ =>
              refine ⟨d1, l1, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
              obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
              refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
              · dsimp only [SecondOrderKPTProof.kptSlot] at h
                split_ifs at h with h0
                · simp at h
                · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
                  rw [hk] at h; exact hc r Y t Z u ψ (by rw [hk]; exact h)
              · cases j with
                | zero => simp at h
                | succ j' => exact hf (j' + 2) Y t ψ h
          | bExStr Yf tf φf =>
              obtain ⟨dφ, kφ, hφ⟩ := multiTC0CompileForm_spec φf
              refine ⟨d1 + dφ + 2, l1, max 1 l1 * kφ + k1 + 3,
                fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
              obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
              have hk1le : k1 ≤ max 1 l1 * kφ + k1 + 3 := by omega
              refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
              · dsimp only [SecondOrderKPTProof.kptSlot] at h
                split_ifs at h with h0
                · simp at h
                · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
                  rw [hk] at h
                  obtain ⟨a1, a2, a3, a4⟩ := hc r Y t Z u ψ (by rw [hk]; exact h)
                  exact ⟨a1, a2, fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1,
                    by have := (a3 C hC).2.2.1; omega,
                    le_trans (a3 C hC).2.2.2.1
                      (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB hk1le)),
                    (a3 C hC).2.2.2.2⟩, a4⟩
              · cases j with
                | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s1.injEq,
                      SigmaB1Form.bExStr.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    obtain ⟨u1, u2, u3, u4⟩ := hf 0 Yf tf φf rfl
                    obtain ⟨v1, v2, v3, v4⟩ := hf 1 Yf tf φf rfl
                    let B' := B ^ max 1 l1
                    have hB' : 2 ≤ B' := le_trans hB (pow_le_pow_max_one hB)
                    have hS' : 1 ≤ B ^ k1 * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
                    let senv' := updateEnv senv Yf ((compileKPT_TC0 n p₁ ρ senv zEnv).finals 0)
                    have hEnv' : TC0MultiEnvOk n (D + d1) (B ^ k1 * S) senv'
                        (fun x => updateEnv (σFn x) Yf ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) :=
                      tc0MultiEnvOk_update (tc0MultiEnvOk_mono hEnv (Nat.le_add_right _ _)
                        (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) _ _ _ u3 u4
                    have hL' : ∀ U, (senv' U).length ≤ B' := fun U => by
                      by_cases hU : U = Yf
                      · subst hU; dsimp only [senv']; rw [updateEnv_same]
                        exact le_trans u2 (pow_le_pow_of_le_exp hB (le_max_right 1 l1))
                      · dsimp only [senv']; rw [updateEnv_ne _ _ hU]
                        exact le_trans (hL U) (pow_le_pow_max_one hB)
                    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hφ n B' (D + d1) (B ^ k1 * S) hB' hS' ρ senv' _
                      (fun y => le_trans (hρ y) (pow_le_pow_max_one hB)) hL' hEnv'
                    have hc4' : (multiTC0CompileForm n ρ senv' φf).gates.length ≤
                        B ^ (max 1 l1 * kφ + k1) * S := by
                      calc (multiTC0CompileForm n ρ senv' φf).gates.length
                          ≤ B' ^ kφ * (B ^ k1 * S) := c4
                        _ = B ^ (max 1 l1 * kφ + k1) * S := by
                            dsimp only [B']; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
                    dsimp only [compileKPT_TC0, kptEval]
                    simp only [↓reduceIte]
                    have hlenEq : ((compileKPT_TC0 n p₁ ρ senv zEnv).finals 0).length =
                        ((compileKPT_TC0 n p₁ ρ senv zEnv).finals 1).length := u1.trans v1.symm
                    refine ⟨by rw [list_zipWith_length_eq _ hlenEq]; exact u1,
                      by rw [list_zipWith_length_eq _ hlenEq]; exact u2,
                      fun C hC => ?_, fun x hx => ?_⟩
                    · obtain ⟨a, ha, b, hb, rfl⟩ := list_mem_zipWith hC
                      have hmb := tc0_mux_bound (D := D) (S := S) (d1 := d1 + dφ) (d2 := d1)
                        (k1 := max 1 l1 * kφ + k1) (k2 := k1) hB hS
                        ⟨c1, c2, by have := c3; omega, hc4', c5⟩ (u3 a ha) (v3 b hb)
                      dsimp only [senv'] at hmb
                      refine ⟨hmb.1, hmb.2.1, by have := hmb.2.2.1; omega, ?_, hmb.2.2.2.2⟩
                      have hmx : max (max 1 l1 * kφ + k1) k1 = max 1 l1 * kφ + k1 :=
                        Nat.max_eq_left (Nat.le_add_left _ _)
                      rw [hmx] at hmb; exact hmb.2.2.2.1
                    · have hmuxEval : ∀ a ∈ (compileKPT_TC0 n p₁ ρ senv zEnv).finals 0,
                          ∀ b ∈ (compileKPT_TC0 n p₁ ρ senv zEnv).finals 1,
                          (tc0Mux n (multiTC0CompileForm n ρ senv' φf) a b).eval x =
                            if satSigmaB0 ρ (updateEnv (σFn x) Yf
                              ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) φf
                            then a.eval x else b.eval x := fun a ha b hb => by
                        have hm := tc0Mux_spec n (multiTC0CompileForm n ρ senv' φf) a b
                          (D + d1 + dφ) 1 (B ^ (max 1 l1 * kφ + k1) * S)
                          c1 (u3 a ha).1 (v3 b hb).1 c2 (u3 a ha).2.1 (v3 b hb).2.1
                          ⟨by omega, by have := (u3 a ha).2.2.1; omega, by have := (v3 b hb).2.2.1; omega⟩
                          ⟨hc4', le_trans (u3 a ha).2.2.2.1 (Nat.mul_le_mul_right S
                              (pow_le_pow_of_le_exp hB (Nat.le_add_left _ _))),
                            le_trans (v3 b hb).2.2.2.1 (Nat.mul_le_mul_right S
                              (pow_le_pow_of_le_exp hB (Nat.le_add_left _ _)))⟩
                          ⟨c5, (u3 a ha).2.2.2.2, (v3 b hb).2.2.2.2⟩
                        rw [hm.2.2.2.2.2 x, c6 x hx]
                      have hzip : (List.zipWith (tc0Mux n (multiTC0CompileForm n ρ senv' φf))
                          ((compileKPT_TC0 n p₁ ρ senv zEnv).finals 0)
                          ((compileKPT_TC0 n p₁ ρ senv zEnv).finals 1)).map (·.eval x) =
                          if satSigmaB0 ρ (updateEnv (σFn x) Yf
                            ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) φf
                          then ((compileKPT_TC0 n p₁ ρ senv zEnv).finals 0).map (·.eval x)
                          else ((compileKPT_TC0 n p₁ ρ senv zEnv).finals 1).map (·.eval x) := by
                        apply List.ext_getElem (by
                          rw [List.length_map, list_zipWith_length_eq _ hlenEq]
                          split_ifs <;> simp [hlenEq])
                        intro i hi1 hi2
                        have hi0 : i < ((compileKPT_TC0 n p₁ ρ senv zEnv).finals 0).length := by
                          rw [List.length_map, list_zipWith_length_eq _ hlenEq] at hi1; exact hi1
                        have hi1' : i < ((compileKPT_TC0 n p₁ ρ senv zEnv).finals 1).length := by
                          omega
                        rw [List.getElem_map, List.getElem_zipWith]
                        rw [hmuxEval _ (List.getElem_mem hi0) _ (List.getElem_mem hi1')]
                        split_ifs <;> simp
                      rw [hzip, u4 x hx, v4 x hx]
                | succ j' =>
                    obtain ⟨a1, a2, a3, a4⟩ := hf (j' + 2) Y t ψ h
                    exact ⟨a1, a2, fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1,
                      by have := (a3 C hC).2.2.1; omega,
                      le_trans (a3 C hC).2.2.2.1
                        (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB hk1le)),
                      (a3 C hC).2.2.2.2⟩, a4⟩
      | bAllStr _ _ _ =>
          refine ⟨d1, l1, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
          obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
          refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
          · dsimp only [SecondOrderKPTProof.kptSlot] at h
            split_ifs at h with h0
            · simp at h
            · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
              rw [hk] at h; exact hc r Y t Z u ψ (by rw [hk]; exact h)
          · cases j with
            | zero => simp at h
            | succ j' => exact hf (j' + 2) Y t ψ h
      | s2 Yf tf Zf uf φf =>
          refine ⟨d1, l1, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
          obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
          refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
          · dsimp only [SecondOrderKPTProof.kptSlot] at h
            split_ifs at h with h0
            · simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              exact hc r Yf tf Zf uf φf (by rw [h0]; rfl)
            · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
              rw [hk] at h; exact hc r Y t Z u ψ (by rw [hk]; exact h)
          · cases j with
            | zero => simp at h
            | succ j' => exact hf (j' + 2) Y t ψ h
  | @exchR _ _ Δ₁ Δ₂ F₁ F₂ p₁ ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      refine ⟨d1, l1, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc, hf⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        rw [← getElem?_exch Δ₁ Δ₂ F₁ F₂ (kptSwapSlot Δ₁.length (p₁.kptSlot r)),
          kptSwapSlot_involutive] at h
        exact hc r Y t Z u ψ h
      · rw [← getElem?_exch Δ₁ Δ₂ F₁ F₂ j] at h
        exact hf (kptSwapSlot Δ₁.length j) Y t ψ h
  | cutSigmaB0 φ p₁ p₂ ih₁ ih₂ =>
      obtain ⟨d1, l1, k1, h1⟩ := ih₁
      obtain ⟨d2, l2, k2, h2⟩ := ih₂
      obtain ⟨dφ, kφ, hφ⟩ := multiTC0CompileForm_spec φ
      refine ⟨max dφ (max d1 d2) + 2, max l1 l2, max kφ (max k1 k2) + 3,
        fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n B D S hB hS ρ senv σFn
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩) zFn
        hρ hL (fun r => hzL _) hEnv (fun r => hzB _) (fun x hx r => hzE x hx _)
      obtain ⟨hc2, hf2⟩ := h2 n B D S hB hS ρ senv σFn
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
        (fun x => (zFn x).drop p₁.kptRounds)
        hρ hL (fun r => hzL _) hEnv (fun r => hzB _)
        (fun x hx r => by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using
            hzE x hx ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hφ n B D S hB hS ρ senv σFn hρ hL hEnv
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [compileKPT_TC0, kptEval]
        split_ifs with hlt
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery ⟨r.val, hlt⟩
          have hne : p₁.kptSlot ⟨r.val, hlt⟩ ≠ 0 := by
            intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot ⟨r.val, hlt⟩ = k + 1 :=
            ⟨p₁.kptSlot ⟨r.val, hlt⟩ - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 ⟨r.val, hlt⟩ Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, by have := (a3 C hC).2.2.1; omega,
              le_trans (a3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by omega))),
              (a3 C hC).2.2.2.2⟩, a4⟩
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc2 _ Y t Z u ψ h
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, by have := (a3 C hC).2.2.1; omega,
              le_trans (a3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by omega))),
              (a3 C hC).2.2.2.2⟩, a4⟩
      · obtain ⟨u1, u2, u3, u4⟩ := hf2 j Y t ψ h
        obtain ⟨v1, v2, v3, v4⟩ := hf1 (j + 1) Y t ψ h
        have hlenEq := u1.trans v1.symm
        dsimp only [compileKPT_TC0, kptEval]
        refine ⟨by rw [list_zipWith_length_eq _ hlenEq]; exact u1,
          by rw [list_zipWith_length_eq _ hlenEq]
             exact le_trans u2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
          fun C hC => ?_, fun x hx => ?_⟩
        · obtain ⟨a, ha, b, hb, rfl⟩ := list_mem_zipWith hC
          exact tc0_mux_bound (D := D) (S := S) (d1 := dφ) (d2 := max d1 d2)
            (k1 := kφ) (k2 := max k1 k2) hB hS ⟨c1, c2, c3, c4, c5⟩
            ⟨(u3 a ha).1, (u3 a ha).2.1, by have := (u3 a ha).2.2.1; omega,
              le_trans (u3 a ha).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _))),
              (u3 a ha).2.2.2.2⟩
            ⟨(v3 b hb).1, (v3 b hb).2.1, by have := (v3 b hb).2.2.1; omega,
              le_trans (v3 b hb).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _))),
              (v3 b hb).2.2.2.2⟩
        · let xs := (compileKPT_TC0 n p₂ ρ senv
            (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)).finals j
          let ys := (compileKPT_TC0 n p₁ ρ senv
            (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)).finals (j + 1)
          have hlenXY : xs.length = ys.length := hlenEq
          have hzip : (List.zipWith (tc0Mux n (multiTC0CompileForm n ρ senv φ)) xs ys).map (·.eval x) =
              if satSigmaB0 ρ (σFn x) φ then xs.map (·.eval x) else ys.map (·.eval x) := by
            apply List.ext_getElem (by
              rw [List.length_map, list_zipWith_length_eq _ hlenXY]; split_ifs <;> simp [hlenXY])
            intro i hi1 hi2
            have hi0 : i < xs.length := by
              rw [List.length_map, list_zipWith_length_eq _ hlenXY] at hi1; exact hi1
            have hi1' : i < ys.length := by omega
            rw [List.getElem_map, List.getElem_zipWith]
            have hm := tc0Mux_spec n (multiTC0CompileForm n ρ senv φ) xs[i] ys[i]
              (D + max dφ (max d1 d2)) 1 (B ^ max kφ (max k1 k2) * S)
              c1 (u3 _ (List.getElem_mem hi0)).1 (v3 _ (List.getElem_mem hi1')).1
              c2 (u3 _ (List.getElem_mem hi0)).2.1 (v3 _ (List.getElem_mem hi1')).2.1
              ⟨by omega, by have := (u3 _ (List.getElem_mem hi0)).2.2.1; omega,
                by have := (v3 _ (List.getElem_mem hi1')).2.2.1; omega⟩
              ⟨le_trans c4 (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _))),
                le_trans (u3 _ (List.getElem_mem hi0)).2.2.2.1
                  (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by omega))),
                le_trans (v3 _ (List.getElem_mem hi1')).2.2.2.1
                  (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by omega)))⟩
              ⟨c5, (u3 _ (List.getElem_mem hi0)).2.2.2.2, (v3 _ (List.getElem_mem hi1')).2.2.2.2⟩
            rw [hm.2.2.2.2.2 x, c6 x hx]
            split_ifs <;> simp
          rw [hzip, u4 x hx, v4 x hx]
  | @cutSigmaB1 _ _ Δc Yc Zc tc φc _ _ _ hZ_Δ _ p₁ p₂ ih₁ ih₂ =>
      obtain ⟨d1, l1, k1, h1⟩ := ih₁
      obtain ⟨d2, l2, k2, h2⟩ := ih₂
      obtain ⟨dφ, kφ, hφ⟩ := multiTC0CompileForm_spec φc
      refine ⟨d1 + max dφ d2 + 2, max l1 (max 1 l1 * l2), max 1 l1 * max kφ k2 + k1 + 3,
        fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n B D S hB hS ρ senv σFn
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩) zFn
        hρ hL (fun r => hzL _) hEnv (fun r => hzB _) (fun x hx r => hzE x hx _)
      obtain ⟨w1, w2, w3, w4⟩ := hf1 0 Yc tc φc rfl
      let w := (compileKPT_TC0 n p₁ ρ senv
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)).finals 0
      let B' := B ^ max 1 l1
      have hB' : 2 ≤ B' := le_trans hB (pow_le_pow_max_one hB)
      have hS' : 1 ≤ B ^ k1 * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hEnvY : TC0MultiEnvOk n (D + d1) (B ^ k1 * S) (updateEnv senv Yc w)
          (fun x => updateEnv (σFn x) Yc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) :=
        tc0MultiEnvOk_update (tc0MultiEnvOk_mono hEnv (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) _ _ _ w3 w4
      have hEnvZ : TC0MultiEnvOk n (D + d1) (B ^ k1 * S) (updateEnv senv Zc w)
          (fun x => updateEnv (σFn x) Zc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) :=
        tc0MultiEnvOk_update (tc0MultiEnvOk_mono hEnv (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) _ _ _ w3 w4
      have hLY : ∀ U, (updateEnv senv Yc w U).length ≤ B' := fun U => by
        by_cases hU : U = Yc
        · subst hU; rw [updateEnv_same]
          exact le_trans w2 (pow_le_pow_of_le_exp hB (le_max_right 1 l1))
        · rw [updateEnv_ne _ _ hU]; exact le_trans (hL U) (pow_le_pow_max_one hB)
      have hLZ : ∀ U, (updateEnv senv Zc w U).length ≤ B' := fun U => by
        by_cases hU : U = Zc
        · subst hU; rw [updateEnv_same]
          exact le_trans w2 (pow_le_pow_of_le_exp hB (le_max_right 1 l1))
        · rw [updateEnv_ne _ _ hU]; exact le_trans (hL U) (pow_le_pow_max_one hB)
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hφ n B' (D + d1) (B ^ k1 * S) hB' hS' ρ
        (updateEnv senv Yc w) _ (fun y => le_trans (hρ y) (pow_le_pow_max_one hB)) hLY hEnvY
      obtain ⟨hc2, hf2⟩ := h2 n B' (D + d1) (B ^ k1 * S) hB' hS' ρ (updateEnv senv Zc w)
        (fun x => updateEnv (σFn x) Zc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0))
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
        (fun x => (zFn x).drop p₁.kptRounds)
        (fun y => le_trans (hρ y) (pow_le_pow_max_one hB)) hLZ
        (fun r => le_trans (hzL _) (pow_le_pow_max_one hB)) hEnvZ
        (fun r C hC => ⟨(hzB _ C hC).1, (hzB _ C hC).2.1,
          le_trans (hzB _ C hC).2.2.1 (Nat.le_add_right _ _),
          le_trans (hzB _ C hC).2.2.2.1 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))),
          (hzB _ C hC).2.2.2.2⟩)
        (fun x hx r => by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using
            hzE x hx ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      have hB'mul : ∀ e, B' ^ e * (B ^ k1 * S) = B ^ (max 1 l1 * e + k1) * S := fun e => by
        dsimp only [B']; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [compileKPT_TC0, kptEval]
        split_ifs with hlt
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery ⟨r.val, hlt⟩
          have hne : p₁.kptSlot ⟨r.val, hlt⟩ ≠ 0 := by
            intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot ⟨r.val, hlt⟩ = k + 1 :=
            ⟨p₁.kptSlot ⟨r.val, hlt⟩ - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 ⟨r.val, hlt⟩ Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, by have := (a3 C hC).2.2.1; omega,
              le_trans (a3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by omega))),
              (a3 C hC).2.2.2.2⟩, a4⟩
        · simp only [hlt, ↓reduceDIte] at h
          have hmem : SOKPTForm.s2 Y t Z u ψ ∈ Δc := List.mem_of_getElem? h
          have htZ : t.hasStrVar Zc = false := by
            have hz := hZ_Δ _ hmem
            simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1.1.1.2
          obtain ⟨a1, a2, a3, a4⟩ := hc2 _ Y t Z u ψ h
          have hfun : (fun U => (updateEnv senv Zc w U).length) =
              updateEnv (fun U => (senv U).length) Zc w.length := by
            funext U; by_cases hU : U = Zc <;> simp [updateEnv, hU]
          rw [hfun, evalLen_updateStr_unused Zc w.length ρ _ t htZ] at a1
          refine ⟨a1, le_trans a2 (by
              dsimp only [B']; rw [← Nat.pow_mul]; exact pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, by have := (a3 C hC).2.2.1; omega,
              le_trans (a3 C hC).2.2.2.1 (by rw [hB'mul]; exact Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by
                have : max 1 l1 * k2 ≤ max 1 l1 * max kφ k2 := Nat.mul_le_mul_left _ (le_max_right _ _)
                omega))),
              (a3 C hC).2.2.2.2⟩, a4⟩
      · have hmem : SOKPTForm.s1 (.bExStr Y t ψ) ∈ Δc := List.mem_of_getElem? h
        have htZ : t.hasStrVar Zc = false := by
          have hz := hZ_Δ _ hmem
          simp only [SOKPTForm.hasStrVar, SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1.2
        obtain ⟨u1, u2, u3, u4⟩ := hf2 j Y t ψ h
        have hfun : (fun U => (updateEnv senv Zc w U).length) =
            updateEnv (fun U => (senv U).length) Zc w.length := by
          funext U; by_cases hU : U = Zc <;> simp [updateEnv, hU]
        rw [hfun, evalLen_updateStr_unused Zc w.length ρ _ t htZ] at u1
        obtain ⟨v1, v2, v3, v4⟩ := hf1 (j + 1) Y t ψ h
        have hlenEq := u1.trans v1.symm
        dsimp only [compileKPT_TC0, kptEval]
        refine ⟨by rw [list_zipWith_length_eq _ hlenEq]; exact u1,
          by rw [list_zipWith_length_eq _ hlenEq]
             exact le_trans u2 (by
               dsimp only [B']; rw [← Nat.pow_mul]; exact pow_le_pow_of_le_exp hB (le_max_right _ _)),
          fun C hC => ?_, fun x hx => ?_⟩
        · obtain ⟨a, ha, b, hb, rfl⟩ := list_mem_zipWith hC
          have hmb := tc0_mux_bound (D := D) (S := S) (d1 := d1 + dφ) (d2 := d1 + d2)
            (k1 := max 1 l1 * kφ + k1) (k2 := max 1 l1 * k2 + k1) hB hS
            ⟨c1, c2, by have := c3; omega, by rw [← hB'mul]; exact c4, c5⟩
            ⟨(u3 a ha).1, (u3 a ha).2.1, by have := (u3 a ha).2.2.1; omega,
              by rw [← hB'mul]; exact (u3 a ha).2.2.2.1, (u3 a ha).2.2.2.2⟩
            ⟨(v3 b hb).1, (v3 b hb).2.1, by have := (v3 b hb).2.2.1; omega,
              le_trans (v3 b hb).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (Nat.le_add_left _ _))),
              (v3 b hb).2.2.2.2⟩
          dsimp only [w] at hmb
          refine ⟨hmb.1, hmb.2.1, by have := hmb.2.2.1; omega, le_trans hmb.2.2.2.1 ?_, hmb.2.2.2.2⟩
          exact Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by
            have h1' : max 1 l1 * kφ ≤ max 1 l1 * max kφ k2 := Nat.mul_le_mul_left _ (le_max_left _ _)
            have h2' : max 1 l1 * k2 ≤ max 1 l1 * max kφ k2 := Nat.mul_le_mul_left _ (le_max_right _ _)
            omega))
        · let xs := (compileKPT_TC0 n p₂ ρ (updateEnv senv Zc w)
            (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)).finals j
          let ys := (compileKPT_TC0 n p₁ ρ senv
            (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)).finals (j + 1)
          have hlenXY : xs.length = ys.length := hlenEq
          have hzip :
              (List.zipWith (tc0Mux n (multiTC0CompileForm n ρ (updateEnv senv Yc w) φc)) xs ys).map
                (·.eval x) =
              if satSigmaB0 ρ (updateEnv (σFn x) Yc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) φc
              then xs.map (·.eval x) else ys.map (·.eval x) := by
            apply List.ext_getElem (by
              rw [List.length_map, list_zipWith_length_eq _ hlenXY]; split_ifs <;> simp [hlenXY])
            intro i hi1 hi2
            have hi0 : i < xs.length := by
              rw [List.length_map, list_zipWith_length_eq _ hlenXY] at hi1; exact hi1
            have hi1' : i < ys.length := by omega
            rw [List.getElem_map, List.getElem_zipWith]
            have hm := tc0Mux_spec n (multiTC0CompileForm n ρ (updateEnv senv Yc w) φc) xs[i] ys[i]
              (D + d1 + max dφ d2) 1 (B ^ (max 1 l1 * max kφ k2 + k1) * S)
              c1 (u3 _ (List.getElem_mem hi0)).1 (v3 _ (List.getElem_mem hi1')).1
              c2 (u3 _ (List.getElem_mem hi0)).2.1 (v3 _ (List.getElem_mem hi1')).2.1
              ⟨by omega, by have := (u3 _ (List.getElem_mem hi0)).2.2.1; omega,
                by have := (v3 _ (List.getElem_mem hi1')).2.2.1; omega⟩
              ⟨le_trans (by rw [← hB'mul]; exact c4) (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by
                  have := Nat.mul_le_mul_left (max 1 l1) (le_max_left kφ k2); omega))),
                le_trans (by rw [← hB'mul]; exact (u3 _ (List.getElem_mem hi0)).2.2.2.1)
                  (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (by
                    have := Nat.mul_le_mul_left (max 1 l1) (le_max_right kφ k2); omega))),
                le_trans (v3 _ (List.getElem_mem hi1')).2.2.2.1
                  (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (Nat.le_add_left _ _)))⟩
              ⟨c5, (u3 _ (List.getElem_mem hi0)).2.2.2.2, (v3 _ (List.getElem_mem hi1')).2.2.2.2⟩
            rw [hm.2.2.2.2.2 x, c6 x hx]
            split_ifs <;> simp
          rw [hzip, u4 x hx, v4 x hx]
  | @allStrR _ _ Δc Za ua φa _ _ _ hZ_Δ p₁ ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      refine ⟨d1, l1, k1, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      let z0 := zEnv ⟨0, by simp [SecondOrderKPTProof.kptRounds]⟩
      have hEnv' : TC0MultiEnvOk n D S (updateEnv senv Za z0)
          (fun x => updateEnv (σFn x) Za ((zFn x).getD 0 [])) :=
        tc0MultiEnvOk_update hEnv Za z0 (fun x => (zFn x).getD 0 []) (hzB _) (fun x hx => hzE x hx _)
      have hL' : ∀ U, (updateEnv senv Za z0 U).length ≤ B := fun U => by
        by_cases hU : U = Za
        · subst hU; rw [updateEnv_same]; exact hzL _
        · rw [updateEnv_ne _ _ hU]; exact hL U
      obtain ⟨hc1, hf1⟩ := h1 n B D S hB hS ρ (updateEnv senv Za z0)
        (fun x => updateEnv (σFn x) Za ((zFn x).getD 0 []))
        (fun r => zEnv ⟨r.val + 1, by simp [SecondOrderKPTProof.kptRounds]; omega⟩)
        (fun x => (zFn x).drop 1)
        hρ hL' (fun r => hzL _) hEnv' (fun r => hzB _)
        (fun x hx r => by
          have h := hzE x hx ⟨r.val + 1, by simp [SecondOrderKPTProof.kptRounds]; omega⟩
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm] using h)
      have hfun : (fun U => (updateEnv senv Za z0 U).length) =
          updateEnv (fun U => (senv U).length) Za z0.length := by
        funext U; by_cases hU : U = Za <;> simp [updateEnv, hU]
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [compileKPT_TC0, kptEval]
        split_ifs with h0
        · simp only [h0, ↓reduceDIte] at h; simp at h
        · simp only [h0, ↓reduceDIte] at h
          let r₁ : Fin p₁.kptRounds :=
            ⟨r.val - 1, by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery r₁
          have hne : p₁.kptSlot r₁ ≠ 0 := by
            intro hz; rw [hz] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r₁ = k + 1 := ⟨p₁.kptSlot r₁ - 1, by omega⟩
          have h' : GetElem?.getElem? (.bAllStr Za ua φa :: Δc) (p₁.kptSlot r₁) =
              some (.s2 Y t Z u ψ) := h
          rw [hk] at h'
          have hmem : SOKPTForm.s2 Y t Z u ψ ∈ Δc := List.mem_of_getElem? h'
          have htZ : t.hasStrVar Za = false := by
            have hz := hZ_Δ _ hmem
            simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1.1.1.2
          obtain ⟨a1, a2, a3, a4⟩ := hc1 r₁ Y t Z u ψ (by rw [hk]; exact h')
          rw [hfun, evalLen_updateStr_unused Za z0.length ρ _ t htZ] at a1
          exact ⟨a1, a2, a3, a4⟩
      · cases j with
        | zero => simp at h
        | succ j' =>
            dsimp only [compileKPT_TC0, kptEval]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            have hmem : SOKPTForm.s1 (.bExStr Y t ψ) ∈ Δc := List.mem_of_getElem? h
            have htZ : t.hasStrVar Za = false := by
              have hz := hZ_Δ _ hmem
              simp only [SOKPTForm.hasStrVar, SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1.2
            obtain ⟨a1, a2, a3, a4⟩ := hf1 (j' + 1) Y t ψ h
            rw [hfun, evalLen_updateStr_unused Za z0.length ρ _ t htZ] at a1
            exact ⟨a1, a2, a3, a4⟩
  | exAllStrR Ye Ze te ue φe F hlen _ _ _ p₁ ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      obtain ⟨dF, lF, kF, hF⟩ := multiTC0CompileSOWit_spec (.strDef F)
      refine ⟨max d1 dF, max l1 lF, max k1 kF,
        fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      obtain ⟨f1, f2, f3, f4⟩ := hF n B D S hB hS ρ senv σFn hρ hL hEnv
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [compileKPT_TC0, kptEval]
        split_ifs with h0
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          rw [h0] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          dsimp only [SOWit.lenTerm] at f1; rw [hlen] at f1
          exact ⟨f1, le_trans f2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun C hC => ⟨(f3 C hC).1, (f3 C hC).2.1, by have := (f3 C hC).2.2.1; omega,
              le_trans (f3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _))),
              (f3 C hC).2.2.2.2⟩, f4⟩
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 r Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, by have := (a3 C hC).2.2.1; omega,
              le_trans (a3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _))),
              (a3 C hC).2.2.2.2⟩, a4⟩
      · cases j with
        | zero => simp at h
        | succ j' =>
            obtain ⟨a1, a2, a3, a4⟩ := hf1 (j' + 1) Y t ψ h
            exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
              fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, by have := (a3 C hC).2.2.1; omega,
                le_trans (a3 C hC).2.2.2.1
                  (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _))),
                (a3 C hC).2.2.2.2⟩, a4⟩
  | exAllStrRename Ye We Ze te ue φe _ _ _ _ p₁ ih =>
      obtain ⟨d1, l1, k1, h1⟩ := ih
      obtain ⟨dF, lF, kF, hF⟩ := multiTC0CompileSOWit_spec (.strVarClamp We te)
      refine ⟨max d1 dF, max l1 lF, max k1 kF,
        fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      obtain ⟨f1, f2, f3, f4⟩ := hF n B D S hB hS ρ senv σFn hρ hL hEnv
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [compileKPT_TC0, kptEval]
        split_ifs with h0
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          rw [h0] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨f1, le_trans f2 (pow_le_pow_of_le_exp hB (le_max_right _ _)),
            fun C hC => ⟨(f3 C hC).1, (f3 C hC).2.1, by have := (f3 C hC).2.2.1; omega,
              le_trans (f3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_right _ _))),
              (f3 C hC).2.2.2.2⟩, f4⟩
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 r Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
            fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, by have := (a3 C hC).2.2.1; omega,
              le_trans (a3 C hC).2.2.2.1
                (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _))),
              (a3 C hC).2.2.2.2⟩, a4⟩
      · cases j with
        | zero => simp at h
        | succ j' =>
            obtain ⟨a1, a2, a3, a4⟩ := hf1 (j' + 1) Y t ψ h
            exact ⟨a1, le_trans a2 (pow_le_pow_of_le_exp hB (le_max_left _ _)),
              fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, by have := (a3 C hC).2.2.1; omega,
                le_trans (a3 C hC).2.2.2.1
                  (Nat.mul_le_mul_right S (pow_le_pow_of_le_exp hB (le_max_left _ _))),
                (a3 C hC).2.2.2.2⟩, a4⟩

end PNP.VTC0AndVNC1KPTWitnessing

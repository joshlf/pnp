/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ViSubstExtCong

/-!
# `ViProof` Numeric Variable Equality Congruence & Substitution Simplification

Establishes capture-free numeric substitution simplification (`toSOCanon{B0,SO}_substNum_unused`),
canonical variable substitution (`toSOCanon{B0,SO}_substNum_var_canon`), syntactic substitution /
renaming commutation (`toSOCanonSO_substNum_comm`, `toSOCanonSO_renameStr_substNum_comm`),
arithmetic trichotomy splitting (`viSplitLtSucc`), string extensionality alias (`vi_strExtCong`),
and full `ViProof` numeric equality congruence (`vi_eq_var_congr_pair`, `vi_eq_var_congr_iff`)
across all `Σ^B_i ∪ Π^B_i` formulas.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Arithmetic Splitting, Unused Substitution & Equality Congruence -/

section ViEqSubstCongSection


/-- Pure `V0Ext` contradiction lifting `¬ a, a ⊢ Δ` inside `ViProof`. -/
def viNotContra {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) : ViProof i L (φ :: .neg φ :: Γ) Δ :=
  viSwapL (.negL φ (viStruct (by viMem) (by viMem) (.ax φ)))

/-- Classical excluded middle `⊢ φ, ¬ φ` inside `ViProof`. -/
def viPropEM {i : Nat} {L : List (Nat × NumTerm)} (Γ Δ : List SOFormula) (φ : SOFormula) :
    ViProof i L Γ (φ :: .neg φ :: Δ) :=
  viStruct (by viMem) (by viMem) (.negR φ (.ax φ))

/-- Lift any valid arithmetic atom disjunction `∀ ρ L, ∃ b ∈ bs, satArithAtom ρ L b = true`
into `ViProof i L Γ Δ`. -/
def viArithValid {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (bs : List SigmaB0Form) (hbs : ∀ b ∈ bs, b.isArithAtom = true)
    (hvalid : ∀ ρ L', ∃ b ∈ bs, satArithAtom ρ L' b = true)
    (hmem : ∀ b ∈ bs, SOFormula.s0 b ∈ Δ) : ViProof i L Γ Δ :=
  viV0Ext (V0ExtProof.basicArith (Γ := []) (Δ := bs)
    (fun b hb => hbs b hb) (fun ρ L' _ => hvalid ρ L'))
    (fun _ h => by cases h) hmem

/-- Lift any single-premise arithmetic implication `a → b` into `ViProof i L Γ Δ`. -/
def viArith1 {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (h : ∀ ρ L', satArithAtomP ρ L' a → satArithAtomP ρ L' b)
    (hma : SOFormula.s0 a ∈ Γ := by simp)
    (hmb : SOFormula.s0 b ∈ Δ := by simp) : ViProof i L Γ Δ :=
  viV0Ext (v0Arith1 (Γ := [a]) (Δ := [b]) a b ha hb h)
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hma)
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hmb)

/-- Lift any two-premise arithmetic implication `a ∧ b → c` into `ViProof i L Γ Δ`. -/
def viArith2 {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc : c.isArithAtom = true)
    (h : ∀ ρ L', satArithAtomP ρ L' a → satArithAtomP ρ L' b → satArithAtomP ρ L' c)
    (hma : SOFormula.s0 a ∈ Γ := by simp)
    (hmb : SOFormula.s0 b ∈ Γ := by simp)
    (hmc : SOFormula.s0 c ∈ Δ := by simp) : ViProof i L Γ Δ :=
  viV0Ext (v0Arith2 (Γ := [a, b]) (Δ := [c]) a b c ha hb hc h)
    (fun _ hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hmc)

/-- Lift any two-premise arithmetic contradiction `a ∧ b → ⊥` into `ViProof i L Γ Δ`. -/
def viArithBot2 {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (h : ∀ ρ L', satArithAtomP ρ L' a → satArithAtomP ρ L' b → False)
    (hma : SOFormula.s0 a ∈ Γ := by simp)
    (hmb : SOFormula.s0 b ∈ Γ := by simp) : ViProof i L Γ Δ :=
  viV0Ext (v0ArithBot2 (Γ := [a, b]) (Δ := []) a b ha hb h)
    (fun _ hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
    (fun _ hx => (List.not_mem_nil hx).elim)

/-- Lift any single-premise arithmetic contradiction `a → ⊥` into `ViProof i L Γ Δ`. -/
def viArithBot1 {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a : SigmaB0Form) (ha : a.isArithAtom = true)
    (h : ∀ ρ L', satArithAtomP ρ L' a → False)
    (hma : SOFormula.s0 a ∈ Γ := by simp) : ViProof i L Γ Δ :=
  viArithBot2 a a ha ha (fun ρ L' ha' _ => h ρ L' ha') hma hma

/-- Case-split `a < b ∨ a = b` on `.s0 (.lt a (.add b .one))`. -/
def viSplitLtSucc {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : NumTerm) (hltMem : SOFormula.s0 (.lt a (.add b .one)) ∈ Γ := by simp)
    (hLt : ViProof i L (.s0 (.lt a b) :: Γ) Δ)
    (hEq : ViProof i L (.s0 (.eq a b) :: Γ) Δ) : ViProof i L Γ Δ := by
  have h1 : ViProof i L Γ [.s0 (.lt a b), .s0 (.eq a b), .s0 (.lt b a)] :=
    viArithValid (Δ := [.s0 (.lt a b), .s0 (.eq a b), .s0 (.lt b a)]) [.lt a b, .eq a b, .lt b a]
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> rfl)
      (fun ρ L' => by
        dsimp only [satArithAtom]
        rcases Nat.lt_trichotomy (a.evalLen ρ L') (b.evalLen ρ L') with h | h | h
        · exact ⟨_, List.mem_cons_self, decide_eq_true h⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true h⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            decide_eq_true h⟩)
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hBot : ViProof i L (.s0 (.lt b a) :: Γ) (.s0 (.eq a b) :: .s0 (.lt a b) :: Δ) :=
    viArithBot2 (.lt a (.add b .one)) (.lt b a) rfl rfl
      (fun ρ L' hlt hgt => by dsimp only [satArithAtomP, NumTerm.evalLen] at hlt hgt; omega)
      (List.mem_cons_of_mem _ hltMem) List.mem_cons_self
  have hL1 : ViProof i L Γ (.s0 (.lt b a) :: .s0 (.eq a b) :: .s0 (.lt a b) :: Δ) :=
    viStruct (fun _ h => h)
      (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      h1
  have hCutB : ViProof i L Γ (.s0 (.eq a b) :: .s0 (.lt a b) :: Δ) :=
    .cut (.s0 (.lt b a)) (by simp [IsSigmaOrPiB]) hL1 hBot
  have hCutEq : ViProof i L Γ (.s0 (.lt a b) :: Δ) :=
    .cut (.s0 (.eq a b)) (by simp [IsSigmaOrPiB]) hCutB (viStructR (by viMem) hEq)
  exact .cut (.s0 (.lt a b)) (by simp [IsSigmaOrPiB]) hCutEq hLt

private theorem numTerm_substNum_unused (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, numHasNumVar x t = false → t.substNum x s = t
  | .var u, h => by
      simp only [numHasNumVar, beq_eq_false_iff_ne] at h
      simp [NumTerm.substNum, h]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused x s a h.1, numTerm_substNum_unused x s b h.2]
  | .mul a b, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused x s a h.1, numTerm_substNum_unused x s b h.2]

private theorem soHasFreeNum_le_maxNumVar :
    ∀ (φ : SOFormula) (y : Nat), soHasFreeNum y φ = true → y ≤ φ.maxNumVar
  | .s0 φ, y, h => b0HasFreeNum_le_maxVar φ y h
  | .neg φ, y, h => soHasFreeNum_le_maxNumVar φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h | .imp φ ψ, y, h => by
      simp only [soHasFreeNum, Bool.or_eq_true] at h
      dsimp only [SOFormula.maxNumVar]
      rcases h with h | h
      · exact Nat.le_trans (soHasFreeNum_le_maxNumVar φ y h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (soHasFreeNum_le_maxNumVar ψ y h) (Nat.le_max_right _ _)
  | .bAll _ b φ, y, h | .bEx _ b φ, y, h => by
      simp only [soHasFreeNum, Bool.or_eq_true, Bool.and_eq_true] at h
      dsimp only [SOFormula.maxNumVar]
      rcases h with h | ⟨_, h⟩
      · exact Nat.le_trans (numHasNumVar_le_maxVar b y h) (by omega)
      · exact Nat.le_trans (soHasFreeNum_le_maxNumVar φ y h) (by omega)
  | .exStr _ t φ, y, h | .allStr _ t φ, y, h => by
      simp only [soHasFreeNum, Bool.or_eq_true] at h
      dsimp only [SOFormula.maxNumVar]
      rcases h with h | h
      · exact Nat.le_trans (numHasNumVar_le_maxVar t y h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (soHasFreeNum_le_maxNumVar φ y h) (Nat.le_max_right _ _)

/-- Substituting an unused free numeric variable preserves canonical `Σ^B_0` representation. -/
theorem toSOCanonB0_substNum_unused (φ : SigmaB0Form) (x : Nat) (s : NumTerm)
    (envN envS : Nat → Option Nat) (hx : b0HasFreeNum x φ = false) :
    toSOCanonB0 envN envS (φ.substNum x s) = toSOCanonB0 envN envS φ := by
  dsimp only [SigmaB0Form.substNum]
  let nextN := max φ.maxVar s.maxVar + 1
  let eN : Nat → Option Nat := fun u => if u < nextN then envN u else none
  have hf : toSOCanonB0 eN envS (SigmaB0Form.freshen id nextN φ).1 = toSOCanonB0 eN envS φ :=
    toSOCanonB0_freshen φ id nextN eN eN envS (fun y hy => by dsimp [nextN]; omega)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun y k hy => by by_cases hlt : y < nextN; exact hlt; simp [eN, hlt] at hy)
  have hxfree : b0HasFreeNum x (SigmaB0Form.freshen id nextN φ).1 = false := by
    cases hfx : b0HasFreeNum x (SigmaB0Form.freshen id nextN φ).1
    · rfl
    · obtain ⟨u, _, heq, hu⟩ := b0HasFreeNum_freshen φ id nextN x
        (fun u hu => by dsimp [nextN]; omega) hfx
      dsimp only [id] at heq; subst heq; rw [hx] at hu; cases hu
  have hcb : toSOCanonB0 envN envS φ = toSOCanonB0 eN envS φ :=
    toSOCanonB0_congr_free φ envN eN envS fun y hy => by
      have hlt : y < nextN := Nat.lt_of_le_of_lt (b0HasFreeNum_le_maxVar φ y hy) (by dsimp [nextN]; omega)
      simp [eN, hlt]
  have hf2 : toSOCanonB0 envN envS (SigmaB0Form.freshen id nextN φ).1 =
      toSOCanonB0 eN envS (SigmaB0Form.freshen id nextN φ).1 :=
    toSOCanonB0_congr_free _ envN eN envS fun y hy => by
      obtain ⟨u, hle, _, _⟩ := b0HasFreeNum_freshen φ id nextN y
        (fun u hu => by dsimp [nextN]; omega) hy
      have hlt : y < nextN := by
        obtain ⟨u', hle', heq', _⟩ := b0HasFreeNum_freshen φ id nextN y
          (fun u hu => by dsimp [nextN]; omega) hy
        dsimp only [id] at heq'; subst heq'; dsimp [nextN]; omega
      simp [eN, hlt]
  rw [toSOCanonB0_substNumRaw_unused _ x s envN envS hxfree, hf2, hf, ← hcb]

private theorem toSOCanonSO_substNumRaw_unused :
    ∀ (φ : SOFormula) (x : Nat) (s : NumTerm) (envN envS : Nat → Option Nat),
      soHasFreeNum x φ = false →
      toSOCanonSO envN envS (φ.substNumRaw x s) = toSOCanonSO envN envS φ
  | .s0 φ, x, s, envN, envS, h => by
      dsimp only [SOFormula.substNumRaw, toSOCanonSO]
      exact congrArg SOCanon.s0 (toSOCanonB0_substNum_unused φ x s envN envS h)
  | .neg φ, x, s, envN, envS, h =>
      congrArg SOCanon.neg (toSOCanonSO_substNumRaw_unused φ x s envN envS h)
  | .and φ ψ, x, s, envN, envS, h
  | .or φ ψ, x, s, envN, envS, h
  | .imp φ ψ, x, s, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.substNumRaw, toSOCanonSO]
      rw [toSOCanonSO_substNumRaw_unused φ x s envN envS h.1,
        toSOCanonSO_substNumRaw_unused ψ x s envN envS h.2]
  | .bAll y b φ, x, s, envN, envS, h | .bEx y b φ, x, s, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      dsimp only [SOFormula.substNumRaw]
      rw [numTerm_substNum_unused x s b h.1]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ↓reduceIte, toSOCanonSO]
        rcases h.2 with hyx' | hf
        · exact absurd hyx' hyx
        · rw [toSOCanonSO_substNumRaw_unused φ x s (pushDBEnv y envN) envS hf]
  | .exStr W t φ, x, s, envN, envS, h | .allStr W t φ, x, s, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.substNumRaw, toSOCanonSO]
      rw [numTerm_substNum_unused x s t h.1,
        toSOCanonSO_substNumRaw_unused φ x s envN (pushDBEnv W envS) h.2]

private theorem soHasFreeStr_le_maxStrVar :
    ∀ (φ : SOFormula) (X : Nat), soHasFreeStr X φ = true → X ≤ φ.maxStrVar
  | .s0 φ, X, h => b0HasStrVar_le_max φ X h
  | .neg φ, X, h => soHasFreeStr_le_maxStrVar φ X h
  | .and φ ψ, X, h | .or φ ψ, X, h | .imp φ ψ, X, h => by
      simp only [soHasFreeStr, Bool.or_eq_true] at h
      dsimp only [SOFormula.maxStrVar]
      exact h.elim (fun h1 => Nat.le_trans (soHasFreeStr_le_maxStrVar φ X h1) (Nat.le_max_left _ _))
        (fun h2 => Nat.le_trans (soHasFreeStr_le_maxStrVar ψ X h2) (Nat.le_max_right _ _))
  | .bAll _ b φ, X, h | .bEx _ b φ, X, h => by
      simp only [soHasFreeStr, Bool.or_eq_true] at h
      dsimp only [SOFormula.maxStrVar]
      exact h.elim (fun h1 => Nat.le_trans (numHasStrVar_le_max b X h1) (Nat.le_max_left _ _))
        (fun h2 => Nat.le_trans (soHasFreeStr_le_maxStrVar φ X h2) (Nat.le_max_right _ _))
  | .exStr _ t φ, X, h | .allStr _ t φ, X, h => by
      simp only [soHasFreeStr, Bool.or_eq_true, Bool.and_eq_true] at h
      dsimp only [SOFormula.maxStrVar]
      rcases h with h1 | ⟨_, h2⟩
      · exact Nat.le_trans (numHasStrVar_le_max t X h1) (by omega)
      · exact Nat.le_trans (soHasFreeStr_le_maxStrVar φ X h2) (by omega)

/-- Substituting an unused free numeric variable preserves canonical `SOFormula` representation. -/
theorem toSOCanonSO_substNum_unused :
    ∀ (φ : SOFormula) (x : Nat) (s : NumTerm) (envN envS : Nat → Option Nat),
      soHasFreeNum x φ = false →
      toSOCanonSO envN envS (φ.substNum x s) = toSOCanonSO envN envS φ
  | .s0 φ, x, s, envN, envS, h => by
      dsimp only [SOFormula.substNum, toSOCanonSO]
      exact congrArg SOCanon.s0 (toSOCanonB0_substNum_unused φ x s envN envS h)
  | .neg φ, x, s, envN, envS, h =>
      congrArg SOCanon.neg (toSOCanonSO_substNum_unused φ x s envN envS h)
  | .and φ ψ, x, s, envN, envS, h
  | .or φ ψ, x, s, envN, envS, h
  | .imp φ ψ, x, s, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.substNum, toSOCanonSO]
      rw [toSOCanonSO_substNum_unused φ x s envN envS h.1,
        toSOCanonSO_substNum_unused ψ x s envN envS h.2]
  | .bAll y b φ, x, s, envN, envS, h | .bEx y b φ, x, s, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      dsimp only [SOFormula.substNum]
      rw [numTerm_substNum_unused x s b h.1]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ↓reduceIte]
        have hf : soHasFreeNum x φ = false := h.2.resolve_left hyx
        by_cases hys : y ≤ s.maxVar
        · simp only [hys, ↓reduceIte, toSOCanonSO]
          congr 1
          let nextN := max φ.maxNumVar (max x (max y s.maxVar)) + 1
          let nextS := max φ.maxStrVar (numTermMaxStrVar s) + 1
          let p := φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS
          have hxf : soHasFreeNum x p.1 = false := by
            cases hfx : soHasFreeNum x p.1
            · rfl
            · obtain ⟨u, _, heq, hu⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id
                (nextN + 1) nextS x (fun u hu => by
                  by_cases huy : u = y
                  · subst huy; simp [updateEnv_same]
                  · simp only [updateEnv_ne _ _ huy, id]; dsimp [nextN]; omega) hfx
              by_cases huy : u = y
              · subst huy; simp only [updateEnv_same] at heq; dsimp [nextN] at heq; omega
              · simp only [updateEnv_ne _ _ huy, id] at heq; subst heq; rw [hf] at hu; cases hu
          rw [toSOCanonSO_substNumRaw_unused p.1 x s (pushDBEnv nextN envN) envS hxf]
          let eN : Nat → Option Nat := fun u => if u < nextN then envN u else none
          let eS : Nat → Option Nat := fun U => if U < nextS then envS U else none
          have hcongr1 : toSOCanonSO (pushDBEnv nextN envN) envS p.1 =
              toSOCanonSO (pushDBEnv nextN eN) eS p.1 :=
            toSOCanonSO_congr_free p.1 _ _ _ _
              (fun u hu => by
                by_cases hun : u = nextN
                · subst hun; simp [pushDBEnv]
                · have hlt : u < nextN := by
                    obtain ⟨v, hle, heq, _⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id
                      (nextN + 1) nextS u (fun v hv => by
                        by_cases hvy : v = y
                        · subst hvy; simp [updateEnv_same]
                        · simp only [updateEnv_ne _ _ hvy, id]; dsimp [nextN]; omega) hu
                    by_cases hvy : v = y
                    · subst hvy; simp only [updateEnv_same] at heq; exact absurd heq.symm hun
                    · simp only [updateEnv_ne _ _ hvy, id] at heq; subst heq; dsimp [nextN]; omega
                  simp [pushDBEnv, hun, eN, hlt])
              (fun U hU => by
                obtain ⟨V, _, heq, _⟩ := soHasFreeStr_freshen φ (updateEnv id y nextN) id
                  (nextN + 1) nextS U (fun V hV => by dsimp [id, nextS]; omega) hU
                dsimp only [id] at heq; subst heq
                have hlt : V < nextS := by dsimp [nextS]; omega
                simp [eS, hlt])
          have hfreshen : toSOCanonSO (pushDBEnv nextN eN) eS p.1 =
              toSOCanonSO (pushDBEnv y eN) eS φ :=
            toSOCanonSO_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
              (pushDBEnv nextN eN) (pushDBEnv y eN) eS eS
              (fun u hu => by
                by_cases huy : u = y
                · subst huy; simp [updateEnv_same]
                · simp only [updateEnv_ne _ _ huy, id]; dsimp [nextN]; omega)
              (fun u hu => by
                by_cases huy : u = y
                · subst huy; simp [updateEnv_same, pushDBEnv]
                · have hun : u ≠ nextN := by dsimp [nextN]; omega
                  simp [updateEnv_ne _ _ huy, id, pushDBEnv, hun, huy])
              (fun u k hu => by
                by_cases hun : u = nextN
                · subst hun; omega
                · simp only [pushDBEnv, hun, ↓reduceIte, Option.map_eq_some_iff] at hu
                  rcases hu with ⟨k₀, hku, _⟩
                  by_cases hlt : u < nextN
                  · omega
                  · simp [eN, hlt] at hku)
              (fun U hU => by dsimp [id, nextS]; omega)
              (fun _ _ => ⟨rfl, fun _ => rfl⟩)
              (fun U k hU => by by_cases hlt : U < nextS; exact hlt; simp [eS, hlt] at hU)
          have hcongr2 : toSOCanonSO (pushDBEnv y eN) eS φ = toSOCanonSO (pushDBEnv y envN) envS φ :=
            toSOCanonSO_congr_free φ _ _ _ _
              (fun u hu => by
                by_cases huy : u = y
                · subst huy; simp [pushDBEnv]
                · have hlt : u < nextN :=
                    Nat.lt_of_le_of_lt (soHasFreeNum_le_maxNumVar φ u hu) (by dsimp [nextN]; omega)
                  simp [pushDBEnv, huy, eN, hlt])
              (fun U hU => by
                have hlt : U < nextS :=
                  Nat.lt_of_le_of_lt (soHasFreeStr_le_maxStrVar φ U hU) (by dsimp [nextS]; omega)
                simp [eS, hlt])
          rw [hcongr1, hfreshen, hcongr2]
        · simp only [hys, ↓reduceIte, toSOCanonSO]
          rw [toSOCanonSO_substNum_unused φ x s (pushDBEnv y envN) envS hf]
  | .exStr W t φ, x, s, envN, envS, h | .allStr W t φ, x, s, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.substNum]
      rw [numTerm_substNum_unused x s t h.1]
      by_cases hsW : s.hasStrVar W
      · simp only [hsW, ↓reduceIte, toSOCanonSO]
        congr 1
        let nextN := max φ.maxNumVar (max x s.maxVar) + 1
        let nextS := max φ.maxStrVar (max W (numTermMaxStrVar s)) + 1
        let p := φ.freshen id (updateEnv id W nextS) nextN (nextS + 1)
        have hxf : soHasFreeNum x p.1 = false := by
          cases hfx : soHasFreeNum x p.1
          · rfl
          · obtain ⟨u, _, heq, hu⟩ := soHasFreeNum_freshen φ id (updateEnv id W nextS)
              nextN (nextS + 1) x (fun u hu => by dsimp [id, nextN]; omega) hfx
            dsimp only [id] at heq; subst heq; rw [h.2] at hu; cases hu
        rw [toSOCanonSO_substNumRaw_unused p.1 x s envN (pushDBEnv nextS envS) hxf]
        let eN : Nat → Option Nat := fun u => if u < nextN then envN u else none
        let eS : Nat → Option Nat := fun U => if U < nextS then envS U else none
        have hcongr1 : toSOCanonSO envN (pushDBEnv nextS envS) p.1 =
            toSOCanonSO eN (pushDBEnv nextS eS) p.1 :=
          toSOCanonSO_congr_free p.1 _ _ _ _
            (fun u hu => by
              obtain ⟨v, _, heq, _⟩ := soHasFreeNum_freshen φ id (updateEnv id W nextS)
                nextN (nextS + 1) u (fun v hv => by dsimp [id, nextN]; omega) hu
              dsimp only [id] at heq; subst heq
              have hlt : v < nextN := by dsimp [nextN]; omega
              simp [eN, hlt])
            (fun U hU => by
              by_cases hUn : U = nextS
              · subst hUn; simp [pushDBEnv]
              · have hlt : U < nextS := by
                  obtain ⟨V, _, heq, _⟩ := soHasFreeStr_freshen φ id (updateEnv id W nextS)
                    nextN (nextS + 1) U (fun V hV => by
                      by_cases hVW : V = W
                      · subst hVW; simp [updateEnv_same]
                      · simp only [updateEnv_ne _ _ hVW, id]; dsimp [nextS]; omega) hU
                  by_cases hVW : V = W
                  · subst hVW; simp only [updateEnv_same] at heq; exact absurd heq.symm hUn
                  · simp only [updateEnv_ne _ _ hVW, id] at heq; subst heq; dsimp [nextS]; omega
                simp [pushDBEnv, hUn, eS, hlt])
        have hfreshen : toSOCanonSO eN (pushDBEnv nextS eS) p.1 =
            toSOCanonSO eN (pushDBEnv W eS) φ :=
          toSOCanonSO_freshen φ id (updateEnv id W nextS) nextN (nextS + 1)
            eN eN (pushDBEnv nextS eS) (pushDBEnv W eS)
            (fun u hu => by dsimp [id, nextN]; omega)
            (fun _ _ => ⟨rfl, fun _ => rfl⟩)
            (fun u k hu => by by_cases hlt : u < nextN; exact hlt; simp [eN, hlt] at hu)
            (fun U hU => by
              by_cases hUW : U = W
              · subst hUW; simp [updateEnv_same]
              · simp only [updateEnv_ne _ _ hUW, id]; dsimp [nextS]; omega)
            (fun U hU => by
              by_cases hUW : U = W
              · subst hUW; simp [updateEnv_same, pushDBEnv]
              · have hUn : U ≠ nextS := by dsimp [nextS]; omega
                simp [updateEnv_ne _ _ hUW, id, pushDBEnv, hUn, hUW])
            (fun U k hU => by
              by_cases hUn : U = nextS
              · subst hUn; omega
              · simp only [pushDBEnv, hUn, ↓reduceIte, Option.map_eq_some_iff] at hU
                rcases hU with ⟨k₀, hkU, _⟩
                by_cases hlt : U < nextS
                · omega
                · simp [eS, hlt] at hkU)
        have hcongr2 : toSOCanonSO eN (pushDBEnv W eS) φ = toSOCanonSO envN (pushDBEnv W envS) φ :=
          toSOCanonSO_congr_free φ _ _ _ _
            (fun u hu => by
              have hlt : u < nextN :=
                Nat.lt_of_le_of_lt (soHasFreeNum_le_maxNumVar φ u hu) (by dsimp [nextN]; omega)
              simp [eN, hlt])
            (fun U hU => by
              by_cases hUW : U = W
              · subst hUW; simp [pushDBEnv]
              · have hlt : U < nextS :=
                  Nat.lt_of_le_of_lt (soHasFreeStr_le_maxStrVar φ U hU) (by dsimp [nextS]; omega)
                simp [pushDBEnv, hUW, eS, hlt])
        rw [hcongr1, hfreshen, hcongr2]
      · simp only [Bool.eq_false_iff.mpr hsW, Bool.false_eq_true, ↓reduceIte, toSOCanonSO]
        rw [toSOCanonSO_substNum_unused φ x s envN (pushDBEnv W envS) h.2]

/-- Sequent equivalence pair for substituting an unused free numeric variable. -/
def vi_substNum_unused_pair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (x : Nat) (s : NumTerm) (φ : SOFormula)
    (hrank : IsSigmaOrPiB (max 1 i) φ = true) (hunused : soHasFreeNum x φ = false) :
    ViProof i L (φ.substNum x s :: Γ₀) [φ] ×
    ViProof i L (φ :: Γ₀) [φ.substNum x s] :=
  have hcan : toSOCanonSO (fun _ => none) (fun _ => none) (φ.substNum x s) =
      toSOCanonSO (fun _ => none) (fun _ => none) φ :=
    toSOCanonSO_substNum_unused φ x s (fun _ => none) (fun _ => none) hunused
  have hrankS : IsSigmaOrPiB (max 1 i) (φ.substNum x s) = true := by simpa using hrank
  ⟨viStruct (by viMem) (by viMem) (viOfSOCanon (φ.substNum x s) φ hrankS hcan),
   viStruct (by viMem) (by viMem) (viOfSOCanon φ (φ.substNum x s) hrank hcan.symm)⟩

private def canonSubstNum (x z : Nat) : SOCanonNum → SOCanonNum
  | .nfvar u => if u = x then .nfvar z else .nfvar u
  | .nbvar k => .nbvar k
  | .zero => .zero
  | .one => .one
  | .sfvar X => .sfvar X
  | .sbvar k => .sbvar k
  | .add a b => .add (canonSubstNum x z a) (canonSubstNum x z b)
  | .mul a b => .mul (canonSubstNum x z a) (canonSubstNum x z b)

private def canonSubstB0 (x z : Nat) : SOCanonB0 → SOCanonB0
  | .eq a b => .eq (canonSubstNum x z a) (canonSubstNum x z b)
  | .le a b => .le (canonSubstNum x z a) (canonSubstNum x z b)
  | .lt a b => .lt (canonSubstNum x z a) (canonSubstNum x z b)
  | .mem t k r => .mem (canonSubstNum x z t) k r
  | .const b => .const b
  | .neg φ => .neg (canonSubstB0 x z φ)
  | .and φ ψ => .and (canonSubstB0 x z φ) (canonSubstB0 x z ψ)
  | .or φ ψ => .or (canonSubstB0 x z φ) (canonSubstB0 x z ψ)
  | .bAll b φ => .bAll (canonSubstNum x z b) (canonSubstB0 x z φ)
  | .bEx b φ => .bEx (canonSubstNum x z b) (canonSubstB0 x z φ)

private def canonSubst (x z : Nat) : SOCanon → SOCanon
  | .s0 φ => .s0 (canonSubstB0 x z φ)
  | .neg φ => .neg (canonSubst x z φ)
  | .and φ ψ => .and (canonSubst x z φ) (canonSubst x z ψ)
  | .or φ ψ => .or (canonSubst x z φ) (canonSubst x z ψ)
  | .imp φ ψ => .imp (canonSubst x z φ) (canonSubst x z ψ)
  | .bAll b φ => .bAll (canonSubstNum x z b) (canonSubst x z φ)
  | .bEx b φ => .bEx (canonSubstNum x z b) (canonSubst x z φ)
  | .exStr t φ => .exStr (canonSubstNum x z t) (canonSubst x z φ)
  | .allStr t φ => .allStr (canonSubstNum x z t) (canonSubst x z φ)

private theorem canonSubstNum_self_of_bound (x z : Nat) :
    ∀ (t : NumTerm) (envN envS : Nat → Option Nat), (∃ k, envN x = some k) →
      canonSubstNum x z (toSOCanonNum envN envS t) = toSOCanonNum envN envS t
  | .var u, envN, envS, ⟨k, hx⟩ => by
      dsimp only [toSOCanonNum]
      by_cases hux : u = x
      · subst hux; rw [hx]; rfl
      · cases envN u <;> simp [canonSubstNum, hux]
  | .zero, _, _, _ | .one, _, _, _ => rfl
  | .len X, _, envS, _ => by dsimp only [toSOCanonNum]; cases envS X <;> rfl
  | .add a b, envN, envS, h | .mul a b, envN, envS, h => by
      dsimp only [toSOCanonNum, canonSubstNum]
      rw [canonSubstNum_self_of_bound x z a envN envS h,
        canonSubstNum_self_of_bound x z b envN envS h]

private theorem canonSubstB0_self_of_bound (x z : Nat) :
    ∀ (φ : SigmaB0Form) (envN envS : Nat → Option Nat), (∃ k, envN x = some k) →
      canonSubstB0 x z (toSOCanonB0 envN envS φ) = toSOCanonB0 envN envS φ
  | .eq a b, envN, envS, h | .le a b, envN, envS, h | .lt a b, envN, envS, h => by
      dsimp only [toSOCanonB0, canonSubstB0]
      rw [canonSubstNum_self_of_bound x z a envN envS h,
        canonSubstNum_self_of_bound x z b envN envS h]
  | .mem t X, envN, envS, h => by
      dsimp only [toSOCanonB0]
      cases envS X <;> simp only [canonSubstB0, canonSubstNum_self_of_bound x z t envN envS h]
  | .const _, _, _, _ => rfl
  | .neg φ, envN, envS, h => congrArg SOCanonB0.neg (canonSubstB0_self_of_bound x z φ envN envS h)
  | .and φ ψ, envN, envS, h | .or φ ψ, envN, envS, h => by
      dsimp only [toSOCanonB0, canonSubstB0]
      rw [canonSubstB0_self_of_bound x z φ envN envS h, canonSubstB0_self_of_bound x z ψ envN envS h]
  | .bAll y b φ, envN, envS, ⟨k, hx⟩ | .bEx y b φ, envN, envS, ⟨k, hx⟩ => by
      dsimp only [toSOCanonB0, canonSubstB0]
      rw [canonSubstNum_self_of_bound x z b envN envS ⟨k, hx⟩]
      congr 1
      refine canonSubstB0_self_of_bound x z φ (pushDBEnv y envN) envS ?_
      by_cases hyx : y = x
      · exact ⟨0, by simp [pushDBEnv, hyx]⟩
      · exact ⟨k + 1, by simp [pushDBEnv, Ne.symm hyx, hx]⟩

private theorem canonSubst_self_of_bound (x z : Nat) :
    ∀ (φ : SOFormula) (envN envS : Nat → Option Nat), (∃ k, envN x = some k) →
      canonSubst x z (toSOCanonSO envN envS φ) = toSOCanonSO envN envS φ
  | .s0 φ, envN, envS, h => congrArg SOCanon.s0 (canonSubstB0_self_of_bound x z φ envN envS h)
  | .neg φ, envN, envS, h => congrArg SOCanon.neg (canonSubst_self_of_bound x z φ envN envS h)
  | .and φ ψ, envN, envS, h | .or φ ψ, envN, envS, h | .imp φ ψ, envN, envS, h => by
      dsimp only [toSOCanonSO, canonSubst]
      rw [canonSubst_self_of_bound x z φ envN envS h, canonSubst_self_of_bound x z ψ envN envS h]
  | .bAll y b φ, envN, envS, ⟨k, hx⟩ | .bEx y b φ, envN, envS, ⟨k, hx⟩ => by
      dsimp only [toSOCanonSO, canonSubst]
      rw [canonSubstNum_self_of_bound x z b envN envS ⟨k, hx⟩]
      congr 1
      refine canonSubst_self_of_bound x z φ (pushDBEnv y envN) envS ?_
      by_cases hyx : y = x
      · exact ⟨0, by simp [pushDBEnv, hyx]⟩
      · exact ⟨k + 1, by simp [pushDBEnv, Ne.symm hyx, hx]⟩
  | .exStr W t φ, envN, envS, h | .allStr W t φ, envN, envS, h => by
      dsimp only [toSOCanonSO, canonSubst]
      rw [canonSubstNum_self_of_bound x z t envN envS h,
        canonSubst_self_of_bound x z φ envN (pushDBEnv W envS) h]

private theorem toSOCanonNum_substNum_var_canon (x z : Nat) :
    ∀ (t : NumTerm) (envN envS : Nat → Option Nat), envN x = none → envN z = none →
      toSOCanonNum envN envS (t.substNum x (.var z)) = canonSubstNum x z (toSOCanonNum envN envS t)
  | .var u, envN, envS, hx, hz => by
      dsimp only [NumTerm.substNum]
      by_cases hux : u = x
      · subst hux; simp [toSOCanonNum, canonSubstNum, hx, hz]
      · simp only [hux, ↓reduceIte, toSOCanonNum]
        cases envN u <;> simp [canonSubstNum, hux]
  | .zero, _, _, _, _ | .one, _, _, _, _ => rfl
  | .len X, _, envS, _, _ => by dsimp only [NumTerm.substNum, toSOCanonNum]; cases envS X <;> rfl
  | .add a b, envN, envS, hx, hz | .mul a b, envN, envS, hx, hz => by
      dsimp only [NumTerm.substNum, toSOCanonNum, canonSubstNum]
      rw [toSOCanonNum_substNum_var_canon x z a envN envS hx hz,
        toSOCanonNum_substNum_var_canon x z b envN envS hx hz]

private theorem toSOCanonB0_substNumRaw_var_canon (x z : Nat) :
    ∀ (φ : SigmaB0Form) (envN envS : Nat → Option Nat),
      φ.boundVarsGe (max x z + 1) → envN x = none → envN z = none →
      toSOCanonB0 envN envS (φ.substNumRaw x (.var z)) = canonSubstB0 x z (toSOCanonB0 envN envS φ)
  | .eq a b, envN, envS, _, hx, hz
  | .le a b, envN, envS, _, hx, hz
  | .lt a b, envN, envS, _, hx, hz => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, canonSubstB0]
      rw [toSOCanonNum_substNum_var_canon x z a envN envS hx hz,
        toSOCanonNum_substNum_var_canon x z b envN envS hx hz]
  | .mem t X, envN, envS, _, hx, hz => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      cases envS X <;> simp only [canonSubstB0, toSOCanonNum_substNum_var_canon x z t envN envS hx hz]
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, envN, envS, hb, hx, hz =>
      congrArg SOCanonB0.neg (toSOCanonB0_substNumRaw_var_canon x z φ envN envS hb hx hz)
  | .and φ ψ, envN, envS, ⟨h1, h2⟩, hx, hz
  | .or φ ψ, envN, envS, ⟨h1, h2⟩, hx, hz => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, canonSubstB0]
      rw [toSOCanonB0_substNumRaw_var_canon x z φ envN envS h1 hx hz,
        toSOCanonB0_substNumRaw_var_canon x z ψ envN envS h2 hx hz]
  | .bAll y b φ, envN, envS, ⟨hy, hφ⟩, hx, hz
  | .bEx y b φ, envN, envS, ⟨hy, hφ⟩, hx, hz => by
      have hyx : y ≠ x := by omega
      have hyz : y ≠ z := by omega
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, canonSubstB0]
      rw [toSOCanonNum_substNum_var_canon x z b envN envS hx hz]
      simp only [hyx, ↓reduceIte, toSOCanonB0]
      congr 1
      exact toSOCanonB0_substNumRaw_var_canon x z φ (pushDBEnv y envN) envS hφ
        (by simp [pushDBEnv, Ne.symm hyx, hx]) (by simp [pushDBEnv, Ne.symm hyz, hz])

private theorem b0BoundVarsGe_mono {n₁ n₂ : Nat} (hn : n₁ ≤ n₂) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe n₂ → φ.boundVarsGe n₁
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => b0BoundVarsGe_mono hn φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ =>
      ⟨b0BoundVarsGe_mono hn φ h1, b0BoundVarsGe_mono hn ψ h2⟩
  | .bAll _ _ φ, ⟨hy, hφ⟩ | .bEx _ _ φ, ⟨hy, hφ⟩ =>
      ⟨Nat.le_trans hn hy, b0BoundVarsGe_mono hn φ hφ⟩

private theorem soBoundsGe_mono' {n₁ n₂ s₁ s₂ : Nat} (hn : n₁ ≤ n₂) (hs : s₁ ≤ s₂) :
    ∀ φ : SOFormula, φ.boundsGe n₂ s₂ → φ.boundsGe n₁ s₁
  | .s0 φ, h => b0BoundVarsGe_mono hn φ h
  | .neg φ, h => soBoundsGe_mono' hn hs φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ =>
      ⟨soBoundsGe_mono' hn hs φ h1, soBoundsGe_mono' hn hs ψ h2⟩
  | .bAll _ _ φ, ⟨hx, hφ⟩ | .bEx _ _ φ, ⟨hx, hφ⟩ =>
      ⟨Nat.le_trans hn hx, soBoundsGe_mono' hn hs φ hφ⟩
  | .exStr _ _ φ, ⟨hX, hφ⟩ | .allStr _ _ φ, ⟨hX, hφ⟩ =>
      ⟨Nat.le_trans hs hX, soBoundsGe_mono' hn hs φ hφ⟩

private theorem canonSubstNum_unused (x z : Nat) :
    ∀ (t : NumTerm) (envN envS : Nat → Option Nat),
      (envN x ≠ none ∨ numHasNumVar x t = false) →
      canonSubstNum x z (toSOCanonNum envN envS t) = toSOCanonNum envN envS t
  | .var u, envN, _, h => by
      dsimp only [toSOCanonNum]
      by_cases hux : u = x
      · subst hux
        cases hx : envN u with
        | none =>
            rcases h with hne | hf
            · exact absurd hx hne
            · simp [numHasNumVar] at hf
        | some k => rfl
      · cases envN u <;> simp [canonSubstNum, hux]
  | .zero, _, _, _ | .one, _, _, _ => rfl
  | .len X, _, envS, _ => by dsimp only [toSOCanonNum]; cases envS X <;> rfl
  | .add a b, envN, envS, h | .mul a b, envN, envS, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      dsimp only [toSOCanonNum, canonSubstNum]
      rw [canonSubstNum_unused x z a envN envS (h.imp id And.left),
        canonSubstNum_unused x z b envN envS (h.imp id And.right)]

private theorem canonSubstB0_unused (x z : Nat) :
    ∀ (φ : SigmaB0Form) (envN envS : Nat → Option Nat),
      (envN x ≠ none ∨ b0HasFreeNum x φ = false) →
      canonSubstB0 x z (toSOCanonB0 envN envS φ) = toSOCanonB0 envN envS φ
  | .eq a b, envN, envS, h | .le a b, envN, envS, h | .lt a b, envN, envS, h => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [toSOCanonB0, canonSubstB0]
      rw [canonSubstNum_unused x z a envN envS (h.imp id And.left),
        canonSubstNum_unused x z b envN envS (h.imp id And.right)]
  | .mem t X, envN, envS, h => by
      dsimp only [b0HasFreeNum] at h
      dsimp only [toSOCanonB0]
      cases envS X <;> simp only [canonSubstB0, canonSubstNum_unused x z t envN envS h]
  | .const _, _, _, _ => rfl
  | .neg φ, envN, envS, h => congrArg SOCanonB0.neg (canonSubstB0_unused x z φ envN envS h)
  | .and φ ψ, envN, envS, h | .or φ ψ, envN, envS, h => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [toSOCanonB0, canonSubstB0]
      rw [canonSubstB0_unused x z φ envN envS (h.imp id And.left),
        canonSubstB0_unused x z ψ envN envS (h.imp id And.right)]
  | .bAll y b φ, envN, envS, h | .bEx y b φ, envN, envS, h => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      dsimp only [toSOCanonB0, canonSubstB0]
      rw [canonSubstNum_unused x z b envN envS (h.imp id And.left)]
      congr 1
      refine canonSubstB0_unused x z φ (pushDBEnv y envN) envS ?_
      by_cases hyx : y = x
      · left; simp [pushDBEnv, hyx]
      · rcases h with hne | ⟨_, hb⟩
        · left; simp [pushDBEnv, Ne.symm hyx, hne]
        · exact Or.inr (hb.resolve_left hyx)

private theorem canonSubst_unused (x z : Nat) :
    ∀ (φ : SOFormula) (envN envS : Nat → Option Nat),
      (envN x ≠ none ∨ soHasFreeNum x φ = false) →
      canonSubst x z (toSOCanonSO envN envS φ) = toSOCanonSO envN envS φ
  | .s0 φ, envN, envS, h => congrArg SOCanon.s0 (canonSubstB0_unused x z φ envN envS h)
  | .neg φ, envN, envS, h => congrArg SOCanon.neg (canonSubst_unused x z φ envN envS h)
  | .and φ ψ, envN, envS, h | .or φ ψ, envN, envS, h | .imp φ ψ, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [toSOCanonSO, canonSubst]
      rw [canonSubst_unused x z φ envN envS (h.imp id And.left),
        canonSubst_unused x z ψ envN envS (h.imp id And.right)]
  | .bAll y b φ, envN, envS, h | .bEx y b φ, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      dsimp only [toSOCanonSO, canonSubst]
      rw [canonSubstNum_unused x z b envN envS (h.imp id And.left)]
      congr 1
      refine canonSubst_unused x z φ (pushDBEnv y envN) envS ?_
      by_cases hyx : y = x
      · left; simp [pushDBEnv, hyx]
      · rcases h with hne | ⟨_, hb⟩
        · left; simp [pushDBEnv, Ne.symm hyx, hne]
        · exact Or.inr (hb.resolve_left hyx)
  | .exStr W t φ, envN, envS, h | .allStr W t φ, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [toSOCanonSO, canonSubst]
      rw [canonSubstNum_unused x z t envN envS (h.imp id And.left),
        canonSubst_unused x z φ envN (pushDBEnv W envS) (h.imp id And.right)]

private theorem numHasNumVar_substNum_var' (x z : Nat) :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y (t.substNum x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ numHasNumVar y t = true)
  | .var u, y, hy => by
      dsimp only [NumTerm.substNum] at hy
      by_cases hux : u = x
      · subst hux; simp only [↓reduceIte, numHasNumVar, beq_iff_eq] at hy; exact Or.inl hy.symm
      · simp only [hux, ↓reduceIte, numHasNumVar, beq_iff_eq] at hy
        subst hy; exact Or.inr ⟨fun h => hux h, by simp [numHasNumVar]⟩
  | .zero, _, hy | .one, _, hy | .len _, _, hy => by simp [NumTerm.substNum, numHasNumVar] at hy
  | .add a b, y, hy | .mul a b, y, hy => by
      simp only [NumTerm.substNum, numHasNumVar, Bool.or_eq_true] at hy
      rcases hy with ha | hb
      · rcases numHasNumVar_substNum_var' x z a y ha with rfl | ⟨hne, ha'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [numHasNumVar, ha']⟩
      · rcases numHasNumVar_substNum_var' x z b y hb with rfl | ⟨hne, hb'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [numHasNumVar, hb']⟩

private theorem b0HasFreeNum_substNumRaw_var' (x z : Nat) :
    ∀ (φ : SigmaB0Form) (y : Nat), b0HasFreeNum y (φ.substNumRaw x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ b0HasFreeNum y φ = true)
  | .eq a b, y, hy | .le a b, y, hy | .lt a b, y, hy => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum, Bool.or_eq_true] at hy
      rcases hy with ha | hb
      · rcases numHasNumVar_substNum_var' x z a y ha with rfl | ⟨hne, ha'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, ha']⟩
      · rcases numHasNumVar_substNum_var' x z b y hb with rfl | ⟨hne, hb'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, hb']⟩
  | .mem t _, y, hy => numHasNumVar_substNum_var' x z t y hy
  | .const _, _, hy => by simp [SigmaB0Form.substNumRaw, b0HasFreeNum] at hy
  | .neg φ, y, hy => b0HasFreeNum_substNumRaw_var' x z φ y hy
  | .and φ ψ, y, hy | .or φ ψ, y, hy => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum, Bool.or_eq_true] at hy
      rcases hy with h1 | h2
      · rcases b0HasFreeNum_substNumRaw_var' x z φ y h1 with rfl | ⟨hne, h1'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, h1']⟩
      · rcases b0HasFreeNum_substNumRaw_var' x z ψ y h2 with rfl | ⟨hne, h2'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, h2']⟩
  | .bAll w b φ, y, hy | .bEx w b φ, y, hy => by
      by_cases hwx : w = x <;> simp only [SigmaB0Form.substNumRaw, hwx, ↓reduceIte,
        b0HasFreeNum, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hy
      · rcases hy with hb | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var' x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [b0HasFreeNum, hb']⟩
        · exact Or.inr ⟨fun he => hne (hwx ▸ he.symm), by simp [b0HasFreeNum, hwx, hne, hφ]⟩
      · rcases hy with hb | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var' x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [b0HasFreeNum, hb']⟩
        · rcases b0HasFreeNum_substNumRaw_var' x z φ y hφ with rfl | ⟨hyx, hφ'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [b0HasFreeNum, hne, hφ']⟩

private theorem toSOCanonB0_substNum_var_canon (x z : Nat) (φ : SigmaB0Form)
    (envN envS : Nat → Option Nat) (hx : envN x = none) (hz : envN z = none) :
    toSOCanonB0 envN envS (φ.substNum x (.var z)) = canonSubstB0 x z (toSOCanonB0 envN envS φ) := by
  by_cases hgt : φ.maxVar < x
  · have hfree : b0HasFreeNum x φ = false := by
      cases hf : b0HasFreeNum x φ
      · rfl
      · have := b0HasFreeNum_le_maxVar φ x hf; omega
    rw [toSOCanonB0_substNum_unused φ x (.var z) envN envS hfree,
      canonSubstB0_unused x z φ envN envS (Or.inr hfree)]
  · dsimp only [SigmaB0Form.substNum]
    let nextN := max φ.maxVar (NumTerm.var z).maxVar + 1
    let eN : Nat → Option Nat := fun u => if u < nextN then envN u else none
    have hxlt : x < nextN := by dsimp [nextN]; omega
    have hzlt : z < nextN := by dsimp [nextN, NumTerm.maxVar]; omega
    have hf : toSOCanonB0 eN envS (SigmaB0Form.freshen id nextN φ).1 = toSOCanonB0 eN envS φ :=
      toSOCanonB0_freshen φ id nextN eN eN envS (fun y hy => by dsimp [nextN]; omega)
        (fun _ _ => ⟨rfl, fun _ => rfl⟩)
        (fun y k hy => by by_cases hlt : y < nextN; exact hlt; simp [eN, hlt] at hy)
    have hcb : toSOCanonB0 envN envS φ = toSOCanonB0 eN envS φ :=
      toSOCanonB0_congr_free φ envN eN envS fun y hy => by
        have hlt : y < nextN := Nat.lt_of_le_of_lt (b0HasFreeNum_le_maxVar φ y hy) (by dsimp [nextN]; omega)
        simp [eN, hlt]
    have hfrLt : ∀ v, b0HasFreeNum v (SigmaB0Form.freshen id nextN φ).1 = true → v < nextN := fun v hv => by
      obtain ⟨u, _, heq, _⟩ := b0HasFreeNum_freshen φ id nextN v (fun u hu => by dsimp [nextN]; omega) hv
      dsimp only [id] at heq; subst heq; dsimp [nextN]; omega
    have hcb' : toSOCanonB0 envN envS ((SigmaB0Form.freshen id nextN φ).1.substNumRaw x (.var z)) =
        toSOCanonB0 eN envS ((SigmaB0Form.freshen id nextN φ).1.substNumRaw x (.var z)) :=
      toSOCanonB0_congr_free _ envN eN envS fun y hy => by
        have hlt : y < nextN := by
          rcases b0HasFreeNum_substNumRaw_var' x z (SigmaB0Form.freshen id nextN φ).1 y hy with rfl | ⟨_, hv⟩
          · exact hzlt
          · exact hfrLt y hv
        simp [eN, hlt]
    rw [hcb, hcb']
    have hbd := b0BoundVarsGe_mono (n₁ := max x z + 1) (n₂ := nextN)
      (by dsimp [nextN, NumTerm.maxVar]; omega) _ (SigmaB0Form.freshen_boundVarsGe id φ nextN)
    rw [toSOCanonB0_substNumRaw_var_canon x z _ eN envS hbd (by simp [eN, hxlt, hx]) (by simp [eN, hzlt, hz]), hf]

private theorem soHasFreeNum_substNumRaw_var' (x z : Nat) :
    ∀ (φ : SOFormula) (y : Nat), soHasFreeNum y (φ.substNumRaw x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ soHasFreeNum y φ = true)
  | .s0 φ, y, hy => by
      dsimp only [SOFormula.substNumRaw, soHasFreeNum] at hy
      dsimp only [SigmaB0Form.substNum] at hy
      rcases b0HasFreeNum_substNumRaw_var' x z (SigmaB0Form.freshen id _ φ).1 y hy with rfl | ⟨hne, hfr⟩
      · exact Or.inl rfl
      · obtain ⟨v, _, heq, hv⟩ := b0HasFreeNum_freshen φ id _ y
          (fun v hv => by dsimp [id]; exact Nat.lt_succ_of_le (Nat.le_trans hv (Nat.le_max_left _ _))) hfr
        dsimp only [id] at heq; subst heq; exact Or.inr ⟨hne, hv⟩
  | .neg φ, y, hy => soHasFreeNum_substNumRaw_var' x z φ y hy
  | .and φ ψ, y, hy | .or φ ψ, y, hy | .imp φ ψ, y, hy => by
      simp only [SOFormula.substNumRaw, soHasFreeNum, Bool.or_eq_true] at hy
      rcases hy with h1 | h2
      · rcases soHasFreeNum_substNumRaw_var' x z φ y h1 with rfl | ⟨hne, h1'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, h1']⟩
      · rcases soHasFreeNum_substNumRaw_var' x z ψ y h2 with rfl | ⟨hne, h2'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, h2']⟩
  | .bAll w b φ, y, hy | .bEx w b φ, y, hy => by
      by_cases hwx : w = x <;> simp only [SOFormula.substNumRaw, hwx, ↓reduceIte,
        soHasFreeNum, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hy
      · rcases hy with hb | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var' x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hb']⟩
        · exact Or.inr ⟨fun he => hne (hwx ▸ he.symm), by simp [soHasFreeNum, hwx, hne, hφ]⟩
      · rcases hy with hb | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var' x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hb']⟩
        · rcases soHasFreeNum_substNumRaw_var' x z φ y hφ with rfl | ⟨hyx, hφ'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hne, hφ']⟩
  | .exStr _ t φ, y, hy | .allStr _ t φ, y, hy => by
      simp only [SOFormula.substNumRaw, soHasFreeNum, Bool.or_eq_true] at hy
      rcases hy with ht | hφ
      · rcases numHasNumVar_substNum_var' x z t y ht with rfl | ⟨hne, ht'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, ht']⟩
      · rcases soHasFreeNum_substNumRaw_var' x z φ y hφ with rfl | ⟨hne, hφ'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, hφ']⟩

private theorem toSOCanonSO_substNumRaw_var_canon (x z : Nat) :
    ∀ (φ : SOFormula) (envN envS : Nat → Option Nat),
      φ.boundsGe (max x z + 1) 0 → envN x = none → envN z = none →
      toSOCanonSO envN envS (φ.substNumRaw x (.var z)) = canonSubst x z (toSOCanonSO envN envS φ)
  | .s0 φ, envN, envS, _, hx, hz =>
      congrArg SOCanon.s0 (toSOCanonB0_substNum_var_canon x z φ envN envS hx hz)
  | .neg φ, envN, envS, hb, hx, hz =>
      congrArg SOCanon.neg (toSOCanonSO_substNumRaw_var_canon x z φ envN envS hb hx hz)
  | .and φ ψ, envN, envS, ⟨h1, h2⟩, hx, hz
  | .or φ ψ, envN, envS, ⟨h1, h2⟩, hx, hz
  | .imp φ ψ, envN, envS, ⟨h1, h2⟩, hx, hz => by
      dsimp only [SOFormula.substNumRaw, toSOCanonSO, canonSubst]
      rw [toSOCanonSO_substNumRaw_var_canon x z φ envN envS h1 hx hz,
        toSOCanonSO_substNumRaw_var_canon x z ψ envN envS h2 hx hz]
  | .bAll y b φ, envN, envS, ⟨hy, hφ⟩, hx, hz
  | .bEx y b φ, envN, envS, ⟨hy, hφ⟩, hx, hz => by
      have hyx : y ≠ x := by omega
      have hyz : y ≠ z := by omega
      dsimp only [SOFormula.substNumRaw, toSOCanonSO, canonSubst]
      rw [toSOCanonNum_substNum_var_canon x z b envN envS hx hz]
      simp only [hyx, ↓reduceIte, toSOCanonSO]
      congr 1
      exact toSOCanonSO_substNumRaw_var_canon x z φ (pushDBEnv y envN) envS hφ
        (by simp [pushDBEnv, Ne.symm hyx, hx]) (by simp [pushDBEnv, Ne.symm hyz, hz])
  | .exStr W t φ, envN, envS, ⟨_, hφ⟩, hx, hz
  | .allStr W t φ, envN, envS, ⟨_, hφ⟩, hx, hz => by
      dsimp only [SOFormula.substNumRaw, toSOCanonSO, canonSubst]
      rw [toSOCanonNum_substNum_var_canon x z t envN envS hx hz,
        toSOCanonSO_substNumRaw_var_canon x z φ envN (pushDBEnv W envS) hφ hx hz]

private theorem toSOCanonSO_substNum_var_canon (x z : Nat) :
    ∀ (φ : SOFormula) (envN envS : Nat → Option Nat), envN x = none → envN z = none →
      toSOCanonSO envN envS (φ.substNum x (.var z)) = canonSubst x z (toSOCanonSO envN envS φ)
  | .s0 φ, envN, envS, hx, hz =>
      congrArg SOCanon.s0 (toSOCanonB0_substNum_var_canon x z φ envN envS hx hz)
  | .neg φ, envN, envS, hx, hz =>
      congrArg SOCanon.neg (toSOCanonSO_substNum_var_canon x z φ envN envS hx hz)
  | .and φ ψ, envN, envS, hx, hz
  | .or φ ψ, envN, envS, hx, hz
  | .imp φ ψ, envN, envS, hx, hz => by
      dsimp only [SOFormula.substNum, toSOCanonSO, canonSubst]
      rw [toSOCanonSO_substNum_var_canon x z φ envN envS hx hz,
        toSOCanonSO_substNum_var_canon x z ψ envN envS hx hz]
  | .bAll y b φ, envN, envS, hx, hz | .bEx y b φ, envN, envS, hx, hz => by
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · subst y
        simp only [↓reduceIte, toSOCanonSO, canonSubst]
        rw [toSOCanonNum_substNum_var_canon x z b envN envS hx hz]
        exact congrArg _
          (canonSubst_self_of_bound x z φ (pushDBEnv x envN) envS ⟨0, by simp [pushDBEnv]⟩).symm
      · by_cases hyz : y ≤ (NumTerm.var z).maxVar
        · simp only [hyx, ↓reduceIte, hyz, toSOCanonSO, canonSubst]
          rw [toSOCanonNum_substNum_var_canon x z b envN envS hx hz]
          congr 1
          let nextN := max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1
          let nextS := max φ.maxStrVar (numTermMaxStrVar (.var z)) + 1
          let p := φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS
          let eN : Nat → Option Nat := fun u => if u < nextN then envN u else none
          let eS : Nat → Option Nat := fun U => if U < nextS then envS U else none
          have hxlt : x < nextN := by dsimp [nextN]; omega
          have hzlt : z < nextN := by dsimp [nextN, NumTerm.maxVar]; omega
          have hspec := soFreshen_boundsGe φ (updateEnv id y nextN) id (nextN + 1) nextS
          have hbd := soBoundsGe_mono' (n₁ := max x z + 1) (n₂ := nextN + 1) (s₁ := 0) (s₂ := nextS)
            (by dsimp [nextN, NumTerm.maxVar]; omega) (Nat.zero_le _) p.1 hspec
          have hcongr1 : toSOCanonSO (pushDBEnv nextN envN) envS (p.1.substNumRaw x (.var z)) =
              toSOCanonSO (pushDBEnv nextN eN) eS (p.1.substNumRaw x (.var z)) :=
            toSOCanonSO_congr_free _ _ _ _ _
              (fun u hu => by
                by_cases hun : u = nextN
                · subst hun; simp [pushDBEnv]
                · have hlt : u < nextN := by
                    rcases soHasFreeNum_substNumRaw_var' x z p.1 u hu with rfl | ⟨_, hfr⟩
                    · exact hzlt
                    · obtain ⟨v, _, heq, _⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id
                        (nextN + 1) nextS u (fun v hv => by
                          by_cases hvy : v = y
                          · subst hvy; simp [updateEnv_same]
                          · simp only [updateEnv_ne _ _ hvy, id]; dsimp [nextN]; omega) hfr
                      by_cases hvy : v = y
                      · subst hvy; simp only [updateEnv_same] at heq; exact absurd heq.symm hun
                      · simp only [updateEnv_ne _ _ hvy, id] at heq; subst heq; dsimp [nextN]; omega
                  simp [pushDBEnv, hun, eN, hlt])
              (fun U hU => by
                have hU' : soHasFreeStr U p.1 = true := by
                  have hterm : ∀ (t : NumTerm), numHasStrVar U (t.substNum x (.var z)) = true →
                      numHasStrVar U t = true := by
                    intro t ht
                    induction t with
                    | len _ => exact ht
                    | var u =>
                        dsimp only [NumTerm.substNum] at ht
                        by_cases hux : u = x <;> simp [hux, numHasStrVar] at ht
                    | zero | one => simp [NumTerm.substNum, numHasStrVar] at ht
                    | add t1 t2 i1 i2 =>
                        simp only [NumTerm.substNum, numHasStrVar, Bool.or_eq_true] at ht ⊢
                        exact ht.imp i1 i2
                    | mul t1 t2 i1 i2 =>
                        simp only [NumTerm.substNum, numHasStrVar, Bool.or_eq_true] at ht ⊢
                        exact ht.imp i1 i2
                  have hnum : ∀ (a : SOFormula), soHasFreeStr U (a.substNumRaw x (.var z)) = true →
                      soHasFreeStr U a = true := by
                    intro a ha
                    induction a with
                    | s0 b0 =>
                        dsimp only [SOFormula.substNumRaw, soHasFreeStr] at ha ⊢
                        have hb0 : ∀ (b : SigmaB0Form), b0HasStrVar U (b.substNum x (.var z)) = true →
                            b0HasStrVar U b = true := by
                          intro b hb
                          dsimp only [SigmaB0Form.substNum] at hb
                          have hraw : ∀ (c : SigmaB0Form), b0HasStrVar U (c.substNumRaw x (.var z)) = true →
                              b0HasStrVar U c = true := by
                            intro c hc
                            induction c with
                            | eq t1 t2 | le t1 t2 | lt t1 t2 =>
                                simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_true] at hc ⊢
                                exact hc.imp (hterm t1) (hterm t2)
                            | mem t _ =>
                                simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_true] at hc ⊢
                                exact hc.imp (hterm t) id
                            | const _ => exact hc
                            | neg c ih => exact ih hc
                            | and c1 c2 i1 i2 | or c1 c2 i1 i2 =>
                                simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_true] at hc ⊢
                                exact hc.imp i1 i2
                            | bAll w t c ih | bEx w t c ih =>
                                by_cases hwx : w = x <;> simp only [SigmaB0Form.substNumRaw, hwx,
                                  ↓reduceIte, b0HasStrVar, Bool.or_eq_true] at hc ⊢
                                · exact hc.imp (hterm t) id
                                · exact hc.imp (hterm t) ih
                          have hfr := hraw (SigmaB0Form.freshen id _ b).1 hb
                          rwa [b0HasStrVar_freshen] at hfr
                        exact hb0 b0 ha
                    | neg a ih => exact ih ha
                    | and a b ia ib | or a b ia ib | imp a b ia ib =>
                        simp only [SOFormula.substNumRaw, soHasFreeStr, Bool.or_eq_true] at ha ⊢
                        exact ha.imp ia ib
                    | bAll w t a ih | bEx w t a ih =>
                        by_cases hwx : w = x <;> simp only [SOFormula.substNumRaw, hwx, ↓reduceIte,
                          soHasFreeStr, Bool.or_eq_true] at ha ⊢
                        · exact ha.imp (hterm t) id
                        · exact ha.imp (hterm t) ih
                    | exStr w t a ih | allStr w t a ih =>
                        simp only [SOFormula.substNumRaw, soHasFreeStr, Bool.or_eq_true, Bool.and_eq_true] at ha ⊢
                        exact ha.imp (hterm t) (fun h2 => ⟨h2.1, ih h2.2⟩)
                  exact hnum p.1 hU
                obtain ⟨V, _, heq, _⟩ := soHasFreeStr_freshen φ (updateEnv id y nextN) id
                  (nextN + 1) nextS U (fun V hV => by dsimp [id, nextS]; omega) hU'
                dsimp only [id] at heq; subst heq
                have hlt : V < nextS := by dsimp [nextS]; omega
                simp [eS, hlt])
          have hfreshen : toSOCanonSO (pushDBEnv nextN eN) eS p.1 =
              toSOCanonSO (pushDBEnv y eN) eS φ :=
            toSOCanonSO_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
              (pushDBEnv nextN eN) (pushDBEnv y eN) eS eS
              (fun u hu => by
                by_cases huy : u = y
                · subst huy; simp [updateEnv_same]
                · simp only [updateEnv_ne _ _ huy, id]; dsimp [nextN]; omega)
              (fun u hu => by
                by_cases huy : u = y
                · subst huy; simp [updateEnv_same, pushDBEnv]
                · have hun : u ≠ nextN := by dsimp [nextN]; omega
                  simp [updateEnv_ne _ _ huy, id, pushDBEnv, hun, huy])
              (fun u k hu => by
                by_cases hun : u = nextN
                · subst hun; omega
                · simp only [pushDBEnv, hun, ↓reduceIte, Option.map_eq_some_iff] at hu
                  rcases hu with ⟨k₀, hku, _⟩
                  by_cases hlt : u < nextN
                  · omega
                  · simp [eN, hlt] at hku)
              (fun U hU => by dsimp [id, nextS]; omega)
              (fun _ _ => ⟨rfl, fun _ => rfl⟩)
              (fun U k hU => by by_cases hlt : U < nextS; exact hlt; simp [eS, hlt] at hU)
          have hcongr2 : toSOCanonSO (pushDBEnv y eN) eS φ = toSOCanonSO (pushDBEnv y envN) envS φ :=
            toSOCanonSO_congr_free φ _ _ _ _
              (fun u hu => by
                by_cases huy : u = y
                · subst huy; simp [pushDBEnv]
                · have hlt : u < nextN :=
                    Nat.lt_of_le_of_lt (soHasFreeNum_le_maxNumVar φ u hu) (by dsimp [nextN]; omega)
                  simp [pushDBEnv, huy, eN, hlt])
              (fun U hU => by
                have hlt : U < nextS :=
                  Nat.lt_of_le_of_lt (soHasFreeStr_le_maxStrVar φ U hU) (by dsimp [nextS]; omega)
                simp [eS, hlt])
          have hxn : (pushDBEnv nextN eN) x = none := by
            have hne : x ≠ nextN := by dsimp [nextN]; omega
            simp [pushDBEnv, hne, eN, hxlt, hx]
          have hzn : (pushDBEnv nextN eN) z = none := by
            have hne : z ≠ nextN := by dsimp [nextN, NumTerm.maxVar]; omega
            simp [pushDBEnv, hne, eN, hzlt, hz]
          rw [hcongr1, toSOCanonSO_substNumRaw_var_canon x z p.1 (pushDBEnv nextN eN) eS hbd hxn hzn,
            hfreshen, hcongr2]
        · have hyzn : y ≠ z := by dsimp [NumTerm.maxVar] at hyz; omega
          simp only [hyx, ↓reduceIte, hyz, toSOCanonSO, canonSubst]
          rw [toSOCanonNum_substNum_var_canon x z b envN envS hx hz,
            toSOCanonSO_substNum_var_canon x z φ (pushDBEnv y envN) envS
              (by simp [pushDBEnv, Ne.symm hyx, hx]) (by simp [pushDBEnv, Ne.symm hyzn, hz])]
  | .exStr W t φ, envN, envS, hx, hz | .allStr W t φ, envN, envS, hx, hz => by
      have hfW : (NumTerm.var z).hasStrVar W = false := rfl
      dsimp only [SOFormula.substNum]
      simp only [hfW, Bool.false_eq_true, ↓reduceIte, toSOCanonSO, canonSubst]
      rw [toSOCanonNum_substNum_var_canon x z t envN envS hx hz,
        toSOCanonSO_substNum_var_canon x z φ envN (pushDBEnv W envS) hx hz]

private theorem canonSubstNum_comm (x z y u : Nat) (hxy : x ≠ y) (hxu : x ≠ u) (hyz : y ≠ z) :
    ∀ c : SOCanonNum, canonSubstNum x z (canonSubstNum y u c) = canonSubstNum y u (canonSubstNum x z c)
  | .nfvar v => by
      dsimp only [canonSubstNum]
      by_cases hvy : v = y
      · subst hvy; simp [hxy.symm, canonSubstNum, hyz.symm, hxu.symm]
      · by_cases hvx : v = x
        · subst hvx; simp [hvy, canonSubstNum, hxu.symm, hyz.symm]
        · simp [hvx, hvy, canonSubstNum]
  | .nbvar _ | .zero | .one | .sfvar _ | .sbvar _ => rfl
  | .add a b | .mul a b => by
      dsimp only [canonSubstNum]
      rw [canonSubstNum_comm x z y u hxy hxu hyz a, canonSubstNum_comm x z y u hxy hxu hyz b]

private theorem canonSubstB0_comm (x z y u : Nat) (hxy : x ≠ y) (hxu : x ≠ u) (hyz : y ≠ z) :
    ∀ c : SOCanonB0, canonSubstB0 x z (canonSubstB0 y u c) = canonSubstB0 y u (canonSubstB0 x z c)
  | .eq a b | .le a b | .lt a b => by
      dsimp only [canonSubstB0]
      rw [canonSubstNum_comm x z y u hxy hxu hyz a, canonSubstNum_comm x z y u hxy hxu hyz b]
  | .mem t k r => congrArg (fun q => SOCanonB0.mem q k r) (canonSubstNum_comm x z y u hxy hxu hyz t)
  | .const _ => rfl
  | .neg c => congrArg SOCanonB0.neg (canonSubstB0_comm x z y u hxy hxu hyz c)
  | .and a b | .or a b => by
      dsimp only [canonSubstB0]
      rw [canonSubstB0_comm x z y u hxy hxu hyz a, canonSubstB0_comm x z y u hxy hxu hyz b]
  | .bAll b c | .bEx b c => by
      dsimp only [canonSubstB0]
      rw [canonSubstNum_comm x z y u hxy hxu hyz b, canonSubstB0_comm x z y u hxy hxu hyz c]

private theorem canonSubst_comm (x z y u : Nat) (hxy : x ≠ y) (hxu : x ≠ u) (hyz : y ≠ z) :
    ∀ c : SOCanon, canonSubst x z (canonSubst y u c) = canonSubst y u (canonSubst x z c)
  | .s0 c => congrArg SOCanon.s0 (canonSubstB0_comm x z y u hxy hxu hyz c)
  | .neg c => congrArg SOCanon.neg (canonSubst_comm x z y u hxy hxu hyz c)
  | .and a b | .or a b | .imp a b => by
      dsimp only [canonSubst]
      rw [canonSubst_comm x z y u hxy hxu hyz a, canonSubst_comm x z y u hxy hxu hyz b]
  | .bAll b c | .bEx b c | .exStr b c | .allStr b c => by
      dsimp only [canonSubst]
      rw [canonSubstNum_comm x z y u hxy hxu hyz b, canonSubst_comm x z y u hxy hxu hyz c]

/-- Commutativity of distinct variable-to-variable numeric substitutions under `toSOCanonSO`. -/
theorem toSOCanonSO_substNum_comm (x z y u : Nat) (hxy : x ≠ y) (hxu : x ≠ u) (hyz : y ≠ z)
    (φ : SOFormula) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((φ.substNum x (.var z)).substNum y (.var u)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((φ.substNum y (.var u)).substNum x (.var z)) := by
  rw [toSOCanonSO_substNum_var_canon y u (φ.substNum x (.var z)) _ _ rfl rfl,
    toSOCanonSO_substNum_var_canon x z φ _ _ rfl rfl,
    toSOCanonSO_substNum_var_canon x z (φ.substNum y (.var u)) _ _ rfl rfl,
    toSOCanonSO_substNum_var_canon y u φ _ _ rfl rfl]
  exact (canonSubst_comm x z y u hxy hxu hyz _).symm

private theorem canonSubstNum_openStr_comm (x z Z d : Nat) :
    ∀ c : SOCanonNum, canonSubstNum x z (openSOCanonStrNum Z d c) = openSOCanonStrNum Z d (canonSubstNum x z c)
  | .nfvar v => by dsimp only [openSOCanonStrNum, canonSubstNum]; by_cases h : v = x <;> simp [h, openSOCanonStrNum]
  | .nbvar _ | .zero | .one | .sfvar _ => rfl
  | .sbvar k => by dsimp only [openSOCanonStrNum]; by_cases h : k = d <;> simp [openSOCanonStrNum, h, canonSubstNum]
  | .add a b | .mul a b => by
      dsimp only [openSOCanonStrNum, canonSubstNum]
      rw [canonSubstNum_openStr_comm x z Z d a, canonSubstNum_openStr_comm x z Z d b]

private theorem canonSubstB0_openStr_comm (x z Z d : Nat) :
    ∀ c : SOCanonB0, canonSubstB0 x z (openSOCanonStrB0 Z d c) = openSOCanonStrB0 Z d (canonSubstB0 x z c)
  | .eq a b | .le a b | .lt a b => by
      dsimp only [openSOCanonStrB0, canonSubstB0]
      rw [canonSubstNum_openStr_comm x z Z d a, canonSubstNum_openStr_comm x z Z d b]
  | .mem t (some k) r => by
      dsimp only [openSOCanonStrB0]
      by_cases h : k = d <;> simp [openSOCanonStrB0, h, canonSubstB0, canonSubstNum_openStr_comm]
  | .mem t none X => congrArg (fun q => SOCanonB0.mem q none X) (canonSubstNum_openStr_comm x z Z d t)
  | .const _ => rfl
  | .neg c => congrArg SOCanonB0.neg (canonSubstB0_openStr_comm x z Z d c)
  | .and a b | .or a b => by
      dsimp only [openSOCanonStrB0, canonSubstB0]
      rw [canonSubstB0_openStr_comm x z Z d a, canonSubstB0_openStr_comm x z Z d b]
  | .bAll b c | .bEx b c => by
      dsimp only [openSOCanonStrB0, canonSubstB0]
      rw [canonSubstNum_openStr_comm x z Z d b, canonSubstB0_openStr_comm x z Z d c]

private theorem canonSubst_openStr_comm (x z Z : Nat) :
    ∀ (d : Nat) (c : SOCanon),
      canonSubst x z (openSOCanonStr Z d c) = openSOCanonStr Z d (canonSubst x z c)
  | d, .s0 c => congrArg SOCanon.s0 (canonSubstB0_openStr_comm x z Z d c)
  | d, .neg c => congrArg SOCanon.neg (canonSubst_openStr_comm x z Z d c)
  | d, .and a b | d, .or a b | d, .imp a b => by
      dsimp only [openSOCanonStr, canonSubst]
      rw [canonSubst_openStr_comm x z Z d a, canonSubst_openStr_comm x z Z d b]
  | d, .bAll b c | d, .bEx b c => by
      dsimp only [openSOCanonStr, canonSubst]
      rw [canonSubstNum_openStr_comm x z Z d b, canonSubst_openStr_comm x z Z d c]
  | d, .exStr b c | d, .allStr b c => by
      dsimp only [openSOCanonStr, canonSubst]
      rw [canonSubstNum_openStr_comm x z Z d b, canonSubst_openStr_comm x z Z (d + 1) c]

/-- Commutativity of string variable renaming and numeric variable substitution under `toSOCanonSO`. -/
theorem toSOCanonSO_renameStr_substNum_comm (V Z x z : Nat) (φ : SOFormula)
    (hZ1 : Z = V ∨ (φ.substNum x (.var z)).hasBoundStrVar Z = false)
    (hZ2 : Z = V ∨ φ.hasBoundStrVar Z = false) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((φ.substNum x (.var z)).renameStr V Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((φ.renameStr V Z).substNum x (.var z)) := by
  rw [toSOCanonSO_renameStr_open0 V Z (φ.substNum x (.var z)) hZ1,
    toSOCanonSO_substNum_var_canon x z φ _ _ rfl rfl,
    ← canonSubst_openStr_comm x z Z 0 (toSOCanonSO (fun _ => none) (pushDBEnv V (fun _ => none)) φ),
    ← toSOCanonSO_renameStr_open0 V Z φ hZ2,
    ← toSOCanonSO_substNum_var_canon x z (φ.renameStr V Z) _ _ rfl rfl]

/-- Negation congruence helper for symmetric sequent pairs. -/
def viNegPair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {a₁ a₂ : SOFormula}
    (ha : ViProof i L (a₁ :: Γ₀) [a₂] × ViProof i L (a₂ :: Γ₀) [a₁]) :
    ViProof i L (.neg a₁ :: Γ₀) [.neg a₂] × ViProof i L (.neg a₂ :: Γ₀) [.neg a₁] :=
  ⟨.negR a₂ (viSwapL (.negL a₁ (viStruct (by viMem) (by viMem) ha.2))),
   .negR a₁ (viSwapL (.negL a₂ (viStruct (by viMem) (by viMem) ha.1)))⟩

/-- Conjunction congruence helper for symmetric sequent pairs. -/
def viAndPair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {a₁ a₂ b₁ b₂ : SOFormula}
    (ha : ViProof i L (a₁ :: Γ₀) [a₂] × ViProof i L (a₂ :: Γ₀) [a₁])
    (hb : ViProof i L (b₁ :: Γ₀) [b₂] × ViProof i L (b₂ :: Γ₀) [b₁]) :
    ViProof i L (.and a₁ b₁ :: Γ₀) [.and a₂ b₂] ×
    ViProof i L (.and a₂ b₂ :: Γ₀) [.and a₁ b₁] :=
  ⟨.andL a₁ b₁ (.andR a₂ b₂ (viStructL (by viMem) ha.1) (viStructL (by viMem) hb.1)),
   .andL a₂ b₂ (.andR a₁ b₁ (viStructL (by viMem) ha.2) (viStructL (by viMem) hb.2))⟩

/-- Disjunction congruence helper for symmetric sequent pairs. -/
def viOrPair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {a₁ a₂ b₁ b₂ : SOFormula}
    (ha : ViProof i L (a₁ :: Γ₀) [a₂] × ViProof i L (a₂ :: Γ₀) [a₁])
    (hb : ViProof i L (b₁ :: Γ₀) [b₂] × ViProof i L (b₂ :: Γ₀) [b₁]) :
    ViProof i L (.or a₁ b₁ :: Γ₀) [.or a₂ b₂] ×
    ViProof i L (.or a₂ b₂ :: Γ₀) [.or a₁ b₁] :=
  ⟨.orL a₁ b₁ (.orR a₂ b₂ (viStructR (by viMem) ha.1)) (.orR a₂ b₂ (viStructR (by viMem) hb.1)),
   .orL a₂ b₂ (.orR a₁ b₁ (viStructR (by viMem) ha.2)) (.orR a₁ b₁ (viStructR (by viMem) hb.2))⟩

/-- Implication congruence helper for symmetric sequent pairs. -/
def viImpPair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {a₁ a₂ b₁ b₂ : SOFormula}
    (ha : ViProof i L (a₁ :: Γ₀) [a₂] × ViProof i L (a₂ :: Γ₀) [a₁])
    (hb : ViProof i L (b₁ :: Γ₀) [b₂] × ViProof i L (b₂ :: Γ₀) [b₁]) :
    ViProof i L (.imp a₁ b₁ :: Γ₀) [.imp a₂ b₂] ×
    ViProof i L (.imp a₂ b₂ :: Γ₀) [.imp a₁ b₁] :=
  ⟨.impR a₂ b₂ (viSwapL (.impL a₁ b₁ (viStructR (by viMem) ha.2) (viStructL (by viMem) hb.1))),
   .impR a₁ b₁ (viSwapL (.impL a₂ b₂ (viStructR (by viMem) ha.1) (viStructL (by viMem) hb.2)))⟩

/-- Rewrap a symmetric sequent pair across alpha-equivalent `toSOCanonSO` endpoints. -/
def viCanonWrapPair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {A B A' B' : SOFormula}
    (hrankA : IsSigmaOrPiB (max 1 i) A = true)
    (hrankA' : IsSigmaOrPiB (max 1 i) A' = true)
    (hrankB : IsSigmaOrPiB (max 1 i) B = true)
    (hrankB' : IsSigmaOrPiB (max 1 i) B' = true)
    (hcanA : toSOCanonSO (fun _ => none) (fun _ => none) A =
      toSOCanonSO (fun _ => none) (fun _ => none) A')
    (hcanB : toSOCanonSO (fun _ => none) (fun _ => none) B =
      toSOCanonSO (fun _ => none) (fun _ => none) B')
    (p : ViProof i L (A' :: Γ₀) [B'] × ViProof i L (B' :: Γ₀) [A']) :
    ViProof i L (A :: Γ₀) [B] × ViProof i L (B :: Γ₀) [A] :=
  ⟨viRewriteR B' B hrankB' (viStructL (by viMem) (viOfSOCanon B' B hrankB' hcanB.symm))
     (viRewriteL A' A hrankA' (viStructL (by viMem) (viOfSOCanon A A' hrankA hcanA)) p.1),
   viRewriteR A' A hrankA' (viStructL (by viMem) (viOfSOCanon A' A hrankA' hcanA.symm))
     (viRewriteL B' B hrankB' (viStructL (by viMem) (viOfSOCanon B B' hrankB hcanB)) p.2)⟩

private def viLtSubstRight {i : Nat} {L : List (Nat × NumTerm)} (a b₁ b₂ : NumTerm) :
    ViProof i L [.s0 (.lt a b₂), .s0 (.eq b₁ b₂)] [.s0 (.lt a b₁)] :=
  viArith2 (.lt a b₂) (.eq b₁ b₂) (.lt a b₁) rfl rfl rfl
    (fun ρ L' hlt heq => by dsimp only [satArithAtomP] at hlt heq ⊢; omega)

private def viLtSubstLeft {i : Nat} {L : List (Nat × NumTerm)} (a b₁ b₂ : NumTerm) :
    ViProof i L [.s0 (.lt a b₁), .s0 (.eq b₁ b₂)] [.s0 (.lt a b₂)] :=
  viArith2 (.lt a b₁) (.eq b₁ b₂) (.lt a b₂) rfl rfl rfl
    (fun ρ L' hlt heq => by dsimp only [satArithAtomP] at hlt heq ⊢; omega)

/-- One-directional congruence step for bounded universal numeric quantification. -/
def viBAllStepDir {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (x_l x_r z : Nat) (b_l b_r : NumTerm) (ψ_l ψ_r mid_l mid_r : SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hrankL : IsSigmaOrPiB (max 1 i) (.bAll x_l b_l ψ_l) = true)
    (hrankML : IsSigmaOrPiB (max 1 i) mid_l = true)
    (hrankMR : IsSigmaOrPiB (max 1 i) mid_r = true)
    (hfresh : (∀ p ∈ L, p.2.maxVar < z) ∧ b_r.maxVar < z ∧ ψ_r.maxNumVar < z ∧
      (∀ γ ∈ (.bAll x_l b_l ψ_l :: Γ₀), γ.maxNumVar < z) ∧ (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z))
    (hEq : ViProof i L Γ₀ [.s0 (.eq b_l b_r)])
    (hBrL : ViProof i L [ψ_l.substNum x_l (.var z)] [mid_l])
    (hMid : ViProof i L (mid_l :: .s0 (.lt (.var z) b_r) :: Γ₀) [mid_r])
    (hBrR : ViProof i L [mid_r] [ψ_r.substNum x_r (.var z)]) :
    ViProof i L (.bAll x_l b_l ψ_l :: Γ₀) [.bAll x_r b_r ψ_r] := by
  refine .bAllR x_r z b_r ψ_r (allSigmaOrPiB_cons hrankL hΓ₀) rfl hfresh ?_
  have hltL : ViProof i L (.s0 (.lt (.var z) b_r) :: .bAll x_l b_l ψ_l :: Γ₀)
      [.s0 (.lt (.var z) b_l)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (viStructL (by viMem) hEq)
      (viStructL (by viMem) (viLtSubstRight (.var z) b_l b_r))
  refine viCut1 _ (by simp [IsSigmaOrPiB]) hltL ?_
  refine viStructL (by viMem) (.bAllL (Γ := .s0 (.lt (.var z) b_r) :: Γ₀) x_l b_l (.var z) ψ_l ?_)
  exact viCut1 _ hrankML (viStructL (by viMem) hBrL)
    (viCut1 _ hrankMR (viStructL (by viMem) hMid) (viStructL (by viMem) hBrR))

/-- One-directional congruence step for bounded existential numeric quantification. -/
def viBExStepDir {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (x_l x_r z : Nat) (b_l b_r : NumTerm) (ψ_l ψ_r mid_l mid_r : SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hrankR : IsSigmaOrPiB (max 1 i) (.bEx x_r b_r ψ_r) = true)
    (hrankML : IsSigmaOrPiB (max 1 i) mid_l = true)
    (hrankMR : IsSigmaOrPiB (max 1 i) mid_r = true)
    (hfresh : (∀ p ∈ L, p.2.maxVar < z) ∧ b_l.maxVar < z ∧ ψ_l.maxNumVar < z ∧
      (∀ γ ∈ Γ₀, γ.maxNumVar < z) ∧ (∀ δ ∈ ([.bEx x_r b_r ψ_r] : List SOFormula), δ.maxNumVar < z))
    (hEq : ViProof i L Γ₀ [.s0 (.eq b_l b_r)])
    (hBrL : ViProof i L [ψ_l.substNum x_l (.var z)] [mid_l])
    (hMid : ViProof i L (mid_l :: .s0 (.lt (.var z) b_l) :: Γ₀) [mid_r])
    (hBrR : ViProof i L [mid_r] [ψ_r.substNum x_r (.var z)]) :
    ViProof i L (.bEx x_l b_l ψ_l :: Γ₀) [.bEx x_r b_r ψ_r] := by
  refine .bExL x_l z b_l ψ_l hΓ₀ (allSigmaOrPiB_cons hrankR rfl) hfresh ?_
  have hltR : ViProof i L (.s0 (.lt (.var z) b_l) :: ψ_l.substNum x_l (.var z) :: Γ₀)
      [.s0 (.lt (.var z) b_r)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (viStructL (by viMem) hEq)
      (viStructL (by viMem) (viLtSubstLeft (.var z) b_l b_r))
  refine viCut1 _ (by simp [IsSigmaOrPiB]) hltR ?_
  refine .bExR x_r b_r (.var z) ψ_r ?_
  exact viCut1 _ hrankML (viStructL (by viMem) hBrL)
    (viCut1 _ hrankMR (viStructL (by viMem) hMid) (viStructL (by viMem) hBrR))

private def b0QDepth : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 0
  | .neg φ => b0QDepth φ + 1
  | .and φ ψ | .or φ ψ => max (b0QDepth φ) (b0QDepth ψ) + 1
  | .bAll _ _ φ | .bEx _ _ φ => b0QDepth φ + 1

private theorem b0QDepth_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, b0QDepth (φ.substNumRaw x s) = b0QDepth φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => congrArg (· + 1) (b0QDepth_substNumRaw x s φ)
  | .and φ ψ | .or φ ψ => by
      dsimp only [SigmaB0Form.substNumRaw, b0QDepth]
      rw [b0QDepth_substNumRaw x s φ, b0QDepth_substNumRaw x s ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [SigmaB0Form.substNumRaw, b0QDepth]
      by_cases hy : y = x <;> simp [hy, b0QDepth_substNumRaw x s φ]

private theorem b0QDepth_freshen (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (n : Nat), b0QDepth (SigmaB0Form.freshen ren n φ).1 = b0QDepth φ
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, n => congrArg (· + 1) (b0QDepth_freshen ren φ n)
  | .and φ ψ, n | .or φ ψ, n => by
      dsimp only [SigmaB0Form.freshen, b0QDepth]
      rw [b0QDepth_freshen ren φ n, b0QDepth_freshen ren ψ _]
  | .bAll x _ φ, n | .bEx x _ φ, n =>
      congrArg (· + 1) (b0QDepth_freshen (updateEnv ren x n) φ (n + 1))

private theorem b0QDepth_substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    b0QDepth (φ.substNum x s) = b0QDepth φ := by
  dsimp only [SigmaB0Form.substNum]
  rw [b0QDepth_substNumRaw, b0QDepth_freshen]

private def viS0LiftPair {i : Nat} {L : List (Nat × NumTerm)} (φ : SigmaB0Form) (ψ : SOFormula)
    (hl : S0Lift φ ψ) : ViProof i L [.s0 φ] [ψ] × ViProof i L [ψ] [.s0 φ] :=
  ⟨.s0UnliftR hl (.ax (.s0 φ)), .s0LiftR hl (.ax ψ)⟩

private def viS0WrapLiftPair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {φ₁ φ₂ : SigmaB0Form} {ψ₁ ψ₂ : SOFormula}
    (hl1 : S0Lift φ₁ ψ₁) (hl2 : S0Lift φ₂ ψ₂)
    (p : ViProof i L (ψ₁ :: Γ₀) [ψ₂] × ViProof i L (ψ₂ :: Γ₀) [ψ₁]) :
    ViProof i L (.s0 φ₁ :: Γ₀) [.s0 φ₂] × ViProof i L (.s0 φ₂ :: Γ₀) [.s0 φ₁] :=
  ⟨.s0LiftL hl1 (.s0LiftR hl2 p.1), .s0LiftL hl2 (.s0LiftR hl1 p.2)⟩

private def openNumViaB0 (z d : Nat) (c : SOCanonNum) : SOCanonNum :=
  match openSOCanonB0 z d (.mem c none 0) with
  | .mem t _ _ => t
  | _ => .zero

private theorem openNumViaB0_nfvar (z d v : Nat) : openNumViaB0 z d (.nfvar v) = .nfvar v := rfl
private theorem openNumViaB0_nbvar (z d k : Nat) :
    openNumViaB0 z d (.nbvar k) = if k = d then .nfvar z else .nbvar k := rfl
private theorem openNumViaB0_add (z d : Nat) (a b : SOCanonNum) :
    openNumViaB0 z d (.add a b) = .add (openNumViaB0 z d a) (openNumViaB0 z d b) := rfl
private theorem openNumViaB0_mul (z d : Nat) (a b : SOCanonNum) :
    openNumViaB0 z d (.mul a b) = .mul (openNumViaB0 z d a) (openNumViaB0 z d b) := rfl
private theorem openSOCanonB0_eq (z d : Nat) (a b : SOCanonNum) :
    openSOCanonB0 z d (.eq a b) = .eq (openNumViaB0 z d a) (openNumViaB0 z d b) := rfl
private theorem openSOCanonB0_le (z d : Nat) (a b : SOCanonNum) :
    openSOCanonB0 z d (.le a b) = .le (openNumViaB0 z d a) (openNumViaB0 z d b) := rfl
private theorem openSOCanonB0_lt (z d : Nat) (a b : SOCanonNum) :
    openSOCanonB0 z d (.lt a b) = .lt (openNumViaB0 z d a) (openNumViaB0 z d b) := rfl
private theorem openSOCanonB0_mem (z d : Nat) (t : SOCanonNum) (X : Option Nat) (r : Nat) :
    openSOCanonB0 z d (.mem t X r) = .mem (openNumViaB0 z d t) X r := rfl
private theorem openSOCanonB0_bAll (z d : Nat) (b : SOCanonNum) (c : SOCanonB0) :
    openSOCanonB0 z d (.bAll b c) = .bAll (openNumViaB0 z d b) (openSOCanonB0 z (d + 1) c) := rfl
private theorem openSOCanonB0_bEx (z d : Nat) (b : SOCanonNum) (c : SOCanonB0) :
    openSOCanonB0 z d (.bEx b c) = .bEx (openNumViaB0 z d b) (openSOCanonB0 z (d + 1) c) := rfl
private theorem openSOCanon_bAll (z d : Nat) (b : SOCanonNum) (c : SOCanon) :
    openSOCanon z d (.bAll b c) = .bAll (openNumViaB0 z d b) (openSOCanon z (d + 1) c) := rfl
private theorem openSOCanon_bEx (z d : Nat) (b : SOCanonNum) (c : SOCanon) :
    openSOCanon z d (.bEx b c) = .bEx (openNumViaB0 z d b) (openSOCanon z (d + 1) c) := rfl
private theorem openSOCanon_exStr (z d : Nat) (b : SOCanonNum) (c : SOCanon) :
    openSOCanon z d (.exStr b c) = .exStr (openNumViaB0 z d b) (openSOCanon z d c) := rfl
private theorem openSOCanon_allStr (z d : Nat) (b : SOCanonNum) (c : SOCanon) :
    openSOCanon z d (.allStr b c) = .allStr (openNumViaB0 z d b) (openSOCanon z d c) := rfl

private theorem canonSubstNum_open_comm (x u z d : Nat) (hxz : x ≠ z) (huz : u ≠ z) :
    ∀ c : SOCanonNum, canonSubstNum x u (openNumViaB0 z d c) = openNumViaB0 z d (canonSubstNum x u c)
  | .nfvar v => by
      rw [openNumViaB0_nfvar]
      dsimp only [canonSubstNum]
      by_cases hvx : v = x
      · subst hvx; simp [openNumViaB0_nfvar]
      · simp [hvx, openNumViaB0_nfvar]
  | .nbvar k => by
      rw [openNumViaB0_nbvar]
      by_cases hkd : k = d
      · simp [hkd, canonSubstNum, hxz.symm, openNumViaB0_nbvar, openNumViaB0_nfvar]
      · simp [hkd, canonSubstNum, openNumViaB0_nbvar]
  | .zero | .one | .sfvar _ | .sbvar _ => rfl
  | .add a b => by
      rw [openNumViaB0_add]
      dsimp only [canonSubstNum]
      rw [openNumViaB0_add, canonSubstNum_open_comm x u z d hxz huz a,
        canonSubstNum_open_comm x u z d hxz huz b]
  | .mul a b => by
      rw [openNumViaB0_mul]
      dsimp only [canonSubstNum]
      rw [openNumViaB0_mul, canonSubstNum_open_comm x u z d hxz huz a,
        canonSubstNum_open_comm x u z d hxz huz b]

private theorem canonSubstB0_open_comm (x u z d : Nat) (hxz : x ≠ z) (huz : u ≠ z) :
    ∀ c : SOCanonB0, canonSubstB0 x u (openSOCanonB0 z d c) = openSOCanonB0 z d (canonSubstB0 x u c)
  | .eq a b => by
      rw [openSOCanonB0_eq]
      dsimp only [canonSubstB0]
      rw [openSOCanonB0_eq, canonSubstNum_open_comm x u z d hxz huz a,
        canonSubstNum_open_comm x u z d hxz huz b]
  | .le a b => by
      rw [openSOCanonB0_le]
      dsimp only [canonSubstB0]
      rw [openSOCanonB0_le, canonSubstNum_open_comm x u z d hxz huz a,
        canonSubstNum_open_comm x u z d hxz huz b]
  | .lt a b => by
      rw [openSOCanonB0_lt]
      dsimp only [canonSubstB0]
      rw [openSOCanonB0_lt, canonSubstNum_open_comm x u z d hxz huz a,
        canonSubstNum_open_comm x u z d hxz huz b]
  | .mem t k r => by
      rw [openSOCanonB0_mem]
      dsimp only [canonSubstB0]
      rw [openSOCanonB0_mem, canonSubstNum_open_comm x u z d hxz huz t]
  | .const _ => rfl
  | .neg c => by
      dsimp only [openSOCanonB0, canonSubstB0]
      rw [canonSubstB0_open_comm x u z d hxz huz c]
  | .and a b | .or a b => by
      dsimp only [openSOCanonB0, canonSubstB0]
      rw [canonSubstB0_open_comm x u z d hxz huz a, canonSubstB0_open_comm x u z d hxz huz b]
  | .bAll b c => by
      rw [openSOCanonB0_bAll]
      dsimp only [canonSubstB0]
      rw [openSOCanonB0_bAll, canonSubstNum_open_comm x u z d hxz huz b,
        canonSubstB0_open_comm x u z (d + 1) hxz huz c]
  | .bEx b c => by
      rw [openSOCanonB0_bEx]
      dsimp only [canonSubstB0]
      rw [openSOCanonB0_bEx, canonSubstNum_open_comm x u z d hxz huz b,
        canonSubstB0_open_comm x u z (d + 1) hxz huz c]

private theorem canonSubst_open_comm (x u z : Nat) (hxz : x ≠ z) (huz : u ≠ z) :
    ∀ (d : Nat) (c : SOCanon), canonSubst x u (openSOCanon z d c) = openSOCanon z d (canonSubst x u c)
  | d, .s0 c => congrArg SOCanon.s0 (canonSubstB0_open_comm x u z d hxz huz c)
  | d, .neg c => congrArg SOCanon.neg (canonSubst_open_comm x u z hxz huz d c)
  | d, .and a b | d, .or a b | d, .imp a b => by
      dsimp only [openSOCanon, canonSubst]
      rw [canonSubst_open_comm x u z hxz huz d a, canonSubst_open_comm x u z hxz huz d b]
  | d, .bAll b c => by
      rw [openSOCanon_bAll]
      dsimp only [canonSubst]
      rw [openSOCanon_bAll, canonSubstNum_open_comm x u z d hxz huz b,
        canonSubst_open_comm x u z hxz huz (d + 1) c]
  | d, .bEx b c => by
      rw [openSOCanon_bEx]
      dsimp only [canonSubst]
      rw [openSOCanon_bEx, canonSubstNum_open_comm x u z d hxz huz b,
        canonSubst_open_comm x u z hxz huz (d + 1) c]
  | d, .exStr b c => by
      rw [openSOCanon_exStr]
      dsimp only [canonSubst]
      rw [openSOCanon_exStr, canonSubstNum_open_comm x u z d hxz huz b,
        canonSubst_open_comm x u z hxz huz d c]
  | d, .allStr b c => by
      rw [openSOCanon_allStr]
      dsimp only [canonSubst]
      rw [openSOCanon_allStr, canonSubstNum_open_comm x u z d hxz huz b,
        canonSubst_open_comm x u z hxz huz d c]

private def viS0ArithEqCongr {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (z₁ z₂ : Nat) (hEq : ViProof i L Γ₀ [.s0 (.eq (.var z₁) (.var z₂))])
    (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (h1 : ∀ ρ L', satArithAtomP ρ L' a → (ρ z₁ = ρ z₂) → satArithAtomP ρ L' b)
    (h2 : ∀ ρ L', satArithAtomP ρ L' b → (ρ z₁ = ρ z₂) → satArithAtomP ρ L' a) :
    ViProof i L (.s0 a :: Γ₀) [.s0 b] × ViProof i L (.s0 b :: Γ₀) [.s0 a] :=
  ⟨viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB])
      (viStructL (by viMem) hEq)
      (viArith2 (.eq (.var z₁) (.var z₂)) a b rfl ha hb
        (fun ρ L' heq ha' => h1 ρ L' ha' heq)
        List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self),
   viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB])
      (viStructL (by viMem) hEq)
      (viArith2 (.eq (.var z₁) (.var z₂)) b a rfl hb ha
        (fun ρ L' heq hb' => h2 ρ L' hb' heq)
        List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)⟩

private theorem evalLen_subst_var_eq (z₁ z₂ : Nat) (t : NumTerm) (ρ L' : Nat → Nat) (heq : ρ z₁ = ρ z₂) :
    (t.substNum z₁ (.var z₂)).evalLen ρ L' = t.evalLen ρ L' := by
  rw [NumTerm.evalLen_substNum]
  have hr : updateEnv ρ z₁ ((NumTerm.var z₂).evalLen ρ L') = ρ := funext fun v => by
    by_cases hv : v = z₁
    · subst hv; simpa [updateEnv, NumTerm.evalLen] using heq.symm
    · simp [updateEnv, hv]
  rw [hr]

private theorem isSigmaOrPiB_bAll_s0 (i y : Nat) (t : NumTerm) (body : SigmaB0Form) :
    IsSigmaOrPiB (max 1 i) (.bAll y t (.s0 body)) = true := by
  rcases (⟨max 1 i - 1, by omega⟩ : ∃ k, max 1 i = k + 1) with ⟨k, hk⟩
  simp only [hk, IsSigmaOrPiB, isSigmaB_succ_bAll, isPiB_succ_bAll, isSigmaB_s0, isPiB_s0, Bool.or_self]

private theorem isSigmaOrPiB_bEx_s0 (i y : Nat) (t : NumTerm) (body : SigmaB0Form) :
    IsSigmaOrPiB (max 1 i) (.bEx y t (.s0 body)) = true := by
  rcases (⟨max 1 i - 1, by omega⟩ : ∃ k, max 1 i = k + 1) with ⟨k, hk⟩
  simp only [hk, IsSigmaOrPiB, isSigmaB_succ_bEx, isPiB_succ_bEx, isSigmaB_s0, isPiB_s0, Bool.or_self]

private theorem isSigmaOrPiB_bAll_substBound {i y : Nat} {t t' : NumTerm} {ψ : SOFormula}
    (h : IsSigmaOrPiB (max 1 i) (.bAll y t ψ) = true) :
    IsSigmaOrPiB (max 1 i) (.bAll y t' ψ) = true := by
  rcases (⟨max 1 i - 1, by omega⟩ : ∃ k, max 1 i = k + 1) with ⟨k, hk⟩
  simp only [hk, IsSigmaOrPiB, isSigmaB_succ_bAll, isPiB_succ_bAll] at h ⊢
  exact h

private theorem isSigmaOrPiB_bEx_substBound {i y : Nat} {t t' : NumTerm} {ψ : SOFormula}
    (h : IsSigmaOrPiB (max 1 i) (.bEx y t ψ) = true) :
    IsSigmaOrPiB (max 1 i) (.bEx y t' ψ) = true := by
  rcases (⟨max 1 i - 1, by omega⟩ : ∃ k, max 1 i = k + 1) with ⟨k, hk⟩
  simp only [hk, IsSigmaOrPiB, isSigmaB_succ_bEx, isPiB_succ_bEx] at h ⊢
  exact h

private theorem numTerm_mapVar_id : ∀ t : NumTerm, t.mapVar id = t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b => by dsimp only [NumTerm.mapVar]; rw [numTerm_mapVar_id a, numTerm_mapVar_id b]
  | .mul a b => by dsimp only [NumTerm.mapVar]; rw [numTerm_mapVar_id a, numTerm_mapVar_id b]

private theorem b0_substNum_eq (x : Nat) (s t₁ t₂ : NumTerm) :
    (SigmaB0Form.eq t₁ t₂).substNum x s = .eq (t₁.substNum x s) (t₂.substNum x s) := by
  dsimp only [SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
  rw [numTerm_mapVar_id, numTerm_mapVar_id]

private theorem b0_substNum_le (x : Nat) (s t₁ t₂ : NumTerm) :
    (SigmaB0Form.le t₁ t₂).substNum x s = .le (t₁.substNum x s) (t₂.substNum x s) := by
  dsimp only [SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
  rw [numTerm_mapVar_id, numTerm_mapVar_id]

private theorem b0_substNum_lt (x : Nat) (s t₁ t₂ : NumTerm) :
    (SigmaB0Form.lt t₁ t₂).substNum x s = .lt (t₁.substNum x s) (t₂.substNum x s) := by
  dsimp only [SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
  rw [numTerm_mapVar_id, numTerm_mapVar_id]

private theorem b0_substNum_mem (x : Nat) (s t : NumTerm) (X : Nat) :
    (SigmaB0Form.mem t X).substNum x s = .mem (t.substNum x s) X := by
  dsimp only [SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
  rw [numTerm_mapVar_id]

private def viS0EqVarCongrAux (i : Nat) : ∀ (n : Nat) (z₁ z₂ : Nat)
    (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
    AllSigmaOrPiB (max 1 i) Γ₀ = true →
    ViProof i L Γ₀ [.s0 (.eq (.var z₁) (.var z₂))] →
    ∀ b : SigmaB0Form, b0QDepth b ≤ n →
      ViProof i L (.s0 b :: Γ₀) [.s0 (b.substNum z₁ (.var z₂))] ×
      ViProof i L (.s0 (b.substNum z₁ (.var z₂)) :: Γ₀) [.s0 b]
  | n, z₁, z₂, L, Γ₀, hΓ₀, hEq, b, hbd => by
      cases b with
      | eq t₁ t₂ =>
          rw [b0_substNum_eq]
          exact viS0ArithEqCongr z₁ z₂ hEq (.eq t₁ t₂)
            (.eq (t₁.substNum z₁ (.var z₂)) (t₂.substNum z₁ (.var z₂))) rfl rfl
            (fun ρ L' ht heq => by
              dsimp only [satArithAtomP] at ht ⊢
              rw [evalLen_subst_var_eq z₁ z₂ t₁ ρ L' heq, evalLen_subst_var_eq z₁ z₂ t₂ ρ L' heq]
              exact ht)
            (fun ρ L' ht heq => by
              dsimp only [satArithAtomP] at ht ⊢
              rw [evalLen_subst_var_eq z₁ z₂ t₁ ρ L' heq, evalLen_subst_var_eq z₁ z₂ t₂ ρ L' heq] at ht
              exact ht)
      | le t₁ t₂ =>
          rw [b0_substNum_le]
          exact viS0ArithEqCongr z₁ z₂ hEq (.le t₁ t₂)
            (.le (t₁.substNum z₁ (.var z₂)) (t₂.substNum z₁ (.var z₂))) rfl rfl
            (fun ρ L' ht heq => by
              dsimp only [satArithAtomP] at ht ⊢
              rw [evalLen_subst_var_eq z₁ z₂ t₁ ρ L' heq, evalLen_subst_var_eq z₁ z₂ t₂ ρ L' heq]
              exact ht)
            (fun ρ L' ht heq => by
              dsimp only [satArithAtomP] at ht ⊢
              rw [evalLen_subst_var_eq z₁ z₂ t₁ ρ L' heq, evalLen_subst_var_eq z₁ z₂ t₂ ρ L' heq] at ht
              exact ht)
      | lt t₁ t₂ =>
          rw [b0_substNum_lt]
          exact viS0ArithEqCongr z₁ z₂ hEq (.lt t₁ t₂)
            (.lt (t₁.substNum z₁ (.var z₂)) (t₂.substNum z₁ (.var z₂))) rfl rfl
            (fun ρ L' ht heq => by
              dsimp only [satArithAtomP] at ht ⊢
              rw [evalLen_subst_var_eq z₁ z₂ t₁ ρ L' heq, evalLen_subst_var_eq z₁ z₂ t₂ ρ L' heq]
              exact ht)
            (fun ρ L' ht heq => by
              dsimp only [satArithAtomP] at ht ⊢
              rw [evalLen_subst_var_eq z₁ z₂ t₁ ρ L' heq, evalLen_subst_var_eq z₁ z₂ t₂ ρ L' heq] at ht
              exact ht)
      | mem t X =>
          rw [b0_substNum_mem]
          let t' := t.substNum z₁ (.var z₂)
          have htEq : ViProof i L Γ₀ [.s0 (.eq t t')] :=
            viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB]) hEq
              (viArith1 (.eq (.var z₁) (.var z₂)) (.eq t t') rfl rfl
                (fun ρ L' heq => by
                  dsimp only [satArithAtomP, t'] at heq ⊢
                  rw [evalLen_subst_var_eq z₁ z₂ t ρ L' heq])
                List.mem_cons_self List.mem_cons_self)
          have htEqRev : ViProof i L Γ₀ [.s0 (.eq t' t)] :=
            viCut1 (.s0 (.eq t t')) (by simp [IsSigmaOrPiB]) htEq
              (viArith1 (.eq t t') (.eq t' t) rfl rfl (fun _ _ h => h.symm)
                List.mem_cons_self List.mem_cons_self)
          refine ⟨viCut1 (.s0 (.eq t t')) (by simp [IsSigmaOrPiB]) (viStructL (by viMem) htEq)
              (viV0Ext (.basicMemCong t t' X)
                (fun _ hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ List.mem_cons_self)
                (fun _ hd => by rw [List.mem_singleton.mp hd]; exact List.mem_cons_self)),
            viCut1 (.s0 (.eq t' t)) (by simp [IsSigmaOrPiB]) (viStructL (by viMem) htEqRev)
              (viV0Ext (.basicMemCong t' t X)
                (fun _ hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ List.mem_cons_self)
                (fun _ hd => by rw [List.mem_singleton.mp hd]; exact List.mem_cons_self))⟩
      | const c =>
          exact ⟨viStruct (by viMem) (by viMem) (.ax _), viStruct (by viMem) (by viMem) (.ax _)⟩
      | neg φ =>
          cases n with
          | zero => simp [b0QDepth] at hbd
          | succ m =>
              have p := viS0EqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq φ (by simp [b0QDepth] at hbd; omega)
              exact viS0WrapLiftPair (.neg φ) (.neg (φ.substNum z₁ (.var z₂))) (viNegPair p)
      | and φ ψ =>
          cases n with
          | zero => simp [b0QDepth] at hbd
          | succ m =>
              have p1 := viS0EqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq φ (by simp [b0QDepth] at hbd; omega)
              have p2 := viS0EqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq ψ (by simp [b0QDepth] at hbd; omega)
              let A' : SigmaB0Form := .and (φ.substNum z₁ (.var z₂)) (ψ.substNum z₁ (.var z₂))
              have hcan : toSOCanonSO (fun _ => none) (fun _ => none)
                    (.s0 ((SigmaB0Form.and φ ψ).substNum z₁ (.var z₂))) =
                  toSOCanonSO (fun _ => none) (fun _ => none) (.s0 A') := by
                dsimp only [toSOCanonSO, A']
                congr 1
                rw [toSOCanonB0_substNum_var_canon z₁ z₂ (.and φ ψ) _ _ rfl rfl]
                dsimp only [toSOCanonB0, canonSubstB0]
                rw [← toSOCanonB0_substNum_var_canon z₁ z₂ φ _ _ rfl rfl,
                  ← toSOCanonB0_substNum_var_canon z₁ z₂ ψ _ _ rfl rfl]
              exact viCanonWrapPair (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB])
                (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB]) rfl hcan
                (viS0WrapLiftPair (.and φ ψ)
                  (.and (φ.substNum z₁ (.var z₂)) (ψ.substNum z₁ (.var z₂))) (viAndPair p1 p2))
      | or φ ψ =>
          cases n with
          | zero => simp [b0QDepth] at hbd
          | succ m =>
              have p1 := viS0EqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq φ (by simp [b0QDepth] at hbd; omega)
              have p2 := viS0EqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq ψ (by simp [b0QDepth] at hbd; omega)
              let A' : SigmaB0Form := .or (φ.substNum z₁ (.var z₂)) (ψ.substNum z₁ (.var z₂))
              have hcan : toSOCanonSO (fun _ => none) (fun _ => none)
                    (.s0 ((SigmaB0Form.or φ ψ).substNum z₁ (.var z₂))) =
                  toSOCanonSO (fun _ => none) (fun _ => none) (.s0 A') := by
                dsimp only [toSOCanonSO, A']
                congr 1
                rw [toSOCanonB0_substNum_var_canon z₁ z₂ (.or φ ψ) _ _ rfl rfl]
                dsimp only [toSOCanonB0, canonSubstB0]
                rw [← toSOCanonB0_substNum_var_canon z₁ z₂ φ _ _ rfl rfl,
                  ← toSOCanonB0_substNum_var_canon z₁ z₂ ψ _ _ rfl rfl]
              exact viCanonWrapPair (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB])
                (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB]) rfl hcan
                (viS0WrapLiftPair (.or φ ψ)
                  (.or (φ.substNum z₁ (.var z₂)) (ψ.substNum z₁ (.var z₂))) (viOrPair p1 p2))
      | bAll y t body =>
          cases n with
          | zero => simp [b0QDepth] at hbd
          | succ m =>
              by_cases hgt : (SigmaB0Form.bAll y t body).maxVar < z₁
              · have hf : b0HasFreeNum z₁ (.bAll y t body) = false := by
                  cases hf0 : b0HasFreeNum z₁ (.bAll y t body)
                  · rfl
                  · have := b0HasFreeNum_le_maxVar _ z₁ hf0; omega
                have hcan : toSOCanonSO (fun _ => none) (fun _ => none)
                      (.s0 ((SigmaB0Form.bAll y t body).substNum z₁ (.var z₂))) =
                    toSOCanonSO (fun _ => none) (fun _ => none) (.s0 (.bAll y t body)) :=
                  congrArg SOCanon.s0 (toSOCanonB0_substNum_unused _ z₁ (.var z₂) _ _ hf)
                exact ⟨viStruct (by viMem) (by viMem)
                    (viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) hcan.symm),
                  viStruct (by viMem) (by viMem)
                    (viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) hcan)⟩
              · by_cases hy1 : y = z₁
                · subst hy1
                  let t' := t.substNum y (.var z₂)
                  let A' : SigmaB0Form := .bAll y t' body
                  have hcan : toSOCanonSO (fun _ => none) (fun _ => none)
                        (.s0 ((SigmaB0Form.bAll y t body).substNum y (.var z₂))) =
                      toSOCanonSO (fun _ => none) (fun _ => none) (.s0 A') := by
                    dsimp only [toSOCanonSO, A']
                    congr 1
                    rw [toSOCanonB0_substNum_var_canon y z₂ (.bAll y t body) _ _ rfl rfl]
                    dsimp only [toSOCanonB0, canonSubstB0]
                    rw [← toSOCanonNum_substNum_var_canon y z₂ t _ _ rfl rfl]
                    exact congrArg _ (canonSubstB0_self_of_bound y z₂ body (pushDBEnv y (fun _ => none))
                      (fun _ => none) ⟨0, by simp [pushDBEnv]⟩)
                  have htEq : ViProof i L Γ₀ [.s0 (.eq t t')] :=
                    viCut1 (.s0 (.eq (.var y) (.var z₂))) (by simp [IsSigmaOrPiB]) hEq
                      (viArith1 (.eq (.var y) (.var z₂)) (.eq t t') rfl rfl
                        (fun ρ L' heq => by
                          dsimp only [satArithAtomP, t'] at heq ⊢
                          rw [evalLen_subst_var_eq y z₂ t ρ L' heq])
                        List.mem_cons_self List.mem_cons_self)
                  have htEqRev : ViProof i L Γ₀ [.s0 (.eq t' t)] :=
                    viCut1 (.s0 (.eq t t')) (by simp [IsSigmaOrPiB]) htEq
                      (viArith1 (.eq t t') (.eq t' t) rfl rfl (fun _ _ h => h.symm)
                        List.mem_cons_self List.mem_cons_self)
                  let z := max (lenCtxMaxNumVar L) (max (soListMaxNumVar Γ₀)
                    (max (SOFormula.bAll y t (.s0 body)).maxNumVar
                      (SOFormula.bAll y t' (.s0 body)).maxNumVar)) + 1
                  have hf1 : (∀ p ∈ L, p.2.maxVar < z) ∧ t'.maxVar < z ∧
                      (SOFormula.s0 body).maxNumVar < z ∧
                      (∀ γ ∈ (SOFormula.bAll y t (.s0 body) :: Γ₀), γ.maxNumVar < z) ∧
                      (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z) :=
                    ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     fun γ hγ => by
                       rcases List.mem_cons.mp hγ with rfl | hγ'
                       · dsimp [z]; omega
                       · have := soListMaxNumVar_mem hγ'; dsimp [z]; omega,
                     fun _ h => absurd h List.not_mem_nil⟩
                  have hf2 : (∀ p ∈ L, p.2.maxVar < z) ∧ t.maxVar < z ∧
                      (SOFormula.s0 body).maxNumVar < z ∧
                      (∀ γ ∈ (SOFormula.bAll y t' (.s0 body) :: Γ₀), γ.maxNumVar < z) ∧
                      (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z) :=
                    ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     fun γ hγ => by
                       rcases List.mem_cons.mp hγ with rfl | hγ'
                       · dsimp [z]; omega
                       · have := soListMaxNumVar_mem hγ'; dsimp [z]; omega,
                     fun _ h => absurd h List.not_mem_nil⟩
                  have pLift : ViProof i L (.bAll y t (.s0 body) :: Γ₀) [.bAll y t' (.s0 body)] ×
                      ViProof i L (.bAll y t' (.s0 body) :: Γ₀) [.bAll y t (.s0 body)] :=
                    ⟨viBAllStepDir y y z t t' (.s0 body) (.s0 body) (.s0 (body.substNum y (.var z)))
                        (.s0 (body.substNum y (.var z))) hΓ₀ (isSigmaOrPiB_bAll_s0 i y t body)
                        (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB]) hf1 htEq (.ax _)
                        (viStruct (by viMem) (by viMem) (.ax _)) (.ax _),
                     viBAllStepDir y y z t' t (.s0 body) (.s0 body) (.s0 (body.substNum y (.var z)))
                        (.s0 (body.substNum y (.var z))) hΓ₀ (isSigmaOrPiB_bAll_s0 i y t' body)
                        (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB]) hf2 htEqRev (.ax _)
                        (viStruct (by viMem) (by viMem) (.ax _)) (.ax _)⟩
                  exact viCanonWrapPair (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB])
                    (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB]) rfl hcan
                    (viS0WrapLiftPair (.bAll y t body) (.bAll y t' body) pLift)
                · let nextN := max (SigmaB0Form.bAll y t body).maxVar (NumTerm.var z₂).maxVar + 1
                  let t_f := t.mapVar id
                  let body_f := (SigmaB0Form.freshen (updateEnv id y nextN) (nextN + 1) body).1
                  let t' := t_f.substNum z₁ (.var z₂)
                  let body' := body_f.substNumRaw z₁ (.var z₂)
                  let A' : SigmaB0Form := .bAll nextN t' body'
                  have heqA' : (SigmaB0Form.bAll y t body).substNum z₁ (.var z₂) = A' := by
                    have hne : max (SigmaB0Form.bAll y t body).maxVar (NumTerm.var z₂).maxVar + 1 ≠ z₁ := by
                      omega
                    dsimp only [SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
                      A', nextN, t_f, body_f, t', body']
                    simp only [hne, ↓reduceIte]
                  have hcanEq := toSOCanonB0_substNum_var_canon z₁ z₂ (.bAll y t body)
                    (fun _ => none) (fun _ => none) rfl rfl
                  rw [heqA'] at hcanEq
                  have hcanBody : toSOCanonB0 (pushDBEnv nextN (fun _ => none)) (fun _ => none) body' =
                      canonSubstB0 z₁ z₂ (toSOCanonB0 (pushDBEnv y (fun _ => none)) (fun _ => none) body) := by
                    dsimp only [A', toSOCanonB0, canonSubstB0] at hcanEq
                    exact (SOCanonB0.bAll.inj hcanEq).2
                  let z := max (lenCtxMaxNumVar L) (max (soListMaxNumVar Γ₀)
                    (max (SOFormula.bAll y t (.s0 body)).maxNumVar
                      (max (SOFormula.bAll nextN t' (.s0 body')).maxNumVar (max z₁ z₂)))) + 1
                  have htEq : ViProof i L Γ₀ [.s0 (.eq t t')] :=
                    viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB]) hEq
                      (viArith1 (.eq (.var z₁) (.var z₂)) (.eq t t') rfl rfl
                        (fun ρ L' heq => by
                          dsimp only [satArithAtomP, t', t_f] at heq ⊢
                          rw [numTerm_mapVar_id t]
                          exact (evalLen_subst_var_eq z₁ z₂ t ρ L' heq).symm)
                        List.mem_cons_self List.mem_cons_self)
                  have htEqRev : ViProof i L Γ₀ [.s0 (.eq t' t)] :=
                    viCut1 (.s0 (.eq t t')) (by simp [IsSigmaOrPiB]) htEq
                      (viArith1 (.eq t t') (.eq t' t) rfl rfl (fun _ _ h => h.symm)
                        List.mem_cons_self List.mem_cons_self)
                  let mid_l := body.substNum y (.var z)
                  let mid_r := mid_l.substNum z₁ (.var z₂)
                  have hpMid := viS0EqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq mid_l
                    (by rw [b0QDepth_substNum]; simp [b0QDepth] at hbd; omega)
                  have hcanMid : toSOCanonSO (fun _ => none) (fun _ => none) (.s0 (body'.substNum nextN (.var z))) =
                      toSOCanonSO (fun _ => none) (fun _ => none) (.s0 mid_r) := by
                    dsimp only [toSOCanonSO, mid_r, mid_l]
                    congr 1
                    rw [toSOCanonB0_substNum_open_push nextN z body', hcanBody,
                      ← canonSubstB0_open_comm z₁ z₂ z 0 (by dsimp [z]; omega) (by dsimp [z]; omega),
                      ← toSOCanonB0_substNum_open_push y z body,
                      ← toSOCanonB0_substNum_var_canon z₁ z₂ (body.substNum y (.var z)) _ _ rfl rfl]
                  have hBrR1 : ViProof i L [.s0 mid_r] [.s0 (body'.substNum nextN (.var z))] :=
                    viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) hcanMid.symm
                  have hBrL2 : ViProof i L [.s0 (body'.substNum nextN (.var z))] [.s0 mid_r] :=
                    viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) hcanMid
                  have hf1 : (∀ p ∈ L, p.2.maxVar < z) ∧ t'.maxVar < z ∧
                      (SOFormula.s0 body').maxNumVar < z ∧
                      (∀ γ ∈ (SOFormula.bAll y t (.s0 body) :: Γ₀), γ.maxNumVar < z) ∧
                      (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z) :=
                    ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     fun γ hγ => by
                       rcases List.mem_cons.mp hγ with rfl | hγ'
                       · dsimp [z]; omega
                       · have := soListMaxNumVar_mem hγ'; dsimp [z]; omega,
                     fun _ h => absurd h List.not_mem_nil⟩
                  have hf2 : (∀ p ∈ L, p.2.maxVar < z) ∧ t.maxVar < z ∧
                      (SOFormula.s0 body).maxNumVar < z ∧
                      (∀ γ ∈ (SOFormula.bAll nextN t' (.s0 body') :: Γ₀), γ.maxNumVar < z) ∧
                      (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z) :=
                    ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     fun γ hγ => by
                       rcases List.mem_cons.mp hγ with rfl | hγ'
                       · dsimp [z]; omega
                       · have := soListMaxNumVar_mem hγ'; dsimp [z]; omega,
                     fun _ h => absurd h List.not_mem_nil⟩
                  have pLift : ViProof i L (.bAll y t (.s0 body) :: Γ₀) [.bAll nextN t' (.s0 body')] ×
                      ViProof i L (.bAll nextN t' (.s0 body') :: Γ₀) [.bAll y t (.s0 body)] :=
                    ⟨viBAllStepDir y nextN z t t' (.s0 body) (.s0 body') (.s0 mid_l) (.s0 mid_r)
                        hΓ₀ (isSigmaOrPiB_bAll_s0 i y t body) (by simp [IsSigmaOrPiB])
                        (by simp [IsSigmaOrPiB]) hf1 htEq (.ax _) (viStructL (by viMem) hpMid.1) hBrR1,
                     viBAllStepDir nextN y z t' t (.s0 body') (.s0 body) (.s0 mid_r) (.s0 mid_l)
                        hΓ₀ (isSigmaOrPiB_bAll_s0 i nextN t' body') (by simp [IsSigmaOrPiB])
                        (by simp [IsSigmaOrPiB]) hf2 htEqRev hBrL2 (viStructL (by viMem) hpMid.2) (.ax _)⟩
                  rw [heqA']
                  exact viS0WrapLiftPair (.bAll y t body) (.bAll nextN t' body') pLift
      | bEx y t body =>
          cases n with
          | zero => simp [b0QDepth] at hbd
          | succ m =>
              by_cases hgt : (SigmaB0Form.bEx y t body).maxVar < z₁
              · have hf : b0HasFreeNum z₁ (.bEx y t body) = false := by
                  cases hf0 : b0HasFreeNum z₁ (.bEx y t body)
                  · rfl
                  · have := b0HasFreeNum_le_maxVar _ z₁ hf0; omega
                have hcan : toSOCanonSO (fun _ => none) (fun _ => none)
                      (.s0 ((SigmaB0Form.bEx y t body).substNum z₁ (.var z₂))) =
                    toSOCanonSO (fun _ => none) (fun _ => none) (.s0 (.bEx y t body)) :=
                  congrArg SOCanon.s0 (toSOCanonB0_substNum_unused _ z₁ (.var z₂) _ _ hf)
                exact ⟨viStruct (by viMem) (by viMem)
                    (viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) hcan.symm),
                  viStruct (by viMem) (by viMem)
                    (viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) hcan)⟩
              · by_cases hy1 : y = z₁
                · subst hy1
                  let t' := t.substNum y (.var z₂)
                  let A' : SigmaB0Form := .bEx y t' body
                  have hcan : toSOCanonSO (fun _ => none) (fun _ => none)
                        (.s0 ((SigmaB0Form.bEx y t body).substNum y (.var z₂))) =
                      toSOCanonSO (fun _ => none) (fun _ => none) (.s0 A') := by
                    dsimp only [toSOCanonSO, A']
                    congr 1
                    rw [toSOCanonB0_substNum_var_canon y z₂ (.bEx y t body) _ _ rfl rfl]
                    dsimp only [toSOCanonB0, canonSubstB0]
                    rw [← toSOCanonNum_substNum_var_canon y z₂ t _ _ rfl rfl]
                    exact congrArg _ (canonSubstB0_self_of_bound y z₂ body (pushDBEnv y (fun _ => none))
                      (fun _ => none) ⟨0, by simp [pushDBEnv]⟩)
                  have htEq : ViProof i L Γ₀ [.s0 (.eq t t')] :=
                    viCut1 (.s0 (.eq (.var y) (.var z₂))) (by simp [IsSigmaOrPiB]) hEq
                      (viArith1 (.eq (.var y) (.var z₂)) (.eq t t') rfl rfl
                        (fun ρ L' heq => by
                          dsimp only [satArithAtomP, t'] at heq ⊢
                          rw [evalLen_subst_var_eq y z₂ t ρ L' heq])
                        List.mem_cons_self List.mem_cons_self)
                  have htEqRev : ViProof i L Γ₀ [.s0 (.eq t' t)] :=
                    viCut1 (.s0 (.eq t t')) (by simp [IsSigmaOrPiB]) htEq
                      (viArith1 (.eq t t') (.eq t' t) rfl rfl (fun _ _ h => h.symm)
                        List.mem_cons_self List.mem_cons_self)
                  let z := max (lenCtxMaxNumVar L) (max (soListMaxNumVar Γ₀)
                    (max (SOFormula.bEx y t (.s0 body)).maxNumVar
                      (SOFormula.bEx y t' (.s0 body)).maxNumVar)) + 1
                  have hf1 : (∀ p ∈ L, p.2.maxVar < z) ∧ t.maxVar < z ∧
                      (SOFormula.s0 body).maxNumVar < z ∧
                      (∀ γ ∈ Γ₀, γ.maxNumVar < z) ∧
                      (∀ δ ∈ ([SOFormula.bEx y t' (.s0 body)] : List SOFormula), δ.maxNumVar < z) :=
                    ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     fun γ hγ => by have := soListMaxNumVar_mem hγ; dsimp [z]; omega,
                     fun δ hδ => by rw [List.mem_singleton.mp hδ]; dsimp [z]; omega⟩
                  have hf2 : (∀ p ∈ L, p.2.maxVar < z) ∧ t'.maxVar < z ∧
                      (SOFormula.s0 body).maxNumVar < z ∧
                      (∀ γ ∈ Γ₀, γ.maxNumVar < z) ∧
                      (∀ δ ∈ ([SOFormula.bEx y t (.s0 body)] : List SOFormula), δ.maxNumVar < z) :=
                    ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     fun γ hγ => by have := soListMaxNumVar_mem hγ; dsimp [z]; omega,
                     fun δ hδ => by rw [List.mem_singleton.mp hδ]; dsimp [z]; omega⟩
                  have pLift : ViProof i L (.bEx y t (.s0 body) :: Γ₀) [.bEx y t' (.s0 body)] ×
                      ViProof i L (.bEx y t' (.s0 body) :: Γ₀) [.bEx y t (.s0 body)] :=
                    ⟨viBExStepDir y y z t t' (.s0 body) (.s0 body) (.s0 (body.substNum y (.var z)))
                        (.s0 (body.substNum y (.var z))) hΓ₀ (isSigmaOrPiB_bEx_s0 i y t' body)
                        (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB]) hf1 htEq (.ax _)
                        (viStruct (by viMem) (by viMem) (.ax _)) (.ax _),
                     viBExStepDir y y z t' t (.s0 body) (.s0 body) (.s0 (body.substNum y (.var z)))
                        (.s0 (body.substNum y (.var z))) hΓ₀ (isSigmaOrPiB_bEx_s0 i y t body)
                        (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB]) hf2 htEqRev (.ax _)
                        (viStruct (by viMem) (by viMem) (.ax _)) (.ax _)⟩
                  exact viCanonWrapPair (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB])
                    (by simp [IsSigmaOrPiB]) (by simp [IsSigmaOrPiB]) rfl hcan
                    (viS0WrapLiftPair (.bEx y t body) (.bEx y t' body) pLift)
                · let nextN := max (SigmaB0Form.bEx y t body).maxVar (NumTerm.var z₂).maxVar + 1
                  let t_f := t.mapVar id
                  let body_f := (SigmaB0Form.freshen (updateEnv id y nextN) (nextN + 1) body).1
                  let t' := t_f.substNum z₁ (.var z₂)
                  let body' := body_f.substNumRaw z₁ (.var z₂)
                  let A' : SigmaB0Form := .bEx nextN t' body'
                  have heqA' : (SigmaB0Form.bEx y t body).substNum z₁ (.var z₂) = A' := by
                    have hne : max (SigmaB0Form.bEx y t body).maxVar (NumTerm.var z₂).maxVar + 1 ≠ z₁ := by
                      omega
                    dsimp only [SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
                      A', nextN, t_f, body_f, t', body']
                    simp only [hne, ↓reduceIte]
                  have hcanEq := toSOCanonB0_substNum_var_canon z₁ z₂ (.bEx y t body)
                    (fun _ => none) (fun _ => none) rfl rfl
                  rw [heqA'] at hcanEq
                  have hcanBody : toSOCanonB0 (pushDBEnv nextN (fun _ => none)) (fun _ => none) body' =
                      canonSubstB0 z₁ z₂ (toSOCanonB0 (pushDBEnv y (fun _ => none)) (fun _ => none) body) := by
                    dsimp only [A', toSOCanonB0, canonSubstB0] at hcanEq
                    exact (SOCanonB0.bEx.inj hcanEq).2
                  let z := max (lenCtxMaxNumVar L) (max (soListMaxNumVar Γ₀)
                    (max (SOFormula.bEx y t (.s0 body)).maxNumVar
                      (max (SOFormula.bEx nextN t' (.s0 body')).maxNumVar (max z₁ z₂)))) + 1
                  have htEq : ViProof i L Γ₀ [.s0 (.eq t t')] :=
                    viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB]) hEq
                      (viArith1 (.eq (.var z₁) (.var z₂)) (.eq t t') rfl rfl
                        (fun ρ L' heq => by
                          dsimp only [satArithAtomP, t', t_f] at heq ⊢
                          rw [numTerm_mapVar_id t]
                          exact (evalLen_subst_var_eq z₁ z₂ t ρ L' heq).symm)
                        List.mem_cons_self List.mem_cons_self)
                  have htEqRev : ViProof i L Γ₀ [.s0 (.eq t' t)] :=
                    viCut1 (.s0 (.eq t t')) (by simp [IsSigmaOrPiB]) htEq
                      (viArith1 (.eq t t') (.eq t' t) rfl rfl (fun _ _ h => h.symm)
                        List.mem_cons_self List.mem_cons_self)
                  let mid_l := body.substNum y (.var z)
                  let mid_r := mid_l.substNum z₁ (.var z₂)
                  have hpMid := viS0EqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq mid_l
                    (by rw [b0QDepth_substNum]; simp [b0QDepth] at hbd; omega)
                  have hcanMid : toSOCanonSO (fun _ => none) (fun _ => none) (.s0 (body'.substNum nextN (.var z))) =
                      toSOCanonSO (fun _ => none) (fun _ => none) (.s0 mid_r) := by
                    dsimp only [toSOCanonSO, mid_r, mid_l]
                    congr 1
                    rw [toSOCanonB0_substNum_open_push nextN z body', hcanBody,
                      ← canonSubstB0_open_comm z₁ z₂ z 0 (by dsimp [z]; omega) (by dsimp [z]; omega),
                      ← toSOCanonB0_substNum_open_push y z body,
                      ← toSOCanonB0_substNum_var_canon z₁ z₂ (body.substNum y (.var z)) _ _ rfl rfl]
                  have hBrR1 : ViProof i L [.s0 mid_r] [.s0 (body'.substNum nextN (.var z))] :=
                    viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) hcanMid.symm
                  have hBrL2 : ViProof i L [.s0 (body'.substNum nextN (.var z))] [.s0 mid_r] :=
                    viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) hcanMid
                  have hf1 : (∀ p ∈ L, p.2.maxVar < z) ∧ t.maxVar < z ∧
                      (SOFormula.s0 body).maxNumVar < z ∧
                      (∀ γ ∈ Γ₀, γ.maxNumVar < z) ∧
                      (∀ δ ∈ ([SOFormula.bEx nextN t' (.s0 body')] : List SOFormula), δ.maxNumVar < z) :=
                    ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     fun γ hγ => by have := soListMaxNumVar_mem hγ; dsimp [z]; omega,
                     fun δ hδ => by rw [List.mem_singleton.mp hδ]; dsimp [z]; omega⟩
                  have hf2 : (∀ p ∈ L, p.2.maxVar < z) ∧ t'.maxVar < z ∧
                      (SOFormula.s0 body').maxNumVar < z ∧
                      (∀ γ ∈ Γ₀, γ.maxNumVar < z) ∧
                      (∀ δ ∈ ([SOFormula.bEx y t (.s0 body)] : List SOFormula), δ.maxNumVar < z) :=
                    ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     by dsimp [z, SOFormula.maxNumVar]; omega,
                     fun γ hγ => by have := soListMaxNumVar_mem hγ; dsimp [z]; omega,
                     fun δ hδ => by rw [List.mem_singleton.mp hδ]; dsimp [z]; omega⟩
                  have pLift : ViProof i L (.bEx y t (.s0 body) :: Γ₀) [.bEx nextN t' (.s0 body')] ×
                      ViProof i L (.bEx nextN t' (.s0 body') :: Γ₀) [.bEx y t (.s0 body)] :=
                    ⟨viBExStepDir y nextN z t t' (.s0 body) (.s0 body') (.s0 mid_l) (.s0 mid_r)
                        hΓ₀ (isSigmaOrPiB_bEx_s0 i nextN t' body') (by simp [IsSigmaOrPiB])
                        (by simp [IsSigmaOrPiB]) hf1 htEq (.ax _) (viStructL (by viMem) hpMid.1) hBrR1,
                     viBExStepDir nextN y z t' t (.s0 body') (.s0 body) (.s0 mid_r) (.s0 mid_l)
                        hΓ₀ (isSigmaOrPiB_bEx_s0 i y t body) (by simp [IsSigmaOrPiB])
                        (by simp [IsSigmaOrPiB]) hf2 htEqRev hBrL2 (viStructL (by viMem) hpMid.2) (.ax _)⟩
                  rw [heqA']
                  exact viS0WrapLiftPair (.bEx y t body) (.bEx nextN t' body') pLift

private theorem toSOCanonSO_freshen_rank (M S : Nat) (ψ : SOFormula) {k : Nat}
    (hM : ψ.maxNumVar < M) (hS : ψ.maxStrVar < S) (hrank : IsSigmaOrPiB k ψ = true) :
    IsSigmaOrPiB k (ψ.freshen id id M S).1 = true := by
  have hc := (toSOCanonSO_freshen ψ id id M S
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    (fun _ _ h => by cases h) (fun _ _ => by dsimp [id]; omega)
    (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)).symm
  rw [← isSigmaOrPiB_eq_of_toSOCanonSO hc k]; exact hrank

private theorem toSOCanonSO_freshen_extStr_substStr (W Z M S : Nat) (t : NumTerm) (ψ : SOFormula)
    (hM1 : ψ.maxNumVar < M) (hM2 : t.maxVar < M)
    (hS0 : ψ.maxStrVar < S) (hS1 : numTermMaxStrVar t < S) (hS2 : W < S) (hS3 : Z < S) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.freshen id id M S).1.substStr W (extStrDef Z t)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ.substStr W (extStrDef Z t)) := by
  have h1 := toSOCanonSO_substStr_template W (extStrDef Z t) ψ M S
    (by dsimp [extStrDef, SigmaB0StrDef.maxVar, SigmaB0Form.maxVar, NumTerm.maxVar]; omega)
    (by dsimp [extStrDef, strDefMaxStrVar, numTermMaxStrVar, sigmaB0MaxStrVar]; omega)
  have h2 := toSOCanonSO_substStrRaw_eq_substStr W (extStrDef Z t) (ψ.freshen id id M S).1
    (soBoundsGe_mono' (n₁ := (extStrDef Z t).maxVar + 1) (n₂ := M)
      (s₁ := max W (strDefMaxStrVar (extStrDef Z t)) + 1) (s₂ := S)
      (by dsimp [extStrDef, SigmaB0StrDef.maxVar, SigmaB0Form.maxVar, NumTerm.maxVar]; omega)
      (by dsimp [extStrDef, strDefMaxStrVar, numTermMaxStrVar, sigmaB0MaxStrVar]; omega)
      _ (soFreshen_boundsGe ψ id id M S))
  exact (h2.symm.trans h1.symm)

private def viExStrEqDir {i W Z : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (t_l t_r : NumTerm) (ψ_l ψ_r midA midB χ_r : SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZtl : t_l.hasStrVar Z = false)
    (hZΓ : ∀ γ ∈ Γ₀, γ.hasFreeStrVar Z = false)
    (hZφr : (SOFormula.exStr W t_r ψ_r).hasFreeStrVar Z = false)
    (hZψl : Z = W ∨ ψ_l.hasStrVar Z = false)
    (hEqStr : ViProof i ((Z, t_l) :: L) Γ₀ [.s0 (.eq (.len Z) t_r)])
    (hψl_rank : IsSigmaOrPiB (max 1 i) ψ_l = true)
    (hmidA_rank : IsSigmaOrPiB (max 1 i) midA = true)
    (hmidB_rank : IsSigmaOrPiB (max 1 i) midB = true)
    (hχ_r_rank : IsSigmaOrPiB (max 1 i) χ_r = true)
    (hχ_r_bds : SOFormula.boundsGe 0 (max W Z + 1) χ_r)
    (hcanStart : toSOCanonSO (fun _ => none) (fun _ => none) (ψ_l.renameStr W Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) midA)
    (hpMid : ViProof i ((Z, t_l) :: L) (midA :: Γ₀) [midB])
    (hcan1 : toSOCanonSO (fun _ => none) (fun _ => none) midB =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ_r.renameStr W Z))
    (hcan2 : toSOCanonSO (fun _ => none) (fun _ => none) (χ_r.substStr W (extStrDef Z t_r)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ_r.substStr W (extStrDef Z t_r))) :
    ViProof i L (.exStr W t_l ψ_l :: Γ₀) [.exStr W t_r ψ_r] := by
  have hRen := (vi_extStrDef_rename_pair W Z t_r Γ₀ hΓ₀ hEqStr χ_r hχ_r_rank hχ_r_bds).2
  have hRenRank : IsSigmaOrPiB (max 1 i) (χ_r.renameStr W Z) = true := by simpa using hχ_r_rank
  have hSubRank : IsSigmaOrPiB (max 1 i) (χ_r.substStr W (extStrDef Z t_r)) = true := by
    simpa using hχ_r_rank
  refine .exStrL W Z t_l ψ_l hZL hZtl hZΓ (fun δ hδ => by rw [List.mem_singleton.mp hδ]; exact hZφr) hZψl
    (.exStrR W t_r ψ_r (extStrDef Z t_r) rfl ?_)
  exact viCut1 midA hmidA_rank
    (viStructL (by viMem) (viOfSOCanon (ψ_l.renameStr W Z) midA (by simpa using hψl_rank) hcanStart))
    (viCut1 midB hmidB_rank (viStructL (by viMem) hpMid)
      (viCut1 (χ_r.renameStr W Z) hRenRank (viStructL (by viMem) (viOfSOCanon midB _ hmidB_rank hcan1))
        (viCut1 (χ_r.substStr W (extStrDef Z t_r)) hSubRank (viStructL (by viMem) hRen)
          (viStructL (by viMem) (viOfSOCanon _ _ hSubRank hcan2)))))

private def viAllStrEqDir {i W Z : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (t_l t_r : NumTerm) (ψ_l ψ_r midA midB χ_l : SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZtr : t_r.hasStrVar Z = false)
    (hZφl : (SOFormula.allStr W t_l ψ_l).hasFreeStrVar Z = false)
    (hZΓ : ∀ γ ∈ Γ₀, γ.hasFreeStrVar Z = false)
    (hZψr : Z = W ∨ ψ_r.hasStrVar Z = false)
    (hEqStr : ViProof i ((Z, t_r) :: L) Γ₀ [.s0 (.eq (.len Z) t_l)])
    (hψl_rank : IsSigmaOrPiB (max 1 i) ψ_l = true)
    (hχ_l_rank : IsSigmaOrPiB (max 1 i) χ_l = true)
    (hmidA_rank : IsSigmaOrPiB (max 1 i) midA = true)
    (hmidB_rank : IsSigmaOrPiB (max 1 i) midB = true)
    (hχ_l_bds : SOFormula.boundsGe 0 (max W Z + 1) χ_l)
    (hcan1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ_l.substStr W (extStrDef Z t_l)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ_l.substStr W (extStrDef Z t_l)))
    (hcan2 : toSOCanonSO (fun _ => none) (fun _ => none) (χ_l.renameStr W Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) midA)
    (hpMid : ViProof i ((Z, t_r) :: L) (midA :: Γ₀) [midB])
    (hcanEnd : toSOCanonSO (fun _ => none) (fun _ => none) midB =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ_r.renameStr W Z)) :
    ViProof i L (.allStr W t_l ψ_l :: Γ₀) [.allStr W t_r ψ_r] := by
  have hRen := (vi_extStrDef_rename_pair W Z t_l Γ₀ hΓ₀ hEqStr χ_l hχ_l_rank hχ_l_bds).1
  have hSubRank : IsSigmaOrPiB (max 1 i) (χ_l.substStr W (extStrDef Z t_l)) = true := by
    simpa using hχ_l_rank
  have hRenRank : IsSigmaOrPiB (max 1 i) (χ_l.renameStr W Z) = true := by simpa using hχ_l_rank
  refine .allStrR W Z t_r ψ_r hZL hZtr
    (fun γ hγ => by rcases List.mem_cons.mp hγ with rfl | hγ'; exact hZφl; exact hZΓ γ hγ')
    (fun _ h => absurd h List.not_mem_nil) hZψr
    (.allStrL W t_l ψ_l (extStrDef Z t_l) rfl ?_)
  exact viCut1 (χ_l.substStr W (extStrDef Z t_l)) hSubRank
    (viStructL (by viMem) (viOfSOCanon _ _ (by simpa using hψl_rank) hcan1))
    (viCut1 (χ_l.renameStr W Z) hRenRank (viStructL (by viMem) hRen)
      (viCut1 midA hmidA_rank (viStructL (by viMem) (viOfSOCanon _ midA hRenRank hcan2))
        (viCut1 midB hmidB_rank (viStructL (by viMem) hpMid)
          (viStructL (by viMem) (viOfSOCanon midB _ hmidB_rank hcanEnd)))))

private def viExStrEqPair {i z₁ z₂ W Z : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (t t' : NumTerm) (ht' : t' = t.substNum z₁ (.var z₂))
    (ψ ψ' : SOFormula) (hψ' : ψ' = ψ.substNum z₁ (.var z₂))
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.var z₁) (.var z₂))])
    (hψrank : IsSigmaOrPiB (max 1 i) ψ = true) (hψ'rank : IsSigmaOrPiB (max 1 i) ψ' = true)
    (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZΓ : ∀ γ ∈ Γ₀, γ.hasFreeStrVar Z = false)
    (hZmax : max (SOFormula.exStr W t ψ).maxStrVar (max (SOFormula.exStr W t' ψ').maxStrVar W) < Z)
    (hpMid1 : ViProof i ((Z, t) :: L) (ψ.renameStr W Z :: Γ₀)
      [(ψ.renameStr W Z).substNum z₁ (.var z₂)])
    (hpMid2 : ViProof i ((Z, t') :: L) ((ψ.renameStr W Z).substNum z₁ (.var z₂) :: Γ₀)
      [ψ.renameStr W Z]) :
    ViProof i L (.exStr W t ψ :: Γ₀) [.exStr W t' ψ'] ×
    ViProof i L (.exStr W t' ψ' :: Γ₀) [.exStr W t ψ] := by
  have hZtl : t.hasStrVar Z = false := numTerm_hasStrVar_of_gt t
    (by dsimp [SOFormula.maxStrVar] at hZmax; omega)
  have hZtr : t'.hasStrVar Z = false := numTerm_hasStrVar_of_gt t'
    (by dsimp [SOFormula.maxStrVar] at hZmax; omega)
  have hZφl : (SOFormula.exStr W t ψ).hasFreeStrVar Z = false :=
    SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ (by omega))
  have hZφr : (SOFormula.exStr W t' ψ').hasFreeStrVar Z = false :=
    SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ (by omega))
  have hZψl : Z = W ∨ ψ.hasStrVar Z = false := Or.inr
    (SOFormula.hasStrVar_of_gt ψ (by dsimp [SOFormula.maxStrVar] at hZmax; omega))
  have hZψr : Z = W ∨ ψ'.hasStrVar Z = false := Or.inr
    (SOFormula.hasStrVar_of_gt ψ' (by dsimp [SOFormula.maxStrVar] at hZmax; omega))
  let mid_l := ψ.renameStr W Z
  let mid_r := mid_l.substNum z₁ (.var z₂)
  have hmidLRank : IsSigmaOrPiB (max 1 i) mid_l = true := by simpa [mid_l] using hψrank
  have hmidRRank : IsSigmaOrPiB (max 1 i) mid_r = true := by simpa [mid_r] using hmidLRank
  let M := max ψ.maxNumVar (max ψ'.maxNumVar (max t.maxVar (max t'.maxVar (max Z (max z₁ z₂))))) + 1
  let S := max ψ.maxStrVar (max ψ'.maxStrVar (max W Z)) + 1
  let χ_r := (ψ'.freshen id id M S).1
  let χ_l := (ψ.freshen id id M S).1
  have hχrRank : IsSigmaOrPiB (max 1 i) χ_r = true :=
    toSOCanonSO_freshen_rank M S ψ' (by dsimp [M]; omega) (by dsimp [S]; omega) hψ'rank
  have hχlRank : IsSigmaOrPiB (max 1 i) χ_l = true :=
    toSOCanonSO_freshen_rank M S ψ (by dsimp [M]; omega) (by dsimp [S]; omega) hψrank
  have hEqStr1 : ViProof i ((Z, t) :: L) Γ₀ [.s0 (.eq (.len Z) t')] :=
    viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB]) (.weakLen (Z, t) hEq)
      (viCut1 (.s0 (.eq (.len Z) t)) (by simp [IsSigmaOrPiB]) (.lenAx Z t List.mem_cons_self)
        (viArith2 (.eq (.len Z) t) (.eq (.var z₁) (.var z₂)) (.eq (.len Z) t') rfl rfl rfl
          (fun ρ L' hl heq => by
            dsimp only [satArithAtomP] at hl heq ⊢
            rw [ht', evalLen_subst_var_eq z₁ z₂ t ρ L' heq]; exact hl)
          List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  have hEqStr2 : ViProof i ((Z, t') :: L) Γ₀ [.s0 (.eq (.len Z) t)] :=
    viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB]) (.weakLen (Z, t') hEq)
      (viCut1 (.s0 (.eq (.len Z) t')) (by simp [IsSigmaOrPiB]) (.lenAx Z t' List.mem_cons_self)
        (viArith2 (.eq (.len Z) t') (.eq (.var z₁) (.var z₂)) (.eq (.len Z) t) rfl rfl rfl
          (fun ρ L' hl heq => by
            dsimp only [satArithAtomP] at hl heq ⊢
            rw [ht', evalLen_subst_var_eq z₁ z₂ t ρ L' heq] at hl; exact hl)
          List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  have hZψb : Z = W ∨ ψ.hasBoundStrVar Z = false :=
    hZψl.imp id (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ)
  have hZψ'b : Z = W ∨ ψ'.hasBoundStrVar Z = false :=
    hZψr.imp id (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ')
  have hcomm : toSOCanonSO (fun _ => none) (fun _ => none) (ψ'.renameStr W Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) mid_r := by
    subst hψ'
    exact toSOCanonSO_renameStr_substNum_comm W Z z₁ z₂ ψ hZψ'b hZψb
  have hcanR1 : toSOCanonSO (fun _ => none) (fun _ => none) mid_r =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ_r.renameStr W Z) :=
    hcomm.symm.trans (toSOCanonSO_renameStr_open_freshen W Z ψ' M S
      (by dsimp [M]; omega) (by dsimp [S]; omega) hZψ'b)
  have hcanR2 : toSOCanonSO (fun _ => none) (fun _ => none) (χ_r.substStr W (extStrDef Z t')) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ'.substStr W (extStrDef Z t')) :=
    toSOCanonSO_freshen_extStr_substStr W Z M S t' ψ' (by dsimp [M]; omega) (by dsimp [M]; omega)
      (by dsimp [S]; omega)
      (by dsimp [S, SOFormula.maxStrVar] at hZmax ⊢; omega) (by dsimp [S]; omega) (by dsimp [S]; omega)
  have hcanL1 : toSOCanonSO (fun _ => none) (fun _ => none) mid_l =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ_l.renameStr W Z) :=
    toSOCanonSO_renameStr_open_freshen W Z ψ M S (by dsimp [M]; omega) (by dsimp [S]; omega) hZψb
  have hcanL2 : toSOCanonSO (fun _ => none) (fun _ => none) (χ_l.substStr W (extStrDef Z t)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ.substStr W (extStrDef Z t)) :=
    toSOCanonSO_freshen_extStr_substStr W Z M S t ψ (by dsimp [M]; omega) (by dsimp [M]; omega)
      (by dsimp [S]; omega)
      (by dsimp [S, SOFormula.maxStrVar] at hZmax ⊢; omega) (by dsimp [S]; omega) (by dsimp [S]; omega)
  exact ⟨viExStrEqDir t t' ψ ψ' mid_l mid_r χ_r hΓ₀ hZL hZtl hZΓ hZφr hZψl hEqStr1 hψrank
      hmidLRank hmidRRank hχrRank (soBoundsGe_mono' (Nat.zero_le _) (by dsimp [S]; omega) χ_r
        (soFreshen_boundsGe ψ' id id M S)) rfl hpMid1 hcanR1 hcanR2,
    viExStrEqDir t' t ψ' ψ mid_r mid_l χ_l hΓ₀ hZL hZtr hZΓ hZφl hZψr hEqStr2 hψ'rank
      hmidRRank hmidLRank hχlRank (soBoundsGe_mono' (Nat.zero_le _) (by dsimp [S]; omega) χ_l
        (soFreshen_boundsGe ψ id id M S)) hcomm hpMid2 hcanL1 hcanL2⟩

private def viAllStrEqPair {i z₁ z₂ W Z : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (t t' : NumTerm) (ht' : t' = t.substNum z₁ (.var z₂))
    (ψ ψ' : SOFormula) (hψ' : ψ' = ψ.substNum z₁ (.var z₂))
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.var z₁) (.var z₂))])
    (hψrank : IsSigmaOrPiB (max 1 i) ψ = true) (hψ'rank : IsSigmaOrPiB (max 1 i) ψ' = true)
    (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZΓ : ∀ γ ∈ Γ₀, γ.hasFreeStrVar Z = false)
    (hZmax : max (SOFormula.allStr W t ψ).maxStrVar (max (SOFormula.allStr W t' ψ').maxStrVar W) < Z)
    (hpMid1 : ViProof i ((Z, t') :: L) (ψ.renameStr W Z :: Γ₀)
      [(ψ.renameStr W Z).substNum z₁ (.var z₂)])
    (hpMid2 : ViProof i ((Z, t) :: L) ((ψ.renameStr W Z).substNum z₁ (.var z₂) :: Γ₀)
      [ψ.renameStr W Z]) :
    ViProof i L (.allStr W t ψ :: Γ₀) [.allStr W t' ψ'] ×
    ViProof i L (.allStr W t' ψ' :: Γ₀) [.allStr W t ψ] := by
  have hZtl : t.hasStrVar Z = false := numTerm_hasStrVar_of_gt t
    (by dsimp [SOFormula.maxStrVar] at hZmax; omega)
  have hZtr : t'.hasStrVar Z = false := numTerm_hasStrVar_of_gt t'
    (by dsimp [SOFormula.maxStrVar] at hZmax; omega)
  have hZφl : (SOFormula.allStr W t ψ).hasFreeStrVar Z = false :=
    SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ (by omega))
  have hZφr : (SOFormula.allStr W t' ψ').hasFreeStrVar Z = false :=
    SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ (by omega))
  have hZψl : Z = W ∨ ψ.hasStrVar Z = false := Or.inr
    (SOFormula.hasStrVar_of_gt ψ (by dsimp [SOFormula.maxStrVar] at hZmax; omega))
  have hZψr : Z = W ∨ ψ'.hasStrVar Z = false := Or.inr
    (SOFormula.hasStrVar_of_gt ψ' (by dsimp [SOFormula.maxStrVar] at hZmax; omega))
  let mid_l := ψ.renameStr W Z
  let mid_r := mid_l.substNum z₁ (.var z₂)
  have hmidLRank : IsSigmaOrPiB (max 1 i) mid_l = true := by simpa [mid_l] using hψrank
  have hmidRRank : IsSigmaOrPiB (max 1 i) mid_r = true := by simpa [mid_r] using hmidLRank
  let M := max ψ.maxNumVar (max ψ'.maxNumVar (max t.maxVar (max t'.maxVar (max Z (max z₁ z₂))))) + 1
  let S := max ψ.maxStrVar (max ψ'.maxStrVar (max W Z)) + 1
  let χ_r := (ψ'.freshen id id M S).1
  let χ_l := (ψ.freshen id id M S).1
  have hχrRank : IsSigmaOrPiB (max 1 i) χ_r = true :=
    toSOCanonSO_freshen_rank M S ψ' (by dsimp [M]; omega) (by dsimp [S]; omega) hψ'rank
  have hχlRank : IsSigmaOrPiB (max 1 i) χ_l = true :=
    toSOCanonSO_freshen_rank M S ψ (by dsimp [M]; omega) (by dsimp [S]; omega) hψrank
  have hEqStr1 : ViProof i ((Z, t') :: L) Γ₀ [.s0 (.eq (.len Z) t)] :=
    viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB]) (.weakLen (Z, t') hEq)
      (viCut1 (.s0 (.eq (.len Z) t')) (by simp [IsSigmaOrPiB]) (.lenAx Z t' List.mem_cons_self)
        (viArith2 (.eq (.len Z) t') (.eq (.var z₁) (.var z₂)) (.eq (.len Z) t) rfl rfl rfl
          (fun ρ L' hl heq => by
            dsimp only [satArithAtomP] at hl heq ⊢
            rw [ht', evalLen_subst_var_eq z₁ z₂ t ρ L' heq] at hl; exact hl)
          List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  have hEqStr2 : ViProof i ((Z, t) :: L) Γ₀ [.s0 (.eq (.len Z) t')] :=
    viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB]) (.weakLen (Z, t) hEq)
      (viCut1 (.s0 (.eq (.len Z) t)) (by simp [IsSigmaOrPiB]) (.lenAx Z t List.mem_cons_self)
        (viArith2 (.eq (.len Z) t) (.eq (.var z₁) (.var z₂)) (.eq (.len Z) t') rfl rfl rfl
          (fun ρ L' hl heq => by
            dsimp only [satArithAtomP] at hl heq ⊢
            rw [ht', evalLen_subst_var_eq z₁ z₂ t ρ L' heq]; exact hl)
          List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  have hZψb : Z = W ∨ ψ.hasBoundStrVar Z = false :=
    hZψl.imp id (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ)
  have hZψ'b : Z = W ∨ ψ'.hasBoundStrVar Z = false :=
    hZψr.imp id (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ')
  have hcomm : toSOCanonSO (fun _ => none) (fun _ => none) mid_r =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ'.renameStr W Z) := by
    subst hψ'
    exact (toSOCanonSO_renameStr_substNum_comm W Z z₁ z₂ ψ hZψ'b hZψb).symm
  have hcanL1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ.substStr W (extStrDef Z t)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ_l.substStr W (extStrDef Z t)) :=
    (toSOCanonSO_freshen_extStr_substStr W Z M S t ψ (by dsimp [M]; omega) (by dsimp [M]; omega)
      (by dsimp [S]; omega)
      (by dsimp [S, SOFormula.maxStrVar] at hZmax ⊢; omega) (by dsimp [S]; omega) (by dsimp [S]; omega)).symm
  have hcanL2 : toSOCanonSO (fun _ => none) (fun _ => none) (χ_l.renameStr W Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) mid_l :=
    (toSOCanonSO_renameStr_open_freshen W Z ψ M S (by dsimp [M]; omega) (by dsimp [S]; omega) hZψb).symm
  have hcanR1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ'.substStr W (extStrDef Z t')) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ_r.substStr W (extStrDef Z t')) :=
    (toSOCanonSO_freshen_extStr_substStr W Z M S t' ψ' (by dsimp [M]; omega) (by dsimp [M]; omega)
      (by dsimp [S]; omega)
      (by dsimp [S, SOFormula.maxStrVar] at hZmax ⊢; omega) (by dsimp [S]; omega) (by dsimp [S]; omega)).symm
  have hcanR2 : toSOCanonSO (fun _ => none) (fun _ => none) (χ_r.renameStr W Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) mid_r :=
    (toSOCanonSO_renameStr_open_freshen W Z ψ' M S
      (by dsimp [M]; omega) (by dsimp [S]; omega) hZψ'b).symm.trans hcomm.symm
  exact ⟨viAllStrEqDir t t' ψ ψ' mid_l mid_r χ_l hΓ₀ hZL hZtr hZφl hZΓ hZψr hEqStr1 hψrank
      hχlRank hmidLRank hmidRRank (soBoundsGe_mono' (Nat.zero_le _) (by dsimp [S]; omega) χ_l
        (soFreshen_boundsGe ψ id id M S)) hcanL1 hcanL2 hpMid1 hcomm,
    viAllStrEqDir t' t ψ' ψ mid_r mid_l χ_r hΓ₀ hZL hZtl hZφr hZΓ hZψl hEqStr2 hψ'rank
      hχrRank hmidRRank hmidLRank (soBoundsGe_mono' (Nat.zero_le _) (by dsimp [S]; omega) χ_r
        (soFreshen_boundsGe ψ' id id M S)) hcanR1 hcanR2 hpMid2 rfl⟩

private def viSOEqVarCongrAux (i : Nat) : ∀ (n : Nat) (z₁ z₂ : Nat)
    (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
    AllSigmaOrPiB (max 1 i) Γ₀ = true →
    ViProof i L Γ₀ [.s0 (.eq (.var z₁) (.var z₂))] →
    ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
      ViProof i L (φ :: Γ₀) [φ.substNum z₁ (.var z₂)] ×
      ViProof i L (φ.substNum z₁ (.var z₂) :: Γ₀) [φ]
  | n, z₁, z₂, L, Γ₀, hΓ₀, hEq, φ, hqd, hrank => by
      cases φ with
      | s0 b =>
          exact viS0EqVarCongrAux i (b0QDepth b) z₁ z₂ L Γ₀ hΓ₀ hEq b (Nat.le_refl _)
      | neg ψ =>
          cases n with
          | zero => simp [SOFormula.soQDepth] at hqd
          | succ m =>
              have hψ : IsSigmaOrPiB (max 1 i) ψ = true := by simpa using hrank
              have p := viSOEqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq ψ
                (by simp [SOFormula.soQDepth] at hqd; omega) hψ
              exact viNegPair p
      | and a b =>
          cases n with
          | zero => simp [SOFormula.soQDepth] at hqd
          | succ m =>
              have ⟨ha, hb⟩ := isSigmaOrPiB_and_elim hrank
              have pa := viSOEqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq a
                (by simp [SOFormula.soQDepth] at hqd; omega) ha
              have pb := viSOEqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq b
                (by simp [SOFormula.soQDepth] at hqd; omega) hb
              exact viAndPair pa pb
      | or a b =>
          cases n with
          | zero => simp [SOFormula.soQDepth] at hqd
          | succ m =>
              have ⟨ha, hb⟩ := isSigmaOrPiB_or_elim hrank
              have pa := viSOEqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq a
                (by simp [SOFormula.soQDepth] at hqd; omega) ha
              have pb := viSOEqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq b
                (by simp [SOFormula.soQDepth] at hqd; omega) hb
              exact viOrPair pa pb
      | imp a b =>
          cases n with
          | zero => simp [SOFormula.soQDepth] at hqd
          | succ m =>
              have ⟨ha, hb⟩ := isSigmaOrPiB_imp_elim hrank
              have pa := viSOEqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq a
                (by simp [SOFormula.soQDepth] at hqd; omega) ha
              have pb := viSOEqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq b
                (by simp [SOFormula.soQDepth] at hqd; omega) hb
              exact viImpPair pa pb
      | bAll y t ψ =>
          cases n with
          | zero => simp [SOFormula.soQDepth] at hqd
          | succ m =>
              have hψrank : IsSigmaOrPiB (max 1 i) ψ = true := isSigmaOrPiB_bAll_elim hrank
              by_cases hy1 : y = z₁
              · subst hy1
                let t' := t.substNum y (.var z₂)
                have hR : (SOFormula.bAll y t ψ).substNum y (.var z₂) = .bAll y t' ψ := by
                  simp [SOFormula.substNum, t']
                rw [hR]
                have htEq : ViProof i L Γ₀ [.s0 (.eq t t')] :=
                  viCut1 (.s0 (.eq (.var y) (.var z₂))) (by simp [IsSigmaOrPiB]) hEq
                    (viArith1 (.eq (.var y) (.var z₂)) (.eq t t') rfl rfl
                      (fun ρ L' heq => by
                        dsimp only [satArithAtomP, t'] at heq ⊢
                        rw [evalLen_subst_var_eq y z₂ t ρ L' heq])
                      List.mem_cons_self List.mem_cons_self)
                have htEqRev : ViProof i L Γ₀ [.s0 (.eq t' t)] :=
                  viCut1 (.s0 (.eq t t')) (by simp [IsSigmaOrPiB]) htEq
                    (viArith1 (.eq t t') (.eq t' t) rfl rfl (fun _ _ h => h.symm)
                      List.mem_cons_self List.mem_cons_self)
                let z := max (lenCtxMaxNumVar L) (max (soListMaxNumVar Γ₀)
                  (max (SOFormula.bAll y t ψ).maxNumVar (SOFormula.bAll y t' ψ).maxNumVar)) + 1
                have hf1 : (∀ p ∈ L, p.2.maxVar < z) ∧ t'.maxVar < z ∧ ψ.maxNumVar < z ∧
                    (∀ γ ∈ (SOFormula.bAll y t ψ :: Γ₀), γ.maxNumVar < z) ∧
                    (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z) :=
                  ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   fun γ hγ => by
                     rcases List.mem_cons.mp hγ with rfl | hγ'
                     · dsimp [z]; omega
                     · have := soListMaxNumVar_mem hγ'; dsimp [z]; omega,
                   fun _ h => absurd h List.not_mem_nil⟩
                have hf2 : (∀ p ∈ L, p.2.maxVar < z) ∧ t.maxVar < z ∧ ψ.maxNumVar < z ∧
                    (∀ γ ∈ (SOFormula.bAll y t' ψ :: Γ₀), γ.maxNumVar < z) ∧
                    (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z) :=
                  ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   fun γ hγ => by
                     rcases List.mem_cons.mp hγ with rfl | hγ'
                     · dsimp [z]; omega
                     · have := soListMaxNumVar_mem hγ'; dsimp [z]; omega,
                   fun _ h => absurd h List.not_mem_nil⟩
                have hrankR : IsSigmaOrPiB (max 1 i) (.bAll y t' ψ) = true :=
                  isSigmaOrPiB_bAll_substBound hrank
                have hmidRank : IsSigmaOrPiB (max 1 i) (ψ.substNum y (.var z)) = true := by
                  simpa using hψrank
                exact ⟨viBAllStepDir y y z t t' ψ ψ _ _ hΓ₀ hrank hmidRank hmidRank hf1 htEq (.ax _)
                    (viStruct (by viMem) (by viMem) (.ax _)) (.ax _),
                  viBAllStepDir y y z t' t ψ ψ _ _ hΓ₀ hrankR hmidRank hmidRank hf2 htEqRev (.ax _)
                    (viStruct (by viMem) (by viMem) (.ax _)) (.ax _)⟩
              · let t' := t.substNum z₁ (.var z₂)
                let nextN := max ψ.maxNumVar (max z₁ (max y (NumTerm.var z₂).maxVar)) + 1
                let nextS := max ψ.maxStrVar (numTermMaxStrVar (.var z₂)) + 1
                let bVar := if y ≤ (NumTerm.var z₂).maxVar then nextN else y
                let bodyR := if y ≤ (NumTerm.var z₂).maxVar then
                  (ψ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.substNumRaw z₁ (.var z₂)
                  else ψ.substNum z₁ (.var z₂)
                have heqφr : (SOFormula.bAll y t ψ).substNum z₁ (.var z₂) = .bAll bVar t' bodyR := by
                  dsimp only [SOFormula.substNum, t', bVar, bodyR]
                  simp only [hy1, ↓reduceIte]
                  split_ifs with h1 <;> rfl
                have hrankR : IsSigmaOrPiB (max 1 i) (.bAll bVar t' bodyR) = true := by
                  rw [← heqφr]; simpa using hrank
                have hcanEq := toSOCanonSO_substNum_var_canon z₁ z₂ (.bAll y t ψ)
                  (fun _ => none) (fun _ => none) rfl rfl
                rw [heqφr] at hcanEq
                have hcanBody : toSOCanonSO (pushDBEnv bVar (fun _ => none)) (fun _ => none) bodyR =
                    canonSubst z₁ z₂ (toSOCanonSO (pushDBEnv y (fun _ => none)) (fun _ => none) ψ) := by
                  dsimp only [toSOCanonSO, canonSubst] at hcanEq
                  exact (SOCanon.bAll.inj hcanEq).2
                let z := max (lenCtxMaxNumVar L) (max (soListMaxNumVar Γ₀)
                  (max (SOFormula.bAll bVar t' bodyR).maxNumVar
                    (max (SOFormula.bAll y t ψ).maxNumVar (max z₁ z₂)))) + 1
                have htEq : ViProof i L Γ₀ [.s0 (.eq t t')] :=
                  viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB]) hEq
                    (viArith1 (.eq (.var z₁) (.var z₂)) (.eq t t') rfl rfl
                      (fun ρ L' heq => by
                        dsimp only [satArithAtomP, t'] at heq ⊢
                        rw [evalLen_subst_var_eq z₁ z₂ t ρ L' heq])
                      List.mem_cons_self List.mem_cons_self)
                have htEqRev : ViProof i L Γ₀ [.s0 (.eq t' t)] :=
                  viCut1 (.s0 (.eq t t')) (by simp [IsSigmaOrPiB]) htEq
                    (viArith1 (.eq t t') (.eq t' t) rfl rfl (fun _ _ h => h.symm)
                      List.mem_cons_self List.mem_cons_self)
                let mid_l := ψ.substNum y (.var z)
                let mid_r := mid_l.substNum z₁ (.var z₂)
                have hpMid := viSOEqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq mid_l
                  (by rw [soQDepth_substNum]; simp [SOFormula.soQDepth] at hqd; omega)
                  (by simpa [mid_l] using hψrank)
                have hcanMid : toSOCanonSO (fun _ => none) (fun _ => none) (bodyR.substNum bVar (.var z)) =
                    toSOCanonSO (fun _ => none) (fun _ => none) mid_r := by
                  dsimp only [mid_r, mid_l]
                  rw [toSOCanonSO_substNum_open0 bVar z bodyR, hcanBody,
                    ← canonSubst_open_comm z₁ z₂ z (by dsimp [z]; omega) (by dsimp [z]; omega) 0,
                    ← toSOCanonSO_substNum_open0 y z ψ,
                    ← toSOCanonSO_substNum_var_canon z₁ z₂ (ψ.substNum y (.var z)) _ _ rfl rfl]
                have hmidLRank : IsSigmaOrPiB (max 1 i) mid_l = true := by simpa [mid_l] using hψrank
                have hmidRRank : IsSigmaOrPiB (max 1 i) mid_r = true := by simpa [mid_r] using hmidLRank
                have hbodyRRank : IsSigmaOrPiB (max 1 i) bodyR = true :=
                  isSigmaOrPiB_bAll_elim hrankR
                have hBrR1 : ViProof i L [mid_r] [bodyR.substNum bVar (.var z)] :=
                  viOfSOCanon _ _ hmidRRank hcanMid.symm
                have hBrL2 : ViProof i L [bodyR.substNum bVar (.var z)] [mid_r] :=
                  viOfSOCanon _ _ (by simpa using hbodyRRank) hcanMid
                have hf1 : (∀ p ∈ L, p.2.maxVar < z) ∧ t'.maxVar < z ∧ bodyR.maxNumVar < z ∧
                    (∀ γ ∈ (SOFormula.bAll y t ψ :: Γ₀), γ.maxNumVar < z) ∧
                    (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z) :=
                  ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   fun γ hγ => by
                     rcases List.mem_cons.mp hγ with rfl | hγ'
                     · dsimp [z]; omega
                     · have := soListMaxNumVar_mem hγ'; dsimp [z]; omega,
                   fun _ h => absurd h List.not_mem_nil⟩
                have hf2 : (∀ p ∈ L, p.2.maxVar < z) ∧ t.maxVar < z ∧ ψ.maxNumVar < z ∧
                    (∀ γ ∈ (SOFormula.bAll bVar t' bodyR :: Γ₀), γ.maxNumVar < z) ∧
                    (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z) :=
                  ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   fun γ hγ => by
                     rcases List.mem_cons.mp hγ with rfl | hγ'
                     · dsimp [z]; omega
                     · have := soListMaxNumVar_mem hγ'; dsimp [z]; omega,
                   fun _ h => absurd h List.not_mem_nil⟩
                rw [heqφr]
                exact ⟨viBAllStepDir y bVar z t t' ψ bodyR mid_l mid_r hΓ₀ hrank hmidLRank hmidRRank
                    hf1 htEq (.ax _) (viStructL (by viMem) hpMid.1) hBrR1,
                  viBAllStepDir bVar y z t' t bodyR ψ mid_r mid_l hΓ₀ hrankR hmidRRank hmidLRank
                    hf2 htEqRev hBrL2 (viStructL (by viMem) hpMid.2) (.ax _)⟩
      | bEx y t ψ =>
          cases n with
          | zero => simp [SOFormula.soQDepth] at hqd
          | succ m =>
              have hψrank : IsSigmaOrPiB (max 1 i) ψ = true := isSigmaOrPiB_bEx_elim hrank
              by_cases hy1 : y = z₁
              · subst hy1
                let t' := t.substNum y (.var z₂)
                have hR : (SOFormula.bEx y t ψ).substNum y (.var z₂) = .bEx y t' ψ := by
                  simp [SOFormula.substNum, t']
                rw [hR]
                have htEq : ViProof i L Γ₀ [.s0 (.eq t t')] :=
                  viCut1 (.s0 (.eq (.var y) (.var z₂))) (by simp [IsSigmaOrPiB]) hEq
                    (viArith1 (.eq (.var y) (.var z₂)) (.eq t t') rfl rfl
                      (fun ρ L' heq => by
                        dsimp only [satArithAtomP, t'] at heq ⊢
                        rw [evalLen_subst_var_eq y z₂ t ρ L' heq])
                      List.mem_cons_self List.mem_cons_self)
                have htEqRev : ViProof i L Γ₀ [.s0 (.eq t' t)] :=
                  viCut1 (.s0 (.eq t t')) (by simp [IsSigmaOrPiB]) htEq
                    (viArith1 (.eq t t') (.eq t' t) rfl rfl (fun _ _ h => h.symm)
                      List.mem_cons_self List.mem_cons_self)
                let z := max (lenCtxMaxNumVar L) (max (soListMaxNumVar Γ₀)
                  (max (SOFormula.bEx y t ψ).maxNumVar (SOFormula.bEx y t' ψ).maxNumVar)) + 1
                have hf1 : (∀ p ∈ L, p.2.maxVar < z) ∧ t.maxVar < z ∧ ψ.maxNumVar < z ∧
                    (∀ γ ∈ Γ₀, γ.maxNumVar < z) ∧
                    (∀ δ ∈ ([SOFormula.bEx y t' ψ] : List SOFormula), δ.maxNumVar < z) :=
                  ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   fun γ hγ => by have := soListMaxNumVar_mem hγ; dsimp [z]; omega,
                   fun δ hδ => by rw [List.mem_singleton.mp hδ]; dsimp [z]; omega⟩
                have hf2 : (∀ p ∈ L, p.2.maxVar < z) ∧ t'.maxVar < z ∧ ψ.maxNumVar < z ∧
                    (∀ γ ∈ Γ₀, γ.maxNumVar < z) ∧
                    (∀ δ ∈ ([SOFormula.bEx y t ψ] : List SOFormula), δ.maxNumVar < z) :=
                  ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   fun γ hγ => by have := soListMaxNumVar_mem hγ; dsimp [z]; omega,
                   fun δ hδ => by rw [List.mem_singleton.mp hδ]; dsimp [z]; omega⟩
                have hrankR : IsSigmaOrPiB (max 1 i) (.bEx y t' ψ) = true :=
                  isSigmaOrPiB_bEx_substBound hrank
                have hmidRank : IsSigmaOrPiB (max 1 i) (ψ.substNum y (.var z)) = true := by
                  simpa using hψrank
                exact ⟨viBExStepDir y y z t t' ψ ψ _ _ hΓ₀ hrankR hmidRank hmidRank hf1 htEq (.ax _)
                    (viStruct (by viMem) (by viMem) (.ax _)) (.ax _),
                  viBExStepDir y y z t' t ψ ψ _ _ hΓ₀ hrank hmidRank hmidRank hf2 htEqRev (.ax _)
                    (viStruct (by viMem) (by viMem) (.ax _)) (.ax _)⟩
              · let t' := t.substNum z₁ (.var z₂)
                let nextN := max ψ.maxNumVar (max z₁ (max y (NumTerm.var z₂).maxVar)) + 1
                let nextS := max ψ.maxStrVar (numTermMaxStrVar (.var z₂)) + 1
                let bVar := if y ≤ (NumTerm.var z₂).maxVar then nextN else y
                let bodyR := if y ≤ (NumTerm.var z₂).maxVar then
                  (ψ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.substNumRaw z₁ (.var z₂)
                  else ψ.substNum z₁ (.var z₂)
                have heqφr : (SOFormula.bEx y t ψ).substNum z₁ (.var z₂) = .bEx bVar t' bodyR := by
                  dsimp only [SOFormula.substNum, t', bVar, bodyR]
                  simp only [hy1, ↓reduceIte]
                  split_ifs with h1 <;> rfl
                have hrankR : IsSigmaOrPiB (max 1 i) (.bEx bVar t' bodyR) = true := by
                  rw [← heqφr]; simpa using hrank
                have hcanEq := toSOCanonSO_substNum_var_canon z₁ z₂ (.bEx y t ψ)
                  (fun _ => none) (fun _ => none) rfl rfl
                rw [heqφr] at hcanEq
                have hcanBody : toSOCanonSO (pushDBEnv bVar (fun _ => none)) (fun _ => none) bodyR =
                    canonSubst z₁ z₂ (toSOCanonSO (pushDBEnv y (fun _ => none)) (fun _ => none) ψ) := by
                  dsimp only [toSOCanonSO, canonSubst] at hcanEq
                  exact (SOCanon.bEx.inj hcanEq).2
                let z := max (lenCtxMaxNumVar L) (max (soListMaxNumVar Γ₀)
                  (max (SOFormula.bEx bVar t' bodyR).maxNumVar
                    (max (SOFormula.bEx y t ψ).maxNumVar (max z₁ z₂)))) + 1
                have htEq : ViProof i L Γ₀ [.s0 (.eq t t')] :=
                  viCut1 (.s0 (.eq (.var z₁) (.var z₂))) (by simp [IsSigmaOrPiB]) hEq
                    (viArith1 (.eq (.var z₁) (.var z₂)) (.eq t t') rfl rfl
                      (fun ρ L' heq => by
                        dsimp only [satArithAtomP, t'] at heq ⊢
                        rw [evalLen_subst_var_eq z₁ z₂ t ρ L' heq])
                      List.mem_cons_self List.mem_cons_self)
                have htEqRev : ViProof i L Γ₀ [.s0 (.eq t' t)] :=
                  viCut1 (.s0 (.eq t t')) (by simp [IsSigmaOrPiB]) htEq
                    (viArith1 (.eq t t') (.eq t' t) rfl rfl (fun _ _ h => h.symm)
                      List.mem_cons_self List.mem_cons_self)
                let mid_l := ψ.substNum y (.var z)
                let mid_r := mid_l.substNum z₁ (.var z₂)
                have hpMid := viSOEqVarCongrAux i m z₁ z₂ L Γ₀ hΓ₀ hEq mid_l
                  (by rw [soQDepth_substNum]; simp [SOFormula.soQDepth] at hqd; omega)
                  (by simpa [mid_l] using hψrank)
                have hcanMid : toSOCanonSO (fun _ => none) (fun _ => none) (bodyR.substNum bVar (.var z)) =
                    toSOCanonSO (fun _ => none) (fun _ => none) mid_r := by
                  dsimp only [mid_r, mid_l]
                  rw [toSOCanonSO_substNum_open0 bVar z bodyR, hcanBody,
                    ← canonSubst_open_comm z₁ z₂ z (by dsimp [z]; omega) (by dsimp [z]; omega) 0,
                    ← toSOCanonSO_substNum_open0 y z ψ,
                    ← toSOCanonSO_substNum_var_canon z₁ z₂ (ψ.substNum y (.var z)) _ _ rfl rfl]
                have hmidLRank : IsSigmaOrPiB (max 1 i) mid_l = true := by simpa [mid_l] using hψrank
                have hmidRRank : IsSigmaOrPiB (max 1 i) mid_r = true := by simpa [mid_r] using hmidLRank
                have hbodyRRank : IsSigmaOrPiB (max 1 i) bodyR = true :=
                  isSigmaOrPiB_bEx_elim hrankR
                have hBrR1 : ViProof i L [mid_r] [bodyR.substNum bVar (.var z)] :=
                  viOfSOCanon _ _ hmidRRank hcanMid.symm
                have hBrL2 : ViProof i L [bodyR.substNum bVar (.var z)] [mid_r] :=
                  viOfSOCanon _ _ (by simpa using hbodyRRank) hcanMid
                have hf1 : (∀ p ∈ L, p.2.maxVar < z) ∧ t.maxVar < z ∧ ψ.maxNumVar < z ∧
                    (∀ γ ∈ Γ₀, γ.maxNumVar < z) ∧
                    (∀ δ ∈ ([SOFormula.bEx bVar t' bodyR] : List SOFormula), δ.maxNumVar < z) :=
                  ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   fun γ hγ => by have := soListMaxNumVar_mem hγ; dsimp [z]; omega,
                   fun δ hδ => by rw [List.mem_singleton.mp hδ]; dsimp [z]; omega⟩
                have hf2 : (∀ p ∈ L, p.2.maxVar < z) ∧ t'.maxVar < z ∧ bodyR.maxNumVar < z ∧
                    (∀ γ ∈ Γ₀, γ.maxNumVar < z) ∧
                    (∀ δ ∈ ([SOFormula.bEx y t ψ] : List SOFormula), δ.maxNumVar < z) :=
                  ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   by dsimp [z, SOFormula.maxNumVar]; omega,
                   fun γ hγ => by have := soListMaxNumVar_mem hγ; dsimp [z]; omega,
                   fun δ hδ => by rw [List.mem_singleton.mp hδ]; dsimp [z]; omega⟩
                rw [heqφr]
                exact ⟨viBExStepDir y bVar z t t' ψ bodyR mid_l mid_r hΓ₀ hrankR hmidLRank hmidRRank
                    hf1 htEq (.ax _) (viStructL (by viMem) hpMid.1) hBrR1,
                  viBExStepDir bVar y z t' t bodyR ψ mid_r mid_l hΓ₀ hrank hmidRRank hmidLRank
                    hf2 htEqRev hBrL2 (viStructL (by viMem) hpMid.2) (.ax _)⟩
      | exStr W t ψ =>
          cases n with
          | zero => simp [SOFormula.soQDepth] at hqd
          | succ m =>
              let t' := t.substNum z₁ (.var z₂)
              let ψ' := ψ.substNum z₁ (.var z₂)
              have heqR : (SOFormula.exStr W t ψ).substNum z₁ (.var z₂) = .exStr W t' ψ' := by
                have hfW : (NumTerm.var z₂).hasStrVar W = false := rfl
                simp [SOFormula.substNum, hfW, t', ψ']
              have hψrank : IsSigmaOrPiB (max 1 i) ψ = true := isSigmaOrPiB_exStr_elim hrank
              have hψ'rank : IsSigmaOrPiB (max 1 i) ψ' = true := by simpa [ψ'] using hψrank
              let Z := max (lenCtxMaxStrVar L) (max (soListMaxStrVar Γ₀)
                (max (SOFormula.exStr W t ψ).maxStrVar (max (SOFormula.exStr W t' ψ').maxStrVar W))) + 1
              have hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false :=
                lenCtx_fresh_of_gt (by dsimp [Z]; omega)
              have hZΓ : ∀ γ ∈ Γ₀, γ.hasFreeStrVar Z = false :=
                soList_fresh_of_gt (by dsimp [Z]; omega)
              let mid_l := ψ.renameStr W Z
              have hmidLRank : IsSigmaOrPiB (max 1 i) mid_l = true := by simpa [mid_l] using hψrank
              have hpMid1 := viSOEqVarCongrAux i m z₁ z₂ ((Z, t) :: L) Γ₀ hΓ₀
                (.weakLen (Z, t) hEq) mid_l
                (by rw [soQDepth_renameStr]; simp [SOFormula.soQDepth] at hqd; omega) hmidLRank
              have hpMid2 := viSOEqVarCongrAux i m z₁ z₂ ((Z, t') :: L) Γ₀ hΓ₀
                (.weakLen (Z, t') hEq) mid_l
                (by rw [soQDepth_renameStr]; simp [SOFormula.soQDepth] at hqd; omega) hmidLRank
              rw [heqR]
              exact viExStrEqPair t t' rfl ψ ψ' rfl hΓ₀ hEq hψrank hψ'rank hZL hZΓ
                (by dsimp [Z]; omega) hpMid1.1 hpMid2.2
      | allStr W t ψ =>
          cases n with
          | zero => simp [SOFormula.soQDepth] at hqd
          | succ m =>
              let t' := t.substNum z₁ (.var z₂)
              let ψ' := ψ.substNum z₁ (.var z₂)
              have heqR : (SOFormula.allStr W t ψ).substNum z₁ (.var z₂) = .allStr W t' ψ' := by
                have hfW : (NumTerm.var z₂).hasStrVar W = false := rfl
                simp [SOFormula.substNum, hfW, t', ψ']
              have hψrank : IsSigmaOrPiB (max 1 i) ψ = true := isSigmaOrPiB_allStr_elim hrank
              have hψ'rank : IsSigmaOrPiB (max 1 i) ψ' = true := by simpa [ψ'] using hψrank
              let Z := max (lenCtxMaxStrVar L) (max (soListMaxStrVar Γ₀)
                (max (SOFormula.allStr W t ψ).maxStrVar (max (SOFormula.allStr W t' ψ').maxStrVar W))) + 1
              have hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false :=
                lenCtx_fresh_of_gt (by dsimp [Z]; omega)
              have hZΓ : ∀ γ ∈ Γ₀, γ.hasFreeStrVar Z = false :=
                soList_fresh_of_gt (by dsimp [Z]; omega)
              let mid_l := ψ.renameStr W Z
              have hmidLRank : IsSigmaOrPiB (max 1 i) mid_l = true := by simpa [mid_l] using hψrank
              have hpMid1 := viSOEqVarCongrAux i m z₁ z₂ ((Z, t') :: L) Γ₀ hΓ₀
                (.weakLen (Z, t') hEq) mid_l
                (by rw [soQDepth_renameStr]; simp [SOFormula.soQDepth] at hqd; omega) hmidLRank
              have hpMid2 := viSOEqVarCongrAux i m z₁ z₂ ((Z, t) :: L) Γ₀ hΓ₀
                (.weakLen (Z, t) hEq) mid_l
                (by rw [soQDepth_renameStr]; simp [SOFormula.soQDepth] at hqd; omega) hmidLRank
              rw [heqR]
              exact viAllStrEqPair t t' rfl ψ ψ' rfl hΓ₀ hEq hψrank hψ'rank hZL hZΓ
                (by dsimp [Z]; omega) hpMid1.1 hpMid2.2

/-- Equality congruence for substituting numeric variable `z₁` with `.var z₂` across any `Σ^B_i ∪ Π^B_i`
formula inside `ViProof`: returns both sequent directions `(φ :: Γ₀ ⊢ φ[z₁ := z₂])` and
`(φ[z₁ := z₂] :: Γ₀ ⊢ φ)`. -/
def vi_eq_var_congr_pair {i : Nat} {L : List (Nat × NumTerm)} (z₁ z₂ : Nat) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.var z₁) (.var z₂))])
    (φ : SOFormula) (hφ : IsSigmaOrPiB (max 1 i) φ = true) :
    ViProof i L (φ :: Γ₀) [φ.substNum z₁ (.var z₂)] ×
    ViProof i L (φ.substNum z₁ (.var z₂) :: Γ₀) [φ] :=
  viSOEqVarCongrAux i φ.soQDepth z₁ z₂ L Γ₀ hΓ₀ hEq φ (Nat.le_refl _) hφ

/-- Biconditional equality congruence `Γ₀ ⊢ φ ↔ φ[z₁ := z₂]` under `z₁ = z₂`. -/
def vi_eq_var_congr_iff {i : Nat} {L : List (Nat × NumTerm)} (z₁ z₂ : Nat) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.var z₁) (.var z₂))])
    (φ : SOFormula) (hφ : IsSigmaOrPiB (max 1 i) φ = true) :
    ViProof i L Γ₀ [φ.iff (φ.substNum z₁ (.var z₂))] :=
  let p := vi_eq_var_congr_pair z₁ z₂ Γ₀ hΓ₀ hEq φ hφ
  viIffR _ _ p.1 p.2

/-- Public string-definition extensionality congruence alias `Γ₀ ⊢ φ[Y := F₁] ↔ φ[Y := F₂]`. -/
def vi_strExtCong {i : Nat} {L : List (Nat × NumTerm)}
    (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hLen : ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)])
    (hBit : ∀ s : NumTerm,
      ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
        [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))])
    (φ : SOFormula) (hφ : IsSigmaOrPiB (max 1 i) φ = true) :
    ViProof i L Γ₀ [(φ.substStr Y F₁).iff (φ.substStr Y F₂)] :=
  vi_substStr_extCong Y F₁ F₂ Γ₀ hΓ₀ hLen hBit φ hφ

end ViEqSubstCongSection

end PNP.SecondOrderPHHierarchy

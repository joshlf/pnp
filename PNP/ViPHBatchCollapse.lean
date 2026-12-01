import PNP.ViPHCollapseCore
import PNP.SecondOrderPHDefinability

/-!
# Batch-Truth Layout & `V^{i+1}` Maximal Prefix Counts

First stage of the `V^i = V^{i+1} ⇒ PH`-collapse pipeline: the packed batch layout used to state the
`Σ^B_{i+1}` batch-truth sentence (`BatchLayout.batchTruth`) for a `Π^B_{i-1}` kernel, together with
a constructive `V^{i+1}` derivation of the maximal achievable prefix count (`MaxPrefix`) via
`Σ^B_i`-MAX. (The batch-truth derivation, normal forms, and KPT halving are later stages.)

## Sections
0. Generic `V^i` substitution / renaming commutation helpers (`vi_substStr_renameStr_pair`).
1. The `BatchLayout` packed-table syntax (`maxCount`, `maxPrefix`, `batchKernel`, `batchTruth`), its
   rank bounds, and `V^{i+1}` provability of `MaxPrefix` (`vi_succ_proves_maxPrefix`) from the
   all-zero base table (`vi_succ_proves_maxCount_zero`) and `Σ^B_i`-MAX.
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

/-! ## Section 0: Generic `V^i` Proof, Rank, and Substitution Helpers -/

/-- Lift any multi-premise universal quantifier-free arithmetic implication `Γ₀ → δ` into
`ViProof i L Γ Δ`. -/
def viArithImp {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Γ₀ : List SigmaB0Form) (δ : SigmaB0Form)
    (hΓ₀ : ∀ b ∈ Γ₀, b.isArithAtom = true) (hδ : δ.isArithAtom = true)
    (hvalid : ∀ ρ L', (∀ b ∈ Γ₀, satArithAtom ρ L' b = true) → satArithAtom ρ L' δ = true)
    (hmΓ : ∀ b ∈ Γ₀, SOFormula.s0 b ∈ Γ) (hmδ : SOFormula.s0 δ ∈ Δ) :
    ViProof i L Γ Δ :=
  viV0Ext
    (V0ExtProof.basicArith (Γ := Γ₀) (Δ := [δ])
      (fun b hb => by
        rcases List.mem_append.mp hb with hb | hb
        · exact hΓ₀ b hb
        · rw [List.mem_singleton.mp hb]; exact hδ)
      (fun ρ L' hsat => ⟨δ, List.mem_cons_self, hvalid ρ L' hsat⟩))
    (fun b hb => hmΓ b hb)
    (fun b hb => by rw [List.mem_singleton.mp hb]; exact hmδ)

/-- Multi-premise arithmetic contradiction `Γ₀ → ⊥` inside `ViProof i L Γ Δ`. -/
def viArithBotList {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Γ₀ : List SigmaB0Form) (hΓ₀ : ∀ b ∈ Γ₀, b.isArithAtom = true)
    (hvalid : ∀ ρ L', (∀ b ∈ Γ₀, satArithAtom ρ L' b = true) → False)
    (hmΓ : ∀ b ∈ Γ₀, SOFormula.s0 b ∈ Γ) : ViProof i L Γ Δ :=
  viV0Ext
    (V0ExtProof.basicArith (Γ := Γ₀) (Δ := [])
      (fun b hb => by
        rcases List.mem_append.mp hb with hb | hb
        · exact hΓ₀ b hb
        · cases hb)
      (fun ρ L' hsat => False.elim (hvalid ρ L' hsat)))
    (fun b hb => hmΓ b hb)
    (fun _ h => by cases h)

/-- Renaming string variables in a `SigmaB0StrDef`. -/
def strDefRenameStr (S U : Nat) (F : SigmaB0StrDef) : SigmaB0StrDef where
  lenTerm := numTermRenameStr S U F.lenTerm
  bitVar := F.bitVar
  bitForm := sigmaB0RenameStr S U F.bitForm

private theorem numTerm_hasStrVar_renameStr_false (S U : Nat) (hSU : S ≠ U) :
    ∀ t : NumTerm, t.hasStrVar S = false → (numTermRenameStr S U t).hasStrVar S = false
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Z, h => by
      dsimp only [NumTerm.hasStrVar] at h
      have hZS : Z ≠ S := beq_eq_false_iff_ne.mp h
      simp [numTermRenameStr, NumTerm.hasStrVar, hZS]
  | .add a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp [numTermRenameStr, NumTerm.hasStrVar,
        numTerm_hasStrVar_renameStr_false S U hSU a h.1,
        numTerm_hasStrVar_renameStr_false S U hSU b h.2]
  | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp [numTermRenameStr, NumTerm.hasStrVar,
        numTerm_hasStrVar_renameStr_false S U hSU a h.1,
        numTerm_hasStrVar_renameStr_false S U hSU b h.2]

private theorem numTerm_maxVar_renameStr (S U : Nat) :
    ∀ t : NumTerm, (numTermRenameStr S U t).maxVar = t.maxVar
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [numTermRenameStr, NumTerm.maxVar]
      rw [numTerm_maxVar_renameStr S U a, numTerm_maxVar_renameStr S U b]

private theorem sigmaB0_maxVar_renameStr (S U : Nat) :
    ∀ φ : SigmaB0Form, (sigmaB0RenameStr S U φ).maxVar = φ.maxVar
  | .const _ => rfl
  | .eq a b | .le a b | .lt a b => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]
      rw [numTerm_maxVar_renameStr, numTerm_maxVar_renameStr]
  | .mem a _ => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]
      rw [numTerm_maxVar_renameStr]
  | .neg φ => sigmaB0_maxVar_renameStr S U φ
  | .and φ ψ | .or φ ψ => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]
      rw [sigmaB0_maxVar_renameStr S U φ, sigmaB0_maxVar_renameStr S U ψ]
  | .bAll _ b φ | .bEx _ b φ => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]
      rw [numTerm_maxVar_renameStr, sigmaB0_maxVar_renameStr S U φ]

private theorem strDef_maxVar_renameStr (S U : Nat) (F : SigmaB0StrDef) :
    (strDefRenameStr S U F).maxVar = F.maxVar := by
  dsimp only [SigmaB0StrDef.maxVar, strDefRenameStr]
  rw [numTerm_maxVar_renameStr, sigmaB0_maxVar_renameStr]

private theorem b0NoBinders_renameStr (S U : Nat) :
    ∀ φ : SigmaB0Form, B0NoBinders φ → B0NoBinders (sigmaB0RenameStr S U φ)
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => b0NoBinders_renameStr S U φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ =>
      ⟨b0NoBinders_renameStr S U φ h1, b0NoBinders_renameStr S U ψ h2⟩

private theorem numTerm_renameStr_unused (S U : Nat) :
    ∀ t : NumTerm, t.hasStrVar S = false → numTermRenameStr S U t = t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Z, h => by
      have hZS : Z ≠ S := by simpa [NumTerm.hasStrVar] using h
      simp [numTermRenameStr, hZS]
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [numTermRenameStr]
      rw [numTerm_renameStr_unused S U a h.1, numTerm_renameStr_unused S U b h.2]

private theorem sigmaB0_renameStr_unused (S U : Nat) :
    ∀ φ : SigmaB0Form, φ.hasStrVar S = false → sigmaB0RenameStr S U φ = φ
  | .const _, _ => rfl
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused S U a h.1, numTerm_renameStr_unused S U b h.2]
  | .mem a Z, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused S U a h.1]
      have hZS : Z ≠ S := decide_eq_false_iff_not.mp h.2
      simp only [hZS, ↓reduceIte]
  | .neg φ, h => congrArg SigmaB0Form.neg (sigmaB0_renameStr_unused S U φ h)
  | .and φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ SigmaB0Form.and
        (sigmaB0_renameStr_unused S U φ h.1) (sigmaB0_renameStr_unused S U ψ h.2)
  | .or φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ SigmaB0Form.or
        (sigmaB0_renameStr_unused S U φ h.1) (sigmaB0_renameStr_unused S U ψ h.2)
  | .bAll y b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused S U b h.1, sigmaB0_renameStr_unused S U φ h.2]
  | .bEx y b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused S U b h.1, sigmaB0_renameStr_unused S U φ h.2]

private theorem numTerm_substStrLen_renameStr (Y S U : Nat) (hSY : S ≠ Y) (lenT : NumTerm) :
    ∀ t : NumTerm, t.hasStrVar S = false →
      numTermRenameStr S U (t.substStrLen Y lenT) =
        t.substStrLen Y (numTermRenameStr S U lenT)
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Z, h => by
      have hZS : Z ≠ S := by simpa [NumTerm.hasStrVar] using h
      by_cases hZY : Z = Y
      · subst hZY; simp [NumTerm.substStrLen]
      · simp [NumTerm.substStrLen, numTermRenameStr, hZY, hZS]
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substStrLen, numTermRenameStr]
      rw [numTerm_substStrLen_renameStr Y S U hSY lenT a h.1,
          numTerm_substStrLen_renameStr Y S U hSY lenT b h.2]

private theorem numTerm_substNum_renameStr (x : Nat) (s : NumTerm) (S U : Nat)
    (hs : s.hasStrVar S = false) :
    ∀ t : NumTerm, numTermRenameStr S U (t.substNum x s) = (numTermRenameStr S U t).substNum x s
  | .var y => by
      dsimp only [NumTerm.substNum, numTermRenameStr]
      split
      · exact numTerm_renameStr_unused S U s hs
      · rfl
  | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum, numTermRenameStr]
      rw [numTerm_substNum_renameStr x s S U hs a, numTerm_substNum_renameStr x s S U hs b]

private theorem b0NoBinders_substNumRaw_renameStr (x : Nat) (s : NumTerm) (S U : Nat)
    (hs : s.hasStrVar S = false) :
    ∀ φ : SigmaB0Form, B0NoBinders φ →
      sigmaB0RenameStr S U (φ.substNumRaw x s) = (sigmaB0RenameStr S U φ).substNumRaw x s
  | .const _, _ => rfl
  | .eq a b, _ | .le a b, _ | .lt a b, _ => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]
      rw [numTerm_substNum_renameStr x s S U hs a, numTerm_substNum_renameStr x s S U hs b]
  | .mem a Z, _ => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]
      rw [numTerm_substNum_renameStr x s S U hs a]
  | .neg φ, h =>
      congrArg SigmaB0Form.neg (b0NoBinders_substNumRaw_renameStr x s S U hs φ h)
  | .and φ ψ, ⟨h1, h2⟩ =>
      congrArg₂ SigmaB0Form.and
        (b0NoBinders_substNumRaw_renameStr x s S U hs φ h1)
        (b0NoBinders_substNumRaw_renameStr x s S U hs ψ h2)
  | .or φ ψ, ⟨h1, h2⟩ =>
      congrArg₂ SigmaB0Form.or
        (b0NoBinders_substNumRaw_renameStr x s S U hs φ h1)
        (b0NoBinders_substNumRaw_renameStr x s S U hs ψ h2)

private theorem b0NoBinders_substNum_eq_raw (x : Nat) (s : NumTerm) (φ : SigmaB0Form)
    (hnb : B0NoBinders φ) : φ.substNum x s = φ.substNumRaw x s := by
  dsimp only [SigmaB0Form.substNum]
  rw [b0NoBinders_freshen_eq φ hnb]

private theorem numTerm_hasStrVar_substStrLen_false (Y S : Nat) (Flen : NumTerm)
    (hFlen : Flen.hasStrVar S = false) :
    ∀ t : NumTerm, t.hasStrVar S = false → (t.substStrLen Y Flen).hasStrVar S = false
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Z, h => by
      dsimp only [NumTerm.substStrLen]
      split
      · exact hFlen
      · exact h
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [NumTerm.substStrLen, NumTerm.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_hasStrVar_substStrLen_false Y S Flen hFlen a h.1,
        numTerm_hasStrVar_substStrLen_false Y S Flen hFlen b h.2⟩

private theorem sigmaB0_hasStrVar_freshen (S : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      (φ.freshen ren next).1.hasStrVar S = φ.hasStrVar S
  | .const _, _, _ => rfl
  | .eq a b, _, _ | .le a b, _, _ | .lt a b, _, _ => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      simp [numTerm_hasStrVar_mapVar]
  | .mem a Z, _, _ => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      simp [numTerm_hasStrVar_mapVar]
  | .neg φ, ren, next => sigmaB0_hasStrVar_freshen S φ ren next
  | .and φ ψ, ren, next | .or φ ψ, ren, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [sigmaB0_hasStrVar_freshen S φ ren next,
          sigmaB0_hasStrVar_freshen S ψ ren (φ.freshen ren next).2]
  | .bAll _ _ φ, ren, next | .bEx _ _ φ, ren, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      simp [numTerm_hasStrVar_mapVar, sigmaB0_hasStrVar_freshen]

private theorem b0_substStrRaw_renameStr (Y S U : Nat) (hSY : S ≠ Y) (F : SigmaB0StrDef)
    (hFlenS : F.lenTerm.hasStrVar S = false) (hFnb : B0NoBinders F.bitForm) :
    ∀ b : SigmaB0Form, b.hasStrVar S = false →
      sigmaB0RenameStr S U (b.substStrRaw Y F) = b.substStrRaw Y (strDefRenameStr S U F)
  | .const _, _ => rfl
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr, strDefRenameStr]
      rw [numTerm_substStrLen_renameStr Y S U hSY F.lenTerm a h.1,
          numTerm_substStrLen_renameStr Y S U hSY F.lenTerm b h.2]
  | .mem t Z, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      dsimp only [SigmaB0Form.substStrRaw]
      by_cases hZY : Z = Y
      · subst hZY
        simp only [↓reduceIte, strDefRenameStr, sigmaB0RenameStr]
        rw [numTerm_substStrLen_renameStr Z S U hSY F.lenTerm t h.1]
        have hs : (t.substStrLen Z F.lenTerm).hasStrVar S = false :=
          numTerm_hasStrVar_substStrLen_false Z S F.lenTerm hFlenS t h.1
        rw [b0NoBinders_substNum_eq_raw _ _ F.bitForm hFnb,
            b0NoBinders_substNum_eq_raw _ _ _ (b0NoBinders_renameStr S U F.bitForm hFnb),
            b0NoBinders_substNumRaw_renameStr F.bitVar _ S U hs F.bitForm hFnb,
            numTerm_renameStr_unused S U F.lenTerm hFlenS]
      · simp only [hZY, ↓reduceIte, sigmaB0RenameStr]
        rw [numTerm_substStrLen_renameStr Y S U hSY F.lenTerm t h.1]
        have hZS : Z ≠ S := decide_eq_false_iff_not.mp h.2
        simp only [hZS, ↓reduceIte]
        rfl
  | .neg b, h =>
      congrArg SigmaB0Form.neg (b0_substStrRaw_renameStr Y S U hSY F hFlenS hFnb b h)
  | .and a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ SigmaB0Form.and
        (b0_substStrRaw_renameStr Y S U hSY F hFlenS hFnb a h.1)
        (b0_substStrRaw_renameStr Y S U hSY F hFlenS hFnb b h.2)
  | .or a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ SigmaB0Form.or
        (b0_substStrRaw_renameStr Y S U hSY F hFlenS hFnb a h.1)
        (b0_substStrRaw_renameStr Y S U hSY F hFlenS hFnb b h.2)
  | .bAll y t b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      rw [numTerm_substStrLen_renameStr Y S U hSY F.lenTerm t h.1,
          b0_substStrRaw_renameStr Y S U hSY F hFlenS hFnb b h.2]
      rfl
  | .bEx y t b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      rw [numTerm_substStrLen_renameStr Y S U hSY F.lenTerm t h.1,
          b0_substStrRaw_renameStr Y S U hSY F hFlenS hFnb b h.2]
      rfl

private theorem b0_substStr_renameStr (Y S U : Nat) (hSY : S ≠ Y) (F : SigmaB0StrDef)
    (hFlenS : F.lenTerm.hasStrVar S = false) (hFnb : B0NoBinders F.bitForm)
    (b : SigmaB0Form) (hb : b.hasStrVar S = false) :
    sigmaB0RenameStr S U (b.substStr Y F) = b.substStr Y (strDefRenameStr S U F) := by
  dsimp only [SigmaB0Form.substStr]
  rw [strDef_maxVar_renameStr]
  exact b0_substStrRaw_renameStr Y S U hSY F hFlenS hFnb _
    (by rw [sigmaB0_hasStrVar_freshen]; exact hb)

private theorem toSOCanonNum_mapVar_congr (ren : Nat → Nat) :
    ∀ (t : NumTerm) (eN eN' eS : Nat → Option Nat),
      (∀ y ≤ t.maxVar, eN (ren y) = eN' y ∧ (eN' y = none → ren y = y)) →
      toSOCanonNum eN eS (t.mapVar ren) = toSOCanonNum eN' eS t
  | .var y, eN, eN', eS, h => by
      dsimp only [NumTerm.mapVar, toSOCanonNum]
      have hy := h y (Nat.le_refl y)
      rw [hy.1]
      cases he : eN' y with
      | none => simp [hy.2 he]
      | some _ => rfl
  | .zero, _, _, _, _ | .one, _, _, _, _ => rfl
  | .len Z, _, _, _, _ => rfl
  | .add a b, eN, eN', eS, h => by
      dsimp only [NumTerm.mapVar, NumTerm.maxVar, toSOCanonNum] at h ⊢
      exact congrArg₂ SOCanonNum.add
        (toSOCanonNum_mapVar_congr ren a eN eN' eS
          (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))))
        (toSOCanonNum_mapVar_congr ren b eN eN' eS
          (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _))))
  | .mul a b, eN, eN', eS, h => by
      dsimp only [NumTerm.mapVar, NumTerm.maxVar, toSOCanonNum] at h ⊢
      exact congrArg₂ SOCanonNum.mul
        (toSOCanonNum_mapVar_congr ren a eN eN' eS
          (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))))
        (toSOCanonNum_mapVar_congr ren b eN eN' eS
          (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _))))

private theorem b0Freshen_le_snd_loc (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat), next ≤ (φ.freshen ren next).2
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => Nat.le_refl _
  | .neg φ, next => b0Freshen_le_snd_loc ren φ next
  | .and φ ψ, next | .or φ ψ, next =>
      Nat.le_trans (b0Freshen_le_snd_loc ren φ next)
        (b0Freshen_le_snd_loc ren ψ (φ.freshen ren next).2)
  | .bAll _ _ φ, next | .bEx _ _ φ, next =>
      Nat.le_trans (Nat.le_succ next) (b0Freshen_le_snd_loc _ φ (next + 1))

private theorem toSOCanonB0_freshen_gt :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat)
      (envN envN' envS : Nat → Option Nat),
      (∀ y ≤ φ.maxVar, ren y < next) →
      (∀ y ≤ φ.maxVar, envN (ren y) = envN' y ∧ (envN' y = none → ren y = y)) →
      toSOCanonB0 envN envS (φ.freshen ren next).1 = toSOCanonB0 envN' envS φ
  | .eq a b, ren, _, envN, envN', envS, _, hN
  | .le a b, ren, _, envN, envN', envS, _, hN
  | .lt a b, ren, _, envN, envN', envS, _, hN => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      rw [toSOCanonNum_mapVar_congr ren a envN envN' envS
            (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))),
          toSOCanonNum_mapVar_congr ren b envN envN' envS
            (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .mem t X, ren, _, envN, envN', envS, _, hN => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      cases envS X <;>
        simp [toSOCanonNum_mapVar_congr ren t envN envN' envS (fun y hy => hN y hy)]
  | .const _, _, _, _, _, _, _, _ => rfl
  | .neg φ, ren, next, envN, envN', envS, hlt, hN =>
      congrArg SOCanonB0.neg (toSOCanonB0_freshen_gt φ ren next envN envN' envS hlt hN)
  | .and φ ψ, ren, next, envN, envN', envS, hlt, hN => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.maxVar, toSOCanonB0] at hlt hN ⊢
      have hle := b0Freshen_le_snd_loc ren φ next
      exact congrArg₂ SOCanonB0.and
        (toSOCanonB0_freshen_gt φ ren next envN envN' envS
          (fun y hy => hlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))))
        (toSOCanonB0_freshen_gt ψ ren _ envN envN' envS
          (fun y hy => Nat.lt_of_lt_of_le (hlt y (Nat.le_trans hy (Nat.le_max_right _ _))) hle)
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _))))
  | .or φ ψ, ren, next, envN, envN', envS, hlt, hN => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.maxVar, toSOCanonB0] at hlt hN ⊢
      have hle := b0Freshen_le_snd_loc ren φ next
      exact congrArg₂ SOCanonB0.or
        (toSOCanonB0_freshen_gt φ ren next envN envN' envS
          (fun y hy => hlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))))
        (toSOCanonB0_freshen_gt ψ ren _ envN envN' envS
          (fun y hy => Nat.lt_of_lt_of_le (hlt y (Nat.le_trans hy (Nat.le_max_right _ _))) hle)
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _))))
  | .bAll x b φ, ren, next, envN, envN', envS, hlt, hN => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.maxVar, toSOCanonB0] at hlt hN ⊢
      refine congrArg₂ SOCanonB0.bAll
        (toSOCanonNum_mapVar_congr ren b envN envN' envS
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_max_right _ _)))))
        (toSOCanonB0_freshen_gt φ (updateEnv ren x next) (next + 1)
          (pushDBEnv next envN) (pushDBEnv x envN') envS ?_ ?_)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv]
        · simp only [updateEnv, hyx, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_max_right _ _))))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv, pushDBEnv]
        · have hne : ren y ≠ next :=
            Nat.ne_of_lt (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_max_right _ _))))
          have hy' := hN y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_max_right _ _)))
          simp [updateEnv, pushDBEnv, hyx, hne, hy'.1]
          intro hnone
          exact hy'.2 (by cases he : envN' y <;> simp [he] at hnone; rfl)
  | .bEx x b φ, ren, next, envN, envN', envS, hlt, hN => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.maxVar, toSOCanonB0] at hlt hN ⊢
      refine congrArg₂ SOCanonB0.bEx
        (toSOCanonNum_mapVar_congr ren b envN envN' envS
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_max_right _ _)))))
        (toSOCanonB0_freshen_gt φ (updateEnv ren x next) (next + 1)
          (pushDBEnv next envN) (pushDBEnv x envN') envS ?_ ?_)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv]
        · simp only [updateEnv, hyx, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_max_right _ _))))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv, pushDBEnv]
        · have hne : ren y ≠ next :=
            Nat.ne_of_lt (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_max_right _ _))))
          have hy' := hN y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_max_right _ _)))
          simp [updateEnv, pushDBEnv, hyx, hne, hy'.1]
          intro hnone
          exact hy'.2 (by cases he : envN' y <;> simp [he] at hnone; rfl)

private theorem toSOCanonNum_closed_compat :
    ∀ (t : NumTerm) (eN1 eN2 eS1 eS2 : Nat → Option Nat),
      (∀ y ≤ t.maxVar, eN1 y = none ∧ eN2 y = none) →
      (∀ Z, t.hasStrVar Z = true → eS1 Z = none ∧ eS2 Z = none) →
      toSOCanonNum eN1 eS1 t = toSOCanonNum eN2 eS2 t
  | .var y, eN1, eN2, _, _, hN, _ => by
      have hy := hN y (Nat.le_refl y)
      simp [toSOCanonNum, hy.1, hy.2]
  | .zero, _, _, _, _, _, _ => rfl
  | .one, _, _, _, _, _, _ => rfl
  | .len W, _, _, eS1, eS2, _, hS => by
      have hw := hS W (by simp [NumTerm.hasStrVar])
      simp [toSOCanonNum, hw.1, hw.2]
  | .add a b, eN1, eN2, eS1, eS2, hN, hS => by
      simp only [NumTerm.maxVar, NumTerm.hasStrVar, Bool.or_eq_true] at hN hS
      dsimp only [toSOCanonNum]
      rw [toSOCanonNum_closed_compat a eN1 eN2 eS1 eS2
            (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun Z hZ => hS Z (Or.inl hZ)),
          toSOCanonNum_closed_compat b eN1 eN2 eS1 eS2
            (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun Z hZ => hS Z (Or.inr hZ))]
  | .mul a b, eN1, eN2, eS1, eS2, hN, hS => by
      simp only [NumTerm.maxVar, NumTerm.hasStrVar, Bool.or_eq_true] at hN hS
      dsimp only [toSOCanonNum]
      rw [toSOCanonNum_closed_compat a eN1 eN2 eS1 eS2
            (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun Z hZ => hS Z (Or.inl hZ)),
          toSOCanonNum_closed_compat b eN1 eN2 eS1 eS2
            (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun Z hZ => hS Z (Or.inr hZ))]

private theorem toSOCanonNum_substStrLen_compat_pred (Y : Nat) (lenT : NumTerm) :
    ∀ (t₁ t₂ : NumTerm) (eN1 eN2 eS1 eS2 : Nat → Option Nat),
      toSOCanonNum eN1 eS1 t₁ = toSOCanonNum eN2 eS2 t₂ →
      (∀ y ≤ lenT.maxVar, eN1 y = none ∧ eN2 y = none) →
      (∀ Z, (Z = Y ∨ lenT.hasStrVar Z = true) → eS1 Z = none ∧ eS2 Z = none) →
      toSOCanonNum eN1 eS1 (t₁.substStrLen Y lenT) =
        toSOCanonNum eN2 eS2 (t₂.substStrLen Y lenT)
  | .var x₁, t₂, eN1, eN2, eS1, eS2, h, _, _ => by
      cases t₂ with
      | var x₂ => dsimp only [NumTerm.substStrLen, toSOCanonNum]; exact h
      | len Z => dsimp only [toSOCanonNum] at h; split at h <;> split at h <;> cases h
      | _ => dsimp only [toSOCanonNum] at h; split at h <;> cases h
  | .zero, t₂, eN1, eN2, eS1, eS2, h, _, _ => by
      cases t₂ with
      | zero => rfl
      | var x => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | len Z => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | _ => simp only [toSOCanonNum] at h; cases h
  | .one, t₂, eN1, eN2, eS1, eS2, h, _, _ => by
      cases t₂ with
      | one => rfl
      | var x => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | len Z => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | _ => simp only [toSOCanonNum] at h; cases h
  | .len Z₁, t₂, eN1, eN2, eS1, eS2, h, hN, hS => by
      cases t₂ with
      | len Z₂ =>
          by_cases hZ1 : Z₁ = Y
          · have hY := (hS Y (Or.inl rfl)).1
            rw [hZ1] at h ⊢
            dsimp only [toSOCanonNum] at h; simp only [hY] at h
            have hZ2 : Z₂ = Y := by
              cases he2 : eS2 Z₂ with
              | none => simp [he2] at h; exact h.symm
              | some _ => simp [he2] at h
            rw [hZ2]
            simp only [NumTerm.substStrLen, ↓reduceIte]
            exact toSOCanonNum_closed_compat lenT eN1 eN2 eS1 eS2 hN
              (fun Z hZ => hS Z (Or.inr hZ))
          · have hZ2 : Z₂ ≠ Y := by
              intro hZY; rw [hZY] at h
              have hY := (hS Y (Or.inl rfl)).2
              dsimp only [toSOCanonNum] at h; simp only [hY] at h
              cases he1 : eS1 Z₁ with
              | none => simp [he1] at h; exact hZ1 h
              | some _ => simp [he1] at h
            simp only [NumTerm.substStrLen, hZ1, hZ2, ↓reduceIte, toSOCanonNum]
            exact h
      | var x => dsimp only [toSOCanonNum] at h; split at h <;> split at h <;> cases h
      | _ => dsimp only [toSOCanonNum] at h; split at h <;> cases h
  | .add a₁ b₁, t₂, eN1, eN2, eS1, eS2, h, hN, hS => by
      cases t₂ with
      | add a₂ b₂ =>
          simp only [toSOCanonNum, SOCanonNum.add.injEq] at h ⊢
          exact congrArg₂ SOCanonNum.add
            (toSOCanonNum_substStrLen_compat_pred Y lenT a₁ a₂ eN1 eN2 eS1 eS2 h.1 hN hS)
            (toSOCanonNum_substStrLen_compat_pred Y lenT b₁ b₂ eN1 eN2 eS1 eS2 h.2 hN hS)
      | var x => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | len Z => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | _ => simp only [toSOCanonNum] at h; cases h
  | .mul a₁ b₁, t₂, eN1, eN2, eS1, eS2, h, hN, hS => by
      cases t₂ with
      | mul a₂ b₂ =>
          simp only [toSOCanonNum, SOCanonNum.mul.injEq] at h ⊢
          exact congrArg₂ SOCanonNum.mul
            (toSOCanonNum_substStrLen_compat_pred Y lenT a₁ a₂ eN1 eN2 eS1 eS2 h.1 hN hS)
            (toSOCanonNum_substStrLen_compat_pred Y lenT b₁ b₂ eN1 eN2 eS1 eS2 h.2 hN hS)
      | var x => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | len Z => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | _ => simp only [toSOCanonNum] at h; cases h

private theorem toSOCanonNum_substNum_compat_loc (x : Nat) (eN1 eN2 eS1 eS2 : Nat → Option Nat)
    (s₁ s₂ : NumTerm) (hs : toSOCanonNum eN1 eS1 s₁ = toSOCanonNum eN2 eS2 s₂) :
    ∀ t : NumTerm,
      (∀ y ≤ t.maxVar, eN1 y = none ∧ eN2 y = none) →
      (∀ Z, t.hasStrVar Z = true → eS1 Z = none ∧ eS2 Z = none) →
      toSOCanonNum eN1 eS1 (t.substNum x s₁) = toSOCanonNum eN2 eS2 (t.substNum x s₂)
  | .var y, hN, _ => by
      dsimp only [NumTerm.substNum]
      split
      · exact hs
      · have hy := hN y (Nat.le_refl y)
        simp [toSOCanonNum, hy.1, hy.2]
  | .zero, _, _ | .one, _, _ => rfl
  | .len W, _, hS => by
      have hw := hS W (by simp [NumTerm.hasStrVar])
      simp [NumTerm.substNum, toSOCanonNum, hw.1, hw.2]
  | .add u v, hN, hS => by
      simp only [NumTerm.maxVar, NumTerm.hasStrVar, Bool.or_eq_true] at hN hS
      dsimp only [NumTerm.substNum, toSOCanonNum]
      rw [toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs u
            (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun Z hZ => hS Z (Or.inl hZ)),
          toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs v
            (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun Z hZ => hS Z (Or.inr hZ))]
  | .mul u v, hN, hS => by
      simp only [NumTerm.maxVar, NumTerm.hasStrVar, Bool.or_eq_true] at hN hS
      dsimp only [NumTerm.substNum, toSOCanonNum]
      rw [toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs u
            (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun Z hZ => hS Z (Or.inl hZ)),
          toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs v
            (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun Z hZ => hS Z (Or.inr hZ))]

private theorem toSOCanonB0_substNumRaw_compat_loc (x : Nat)
    (eN1 eN2 eS1 eS2 : Nat → Option Nat) (s₁ s₂ : NumTerm)
    (hs : toSOCanonNum eN1 eS1 s₁ = toSOCanonNum eN2 eS2 s₂) :
    ∀ b : SigmaB0Form, B0NoBinders b →
      (∀ y ≤ b.maxVar, eN1 y = none ∧ eN2 y = none) →
      (∀ Z, b.hasStrVar Z = true → eS1 Z = none ∧ eS2 Z = none) →
      toSOCanonB0 eN1 eS1 (b.substNumRaw x s₁) = toSOCanonB0 eN2 eS2 (b.substNumRaw x s₂)
  | .const _, _, _, _ => rfl
  | .eq u v, _, hN, hS => by
      simp only [SigmaB0Form.substNumRaw, SigmaB0Form.maxVar,
        SigmaB0Form.hasStrVar, Bool.or_eq_true, toSOCanonB0] at hN hS ⊢
      exact congrArg₂ SOCanonB0.eq
        (toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs u
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _)))
          (fun Z hZ => hS Z (Or.inl hZ)))
        (toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs v
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))
          (fun Z hZ => hS Z (Or.inr hZ)))
  | .le u v, _, hN, hS => by
      simp only [SigmaB0Form.substNumRaw, SigmaB0Form.maxVar,
        SigmaB0Form.hasStrVar, Bool.or_eq_true, toSOCanonB0] at hN hS ⊢
      exact congrArg₂ SOCanonB0.le
        (toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs u
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _)))
          (fun Z hZ => hS Z (Or.inl hZ)))
        (toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs v
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))
          (fun Z hZ => hS Z (Or.inr hZ)))
  | .lt u v, _, hN, hS => by
      simp only [SigmaB0Form.substNumRaw, SigmaB0Form.maxVar,
        SigmaB0Form.hasStrVar, Bool.or_eq_true, toSOCanonB0] at hN hS ⊢
      exact congrArg₂ SOCanonB0.lt
        (toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs u
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _)))
          (fun Z hZ => hS Z (Or.inl hZ)))
        (toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs v
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))
          (fun Z hZ => hS Z (Or.inr hZ)))
  | .mem u W, _, hN, hS => by
      simp only [SigmaB0Form.substNumRaw, SigmaB0Form.maxVar,
        SigmaB0Form.hasStrVar, Bool.or_eq_true, toSOCanonB0] at hN hS ⊢
      have hw := hS W (Or.inr (by simp))
      simp [hw.1, hw.2,
        toSOCanonNum_substNum_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs u hN
          (fun Z hZ => hS Z (Or.inl hZ))]
  | .neg φ, hnb, hN, hS =>
      congrArg SOCanonB0.neg (toSOCanonB0_substNumRaw_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs φ hnb hN hS)
  | .and φ ψ, ⟨h1, h2⟩, hN, hS => by
      simp only [SigmaB0Form.maxVar, SigmaB0Form.hasStrVar, Bool.or_eq_true] at hN hS
      exact congrArg₂ SOCanonB0.and
        (toSOCanonB0_substNumRaw_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs φ h1
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _)))
          (fun Z hZ => hS Z (Or.inl hZ)))
        (toSOCanonB0_substNumRaw_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs ψ h2
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))
          (fun Z hZ => hS Z (Or.inr hZ)))
  | .or φ ψ, ⟨h1, h2⟩, hN, hS => by
      simp only [SigmaB0Form.maxVar, SigmaB0Form.hasStrVar, Bool.or_eq_true] at hN hS
      exact congrArg₂ SOCanonB0.or
        (toSOCanonB0_substNumRaw_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs φ h1
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _)))
          (fun Z hZ => hS Z (Or.inl hZ)))
        (toSOCanonB0_substNumRaw_compat_loc x eN1 eN2 eS1 eS2 s₁ s₂ hs ψ h2
          (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))
          (fun Z hZ => hS Z (Or.inr hZ)))

private theorem toSOCanonB0_substStrRaw_equiv_pred (Y : Nat) (F : SigmaB0StrDef)
    (hFnb : B0NoBinders F.bitForm) :
    ∀ (b₁ b₂ : SigmaB0Form) (eN1 eN2 eS1 eS2 : Nat → Option Nat),
      toSOCanonB0 eN1 eS1 b₁ = toSOCanonB0 eN2 eS2 b₂ →
      b₁.boundVarsGe (F.maxVar + 1) →
      b₂.boundVarsGe (F.maxVar + 1) →
      (∀ y ≤ F.maxVar, eN1 y = none ∧ eN2 y = none) →
      (∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true ∨ F.bitForm.hasStrVar Z = true) →
        eS1 Z = none ∧ eS2 Z = none) →
      toSOCanonB0 eN1 eS1 (b₁.substStrRaw Y F) =
        toSOCanonB0 eN2 eS2 (b₂.substStrRaw Y F)
  | .const c₁, b₂, eN1, eN2, eS1, eS2, h, _, _, _, _ => by
      cases b₂ with
      | const c₂ => exact h
      | mem _ Z₂ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .eq a₁ b₁, b₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      cases b₂ with
      | eq a₂ b₂' =>
          simp only [toSOCanonB0, SOCanonB0.eq.injEq] at h
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))
          have hSlen : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true) → eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (hZ.elim Or.inl (fun hl => Or.inr (Or.inl hl)))
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          exact congrArg₂ SOCanonB0.eq
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm b₁ b₂' eN1 eN2 eS1 eS2 h.2 hNlen hSlen)
      | mem _ Z₂ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .le a₁ b₁, b₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      cases b₂ with
      | le a₂ b₂' =>
          simp only [toSOCanonB0, SOCanonB0.le.injEq] at h
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))
          have hSlen : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true) → eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (hZ.elim Or.inl (fun hl => Or.inr (Or.inl hl)))
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          exact congrArg₂ SOCanonB0.le
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm b₁ b₂' eN1 eN2 eS1 eS2 h.2 hNlen hSlen)
      | mem _ Z₂ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .lt a₁ b₁, b₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      cases b₂ with
      | lt a₂ b₂' =>
          simp only [toSOCanonB0, SOCanonB0.lt.injEq] at h
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))
          have hSlen : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true) → eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (hZ.elim Or.inl (fun hl => Or.inr (Or.inl hl)))
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          exact congrArg₂ SOCanonB0.lt
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm b₁ b₂' eN1 eN2 eS1 eS2 h.2 hNlen hSlen)
      | mem _ Z₂ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .mem t₁ Z₁, b₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      cases b₂ with
      | mem t₂ Z₂ =>
          have ht : toSOCanonNum eN1 eS1 t₁ = toSOCanonNum eN2 eS2 t₂ := by
            dsimp only [toSOCanonB0] at h
            cases h1 : eS1 Z₁ <;> cases h2 : eS2 Z₂ <;> simp [h1, h2] at h
            · exact h.1
            · exact h.1
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))
          have hSlen : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true) →
              eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (hZ.elim Or.inl (fun hl => Or.inr (Or.inl hl)))
          have htlen := toSOCanonNum_substStrLen_compat_pred Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2 ht
            hNlen hSlen
          by_cases hZ1 : Z₁ = Y
          · have hY := (hS Y (Or.inl rfl)).1
            rw [hZ1] at h ⊢
            have hZ2 : Z₂ = Y := by
              dsimp only [toSOCanonB0] at h
              cases he2 : eS2 Z₂ <;> simp [hY, he2] at h
              exact h.2.symm
            rw [hZ2]
            simp only [SigmaB0Form.substStrRaw, ↓reduceIte, toSOCanonB0]
            refine congrArg₂ SOCanonB0.and (congrArg₂ SOCanonB0.lt htlen
              (toSOCanonNum_closed_compat F.lenTerm eN1 eN2 eS1 eS2 hNlen
                (fun Z hZ => hSlen Z (Or.inr hZ)))) ?_
            · simp only [b0NoBinders_substNum_eq_raw _ _ F.bitForm hFnb]
              exact toSOCanonB0_substNumRaw_compat_loc F.bitVar eN1 eN2 eS1 eS2
                (t₁.substStrLen Y F.lenTerm) (t₂.substStrLen Y F.lenTerm) htlen F.bitForm hFnb
                (fun y hy => hN y (by dsimp only [SigmaB0StrDef.maxVar]; omega))
                (fun Z hZ => hS Z (Or.inr (Or.inr hZ)))
          · have hZ2 : Z₂ ≠ Y := by
              intro hZY; rw [hZY] at h
              have hY := (hS Y (Or.inl rfl)).2
              dsimp only [toSOCanonB0] at h
              cases he1 : eS1 Z₁ <;> simp [he1, hY] at h
              exact hZ1 h.2
            simp only [SigmaB0Form.substStrRaw, hZ1, hZ2, ↓reduceIte, toSOCanonB0]
            dsimp only [toSOCanonB0] at h
            cases h1 : eS1 Z₁ <;> cases h2 : eS2 Z₂ <;> simp [h1, h2] at h
            · simp [htlen, h]
            · simp [htlen, h]
      | _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
  | .neg a₁, b₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases b₂ with
      | neg a₂ =>
          simp only [toSOCanonB0, SOCanonB0.neg.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          exact congrArg SOCanonB0.neg
            (toSOCanonB0_substStrRaw_equiv_pred Y F hFnb a₁ a₂ eN1 eN2 eS1 eS2 h hb1 hb2 hN hS)
      | mem _ Z₂ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .and a₁ b₁, b₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases b₂ with
      | and a₂ b₂' =>
          simp only [toSOCanonB0, SOCanonB0.and.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          exact congrArg₂ SOCanonB0.and
            (toSOCanonB0_substStrRaw_equiv_pred Y F hFnb a₁ a₂ eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hN hS)
            (toSOCanonB0_substStrRaw_equiv_pred Y F hFnb b₁ b₂' eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hN hS)
      | mem _ Z₂ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .or a₁ b₁, b₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases b₂ with
      | or a₂ b₂' =>
          simp only [toSOCanonB0, SOCanonB0.or.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          exact congrArg₂ SOCanonB0.or
            (toSOCanonB0_substStrRaw_equiv_pred Y F hFnb a₁ a₂ eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hN hS)
            (toSOCanonB0_substStrRaw_equiv_pred Y F hFnb b₁ b₂' eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hN hS)
      | mem _ Z₂ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .bAll x₁ a₁ b₁, b₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases b₂ with
      | bAll x₂ a₂ b₂' =>
          simp only [toSOCanonB0, SOCanonB0.bAll.injEq] at h
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))
          have hSlen : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true) → eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (hZ.elim Or.inl (fun hl => Or.inr (Or.inl hl)))
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          refine congrArg₂ SOCanonB0.bAll
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonB0_substStrRaw_equiv_pred Y F hFnb b₁ b₂'
              (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2 h.2 hb1.2 hb2.2 ?_ hS)
          intro y hy
          have hx1 : y ≠ x₁ := by have := hb1.1; omega
          have hx2 : y ≠ x₂ := by have := hb2.1; omega
          simp [pushDBEnv, hx1, hx2, (hN y hy).1, (hN y hy).2]
      | mem _ Z₂ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .bEx x₁ a₁ b₁, b₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases b₂ with
      | bEx x₂ a₂ b₂' =>
          simp only [toSOCanonB0, SOCanonB0.bEx.injEq] at h
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))
          have hSlen : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true) → eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (hZ.elim Or.inl (fun hl => Or.inr (Or.inl hl)))
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          refine congrArg₂ SOCanonB0.bEx
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonB0_substStrRaw_equiv_pred Y F hFnb b₁ b₂'
              (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2 h.2 hb1.2 hb2.2 ?_ hS)
          intro y hy
          have hx1 : y ≠ x₁ := by have := hb1.1; omega
          have hx2 : y ≠ x₂ := by have := hb2.1; omega
          simp [pushDBEnv, hx1, hx2, (hN y hy).1, (hN y hy).2]
      | mem _ Z₂ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h

private theorem toSOCanonB0_substStr_compat_pred (Y : Nat) (F : SigmaB0StrDef)
    (hFnb : B0NoBinders F.bitForm) (b₁ b₂ : SigmaB0Form)
    (eN1 eN2 eS1 eS2 : Nat → Option Nat)
    (h : toSOCanonB0 eN1 eS1 b₁ = toSOCanonB0 eN2 eS2 b₂)
    (hN : ∀ y ≤ F.maxVar, eN1 y = none ∧ eN2 y = none)
    (hS : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true ∨ F.bitForm.hasStrVar Z = true) →
      eS1 Z = none ∧ eS2 Z = none) :
    toSOCanonB0 eN1 eS1 (b₁.substStr Y F) = toSOCanonB0 eN2 eS2 (b₂.substStr Y F) := by
  dsimp only [SigmaB0Form.substStr]
  let n₁ := max b₁.maxVar F.maxVar + 1
  let n₂ := max b₂.maxVar F.maxVar + 1
  have h1 := toSOCanonB0_freshen_gt b₁ id n₁ eN1 eN1 eS1
    (fun y hy => by dsimp [id, n₁]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
  have h2 := toSOCanonB0_freshen_gt b₂ id n₂ eN2 eN2 eS2
    (fun y hy => by dsimp [id, n₂]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
  exact toSOCanonB0_substStrRaw_equiv_pred Y F hFnb _ _ eN1 eN2 eS1 eS2 (by rw [h1, h2, h])
    (boundVarsGe_mono (by dsimp [n₁]; omega) _ (SigmaB0Form.freshen_boundVarsGe id b₁ n₁))
    (boundVarsGe_mono (by dsimp [n₂]; omega) _ (SigmaB0Form.freshen_boundVarsGe id b₂ n₂)) hN hS

private theorem numTerm_hasStrVar_le_maxStrVar (Z : Nat) :
    ∀ t : NumTerm, t.hasStrVar Z = true → Z ≤ numTermMaxStrVar t
  | .var _, h | .zero, h | .one, h => by simp [NumTerm.hasStrVar] at h
  | .len W, h => by
      simp only [NumTerm.hasStrVar, decide_eq_true_eq] at h
      subst h; exact Nat.le_refl _
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_true] at h
      dsimp only [numTermMaxStrVar]
      rcases h with ha | hb
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar Z a ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar Z b hb) (Nat.le_max_right _ _)

private theorem b0_hasStrVar_le_maxStrVar (Z : Nat) :
    ∀ b : SigmaB0Form, b.hasStrVar Z = true → Z ≤ sigmaB0MaxStrVar b
  | .const _, h => by simp [SigmaB0Form.hasStrVar] at h
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true] at h
      dsimp only [sigmaB0MaxStrVar]
      rcases h with ha | hb
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar Z a ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar Z b hb) (Nat.le_max_right _ _)
  | .mem t W, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true, decide_eq_true_eq] at h
      dsimp only [sigmaB0MaxStrVar]
      rcases h with ht | rfl
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar Z t ht) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _
  | .neg φ, h => b0_hasStrVar_le_maxStrVar Z φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true] at h
      dsimp only [sigmaB0MaxStrVar]
      rcases h with h1 | h2
      · exact Nat.le_trans (b0_hasStrVar_le_maxStrVar Z φ h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (b0_hasStrVar_le_maxStrVar Z ψ h2) (Nat.le_max_right _ _)
  | .bAll _ t φ, h | .bEx _ t φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true] at h
      dsimp only [sigmaB0MaxStrVar]
      rcases h with ht | hφ
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar Z t ht) (Nat.le_max_left _ _)
      · exact Nat.le_trans (b0_hasStrVar_le_maxStrVar Z φ hφ) (Nat.le_max_right _ _)

private theorem numTerm_hasStrVar_of_renameStr_loc {S U Z : Nat} (hZU : Z ≠ U) :
    ∀ t : NumTerm, (numTermRenameStr S U t).hasStrVar Z = true → t.hasStrVar Z = true
  | .var _, h | .zero, h | .one, h => by simp [numTermRenameStr, NumTerm.hasStrVar] at h
  | .len W, h => by
      dsimp only [numTermRenameStr] at h
      by_cases hWS : W = S
      · subst hWS
        simp only [↓reduceIte, NumTerm.hasStrVar, decide_eq_true_eq] at h
        exact absurd h hZU.symm
      · simp only [hWS, ↓reduceIte, NumTerm.hasStrVar, decide_eq_true_eq] at h ⊢
        exact h
  | .add a b, h | .mul a b, h => by
      simp only [numTermRenameStr, NumTerm.hasStrVar, Bool.or_eq_true] at h ⊢
      exact h.imp (numTerm_hasStrVar_of_renameStr_loc hZU a)
        (numTerm_hasStrVar_of_renameStr_loc hZU b)

private theorem b0NoBinders_hasStrVar_of_renameStr {S U Z : Nat} (hZU : Z ≠ U) :
    ∀ b : SigmaB0Form, B0NoBinders b →
      (sigmaB0RenameStr S U b).hasStrVar Z = true → b.hasStrVar Z = true
  | .const _, _, h => by simp [sigmaB0RenameStr, SigmaB0Form.hasStrVar] at h
  | .eq a b, _, h | .le a b, _, h | .lt a b, _, h => by
      simp only [sigmaB0RenameStr, SigmaB0Form.hasStrVar, Bool.or_eq_true] at h ⊢
      exact h.imp (numTerm_hasStrVar_of_renameStr_loc hZU a)
        (numTerm_hasStrVar_of_renameStr_loc hZU b)
  | .mem a W, _, h => by
      simp only [sigmaB0RenameStr, SigmaB0Form.hasStrVar, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
      rcases h with ha | hW
      · exact Or.inl (numTerm_hasStrVar_of_renameStr_loc hZU a ha)
      · right
        by_cases hWS : W = S
        · subst hWS; simp only [↓reduceIte] at hW; exact absurd hW hZU.symm
        · simpa [hWS] using hW
  | .neg φ, hnb, h => b0NoBinders_hasStrVar_of_renameStr hZU φ hnb h
  | .and φ ψ, ⟨h1, h2⟩, h | .or φ ψ, ⟨h1, h2⟩, h => by
      simp only [sigmaB0RenameStr, SigmaB0Form.hasStrVar, Bool.or_eq_true] at h ⊢
      exact h.imp (b0NoBinders_hasStrVar_of_renameStr hZU φ h1)
        (b0NoBinders_hasStrVar_of_renameStr hZU ψ h2)

private theorem toSOCanonSO_substStrRaw_renameStr_equiv
    (Y S U : Nat) (hSY : S ≠ Y) (F : SigmaB0StrDef)
    (hFlenS : F.lenTerm.hasStrVar S = false) (hFnb : B0NoBinders F.bitForm) :
    ∀ (φ₁ φ₂ : SOFormula) (eN1 eN2 eS1 eS2 : Nat → Option Nat),
      toSOCanonSO eN1 eS1 φ₁ = toSOCanonSO eN2 eS2 φ₂ →
      φ₁.boundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1) →
      φ₂.boundsGe (F.maxVar + 1) (max Y (max (strDefMaxStrVar F) (max S U)) + 1) →
      φ₁.hasStrVar S = false →
      φ₁.hasBoundStrVar U = false →
      (∀ y ≤ F.maxVar, eN1 y = none ∧ eN2 y = none) →
      (∀ Z, (Z = Y ∨ Z = U ∨ F.lenTerm.hasStrVar Z = true ∨ F.bitForm.hasStrVar Z = true) →
        eS1 Z = none ∧ eS2 Z = none) →
      toSOCanonSO eN1 eS1 ((φ₁.substStrRaw Y F).renameStr S U) =
        toSOCanonSO eN2 eS2 (φ₂.substStrRaw Y (strDefRenameStr S U F))
  | .s0 b₁, φ₂, eN1, eN2, eS1, eS2, h, _, _, hbS, _, hN, hS => by
      cases φ₂ with
      | s0 b₂ =>
          simp only [toSOCanonSO, SOCanon.s0.injEq] at h
          dsimp only [SOFormula.substStrRaw, SOFormula.renameStr, toSOCanonSO]
          refine congrArg SOCanon.s0 ?_
          rw [b0_substStr_renameStr Y S U hSY F hFlenS hFnb b₁ hbS]
          refine toSOCanonB0_substStr_compat_pred Y (strDefRenameStr S U F)
            (b0NoBinders_renameStr S U F.bitForm hFnb) b₁ b₂ eN1 eN2 eS1 eS2 h
            (by rw [strDef_maxVar_renameStr]; exact hN) ?_
          intro Z hZ
          apply hS Z
          rcases hZ with rfl | hlen | hbit
          · exact Or.inl rfl
          · right; right; left
            dsimp only [strDefRenameStr] at hlen
            rwa [numTerm_renameStr_unused S U F.lenTerm hFlenS] at hlen
          · dsimp only [strDefRenameStr] at hbit
            by_cases hZU : Z = U
            · exact Or.inr (Or.inl hZU)
            · exact Or.inr (Or.inr (Or.inr
                (b0NoBinders_hasStrVar_of_renameStr hZU F.bitForm hFnb hbit)))
      | _ => simp only [toSOCanonSO] at h; cases h
  | .neg a₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS1, hU1, hN, hS => by
      cases φ₂ with
      | neg a₂ =>
          simp only [toSOCanonSO, SOCanon.neg.injEq] at h
          dsimp only [SOFormula.substStrRaw, SOFormula.renameStr, toSOCanonSO]
          exact congrArg SOCanon.neg
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb a₁ a₂
              eN1 eN2 eS1 eS2 h hb1 hb2 hS1 hU1 hN hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .and a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS1, hU1, hN, hS => by
      cases φ₂ with
      | and a₂ b₂ =>
          simp only [toSOCanonSO, SOCanon.and.injEq] at h
          simp only [SOFormula.hasStrVar, SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hS1 hU1
          dsimp only [SOFormula.substStrRaw, SOFormula.renameStr, toSOCanonSO]
          exact congrArg₂ SOCanon.and
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb a₁ a₂
              eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hS1.1 hU1.1 hN hS)
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb b₁ b₂
              eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hS1.2 hU1.2 hN hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .or a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS1, hU1, hN, hS => by
      cases φ₂ with
      | or a₂ b₂ =>
          simp only [toSOCanonSO, SOCanon.or.injEq] at h
          simp only [SOFormula.hasStrVar, SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hS1 hU1
          dsimp only [SOFormula.substStrRaw, SOFormula.renameStr, toSOCanonSO]
          exact congrArg₂ SOCanon.or
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb a₁ a₂
              eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hS1.1 hU1.1 hN hS)
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb b₁ b₂
              eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hS1.2 hU1.2 hN hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .imp a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS1, hU1, hN, hS => by
      cases φ₂ with
      | imp a₂ b₂ =>
          simp only [toSOCanonSO, SOCanon.imp.injEq] at h
          simp only [SOFormula.hasStrVar, SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hS1 hU1
          dsimp only [SOFormula.substStrRaw, SOFormula.renameStr, toSOCanonSO]
          exact congrArg₂ SOCanon.imp
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb a₁ a₂
              eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hS1.1 hU1.1 hN hS)
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb b₁ b₂
              eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hS1.2 hU1.2 hN hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .bAll x₁ t₁ a₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS1, hU1, hN, hS => by
      cases φ₂ with
      | bAll x₂ t₂ a₂ =>
          simp only [toSOCanonSO, SOCanon.bAll.injEq] at h
          simp only [SOFormula.hasStrVar, SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hS1 hU1
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))
          have hSlen : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true) →
              eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (hZ.elim Or.inl (fun hl => Or.inr (Or.inr (Or.inl hl))))
          dsimp only [SOFormula.substStrRaw, SOFormula.renameStr, toSOCanonSO]
          have hlen' : (strDefRenameStr S U F).lenTerm = F.lenTerm :=
            numTerm_renameStr_unused S U F.lenTerm hFlenS
          rw [numTerm_substStrLen_renameStr Y S U hSY F.lenTerm t₁ hS1.1,
              numTerm_renameStr_unused S U F.lenTerm hFlenS, hlen']
          refine congrArg₂ SOCanon.bAll
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb a₁ a₂
              (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2 h.2 hb1.2 hb2.2 hS1.2 hU1 ?_ hS)
          intro y hy
          have hx1 : y ≠ x₁ := by have := hb1.1; omega
          have hx2 : y ≠ x₂ := by have := hb2.1; omega
          simp [pushDBEnv, hx1, hx2, (hN y hy).1, (hN y hy).2]
      | _ => simp only [toSOCanonSO] at h; cases h
  | .bEx x₁ t₁ a₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS1, hU1, hN, hS => by
      cases φ₂ with
      | bEx x₂ t₂ a₂ =>
          simp only [toSOCanonSO, SOCanon.bEx.injEq] at h
          simp only [SOFormula.hasStrVar, SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hS1 hU1
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))
          have hSlen : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true) →
              eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (hZ.elim Or.inl (fun hl => Or.inr (Or.inr (Or.inl hl))))
          dsimp only [SOFormula.substStrRaw, SOFormula.renameStr, toSOCanonSO]
          have hlen' : (strDefRenameStr S U F).lenTerm = F.lenTerm :=
            numTerm_renameStr_unused S U F.lenTerm hFlenS
          rw [numTerm_substStrLen_renameStr Y S U hSY F.lenTerm t₁ hS1.1,
              numTerm_renameStr_unused S U F.lenTerm hFlenS, hlen']
          refine congrArg₂ SOCanon.bEx
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb a₁ a₂
              (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2 h.2 hb1.2 hb2.2 hS1.2 hU1 ?_ hS)
          intro y hy
          have hx1 : y ≠ x₁ := by have := hb1.1; omega
          have hx2 : y ≠ x₂ := by have := hb2.1; omega
          simp [pushDBEnv, hx1, hx2, (hN y hy).1, (hN y hy).2]
      | _ => simp only [toSOCanonSO] at h; cases h
  | .exStr W₁ t₁ a₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS1, hU1, hN, hS => by
      cases φ₂ with
      | exStr W₂ t₂ a₂ =>
          simp only [toSOCanonSO, SOCanon.exStr.injEq] at h
          simp only [SOFormula.hasStrVar, SOFormula.hasBoundStrVar,
            Bool.or_eq_false_iff, decide_eq_false_iff_not] at hS1 hU1
          rcases hS1 with ⟨hW1S, ht1S, ha1S⟩
          rcases hU1 with ⟨hW1U, ha1U⟩
          have hW1Y : W₁ ≠ Y := by have := hb1.1; omega
          have hW2Y : W₂ ≠ Y := by have := hb2.1; omega
          have hW2U : W₂ ≠ U := by have := hb2.1; omega
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))
          have hSlen : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true) →
              eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (hZ.elim Or.inl (fun hl => Or.inr (Or.inr (Or.inl hl))))
          simp only [SOFormula.substStrRaw, hW1Y, hW2Y, ↓reduceIte, SOFormula.renameStr, hW1S,
            toSOCanonSO]
          have hlen' : (strDefRenameStr S U F).lenTerm = F.lenTerm :=
            numTerm_renameStr_unused S U F.lenTerm hFlenS
          rw [numTerm_substStrLen_renameStr Y S U hSY F.lenTerm t₁ ht1S,
              numTerm_renameStr_unused S U F.lenTerm hFlenS, hlen']
          refine congrArg₂ SOCanon.exStr
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb a₁ a₂
              eN1 eN2 (pushDBEnv W₁ eS1) (pushDBEnv W₂ eS2) h.2 hb1.2 hb2.2 ha1S ha1U hN ?_)
          intro Z hZ
          have hZW1 : Z ≠ W₁ := by
            rcases hZ with rfl | rfl | hl | hb
            · exact Ne.symm hW1Y
            · exact Ne.symm hW1U
            · have := numTerm_hasStrVar_le_maxStrVar Z F.lenTerm hl
              have := hb1.1; dsimp [strDefMaxStrVar] at this; omega
            · have := b0_hasStrVar_le_maxStrVar Z F.bitForm hb
              have := hb1.1; dsimp [strDefMaxStrVar] at this; omega
          have hZW2 : Z ≠ W₂ := by
            rcases hZ with rfl | rfl | hl | hb
            · exact Ne.symm hW2Y
            · exact Ne.symm hW2U
            · have := numTerm_hasStrVar_le_maxStrVar Z F.lenTerm hl
              have := hb2.1; dsimp [strDefMaxStrVar] at this; omega
            · have := b0_hasStrVar_le_maxStrVar Z F.bitForm hb
              have := hb2.1; dsimp [strDefMaxStrVar] at this; omega
          simp [pushDBEnv, hZW1, hZW2, (hS Z hZ).1, (hS Z hZ).2]
      | _ => simp only [toSOCanonSO] at h; cases h
  | .allStr W₁ t₁ a₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS1, hU1, hN, hS => by
      cases φ₂ with
      | allStr W₂ t₂ a₂ =>
          simp only [toSOCanonSO, SOCanon.allStr.injEq] at h
          simp only [SOFormula.hasStrVar, SOFormula.hasBoundStrVar,
            Bool.or_eq_false_iff, decide_eq_false_iff_not] at hS1 hU1
          rcases hS1 with ⟨hW1S, ht1S, ha1S⟩
          rcases hU1 with ⟨hW1U, ha1U⟩
          have hW1Y : W₁ ≠ Y := by have := hb1.1; omega
          have hW2Y : W₂ ≠ Y := by have := hb2.1; omega
          have hW2U : W₂ ≠ U := by have := hb2.1; omega
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _))
          have hSlen : ∀ Z, (Z = Y ∨ F.lenTerm.hasStrVar Z = true) →
              eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (hZ.elim Or.inl (fun hl => Or.inr (Or.inr (Or.inl hl))))
          simp only [SOFormula.substStrRaw, hW1Y, hW2Y, ↓reduceIte, SOFormula.renameStr, hW1S,
            toSOCanonSO]
          have hlen' : (strDefRenameStr S U F).lenTerm = F.lenTerm :=
            numTerm_renameStr_unused S U F.lenTerm hFlenS
          rw [numTerm_substStrLen_renameStr Y S U hSY F.lenTerm t₁ ht1S,
              numTerm_renameStr_unused S U F.lenTerm hFlenS, hlen']
          refine congrArg₂ SOCanon.allStr
            (toSOCanonNum_substStrLen_compat_pred Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb a₁ a₂
              eN1 eN2 (pushDBEnv W₁ eS1) (pushDBEnv W₂ eS2) h.2 hb1.2 hb2.2 ha1S ha1U hN ?_)
          intro Z hZ
          have hZW1 : Z ≠ W₁ := by
            rcases hZ with rfl | rfl | hl | hb
            · exact Ne.symm hW1Y
            · exact Ne.symm hW1U
            · have := numTerm_hasStrVar_le_maxStrVar Z F.lenTerm hl
              have := hb1.1; dsimp [strDefMaxStrVar] at this; omega
            · have := b0_hasStrVar_le_maxStrVar Z F.bitForm hb
              have := hb1.1; dsimp [strDefMaxStrVar] at this; omega
          have hZW2 : Z ≠ W₂ := by
            rcases hZ with rfl | rfl | hl | hb
            · exact Ne.symm hW2Y
            · exact Ne.symm hW2U
            · have := numTerm_hasStrVar_le_maxStrVar Z F.lenTerm hl
              have := hb2.1; dsimp [strDefMaxStrVar] at this; omega
            · have := b0_hasStrVar_le_maxStrVar Z F.bitForm hb
              have := hb2.1; dsimp [strDefMaxStrVar] at this; omega
          simp [pushDBEnv, hZW1, hZW2, (hS Z hZ).1, (hS Z hZ).2]
      | _ => simp only [toSOCanonSO] at h; cases h

private theorem numTerm_hasStrVar_mapStr (S : Nat) (renS : Nat → Nat) :
    ∀ t : NumTerm, (numTermMapStr renS t).hasStrVar S = true →
      ∃ X, t.hasStrVar X = true ∧ renS X = S
  | .var _, h | .zero, h | .one, h => by simp [numTermMapStr, NumTerm.hasStrVar] at h
  | .len W, h => by
      simp only [numTermMapStr, NumTerm.hasStrVar, decide_eq_true_eq] at h
      exact ⟨W, by simp [NumTerm.hasStrVar], h⟩
  | .add u v, h | .mul u v, h => by
      simp only [numTermMapStr, NumTerm.hasStrVar, Bool.or_eq_true] at h
      rcases h with hu | hv
      · rcases numTerm_hasStrVar_mapStr S renS u hu with ⟨X, hX, rfl⟩
        exact ⟨X, by simp [NumTerm.hasStrVar, hX], rfl⟩
      · rcases numTerm_hasStrVar_mapStr S renS v hv with ⟨X, hX, rfl⟩
        exact ⟨X, by simp [NumTerm.hasStrVar, hX], rfl⟩

private theorem sigmaB0_hasStrVar_mapStr (S : Nat) (renS : Nat → Nat) :
    ∀ b : SigmaB0Form, (sigmaB0MapStr renS b).hasStrVar S = true →
      ∃ X, b.hasStrVar X = true ∧ renS X = S
  | .const _, h => by simp [sigmaB0MapStr, SigmaB0Form.hasStrVar] at h
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [sigmaB0MapStr, SigmaB0Form.hasStrVar, Bool.or_eq_true] at h ⊢
      rcases h with ha | hb
      · rcases numTerm_hasStrVar_mapStr S renS a ha with ⟨X, hX, rfl⟩
        exact ⟨X, Or.inl hX, rfl⟩
      · rcases numTerm_hasStrVar_mapStr S renS b hb with ⟨X, hX, rfl⟩
        exact ⟨X, Or.inr hX, rfl⟩
  | .mem t W, h => by
      simp only [sigmaB0MapStr, SigmaB0Form.hasStrVar, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
      rcases h with ht | rfl
      · rcases numTerm_hasStrVar_mapStr S renS t ht with ⟨X, hX, rfl⟩
        exact ⟨X, Or.inl hX, rfl⟩
      · exact ⟨W, Or.inr rfl, rfl⟩
  | .neg b, h => sigmaB0_hasStrVar_mapStr S renS b h
  | .and a b, h | .or a b, h => by
      simp only [sigmaB0MapStr, SigmaB0Form.hasStrVar, Bool.or_eq_true] at h ⊢
      rcases h with ha | hb
      · rcases sigmaB0_hasStrVar_mapStr S renS a ha with ⟨X, hX, rfl⟩; exact ⟨X, Or.inl hX, rfl⟩
      · rcases sigmaB0_hasStrVar_mapStr S renS b hb with ⟨X, hX, rfl⟩; exact ⟨X, Or.inr hX, rfl⟩
  | .bAll _ t b, h | .bEx _ t b, h => by
      simp only [sigmaB0MapStr, SigmaB0Form.hasStrVar, Bool.or_eq_true] at h ⊢
      rcases h with ht | hb
      · rcases numTerm_hasStrVar_mapStr S renS t ht with ⟨X, hX, rfl⟩
        exact ⟨X, Or.inl hX, rfl⟩
      · rcases sigmaB0_hasStrVar_mapStr S renS b hb with ⟨X, hX, rfl⟩; exact ⟨X, Or.inr hX, rfl⟩

private theorem numTerm_hasStrVar_mapStr_mapVar (S : Nat) (renN renS : Nat → Nat) (t : NumTerm)
    (h : ((numTermMapStr renS t).mapVar renN).hasStrVar S = true) :
    ∃ X, t.hasStrVar X = true ∧ renS X = S := by
  rw [numTerm_hasStrVar_mapVar] at h
  exact numTerm_hasStrVar_mapStr S renS t h

private theorem soFormula_hasStrVar_freshen_imp (S : Nat) :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nN nS : Nat),
      S < nS → (φ.freshen renN renS nN nS).1.hasStrVar S = true →
      ∃ X, φ.hasFreeStrVar X = true ∧ renS X = S
  | .s0 b, renN, renS, nN, _, _, h => by
      dsimp only [SOFormula.freshen, SOFormula.hasStrVar] at h
      rw [sigmaB0_hasStrVar_freshen] at h
      exact sigmaB0_hasStrVar_mapStr S renS b h
  | .neg φ, renN, renS, nN, nS, hnS, h =>
      soFormula_hasStrVar_freshen_imp S φ renN renS nN nS hnS h
  | .and φ ψ, renN, renS, nN, nS, hnS, h
  | .or φ ψ, renN, renS, nN, nS, hnS, h
  | .imp φ ψ, renN, renS, nN, nS, hnS, h => by
      simp only [SOFormula.freshen, SOFormula.hasStrVar, Bool.or_eq_true] at h
      have hge := soFreshen_le_snd renN renS φ nN nS
      rcases h with h1 | h2
      · rcases soFormula_hasStrVar_freshen_imp S φ renN renS nN nS hnS h1 with ⟨X, hX, rfl⟩
        exact ⟨X, by simp [SOFormula.hasFreeStrVar, hX], rfl⟩
      · rcases soFormula_hasStrVar_freshen_imp S ψ renN renS _ _ (Nat.lt_of_lt_of_le hnS hge.2) h2
          with ⟨X, hX, rfl⟩
        exact ⟨X, by simp [SOFormula.hasFreeStrVar, hX], rfl⟩
  | .bAll _ t φ, renN, renS, nN, nS, hnS, h
  | .bEx _ t φ, renN, renS, nN, nS, hnS, h => by
      simp only [SOFormula.freshen, SOFormula.hasStrVar, Bool.or_eq_true] at h
      rcases h with ht | hφ
      · rcases numTerm_hasStrVar_mapStr_mapVar S renN renS t ht with ⟨X, hX, rfl⟩
        exact ⟨X, by simp [SOFormula.hasFreeStrVar, hX], rfl⟩
      · rcases soFormula_hasStrVar_freshen_imp S φ _ renS (nN + 1) nS hnS hφ with ⟨X, hX, rfl⟩
        exact ⟨X, by simp [SOFormula.hasFreeStrVar, hX], rfl⟩
  | .exStr W t φ, renN, renS, nN, nS, hnS, h
  | .allStr W t φ, renN, renS, nN, nS, hnS, h => by
      simp only [SOFormula.freshen, SOFormula.hasStrVar, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hns | ht | hφ
      · exact absurd hns (Nat.ne_of_lt hnS).symm
      · rcases numTerm_hasStrVar_mapStr_mapVar S renN renS t ht with ⟨X, hX, rfl⟩
        exact ⟨X, by simp [SOFormula.hasFreeStrVar, hX], rfl⟩
      · rcases soFormula_hasStrVar_freshen_imp S φ renN (updateEnv renS W nS) nN (nS + 1)
          (Nat.lt_succ_of_lt hnS) hφ with ⟨X, hX, hupd⟩
        by_cases hXW : X = W
        · subst hXW; simp [updateEnv] at hupd; exact absurd hupd (Nat.ne_of_lt hnS).symm
        · simp only [updateEnv, hXW, ↓reduceIte] at hupd
          exact ⟨X, by simp [SOFormula.hasFreeStrVar, hX, Ne.symm hXW], hupd⟩

private theorem soBoundsGe_hasBoundStrVar_false (U : Nat) :
    ∀ (φ : SOFormula) (nN nS : Nat), φ.boundsGe nN nS → U < nS → φ.hasBoundStrVar U = false
  | .s0 _, _, _, _, _ => rfl
  | .neg φ, nN, nS, hb, hU => soBoundsGe_hasBoundStrVar_false U φ nN nS hb hU
  | .and φ ψ, nN, nS, ⟨h1, h2⟩, hU
  | .or φ ψ, nN, nS, ⟨h1, h2⟩, hU
  | .imp φ ψ, nN, nS, ⟨h1, h2⟩, hU => by
      simp [SOFormula.hasBoundStrVar,
        soBoundsGe_hasBoundStrVar_false U φ nN nS h1 hU,
        soBoundsGe_hasBoundStrVar_false U ψ nN nS h2 hU]
  | .bAll _ _ φ, nN, nS, ⟨_, hb⟩, hU | .bEx _ _ φ, nN, nS, ⟨_, hb⟩, hU =>
      soBoundsGe_hasBoundStrVar_false U φ nN nS hb hU
  | .exStr W _ φ, nN, nS, ⟨hW, hb⟩, hU | .allStr W _ φ, nN, nS, ⟨hW, hb⟩, hU => by
      have hne : W ≠ U := by omega
      simp [SOFormula.hasBoundStrVar, hne, soBoundsGe_hasBoundStrVar_false U φ nN nS hb hU]

private theorem soFormula_hasBoundStrVar_substStrRaw (U Y : Nat) (F : SigmaB0StrDef) :
    ∀ φ : SOFormula, (φ.substStrRaw Y F).hasBoundStrVar U = φ.hasBoundStrVar U
  | .s0 _ => rfl
  | .neg φ => soFormula_hasBoundStrVar_substStrRaw U Y F φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substStrRaw, SOFormula.hasBoundStrVar]
      rw [soFormula_hasBoundStrVar_substStrRaw U Y F φ,
          soFormula_hasBoundStrVar_substStrRaw U Y F ψ]
  | .bAll _ _ φ | .bEx _ _ φ => soFormula_hasBoundStrVar_substStrRaw U Y F φ
  | .exStr W _ φ | .allStr W _ φ => by
      dsimp only [SOFormula.substStrRaw, SOFormula.hasBoundStrVar]
      split
      · rfl
      · rw [soFormula_hasBoundStrVar_substStrRaw U Y F φ]

/-- `SOFormula.renameStr S U` is the identity when `S` does not occur anywhere in `φ`. -/
theorem soFormula_renameStr_unused (S U : Nat) :
    ∀ φ : SOFormula, φ.hasStrVar S = false → φ.renameStr S U = φ
  | .s0 b, h => congrArg SOFormula.s0 (sigmaB0_renameStr_unused S U b h)
  | .neg φ, h => congrArg SOFormula.neg (soFormula_renameStr_unused S U φ h)
  | .and φ ψ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ SOFormula.and
        (soFormula_renameStr_unused S U φ h.1) (soFormula_renameStr_unused S U ψ h.2)
  | .or φ ψ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ SOFormula.or
        (soFormula_renameStr_unused S U φ h.1) (soFormula_renameStr_unused S U ψ h.2)
  | .imp φ ψ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ SOFormula.imp
        (soFormula_renameStr_unused S U φ h.1) (soFormula_renameStr_unused S U ψ h.2)
  | .bAll x b φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.renameStr]
      rw [numTerm_renameStr_unused S U b h.1, soFormula_renameStr_unused S U φ h.2]
  | .bEx x b φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.renameStr]
      rw [numTerm_renameStr_unused S U b h.1, soFormula_renameStr_unused S U φ h.2]
  | .exStr W t φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with ⟨hWS, htS, hφS⟩
      simp only [SOFormula.renameStr, hWS, ↓reduceIte,
        numTerm_renameStr_unused S U t htS, soFormula_renameStr_unused S U φ hφS]
  | .allStr W t φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with ⟨hWS, htS, hφS⟩
      simp only [SOFormula.renameStr, hWS, ↓reduceIte,
        numTerm_renameStr_unused S U t htS, soFormula_renameStr_unused S U φ hφS]

private theorem numTerm_renameStr_chain_unused (A Z B : Nat) (hAZ : A ≠ Z) :
    ∀ t : NumTerm, t.hasStrVar Z = false →
      numTermRenameStr Z B (numTermRenameStr A Z t) = numTermRenameStr A B t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len W, ht => by
      have hWZ : W ≠ Z := by simpa [NumTerm.hasStrVar] using ht
      by_cases hWA : W = A <;> simp [numTermRenameStr, hWA, hWZ]
  | .add u v, ht | .mul u v, ht => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at ht
      dsimp only [numTermRenameStr]
      rw [numTerm_renameStr_chain_unused A Z B hAZ u ht.1,
          numTerm_renameStr_chain_unused A Z B hAZ v ht.2]

/-- Chained string variable renaming `(φ.renameStr A Z).renameStr Z B = φ.renameStr A B`
when `Z` does not occur anywhere in `φ`. -/
theorem renameStr_chain_unused (A Z B : Nat) (hAZ : A ≠ Z) :
    ∀ φ : SOFormula, φ.hasStrVar Z = false → (φ.renameStr A Z).renameStr Z B = φ.renameStr A B
  | .s0 b, h => by
      dsimp only [SOFormula.renameStr]
      congr 1
      have hb0 : ∀ b : SigmaB0Form, b.hasStrVar Z = false →
          sigmaB0RenameStr Z B (sigmaB0RenameStr A Z b) = sigmaB0RenameStr A B b := by
        intro b hb
        induction b with
        | const _ => rfl
        | eq u v | le u v | lt u v =>
            simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at hb
            dsimp only [sigmaB0RenameStr]
            rw [numTerm_renameStr_chain_unused A Z B hAZ u hb.1,
                numTerm_renameStr_chain_unused A Z B hAZ v hb.2]
        | mem u W =>
            simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
            dsimp only [sigmaB0RenameStr]
            rw [numTerm_renameStr_chain_unused A Z B hAZ u hb.1]
            have hWZ : W ≠ Z := hb.2
            by_cases hWA : W = A <;> simp [hWA, hWZ]
        | neg φ ih => exact congrArg SigmaB0Form.neg (ih hb)
        | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
            simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at hb
            dsimp only [sigmaB0RenameStr]
            rw [ih1 hb.1, ih2 hb.2]
        | bAll _ u φ ih | bEx _ u φ ih =>
            simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at hb
            dsimp only [sigmaB0RenameStr]
            rw [numTerm_renameStr_chain_unused A Z B hAZ u hb.1, ih hb.2]
      exact hb0 b h
  | .neg φ, h => congrArg SOFormula.neg (renameStr_chain_unused A Z B hAZ φ h)
  | .and φ ψ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ SOFormula.and
        (renameStr_chain_unused A Z B hAZ φ h.1) (renameStr_chain_unused A Z B hAZ ψ h.2)
  | .or φ ψ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ SOFormula.or
        (renameStr_chain_unused A Z B hAZ φ h.1) (renameStr_chain_unused A Z B hAZ ψ h.2)
  | .imp φ ψ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ SOFormula.imp
        (renameStr_chain_unused A Z B hAZ φ h.1) (renameStr_chain_unused A Z B hAZ ψ h.2)
  | .bAll x t φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.renameStr]
      rw [numTerm_renameStr_chain_unused A Z B hAZ t h.1, renameStr_chain_unused A Z B hAZ φ h.2]
  | .bEx x t φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.renameStr]
      rw [numTerm_renameStr_chain_unused A Z B hAZ t h.1, renameStr_chain_unused A Z B hAZ φ h.2]
  | .exStr W t φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with ⟨hWZ, htZ, hφZ⟩
      have htEq := numTerm_renameStr_chain_unused A Z B hAZ t htZ
      by_cases hWA : W = A
      · subst hWA
        simp only [SOFormula.renameStr, ↓reduceIte, hAZ, htEq,
          soFormula_renameStr_unused Z B φ hφZ]
      · simp only [SOFormula.renameStr, hWA, ↓reduceIte, hWZ, htEq,
          renameStr_chain_unused A Z B hAZ φ hφZ]
  | .allStr W t φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with ⟨hWZ, htZ, hφZ⟩
      have htEq := numTerm_renameStr_chain_unused A Z B hAZ t htZ
      by_cases hWA : W = A
      · subst hWA
        simp only [SOFormula.renameStr, ↓reduceIte, hAZ, htEq,
          soFormula_renameStr_unused Z B φ hφZ]
      · simp only [SOFormula.renameStr, hWA, ↓reduceIte, hWZ, htEq,
          renameStr_chain_unused A Z B hAZ φ hφZ]

private theorem toSOCanonSO_substStr_renameStr_nonS0 (Y S U : Nat) (hSY : S ≠ Y) (F : SigmaB0StrDef)
    (hFnb : B0NoBinders F.bitForm) (hFlenS : F.lenTerm.hasStrVar S = false)
    (φ : SOFormula) (hns0 : ∀ b, φ ≠ .s0 b)
    (hφS : φ.hasFreeStrVar S = false)
    (hSlt : S ≤ max φ.maxStrVar (max Y (strDefMaxStrVar F)))
    (hφU : (φ.substStr Y F).hasBoundStrVar U = false) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((φ.substStr Y F).renameStr S U) =
      toSOCanonSO (fun _ => none) (fun _ => none) (φ.substStr Y (strDefRenameStr S U F)) := by
  let F' := strDefRenameStr S U F
  let nextN := max φ.maxNumVar F.maxVar + 1
  let nextS := max φ.maxStrVar (max Y (strDefMaxStrVar F)) + 1
  let Mbig := max φ.maxNumVar F'.maxVar + 1
  let Sbig := max φ.maxStrVar (max Y (max (strDefMaxStrVar F) (max (strDefMaxStrVar F')
    (max S U)))) + 1
  let φ₁ := (φ.freshen id id nextN nextS).1
  let φ₂ := (φ.freshen id id Mbig Sbig).1
  have hunf : φ.substStr Y F = φ₁.substStrRaw Y F := by
    cases φ with
    | s0 b => exact absurd rfl (hns0 b)
    | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ => rfl
  have hSn : S < nextS := by
    dsimp only [nextS]; omega
  have hφ1S : φ₁.hasStrVar S = false := by
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    rcases soFormula_hasStrVar_freshen_imp S φ id id nextN nextS hSn htr with ⟨X, hX, hXS⟩
    dsimp [id] at hXS
    subst hXS
    simp [hX] at hφS
  have hφ1U : φ₁.hasBoundStrVar U = false := by
    rw [hunf, soFormula_hasBoundStrVar_substStrRaw] at hφU
    exact hφU
  have h12 : toSOCanonSO (fun _ => none) (fun _ => none) φ₁ =
      toSOCanonSO (fun _ => none) (fun _ => none) φ₂ := by
    have hf1 := toSOCanonSO_freshen φ id id nextN nextS (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ _ => by dsimp [id, nextN]; omega)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
      (fun _ _ => by dsimp [id, nextS]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ h => by cases h)
    have hf2 := toSOCanonSO_freshen φ id id Mbig Sbig (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ _ => by dsimp [id, Mbig]; omega)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
      (fun _ _ => by dsimp [id, Sbig]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ h => by cases h)
    exact hf1.trans hf2.symm
  have heqv := toSOCanonSO_substStrRaw_renameStr_equiv Y S U hSY F hFlenS hFnb φ₁ φ₂
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) h12
    (soBoundsGe_mono (by dsimp [nextN]; omega) (by dsimp [nextS]; omega) _
      (soFreshen_boundsGe φ id id nextN nextS))
    (soBoundsGe_mono (by dsimp [Mbig]; rw [strDef_maxVar_renameStr]; omega)
      (by dsimp [Sbig]; omega) _ (soFreshen_boundsGe φ id id Mbig Sbig))
    hφ1S hφ1U (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
  have htempl := toSOCanonSO_substStr_template Y F' φ Mbig Sbig
    (by dsimp [Mbig]; omega) (by dsimp [Sbig]; omega)
  rw [hunf, heqv, ← htempl]

/-- Canonical equivalence commuting outer string variable renaming `S ↦ U` past capture-free
string substitution `Y := F` when `S ≠ Y`, `S` does not appear free in `φ` or `F.lenTerm`, `U` is
not a bound string variable of `φ.substStr Y F`, and `F.bitForm` is quantifier-free (`B0NoBinders`). -/
theorem toSOCanonSO_substStr_renameStr_eq (Y S U : Nat) (hSY : S ≠ Y) (F : SigmaB0StrDef)
    (hFnb : B0NoBinders F.bitForm) (hFlenS : F.lenTerm.hasStrVar S = false)
    (φ : SOFormula) (hφS : φ.hasFreeStrVar S = false)
    (hSlt : S ≤ max φ.maxStrVar (max Y (strDefMaxStrVar F)))
    (hφU : (φ.substStr Y F).hasBoundStrVar U = false) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((φ.substStr Y F).renameStr S U) =
      toSOCanonSO (fun _ => none) (fun _ => none) (φ.substStr Y (strDefRenameStr S U F)) := by
  by_cases hs0 : ∃ b, φ = .s0 b
  · rcases hs0 with ⟨b, rfl⟩
    dsimp only [SOFormula.substStr, SOFormula.renameStr, toSOCanonSO]
    have hbS : b.hasStrVar S = false := by simpa [SOFormula.hasFreeStrVar] using hφS
    rw [b0_substStr_renameStr Y S U hSY F hFlenS hFnb b hbS]
  · exact toSOCanonSO_substStr_renameStr_nonS0 Y S U hSY F hFnb hFlenS φ
      (fun b h => hs0 ⟨b, h⟩) hφS hSlt hφU

/-- Proof-theoretic pair commuting string variable renaming `S ↦ U` past capture-free string
substitution `Y := F` inside `ViProof i L`. -/
def vi_substStr_renameStr_pair {i : Nat} {L : List (Nat × NumTerm)}
    (Γ₀ : List SOFormula) (Y S U : Nat) (hSY : S ≠ Y) (F : SigmaB0StrDef)
    (hFnb : B0NoBinders F.bitForm) (hFlenS : F.lenTerm.hasStrVar S = false)
    (φ : SOFormula) (hφ : IsSigmaOrPiB (max 1 i) φ = true)
    (hφS : φ.hasFreeStrVar S = false)
    (hSlt : S ≤ max φ.maxStrVar (max Y (strDefMaxStrVar F)))
    (hφU : (φ.substStr Y F).hasBoundStrVar U = false) :
    ViProof i L (((φ.substStr Y F).renameStr S U) :: Γ₀)
      [φ.substStr Y (strDefRenameStr S U F)] ×
    ViProof i L ((φ.substStr Y (strDefRenameStr S U F)) :: Γ₀)
      [(φ.substStr Y F).renameStr S U] :=
  let hcan := toSOCanonSO_substStr_renameStr_eq Y S U hSY F hFnb hFlenS φ hφS hSlt hφU
  have h1 : IsSigmaOrPiB (max 1 i) ((φ.substStr Y F).renameStr S U) = true := by
    simpa using hφ
  have h2 : IsSigmaOrPiB (max 1 i) (φ.substStr Y (strDefRenameStr S U F)) = true := by
    simpa using hφ
  ⟨viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (viOfSOCanon _ _ h1 hcan),
   viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (viOfSOCanon _ _ h2 hcan.symm)⟩

/-! ## Section 1: `(Y, U)` Prefix-Count Layout, `MaxPrefix`, and `BatchTruth` in `V^{i+1}` -/

private theorem numHasNumVar_of_gt (x : Nat) :
    ∀ t : NumTerm, t.maxVar < x → numHasNumVar x t = false
  | .var y, h => by
      dsimp only [NumTerm.maxVar] at h
      simp [numHasNumVar, show y ≠ x by omega]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      dsimp only [NumTerm.maxVar] at h
      simp only [numHasNumVar, Bool.or_eq_false_iff]
      exact ⟨numHasNumVar_of_gt x a (by omega), numHasNumVar_of_gt x b (by omega)⟩

private theorem b0HasFreeNum_of_gt (x : Nat) :
    ∀ b : SigmaB0Form, b.maxVar < x → b0HasFreeNum x b = false
  | .const _, _ => rfl
  | .eq a b, h | .le a b, h | .lt a b, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [b0HasFreeNum, Bool.or_eq_false_iff]
      exact ⟨numHasNumVar_of_gt x a (by omega), numHasNumVar_of_gt x b (by omega)⟩
  | .mem a _, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      exact numHasNumVar_of_gt x a h
  | .neg φ, h => b0HasFreeNum_of_gt x φ h
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [b0HasFreeNum, Bool.or_eq_false_iff]
      exact ⟨b0HasFreeNum_of_gt x φ (by omega), b0HasFreeNum_of_gt x ψ (by omega)⟩
  | .bAll y t φ, h | .bEx y t φ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq]
      exact ⟨numHasNumVar_of_gt x t (by omega), Or.inr (b0HasFreeNum_of_gt x φ (by omega))⟩

private theorem soHasFreeNum_of_gt (x : Nat) :
    ∀ φ : SOFormula, φ.maxNumVar < x → soHasFreeNum x φ = false
  | .s0 b, h => b0HasFreeNum_of_gt x b h
  | .neg φ, h => soHasFreeNum_of_gt x φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      dsimp only [SOFormula.maxNumVar] at h
      simp only [soHasFreeNum, Bool.or_eq_false_iff]
      exact ⟨soHasFreeNum_of_gt x φ (by omega), soHasFreeNum_of_gt x ψ (by omega)⟩
  | .bAll y t φ, h | .bEx y t φ, h => by
      dsimp only [SOFormula.maxNumVar] at h
      simp only [soHasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq]
      exact ⟨numHasNumVar_of_gt x t (by omega), Or.inr (soHasFreeNum_of_gt x φ (by omega))⟩
  | .exStr _ t φ, h | .allStr _ t φ, h => by
      dsimp only [SOFormula.maxNumVar] at h
      simp only [soHasFreeNum, Bool.or_eq_false_iff]
      exact ⟨numHasNumVar_of_gt x t (by omega), soHasFreeNum_of_gt x φ (by omega)⟩

private theorem numTerm_maxVar_substStrLen_le (Y : Nat) (lenT : NumTerm) :
    ∀ t : NumTerm, (t.substStrLen Y lenT).maxVar ≤ max t.maxVar lenT.maxVar
  | .var _ => Nat.le_max_left _ _
  | .zero | .one => Nat.zero_le _
  | .len Z => by
      dsimp only [NumTerm.substStrLen]
      split
      · exact Nat.le_max_right _ _
      · exact Nat.zero_le _
  | .add a b | .mul a b => by
      have ha := numTerm_maxVar_substStrLen_le Y lenT a
      have hb := numTerm_maxVar_substStrLen_le Y lenT b
      dsimp only [NumTerm.substStrLen, NumTerm.maxVar] at ha hb ⊢
      omega

private theorem numTerm_hasStrVar_substStrLen_ne (Y : Nat) (lenT : NumTerm) (Z : Nat)
    (hZlen : lenT.hasStrVar Z = false) (hZY : Z ≠ Y) :
    ∀ t : NumTerm, (∀ W ≠ Y, t.hasStrVar W = false) → (t.substStrLen Y lenT).hasStrVar Z = false
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len W, ht => by
      dsimp only [NumTerm.substStrLen]
      split
      · exact hZlen
      · rename_i hWY
        have := ht W hWY
        dsimp only [NumTerm.hasStrVar] at this ⊢
        by_cases hWZ : W = Z
        · subst hWZ; simp [NumTerm.hasStrVar] at this
        · simp [hWZ]
  | .add a b, ht | .mul a b, ht => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at ht
      dsimp only [NumTerm.substStrLen, NumTerm.hasStrVar]
      rw [Bool.or_eq_false_iff]
      exact ⟨numTerm_hasStrVar_substStrLen_ne Y lenT Z hZlen hZY a (fun W hWY => (ht W hWY).1),
        numTerm_hasStrVar_substStrLen_ne Y lenT Z hZlen hZY b (fun W hWY => (ht W hWY).2)⟩

private theorem numTerm_hasStrVar_substStrLen_self (Y : Nat) (lenT : NumTerm)
    (hY : lenT.hasStrVar Y = false) :
    ∀ t : NumTerm, (t.substStrLen Y lenT).hasStrVar Y = false
  | .var _ | .zero | .one => rfl
  | .len W => by
      dsimp only [NumTerm.substStrLen]
      split
      · exact hY
      · rename_i hne; simp [NumTerm.hasStrVar, hne]
  | .add a b | .mul a b => by
      simp only [NumTerm.substStrLen, NumTerm.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_hasStrVar_substStrLen_self Y lenT hY a,
        numTerm_hasStrVar_substStrLen_self Y lenT hY b⟩

private theorem numTerm_substNum_unused_eq (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, numHasNumVar x t = false → t.substNum x s = t
  | .var y, h => by
      simp only [numHasNumVar, beq_eq_false_iff_ne] at h
      simp [NumTerm.substNum, h]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused_eq x s a h.1, numTerm_substNum_unused_eq x s b h.2]

private def viS0ImpL {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SigmaB0Form) (h1 : ViProof i L Γ (.s0 a :: Δ))
    (h2 : ViProof i L (.s0 b :: Γ) Δ) :
    ViProof i L (.s0 (a.imp b) :: Γ) Δ :=
  .s0LiftL (S0Lift.or (.neg a) b) (.orL (.s0 (.neg a)) (.s0 b)
    (.s0LiftL (S0Lift.neg a) (.negL (.s0 a) h1)) h2)

private def viS0ImpR {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SigmaB0Form) (h : ViProof i L (.s0 a :: Γ) (.s0 b :: Δ)) :
    ViProof i L Γ (.s0 (a.imp b) :: Δ) :=
  .s0LiftR (S0Lift.or (.neg a) b) (.orR (.s0 (.neg a)) (.s0 b)
    (.s0LiftR (S0Lift.neg a) (.negR (.s0 a) h)))

private def viS0IffElimL {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SigmaB0Form)
    (h1 : ViProof i L Γ (.s0 a :: Δ))
    (h2 : ViProof i L (.s0 b :: Γ) Δ) :
    ViProof i L (.s0 (a.iff b) :: Γ) Δ :=
  .s0LiftL (S0Lift.and (a.imp b) (b.imp a))
    (.andL (.s0 (a.imp b)) (.s0 (b.imp a))
      (viStructL (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        (viS0ImpL a b h1 h2)))

private def viS0IffElimR {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SigmaB0Form)
    (h1 : ViProof i L Γ (.s0 b :: Δ))
    (h2 : ViProof i L (.s0 a :: Γ) Δ) :
    ViProof i L (.s0 (a.iff b) :: Γ) Δ :=
  .s0LiftL (S0Lift.and (a.imp b) (b.imp a))
    (.andL (.s0 (a.imp b)) (.s0 (b.imp a))
      (viStructL (fun _ hx => List.mem_cons_of_mem _ hx) (viS0ImpL b a h1 h2)))

private def viS0IffR {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SigmaB0Form)
    (h1 : ViProof i L (.s0 a :: Γ) (.s0 b :: Δ))
    (h2 : ViProof i L (.s0 b :: Γ) (.s0 a :: Δ)) :
    ViProof i L Γ (.s0 (a.iff b) :: Δ) :=
  .s0LiftR (S0Lift.and (a.imp b) (b.imp a))
    (.andR (.s0 (a.imp b)) (.s0 (b.imp a)) (viS0ImpR a b h1) (viS0ImpR b a h2))

/-- Batch-truth problem specification pairing a `Π^B_{i-1}` kernel formula `ψ` (with input string
variable `0` and witness string variable `1`) and an input-length witness bound `mLen0`. -/
structure BatchLayout where
  -- Kernel verifier formula `ψ(x, w)` (input string variable `0`, witness string variable `1`).
  ψ : SOFormula
  -- Witness length term `M(|x|)` (no free numeric variables, at most string variable `0`).
  mLen0 : NumTerm

namespace BatchLayout

/-- Numeric variable index holding the length `n = |x_j|` of each input in the batch. -/
def nVar (B : BatchLayout) : Nat := max B.ψ.maxNumVar B.mLen0.maxVar + 1

/-- Numeric variable index holding the batch size `K`. -/
def kVar (B : BatchLayout) : Nat := B.nVar + 1

/-- Bound numeric variable index ranging over batch slots `j < K`. -/
def jVar (B : BatchLayout) : Nat := B.nVar + 3

/-- String variable index holding the packed batch `B = x_0 ++ ... ++ x_{K-1}`. -/
def BVar (B : BatchLayout) : Nat := max B.ψ.maxStrVar 2 + 1

/-- Term `.var B.nVar` denoting `n`. -/
def N (B : BatchLayout) : NumTerm := .var B.nVar

/-- Term `.var B.kVar` denoting `K`. -/
def K (B : BatchLayout) : NumTerm := .var B.kVar

/-- Witness length term `mLen0[len 0 := N]` with no string variables and max numeric var `≤ nVar`. -/
def mLenN (B : BatchLayout) : NumTerm := B.mLen0.substStrLen 0 B.N

/-- `Σ^B_0`-definable slice extracting input word `x_{idx}` of length `N` from `B.BVar`. -/
def xDef (B : BatchLayout) (idx : NumTerm) : SigmaB0StrDef :=
  ⟨B.N, 0, .mem (.add (.mul idx B.N) (.var 0)) B.BVar⟩

/-- Kernel formula with input `0` instantiated to slice `x_{idx}`. -/
def ψAt (B : BatchLayout) (idx : NumTerm) : SOFormula :=
  B.ψ.substStr 0 (B.xDef idx)

/-- Outer existential string variable index packing `(C, W)`. -/
def YVar (B : BatchLayout) : Nat := max (B.ψAt (.var B.jVar)).maxStrVar B.BVar + 1

/-- `Σ^B_0`-definable slice extracting witness `w_{idx}` of length `M` from `Y` at offset `K`. -/
def wDef (B : BatchLayout) (Y : Nat) (idx : NumTerm) : SigmaB0StrDef :=
  ⟨B.mLenN, 0, .mem (.add B.K (.add (.mul idx B.mLenN) (.var 0))) Y⟩

/-- Positive-arm formula asserting `ψ(x_{idx}, w_{idx})` from witness table `Y`. -/
def posAt (B : BatchLayout) (Y : Nat) (idx : NumTerm) : SOFormula :=
  (B.ψAt idx).substStr 1 (B.wDef Y idx)

/-- Positive-arm formula evaluated at index `.var B.jVar` and packed table `B.YVar`. -/
def posArm (B : BatchLayout) : SOFormula :=
  B.posAt B.YVar (.var B.jVar)

/-- Universal witness string variable index for the negative arm `∀ Z ≤ M, ¬ ψ(x_j, Z)`. -/
def ZVar (B : BatchLayout) : Nat :=
  max B.posArm.maxStrVar (max (B.ψAt (.var B.jVar)).maxStrVar B.YVar) + 1

/-- Negative-arm body asserting `ψ(x_{idx}, Z)` for string variable `Z`. -/
def negAt (B : BatchLayout) (Z : Nat) (idx : NumTerm) : SOFormula :=
  (B.ψAt idx).renameStr 1 Z

/-- Negative-arm body evaluated at `.var B.jVar` and `B.ZVar`. -/
def negArmBody (B : BatchLayout) : SOFormula :=
  B.negAt B.ZVar (.var B.jVar)

/-- Auxiliary existential string variable index for the prefix-count table `U`. -/
def UVar (B : BatchLayout) : Nat := B.ZVar + 1

/-- Length term `K + K * M` of the packed string `Y = C ++ W`. -/
def lenY (B : BatchLayout) : NumTerm := .add B.K (.mul B.K B.mLenN)

/-- Length term `(K + 1) * K` of the unary prefix-count table `U`. -/
def lenU (B : BatchLayout) : NumTerm := .mul (.add B.K .one) B.K

private def baseNumBound (B : BatchLayout) : Nat :=
  max B.posArm.maxNumVar (max B.negArmBody.maxNumVar (max B.jVar B.kVar))

/-- Induction count variable `c` in `MaxPrefix`. -/
def cVar (B : BatchLayout) : Nat := B.baseNumBound + 1

/-- Maximality bound variable `c'` in `MaxPrefix`. -/
def c'Var (B : BatchLayout) : Nat := B.baseNumBound + 2

/-- Bit-index quantifier variable `b < M` in `F_Y2`. -/
def bVar (B : BatchLayout) : Nat := B.baseNumBound + 3

/-- Comprehension bit-position variable `posVar`. -/
def posVar (B : BatchLayout) : Nat := B.baseNumBound + 4

/-- Row quantifier variable `j₁` in `ValidTable`. -/
def j1Var (B : BatchLayout) : Nat := B.baseNumBound + 5

/-- Column quantifier variable `u₁` in `ValidTable` and `SumEq`. -/
def u1Var (B : BatchLayout) : Nat := B.baseNumBound + 6

/-- Predecessor quantifier variable `v` in `ValidTable`. -/
def vVar (B : BatchLayout) : Nat := B.baseNumBound + 7

/-- Table bit offset `r * K + c`. -/
def tblIdx (B : BatchLayout) (r c : NumTerm) : NumTerm := .add (.mul r B.K) c

/-- Row `0` emptiness constraint `∀ u₁ < K, ¬ U[0, u₁]`. -/
def row0B0 (B : BatchLayout) (U : Nat) : SigmaB0Form :=
  .bAll B.u1Var B.K (.neg (.mem (B.tblIdx .zero (.var B.u1Var)) U))

/-- Unary counter row-transition constraint for prefix table `U` relative to selector bits `Y[0..K)`. -/
def stepB0 (B : BatchLayout) (Y U : Nat) : SigmaB0Form :=
  .bAll B.j1Var B.K
    (.bAll B.u1Var B.K
      (.and
        ((SigmaB0Form.neg (.mem (.var B.j1Var) Y)).imp
          ((SigmaB0Form.mem (B.tblIdx (.add (.var B.j1Var) .one) (.var B.u1Var)) U).iff
            (.mem (B.tblIdx (.var B.j1Var) (.var B.u1Var)) U)))
        ((SigmaB0Form.mem (.var B.j1Var) Y).imp
          (.and
            ((SigmaB0Form.eq (.var B.u1Var) .zero).imp
              (.mem (B.tblIdx (.add (.var B.j1Var) .one) .zero) U))
            (.bAll B.vVar B.K
              ((SigmaB0Form.eq (.var B.u1Var) (.add (.var B.vVar) .one)).imp
                ((SigmaB0Form.mem (B.tblIdx (.add (.var B.j1Var) .one) (.var B.u1Var)) U).iff
                  (.mem (B.tblIdx (.var B.j1Var) (.var B.vVar)) U))))))))

/-- Final row constraint `∀ u₁ < K, U[K, u₁] ↔ u₁ < c`. -/
def sumEqB0 (B : BatchLayout) (U : Nat) (c : NumTerm) : SigmaB0Form :=
  .bAll B.u1Var B.K (.iff (.mem (B.tblIdx B.K (.var B.u1Var)) U) (.lt (.var B.u1Var) c))

/-- Combined unary prefix-count table invariant `Row0 ∧ Step ∧ SumEq(c)`. -/
def validTableB0 (B : BatchLayout) (Y U : Nat) (c : NumTerm) : SigmaB0Form :=
  .and (.and (B.row0B0 U) (B.stepB0 Y U)) (B.sumEqB0 U c)

/-- Inner body of `MaxCount` over the packed table `B.YVar` and prefix table `B.UVar` with count `c`. -/
def maxBody (B : BatchLayout) (c : NumTerm) : SOFormula :=
  .and (.s0 (B.validTableB0 B.YVar B.UVar c))
    (.bAll B.jVar B.K (.imp (.s0 (.mem (.var B.jVar) B.YVar)) B.posArm))

/-- `Σ^B_i` formula asserting there exist packed `(C, W)` (`Y`) and prefix table `U` with count `c`. -/
def maxCount (B : BatchLayout) (c : NumTerm) : SOFormula :=
  .exStr B.YVar B.lenY (.exStr B.UVar B.lenU (B.maxBody c))

/-- Existence of a maximal achievable positive-selector count `c < K + 1` (in the exact syntactic
shape produced by `vi_succ_proves_sigmaB_i_max`). -/
def maxPrefix (B : BatchLayout) : SOFormula :=
  .bEx B.cVar (.add B.K .one)
    (.and (B.maxCount (.var B.cVar))
      (.bAll B.c'Var (.add B.K .one)
        (.imp (.s0 (.lt (.var B.cVar) (.var B.c'Var)))
          (.neg ((B.maxCount (.var B.cVar)).substNum B.cVar (.var B.c'Var))))))

/-- `Δ^B_i` kernel of `BatchTruth` asserting every batch slot `j < K` matches either `posArm` or `¬ negArmBody`. -/
def batchKernel (B : BatchLayout) : SOFormula :=
  .bAll B.jVar B.K
    (.and
      (.imp (.s0 (.mem (.var B.jVar) B.YVar)) B.posArm)
      (.imp (.s0 (.neg (.mem (.var B.jVar) B.YVar))) (.neg B.negArmBody)))

/-- `Σ^B_{i+1}` batch-truth sentence `∃ Y ≤ K + K * M, ∀ Z ≤ M, batchKernel`. -/
def batchTruth (B : BatchLayout) : SOFormula :=
  .exStr B.YVar B.lenY (.allStr B.ZVar B.mLenN B.batchKernel)

private theorem BVar_gt_1 (B : BatchLayout) : 2 < B.BVar := by
  dsimp only [BVar]; omega

private theorem BVar_ne_0 (B : BatchLayout) : B.BVar ≠ 0 := by
  have := B.BVar_gt_1; omega

private theorem BVar_ne_1 (B : BatchLayout) : B.BVar ≠ 1 := by
  have := B.BVar_gt_1; omega

private theorem posAt_isPiB (B : BatchLayout) {r : Nat} (hψ : IsPiB r B.ψ = true)
    (Y : Nat) (idx : NumTerm) : IsPiB r (B.posAt Y idx) = true := by
  dsimp only [posAt, ψAt]
  simp [hψ]

private theorem negAt_isPiB (B : BatchLayout) {r : Nat} (hψ : IsPiB r B.ψ = true)
    (Z : Nat) (idx : NumTerm) : IsPiB r (B.negAt Z idx) = true := by
  dsimp only [negAt, ψAt]
  simp [hψ]

/-- `B.maxCount c` lies in `Σ^B_i` whenever `1 ≤ i` and `IsPiB (i - 1) B.ψ = true`. -/
theorem maxCount_isSigmaB (B : BatchLayout) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (c : NumTerm) :
    IsSigmaB i (B.maxCount c) = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_one] at hψ
  dsimp only [maxCount, maxBody]
  simp only [isSigmaB_succ_exStr, isSigmaB_succ_and, isSigmaB_s0, isSigmaB_succ_bAll,
    isSigmaB_succ_imp, isPiB_s0, Bool.true_and]
  exact isPiB_to_isSigmaB_succ (B.posAt_isPiB hψ B.YVar (.var B.jVar))

/-- `B.batchKernel` lies in `Δ^B_i` whenever `1 ≤ i` and `IsPiB (i - 1) B.ψ = true`. -/
theorem batchKernel_isDeltaB (B : BatchLayout) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) :
    IsDeltaB i B.batchKernel = true := by
  have hpos : IsDeltaB i B.posArm = true :=
    isDeltaB_of_isPiB_pred hi (B.posAt_isPiB hψ B.YVar (.var B.jVar))
  have hneg : IsDeltaB i (.neg B.negArmBody) = true := by
    rw [isDeltaB_neg]
    exact isDeltaB_of_isPiB_pred hi (B.negAt_isPiB hψ B.ZVar (.var B.jVar))
  dsimp only [batchKernel]
  rw [isDeltaB_bAll, isDeltaB_and, isDeltaB_imp, isDeltaB_imp, isDeltaB_s0, isDeltaB_s0]
  simp [hpos, hneg]

/-- `B.batchTruth` lies in `Σ^B_{i+1}` whenever `1 ≤ i` and `IsPiB (i - 1) B.ψ = true`. -/
theorem batchTruth_isSigmaB (B : BatchLayout) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) :
    IsSigmaB (i + 1) B.batchTruth = true := by
  have hkd := B.batchKernel_isDeltaB hi hψ
  dsimp only [batchTruth]
  rw [isSigmaB_succ_exStr]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [isSigmaB_succ_allStr, isPiB_succ_allStr]
  exact (Bool.and_eq_true _ _ |>.mp hkd).2

/-- The instantiated witness length `B.mLenN` only mentions numeric variables `≤ B.nVar`. -/
theorem mLenN_maxVar_le (B : BatchLayout) : B.mLenN.maxVar ≤ B.nVar := by
  have h := numTerm_maxVar_substStrLen_le 0 B.N B.mLen0
  dsimp only [mLenN, N, NumTerm.maxVar] at h ⊢
  dsimp only [nVar] at h ⊢
  omega

/-- Well-formedness predicate for `BatchLayout`: `mLen0` has no free numeric variables and at most
string variable `0`. -/
structure Valid (B : BatchLayout) : Prop where
  -- `mLen0` has no free numeric variables.
  mLen0_closed_num : ∀ v, numHasNumVar v B.mLen0 = false
  -- `mLen0` uses at most string variable `0`.
  mLen0_str_zero : ∀ U, U ≠ 0 → B.mLen0.hasStrVar U = false

/-- The instantiated witness length `B.mLenN` mentions no string variable. -/
theorem mLenN_hasStrVar_false (B : BatchLayout) (hV : B.Valid) (Z : Nat) :
    B.mLenN.hasStrVar Z = false := by
  dsimp only [mLenN]
  have hZN : B.N.hasStrVar Z = false := rfl
  by_cases hZ0 : Z = 0
  · subst hZ0; exact numTerm_hasStrVar_substStrLen_self 0 B.N hZN B.mLen0
  · exact numTerm_hasStrVar_substStrLen_ne 0 B.N Z hZN hZ0 B.mLen0 hV.mLen0_str_zero

/-- A term mentioning no string variable has `numTermMaxStrVar = 0`. -/
theorem numTermMaxStrVar_eq_zero_of_false :
    ∀ t : NumTerm, (∀ Z, t.hasStrVar Z = false) → numTermMaxStrVar t = 0
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Z, h => by
      have := h Z; simp [NumTerm.hasStrVar] at this
  | .add a b, h | .mul a b, h => by
      have ha : numTermMaxStrVar a = 0 := numTermMaxStrVar_eq_zero_of_false a fun Z => by
        have hz := h Z; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1
      have hb : numTermMaxStrVar b = 0 := numTermMaxStrVar_eq_zero_of_false b fun Z => by
        have hz := h Z; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.2
      dsimp only [numTermMaxStrVar]; omega

/-- Freshness of `Z` in an extended length context `p :: L`. -/
theorem lenCtx_fresh_of_all_str_false {L : List (Nat × NumTerm)}
    {p : Nat × NumTerm} (hL : ∀ q ∈ L, q.1 ≠ p.1 ∧ q.2.hasStrVar p.1 = false)
    {Z : Nat} (hZ_self : Z ≠ p.1) (hpS : ∀ W, p.2.hasStrVar W = false)
    (hZL : ∀ q ∈ L, q.1 ≠ Z ∧ q.2.hasStrVar Z = false) :
    ∀ q ∈ p :: L, q.1 ≠ Z ∧ q.2.hasStrVar Z = false := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨hZ_self.symm, hpS Z⟩
  · exact hZL q hq

/-- Instantiate a bounded universal antecedent `∀x < b, φ` at a term `s` with `s < b`. -/
def viBAllElim {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (x : Nat) (b s : NumTerm) (φ : SOFormula)
    (hlt : ViProof i L Γ [.s0 (.lt s b)])
    (hbody : ViProof i L (φ.substNum x s :: Γ) Δ) :
    ViProof i L (.bAll x b φ :: Γ) Δ :=
  viCut1 (.s0 (.lt s b)) (by simp [IsSigmaOrPiB])
    (viStructL (fun _ h => List.mem_cons_of_mem _ h) hlt)
    (.bAllL x b s φ hbody)

/-- Instantiate an embedded quantifier-free bounded universal antecedent at `s < b`. -/
def viS0BAllElim {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (x : Nat) (b s : NumTerm) (φ : SigmaB0Form) (hnb : B0NoBinders φ)
    (hlt : ViProof i L Γ [.s0 (.lt s b)])
    (hbody : ViProof i L (.s0 (φ.substNumRaw x s) :: Γ) Δ) :
    ViProof i L (.s0 (.bAll x b φ) :: Γ) Δ := by
  refine .s0LiftL (S0Lift.bAll x b φ) (viBAllElim x b s (.s0 φ) hlt ?_)
  dsimp only [SOFormula.substNum]
  rw [b0NoBinders_substNum_eq_raw x s φ hnb]
  exact hbody

/-- Introduce a bounded existential succedent `∃x < b, φ` from a witness `s < b`. -/
def viBExIntro {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (x : Nat) (b s : NumTerm) (φ : SOFormula)
    (hlt : ViProof i L Γ [.s0 (.lt s b)])
    (hbody : ViProof i L Γ (φ.substNum x s :: Δ)) :
    ViProof i L Γ (.bEx x b φ :: Δ) :=
  viCut1 (.s0 (.lt s b)) (by simp [IsSigmaOrPiB]) hlt
    (.bExR x b s φ hbody)

/-- Renaming `A ↦ B` preserves absence of a string variable `Z ≠ B` in a `NumTerm`. -/
theorem numTerm_hasStrVar_renameStr_false_ne (A B Z : Nat) (hZB : Z ≠ B) :
    ∀ t : NumTerm, t.hasStrVar Z = false → (numTermRenameStr A B t).hasStrVar Z = false
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len W, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      dsimp only [numTermRenameStr]
      by_cases hWA : W = A
      · simp [hWA, NumTerm.hasStrVar, hZB.symm]
      · simp [hWA, NumTerm.hasStrVar, h]
  | .add a b, h | .mul a b, h => by
      simp only [numTermRenameStr, NumTerm.hasStrVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨numTerm_hasStrVar_renameStr_false_ne A B Z hZB a h.1,
        numTerm_hasStrVar_renameStr_false_ne A B Z hZB b h.2⟩

private theorem sigmaB0_hasStrVar_renameStr_false (A B Z : Nat) (hZB : Z ≠ B) :
    ∀ φ : SigmaB0Form, φ.hasStrVar Z = false → (sigmaB0RenameStr A B φ).hasStrVar Z = false
  | .const _, _ => rfl
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [sigmaB0RenameStr, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨numTerm_hasStrVar_renameStr_false_ne A B Z hZB a h.1,
        numTerm_hasStrVar_renameStr_false_ne A B Z hZB b h.2⟩
  | .mem a W, h => by
      simp only [sigmaB0RenameStr, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at h ⊢
      refine ⟨numTerm_hasStrVar_renameStr_false_ne A B Z hZB a h.1, ?_⟩
      by_cases hWA : W = A
      · simp [hWA, hZB.symm]
      · simp [hWA, h.2]
  | .neg φ, h => sigmaB0_hasStrVar_renameStr_false A B Z hZB φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [sigmaB0RenameStr, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨sigmaB0_hasStrVar_renameStr_false A B Z hZB φ h.1,
        sigmaB0_hasStrVar_renameStr_false A B Z hZB ψ h.2⟩
  | .bAll _ t φ, h | .bEx _ t φ, h => by
      simp only [sigmaB0RenameStr, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨numTerm_hasStrVar_renameStr_false_ne A B Z hZB t h.1,
        sigmaB0_hasStrVar_renameStr_false A B Z hZB φ h.2⟩

/-- Renaming `A ↦ B` preserves absence of a string variable `Z ≠ B`. -/
theorem soFormula_hasStrVar_renameStr_false (A B Z : Nat) (hZB : Z ≠ B) :
    ∀ φ : SOFormula, φ.hasStrVar Z = false → (φ.renameStr A B).hasStrVar Z = false
  | .s0 b, h => sigmaB0_hasStrVar_renameStr_false A B Z hZB b h
  | .neg φ, h => soFormula_hasStrVar_renameStr_false A B Z hZB φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [SOFormula.renameStr, SOFormula.hasStrVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨soFormula_hasStrVar_renameStr_false A B Z hZB φ h.1,
        soFormula_hasStrVar_renameStr_false A B Z hZB ψ h.2⟩
  | .bAll _ t φ, h | .bEx _ t φ, h => by
      simp only [SOFormula.renameStr, SOFormula.hasStrVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨numTerm_hasStrVar_renameStr_false_ne A B Z hZB t h.1,
        soFormula_hasStrVar_renameStr_false A B Z hZB φ h.2⟩
  | .exStr W t φ, h | .allStr W t φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with ⟨hWZ, htZ, hφZ⟩
      dsimp only [SOFormula.renameStr]
      split
      · simp [SOFormula.hasStrVar, hWZ, numTerm_hasStrVar_renameStr_false_ne A B Z hZB t htZ, hφZ]
      · simp [SOFormula.hasStrVar, hWZ, numTerm_hasStrVar_renameStr_false_ne A B Z hZB t htZ,
          soFormula_hasStrVar_renameStr_false A B Z hZB φ hφZ]

private theorem sumEqB0_hasStrVar_false_of_ne (B : BatchLayout)
    (U Z : Nat) (hZU : Z ≠ U) (c : NumTerm) (hZc : c.hasStrVar Z = false) :
    (B.sumEqB0 U c).hasStrVar Z = false := by
  dsimp only [sumEqB0, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar,
    tblIdx, K, NumTerm.hasStrVar]
  simp [hZU.symm, hZc]

private theorem row0B0_hasStrVar_false_of_ne (B : BatchLayout) (U Z : Nat) (hZU : Z ≠ U) :
    (B.row0B0 U).hasStrVar Z = false := by
  dsimp only [row0B0, SigmaB0Form.hasStrVar, tblIdx, K, NumTerm.hasStrVar]
  simp [hZU.symm]

private theorem stepB0_hasStrVar_false_of_ne (B : BatchLayout) (Y U Z : Nat)
    (hZY : Z ≠ Y) (hZU : Z ≠ U) : (B.stepB0 Y U).hasStrVar Z = false := by
  dsimp only [stepB0, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar,
    tblIdx, K, NumTerm.hasStrVar]
  simp [hZY.symm, hZU.symm]

private theorem numTerm_renameStr_self (Z : Nat) :
    ∀ t : NumTerm, numTermRenameStr Z Z t = t
  | .var _ | .zero | .one => rfl
  | .len W => by dsimp only [numTermRenameStr]; split <;> simp_all
  | .add a b | .mul a b => by
      dsimp only [numTermRenameStr]
      rw [numTerm_renameStr_self Z a, numTerm_renameStr_self Z b]

private theorem sigmaB0_renameStr_self (Z : Nat) :
    ∀ φ : SigmaB0Form, sigmaB0RenameStr Z Z φ = φ
  | .const _ => rfl
  | .eq a b | .le a b | .lt a b => by
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_self Z a, numTerm_renameStr_self Z b]
  | .mem a W => by
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_self Z a]
      split <;> simp_all
  | .neg φ => congrArg SigmaB0Form.neg (sigmaB0_renameStr_self Z φ)
  | .and φ ψ | .or φ ψ => by
      dsimp only [sigmaB0RenameStr]
      rw [sigmaB0_renameStr_self Z φ, sigmaB0_renameStr_self Z ψ]
  | .bAll y t φ | .bEx y t φ => by
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_self Z t, sigmaB0_renameStr_self Z φ]

/-- Renaming a string variable to itself is the identity. -/
theorem soFormula_renameStr_self (Z : Nat) :
    ∀ φ : SOFormula, φ.renameStr Z Z = φ
  | .s0 b => congrArg SOFormula.s0 (sigmaB0_renameStr_self Z b)
  | .neg φ => congrArg SOFormula.neg (soFormula_renameStr_self Z φ)
  | .and φ ψ => by
      dsimp only [SOFormula.renameStr]
      rw [soFormula_renameStr_self Z φ, soFormula_renameStr_self Z ψ]
  | .or φ ψ => by
      dsimp only [SOFormula.renameStr]
      rw [soFormula_renameStr_self Z φ, soFormula_renameStr_self Z ψ]
  | .imp φ ψ => by
      dsimp only [SOFormula.renameStr]
      rw [soFormula_renameStr_self Z φ, soFormula_renameStr_self Z ψ]
  | .bAll _ t φ => by
      dsimp only [SOFormula.renameStr]
      rw [numTerm_renameStr_self Z t, soFormula_renameStr_self Z φ]
  | .bEx _ t φ => by
      dsimp only [SOFormula.renameStr]
      rw [numTerm_renameStr_self Z t, soFormula_renameStr_self Z φ]
  | .exStr W t φ => by
      dsimp only [SOFormula.renameStr]
      rw [numTerm_renameStr_self Z t]
      split
      · rfl
      · rw [soFormula_renameStr_self Z φ]
  | .allStr W t φ => by
      dsimp only [SOFormula.renameStr]
      rw [numTerm_renameStr_self Z t]
      split
      · rfl
      · rw [soFormula_renameStr_self Z φ]

/-- Whether numeric variable `x` is bound by some quantifier inside a `SigmaB0Form`. -/
def b0HasBoundNum : Nat → SigmaB0Form → Bool
  | _, .const _ | _, .eq _ _ | _, .le _ _ | _, .lt _ _ | _, .mem _ _ => false
  | x, .neg φ => b0HasBoundNum x φ
  | x, .and φ ψ | x, .or φ ψ => b0HasBoundNum x φ || b0HasBoundNum x ψ
  | x, .bAll y _ φ | x, .bEx y _ φ => decide (y = x) || b0HasBoundNum x φ

/-- Variables above `φ.maxVar` are never bound in `φ`. -/
theorem b0HasBoundNum_of_gt (x : Nat) :
    ∀ φ : SigmaB0Form, φ.maxVar < x → b0HasBoundNum x φ = false
  | .const _, _ | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ => rfl
  | .neg φ, h => b0HasBoundNum_of_gt x φ h
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [b0HasBoundNum, Bool.or_eq_false_iff]
      exact ⟨b0HasBoundNum_of_gt x φ (by omega), b0HasBoundNum_of_gt x ψ (by omega)⟩
  | .bAll y _ φ, h | .bEx y _ φ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [b0HasBoundNum, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by omega, b0HasBoundNum_of_gt x φ (by omega)⟩

private theorem b0HasBoundNum_of_boundVarsGe (x lo : Nat) (hx : x < lo) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe lo → b0HasBoundNum x φ = false
  | .const _, _ | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ => rfl
  | .neg φ, h => b0HasBoundNum_of_boundVarsGe x lo hx φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [b0HasBoundNum, Bool.or_eq_false_iff]
      exact ⟨b0HasBoundNum_of_boundVarsGe x lo hx φ h.1,
        b0HasBoundNum_of_boundVarsGe x lo hx ψ h.2⟩
  | .bAll y _ φ, h | .bEx y _ φ, h => by
      simp only [b0HasBoundNum, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by have := h.1; omega, b0HasBoundNum_of_boundVarsGe x lo hx φ h.2⟩

private theorem numHasNumVar_le_maxVar (v : Nat) (s : NumTerm) (h : numHasNumVar v s = true) :
    v ≤ s.maxVar := by
  by_contra hlt
  rw [numHasNumVar_of_gt v s (by omega)] at h
  cases h

private theorem toSOCanonNum_eq_of_vars_none :
    ∀ (s : NumTerm) (eN1 eN2 eS : Nat → Option Nat),
      (∀ v, numHasNumVar v s = true → eN1 v = none ∧ eN2 v = none) →
      (∀ Z, s.hasStrVar Z = false) →
      toSOCanonNum eN1 eS s = toSOCanonNum eN2 eS s
  | .var y, eN1, eN2, _, hN, _ => by
      have hy := hN y (by simp [numHasNumVar])
      simp [toSOCanonNum, hy.1, hy.2]
  | .zero, _, _, _, _, _ | .one, _, _, _, _, _ => rfl
  | .len Z, _, _, _, _, hS => by have := hS Z; simp [NumTerm.hasStrVar] at this
  | .add a b, eN1, eN2, eS, hN, hS => by
      have haS : ∀ Z, a.hasStrVar Z = false := fun Z => by
        have hz := hS Z; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1
      have hbS : ∀ Z, b.hasStrVar Z = false := fun Z => by
        have hz := hS Z; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.2
      dsimp only [toSOCanonNum]
      rw [toSOCanonNum_eq_of_vars_none a eN1 eN2 eS
            (fun v hv => hN v (by simp [numHasNumVar, hv])) haS,
          toSOCanonNum_eq_of_vars_none b eN1 eN2 eS
            (fun v hv => hN v (by simp [numHasNumVar, hv])) hbS]
  | .mul a b, eN1, eN2, eS, hN, hS => by
      have haS : ∀ Z, a.hasStrVar Z = false := fun Z => by
        have hz := hS Z; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1
      have hbS : ∀ Z, b.hasStrVar Z = false := fun Z => by
        have hz := hS Z; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.2
      dsimp only [toSOCanonNum]
      rw [toSOCanonNum_eq_of_vars_none a eN1 eN2 eS
            (fun v hv => hN v (by simp [numHasNumVar, hv])) haS,
          toSOCanonNum_eq_of_vars_none b eN1 eN2 eS
            (fun v hv => hN v (by simp [numHasNumVar, hv])) hbS]

private theorem toSOCanonNum_substNum_compat_gen (x : Nat) (s : NumTerm) :
    ∀ (t₁ t₂ : NumTerm) (eN1 eN2 eS : Nat → Option Nat),
      toSOCanonNum eN1 eS t₁ = toSOCanonNum eN2 eS t₂ →
      eN1 x = none → eN2 x = none →
      toSOCanonNum eN1 eS s = toSOCanonNum eN2 eS s →
      toSOCanonNum eN1 eS (t₁.substNum x s) = toSOCanonNum eN2 eS (t₂.substNum x s)
  | .var u₁, t₂, eN1, eN2, eS, h, hx1, hx2, hs => by
      cases t₂ with
      | var u₂ =>
          dsimp only [toSOCanonNum] at h
          by_cases hu1 : u₁ = x
          · rw [hu1, hx1] at h
            have hu2 : u₂ = x := by
              cases he2 : eN2 u₂ with
              | none => simp [he2] at h; exact h.symm
              | some _ => simp [he2] at h
            rw [hu1, hu2]
            simp only [NumTerm.substNum, ↓reduceIte]
            exact hs
          · have hu2 : u₂ ≠ x := by
              intro hu2; rw [hu2, hx2] at h
              cases he1 : eN1 u₁ with
              | none => simp [he1] at h; exact hu1 h
              | some _ => simp [he1] at h
            simp only [NumTerm.substNum, hu1, hu2, ↓reduceIte, toSOCanonNum]
            exact h
      | len Z => dsimp only [toSOCanonNum] at h; split at h <;> split at h <;> cases h
      | _ => dsimp only [toSOCanonNum] at h; split at h <;> cases h
  | .zero, t₂, _, _, _, h, _, _, _ => by
      cases t₂ with
      | zero => rfl
      | var _ | len _ => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | _ => cases h
  | .one, t₂, _, _, _, h, _, _, _ => by
      cases t₂ with
      | one => rfl
      | var _ | len _ => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | _ => cases h
  | .len Z₁, t₂, _, _, _, h, _, _, _ => by
      cases t₂ with
      | len Z₂ => exact h
      | var _ => dsimp only [toSOCanonNum] at h; split at h <;> split at h <;> cases h
      | _ => dsimp only [toSOCanonNum] at h; split at h <;> cases h
  | .add a₁ b₁, t₂, eN1, eN2, eS, h, hx1, hx2, hs => by
      cases t₂ with
      | add a₂ b₂ =>
          simp only [toSOCanonNum, SOCanonNum.add.injEq] at h
          dsimp only [NumTerm.substNum, toSOCanonNum]
          exact congrArg₂ SOCanonNum.add
            (toSOCanonNum_substNum_compat_gen x s a₁ a₂ eN1 eN2 eS h.1 hx1 hx2 hs)
            (toSOCanonNum_substNum_compat_gen x s b₁ b₂ eN1 eN2 eS h.2 hx1 hx2 hs)
      | var _ | len _ => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | _ => cases h
  | .mul a₁ b₁, t₂, eN1, eN2, eS, h, hx1, hx2, hs => by
      cases t₂ with
      | mul a₂ b₂ =>
          simp only [toSOCanonNum, SOCanonNum.mul.injEq] at h
          dsimp only [NumTerm.substNum, toSOCanonNum]
          exact congrArg₂ SOCanonNum.mul
            (toSOCanonNum_substNum_compat_gen x s a₁ a₂ eN1 eN2 eS h.1 hx1 hx2 hs)
            (toSOCanonNum_substNum_compat_gen x s b₁ b₂ eN1 eN2 eS h.2 hx1 hx2 hs)
      | var _ | len _ => dsimp only [toSOCanonNum] at h; split at h <;> cases h
      | _ => cases h

private theorem b0HasBoundNum_bind {v y : Nat} {t : NumTerm} {φ : SigmaB0Form}
    (h : b0HasBoundNum v (.bAll y t φ) = false) : y ≠ v ∧ b0HasBoundNum v φ = false := by
  simp only [b0HasBoundNum, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact h

private theorem b0HasBoundNum_bindEx {v y : Nat} {t : NumTerm} {φ : SigmaB0Form}
    (h : b0HasBoundNum v (.bEx y t φ) = false) : y ≠ v ∧ b0HasBoundNum v φ = false := by
  simp only [b0HasBoundNum, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact h

private theorem b0HasBoundNum_split {v : Nat} {φ ψ : SigmaB0Form}
    (h : (b0HasBoundNum v φ || b0HasBoundNum v ψ) = false) :
    b0HasBoundNum v φ = false ∧ b0HasBoundNum v ψ = false := by
  simp only [Bool.or_eq_false_iff] at h
  exact h

private theorem pushDBEnv_none_of_ne {y v : Nat} {e : Nat → Option Nat}
    (hne : v ≠ y) (he : e v = none) : pushDBEnv y e v = none := by
  simp [pushDBEnv, hne, he]

private theorem toSOCanonB0_substNumRaw_equiv_gen (x : Nat) (s : NumTerm)
    (hsS : ∀ Z, s.hasStrVar Z = false) :
    ∀ (b₁ b₂ : SigmaB0Form) (eN1 eN2 eS : Nat → Option Nat),
      toSOCanonB0 eN1 eS b₁ = toSOCanonB0 eN2 eS b₂ →
      b0HasBoundNum x b₁ = false → b0HasBoundNum x b₂ = false →
      (∀ v, numHasNumVar v s = true → b0HasBoundNum v b₁ = false) →
      (∀ v, numHasNumVar v s = true → b0HasBoundNum v b₂ = false) →
      eN1 x = none → eN2 x = none →
      (∀ v, numHasNumVar v s = true → eN1 v = none ∧ eN2 v = none) →
      toSOCanonB0 eN1 eS (b₁.substNumRaw x s) = toSOCanonB0 eN2 eS (b₂.substNumRaw x s)
  | .const _, b₂, _, _, _, h, _, _, _, _, _, _, _ => by
      cases b₂ with
      | const _ => exact h
      | mem _ _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => cases h
  | .eq a₁ c₁, b₂, eN1, eN2, eS, h, _, _, _, _, hx1, hx2, hsN => by
      have hs := toSOCanonNum_eq_of_vars_none s eN1 eN2 eS hsN hsS
      cases b₂ with
      | eq a₂ c₂ =>
          simp only [toSOCanonB0, SOCanonB0.eq.injEq] at h
          exact congrArg₂ SOCanonB0.eq
            (toSOCanonNum_substNum_compat_gen x s a₁ a₂ eN1 eN2 eS h.1 hx1 hx2 hs)
            (toSOCanonNum_substNum_compat_gen x s c₁ c₂ eN1 eN2 eS h.2 hx1 hx2 hs)
      | mem _ _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => cases h
  | .le a₁ c₁, b₂, eN1, eN2, eS, h, _, _, _, _, hx1, hx2, hsN => by
      have hs := toSOCanonNum_eq_of_vars_none s eN1 eN2 eS hsN hsS
      cases b₂ with
      | le a₂ c₂ =>
          simp only [toSOCanonB0, SOCanonB0.le.injEq] at h
          exact congrArg₂ SOCanonB0.le
            (toSOCanonNum_substNum_compat_gen x s a₁ a₂ eN1 eN2 eS h.1 hx1 hx2 hs)
            (toSOCanonNum_substNum_compat_gen x s c₁ c₂ eN1 eN2 eS h.2 hx1 hx2 hs)
      | mem _ _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => cases h
  | .lt a₁ c₁, b₂, eN1, eN2, eS, h, _, _, _, _, hx1, hx2, hsN => by
      have hs := toSOCanonNum_eq_of_vars_none s eN1 eN2 eS hsN hsS
      cases b₂ with
      | lt a₂ c₂ =>
          simp only [toSOCanonB0, SOCanonB0.lt.injEq] at h
          exact congrArg₂ SOCanonB0.lt
            (toSOCanonNum_substNum_compat_gen x s a₁ a₂ eN1 eN2 eS h.1 hx1 hx2 hs)
            (toSOCanonNum_substNum_compat_gen x s c₁ c₂ eN1 eN2 eS h.2 hx1 hx2 hs)
      | mem _ _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => cases h
  | .mem a₁ Z₁, b₂, eN1, eN2, eS, h, _, _, _, _, hx1, hx2, hsN => by
      have hs := toSOCanonNum_eq_of_vars_none s eN1 eN2 eS hsN hsS
      cases b₂ with
      | mem a₂ Z₂ =>
          dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0] at h ⊢
          cases h1 : eS Z₁ <;> cases h2 : eS Z₂ <;> simp only [h1, h2, SOCanonB0.mem.injEq] at h ⊢ <;>
            exact ⟨toSOCanonNum_substNum_compat_gen x s a₁ a₂ eN1 eN2 eS h.1 hx1 hx2 hs, h.2⟩
      | _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
  | .neg φ₁, b₂, eN1, eN2, eS, h, hxa, hxb, hca, hcb, hx1, hx2, hsN => by
      cases b₂ with
      | neg φ₂ =>
          simp only [toSOCanonB0, SOCanonB0.neg.injEq] at h
          exact congrArg SOCanonB0.neg
            (toSOCanonB0_substNumRaw_equiv_gen x s hsS φ₁ φ₂ eN1 eN2 eS h hxa hxb hca hcb
              hx1 hx2 hsN)
      | mem _ _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => cases h
  | .and φ₁ ψ₁, b₂, eN1, eN2, eS, h, hxa, hxb, hca, hcb, hx1, hx2, hsN => by
      cases b₂ with
      | and φ₂ ψ₂ =>
          simp only [toSOCanonB0, SOCanonB0.and.injEq] at h
          have hxa' := b0HasBoundNum_split hxa
          have hxb' := b0HasBoundNum_split hxb
          exact congrArg₂ SOCanonB0.and
            (toSOCanonB0_substNumRaw_equiv_gen x s hsS φ₁ φ₂ eN1 eN2 eS h.1 hxa'.1 hxb'.1
              (fun v hv => (b0HasBoundNum_split (hca v hv)).1)
              (fun v hv => (b0HasBoundNum_split (hcb v hv)).1) hx1 hx2 hsN)
            (toSOCanonB0_substNumRaw_equiv_gen x s hsS ψ₁ ψ₂ eN1 eN2 eS h.2 hxa'.2 hxb'.2
              (fun v hv => (b0HasBoundNum_split (hca v hv)).2)
              (fun v hv => (b0HasBoundNum_split (hcb v hv)).2) hx1 hx2 hsN)
      | mem _ _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => cases h
  | .or φ₁ ψ₁, b₂, eN1, eN2, eS, h, hxa, hxb, hca, hcb, hx1, hx2, hsN => by
      cases b₂ with
      | or φ₂ ψ₂ =>
          simp only [toSOCanonB0, SOCanonB0.or.injEq] at h
          have hxa' := b0HasBoundNum_split hxa
          have hxb' := b0HasBoundNum_split hxb
          exact congrArg₂ SOCanonB0.or
            (toSOCanonB0_substNumRaw_equiv_gen x s hsS φ₁ φ₂ eN1 eN2 eS h.1 hxa'.1 hxb'.1
              (fun v hv => (b0HasBoundNum_split (hca v hv)).1)
              (fun v hv => (b0HasBoundNum_split (hcb v hv)).1) hx1 hx2 hsN)
            (toSOCanonB0_substNumRaw_equiv_gen x s hsS ψ₁ ψ₂ eN1 eN2 eS h.2 hxa'.2 hxb'.2
              (fun v hv => (b0HasBoundNum_split (hca v hv)).2)
              (fun v hv => (b0HasBoundNum_split (hcb v hv)).2) hx1 hx2 hsN)
      | mem _ _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => cases h
  | .bAll y₁ t₁ φ₁, b₂, eN1, eN2, eS, h, hxa, hxb, hca, hcb, hx1, hx2, hsN => by
      have hs := toSOCanonNum_eq_of_vars_none s eN1 eN2 eS hsN hsS
      cases b₂ with
      | bAll y₂ t₂ φ₂ =>
          simp only [toSOCanonB0, SOCanonB0.bAll.injEq] at h
          have hxa' := b0HasBoundNum_bind hxa
          have hxb' := b0HasBoundNum_bind hxb
          simp only [SigmaB0Form.substNumRaw, hxa'.1, hxb'.1, ↓reduceIte, toSOCanonB0]
          refine congrArg₂ SOCanonB0.bAll
            (toSOCanonNum_substNum_compat_gen x s t₁ t₂ eN1 eN2 eS h.1 hx1 hx2 hs)
            (toSOCanonB0_substNumRaw_equiv_gen x s hsS φ₁ φ₂ (pushDBEnv y₁ eN1)
              (pushDBEnv y₂ eN2) eS h.2 hxa'.2 hxb'.2
              (fun v hv => (b0HasBoundNum_bind (hca v hv)).2)
              (fun v hv => (b0HasBoundNum_bind (hcb v hv)).2)
              (pushDBEnv_none_of_ne (Ne.symm hxa'.1) hx1)
              (pushDBEnv_none_of_ne (Ne.symm hxb'.1) hx2)
              (fun v hv => ⟨pushDBEnv_none_of_ne (Ne.symm (b0HasBoundNum_bind (hca v hv)).1)
                  (hsN v hv).1,
                pushDBEnv_none_of_ne (Ne.symm (b0HasBoundNum_bind (hcb v hv)).1) (hsN v hv).2⟩))
      | mem _ _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => cases h
  | .bEx y₁ t₁ φ₁, b₂, eN1, eN2, eS, h, hxa, hxb, hca, hcb, hx1, hx2, hsN => by
      have hs := toSOCanonNum_eq_of_vars_none s eN1 eN2 eS hsN hsS
      cases b₂ with
      | bEx y₂ t₂ φ₂ =>
          simp only [toSOCanonB0, SOCanonB0.bEx.injEq] at h
          have hxa' := b0HasBoundNum_bindEx hxa
          have hxb' := b0HasBoundNum_bindEx hxb
          simp only [SigmaB0Form.substNumRaw, hxa'.1, hxb'.1, ↓reduceIte, toSOCanonB0]
          refine congrArg₂ SOCanonB0.bEx
            (toSOCanonNum_substNum_compat_gen x s t₁ t₂ eN1 eN2 eS h.1 hx1 hx2 hs)
            (toSOCanonB0_substNumRaw_equiv_gen x s hsS φ₁ φ₂ (pushDBEnv y₁ eN1)
              (pushDBEnv y₂ eN2) eS h.2 hxa'.2 hxb'.2
              (fun v hv => (b0HasBoundNum_bindEx (hca v hv)).2)
              (fun v hv => (b0HasBoundNum_bindEx (hcb v hv)).2)
              (pushDBEnv_none_of_ne (Ne.symm hxa'.1) hx1)
              (pushDBEnv_none_of_ne (Ne.symm hxb'.1) hx2)
              (fun v hv => ⟨pushDBEnv_none_of_ne (Ne.symm (b0HasBoundNum_bindEx (hca v hv)).1)
                  (hsN v hv).1,
                pushDBEnv_none_of_ne (Ne.symm (b0HasBoundNum_bindEx (hcb v hv)).1) (hsN v hv).2⟩))
      | mem _ _ => dsimp only [toSOCanonB0] at h; split at h <;> cases h
      | _ => cases h

private theorem b0_substNumRaw_unused_of_gt (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, φ.maxVar < x → φ.substNumRaw x s = φ
  | .const _, _ => rfl
  | .eq a b, h | .le a b, h | .lt a b, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.substNumRaw]
      rw [numTerm_substNum_unused_eq x s a (numHasNumVar_of_gt x a (by omega)),
          numTerm_substNum_unused_eq x s b (numHasNumVar_of_gt x b (by omega))]
  | .mem a W, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.substNumRaw]
      rw [numTerm_substNum_unused_eq x s a (numHasNumVar_of_gt x a h)]
  | .neg φ, h => congrArg SigmaB0Form.neg (b0_substNumRaw_unused_of_gt x s φ h)
  | .and φ ψ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      exact congrArg₂ SigmaB0Form.and
        (b0_substNumRaw_unused_of_gt x s φ (by omega))
        (b0_substNumRaw_unused_of_gt x s ψ (by omega))
  | .or φ ψ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      exact congrArg₂ SigmaB0Form.or
        (b0_substNumRaw_unused_of_gt x s φ (by omega))
        (b0_substNumRaw_unused_of_gt x s ψ (by omega))
  | .bAll y t φ, h | .bEx y t φ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      have hne : y ≠ x := by omega
      simp only [SigmaB0Form.substNumRaw, hne, ↓reduceIte]
      rw [numTerm_substNum_unused_eq x s t (numHasNumVar_of_gt x t (by omega)),
          b0_substNumRaw_unused_of_gt x s φ (by omega)]

/-- Canonical equivalence between capture-free `SigmaB0Form.substNum x s` and raw substitution
`substNumRaw x s` when `x` is never bound in `φ` and no binder of `φ` occurs in `s`. -/
theorem toSOCanonB0_substNum_eq_raw (x : Nat) (s : NumTerm)
    (hsS : ∀ Z, s.hasStrVar Z = false) (φ : SigmaB0Form)
    (hxφ : b0HasBoundNum x φ = false)
    (hcap : ∀ v, numHasNumVar v s = true → b0HasBoundNum v φ = false)
    (eS : Nat → Option Nat) :
    toSOCanonB0 (fun _ => none) eS (φ.substNum x s) =
      toSOCanonB0 (fun _ => none) eS (φ.substNumRaw x s) := by
  by_cases hxn : x < max φ.maxVar s.maxVar + 1
  · dsimp only [SigmaB0Form.substNum]
    have h1 : toSOCanonB0 (fun _ => none) eS (φ.freshen id (max φ.maxVar s.maxVar + 1)).1 =
        toSOCanonB0 (fun _ => none) eS φ :=
      toSOCanonB0_freshen_gt φ id _ (fun _ => none) (fun _ => none) eS
        (fun y hy => by dsimp only [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    have hge := SigmaB0Form.freshen_boundVarsGe id φ (max φ.maxVar s.maxVar + 1)
    exact toSOCanonB0_substNumRaw_equiv_gen x s hsS _ φ (fun _ => none) (fun _ => none) eS h1
      (b0HasBoundNum_of_boundVarsGe x _ hxn _ hge) hxφ
      (fun v hv => b0HasBoundNum_of_boundVarsGe v _
        (by have := numHasNumVar_le_maxVar v s hv; omega) _ hge)
      hcap rfl rfl (fun _ _ => ⟨rfl, rfl⟩)
  · have hmax : φ.maxVar < x := by omega
    rw [toSOCanonB0_substNum_unused φ x s _ _ (b0HasFreeNum_of_gt x φ hmax),
        b0_substNumRaw_unused_of_gt x s φ hmax]

/-- `SOFormula.substNum` commutes with `exStr` when the substituted term avoids the binder. -/
theorem soSubstNum_exStr (X x : Nat) (t s : NumTerm) (φ : SOFormula)
    (h : s.hasStrVar X = false) :
    (SOFormula.exStr X t φ).substNum x s = .exStr X (t.substNum x s) (φ.substNum x s) := by
  simp only [SOFormula.substNum, h, Bool.false_eq_true, ↓reduceIte]

/-- `SOFormula.substNum` distributes over `and`. -/
theorem soSubstNum_and (x : Nat) (s : NumTerm) (φ ψ : SOFormula) :
    (SOFormula.and φ ψ).substNum x s = .and (φ.substNum x s) (ψ.substNum x s) := by
  simp only [SOFormula.substNum]

/-- `SOFormula.substNum` on an embedded `SigmaB0Form`. -/
theorem soSubstNum_s0 (x : Nat) (s : NumTerm) (b : SigmaB0Form) :
    (SOFormula.s0 b).substNum x s = .s0 (b.substNum x s) := by
  simp only [SOFormula.substNum]

/-- Strict ordering of the auxiliary numeric variable indices of a `BatchLayout`. -/
theorem var_order (B : BatchLayout) :
    B.kVar < B.cVar ∧ B.jVar < B.cVar ∧ B.cVar < B.c'Var ∧ B.c'Var < B.bVar ∧
      B.bVar < B.posVar ∧ B.posVar < B.j1Var ∧ B.j1Var < B.u1Var ∧ B.u1Var < B.vVar ∧
      B.nVar < B.kVar ∧ B.kVar < B.jVar ∧
      B.posArm.maxNumVar < B.cVar ∧ B.negArmBody.maxNumVar < B.cVar := by
  dsimp only [cVar, c'Var, bVar, posVar, j1Var, u1Var, vVar, baseNumBound, kVar, jVar]
  omega

private theorem validTableB0_substNumRaw (B : BatchLayout) (s : NumTerm) :
    (B.validTableB0 B.YVar B.UVar (.var B.cVar)).substNumRaw B.cVar s =
      B.validTableB0 B.YVar B.UVar s := by
  obtain ⟨hkc, _, _, _, _, _, _, _, _, _, _, _⟩ := B.var_order
  have hk : B.kVar ≠ B.cVar := Nat.ne_of_lt hkc
  have hj1 : B.j1Var ≠ B.cVar := by have := B.var_order; omega
  have hu1 : B.u1Var ≠ B.cVar := by have := B.var_order; omega
  have hv : B.vVar ≠ B.cVar := by have := B.var_order; omega
  simp [validTableB0, row0B0, stepB0, sumEqB0, SigmaB0Form.substNumRaw, SigmaB0Form.iff,
    SigmaB0Form.imp, tblIdx, K, NumTerm.substNum, hk, hj1, hu1, hv]

private theorem validTableB0_boundVarsGe (B : BatchLayout) (Y U : Nat) (c : NumTerm) :
    (B.validTableB0 Y U c).boundVarsGe B.j1Var := by
  have := B.var_order
  simp only [validTableB0, row0B0, stepB0, sumEqB0, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.boundVarsGe, and_true, true_and]
  omega

private theorem maxCount_substNum_canon (B : BatchLayout) (s : NumTerm)
    (eS : Nat → Option Nat)
    (hsMax : s.maxVar < B.j1Var) (hsStr : ∀ Z, s.hasStrVar Z = false) :
    toSOCanonSO (fun _ => none) eS ((B.maxCount (.var B.cVar)).substNum B.cVar s) =
      toSOCanonSO (fun _ => none) eS (B.maxCount s) := by
  obtain ⟨hkc, hjc, hcc', hc'b, hbp, hpj1, hj1u1', hu1v', hnk, hkj, hposc, hnegc⟩ := B.var_order
  have hmL : B.mLenN.maxVar < B.cVar := Nat.lt_of_le_of_lt B.mLenN_maxVar_le (by omega)
  have hlenY : B.lenY.substNum B.cVar s = B.lenY :=
    numTerm_substNum_unused_eq B.cVar s B.lenY (numHasNumVar_of_gt B.cVar B.lenY (by
      dsimp only [lenY, K, NumTerm.maxVar]; omega))
  have hlenU : B.lenU.substNum B.cVar s = B.lenU :=
    numTerm_substNum_unused_eq B.cVar s B.lenU (numHasNumVar_of_gt B.cVar B.lenU (by
      dsimp only [lenU, K, NumTerm.maxVar]; omega))
  have hVT : ∀ eS' : Nat → Option Nat,
      toSOCanonB0 (fun _ => none) eS' ((B.validTableB0 B.YVar B.UVar (.var B.cVar)).substNum B.cVar s) =
        toSOCanonB0 (fun _ => none) eS' (B.validTableB0 B.YVar B.UVar s) := fun eS' => by
    rw [toSOCanonB0_substNum_eq_raw B.cVar s hsStr _
      (b0HasBoundNum_of_boundVarsGe B.cVar B.j1Var (by omega) _ (B.validTableB0_boundVarsGe _ _ _))
      (fun v hv => b0HasBoundNum_of_boundVarsGe v B.j1Var
        (by have := numHasNumVar_le_maxVar v s hv; omega) _ (B.validTableB0_boundVarsGe _ _ _)) eS',
      B.validTableB0_substNumRaw s]
  have hpos : ∀ eS' : Nat → Option Nat,
      toSOCanonSO (fun _ => none) eS'
        ((SOFormula.bAll B.jVar B.K (.imp (.s0 (.mem (.var B.jVar) B.YVar)) B.posArm)).substNum B.cVar s) =
      toSOCanonSO (fun _ => none) eS'
        (.bAll B.jVar B.K (.imp (.s0 (.mem (.var B.jVar) B.YVar)) B.posArm)) := fun eS' => by
    refine toSOCanonSO_substNum_unused _ B.cVar s _ _ ?_
    exact soHasFreeNum_of_gt B.cVar _ (by
      simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, K, NumTerm.maxVar]
      omega)
  dsimp only [maxCount, maxBody]
  generalize hP : SOFormula.bAll B.jVar B.K (.imp (.s0 (.mem (.var B.jVar) B.YVar)) B.posArm) = P
    at hpos ⊢
  rw [soSubstNum_exStr _ _ _ _ _ (hsStr _), soSubstNum_exStr _ _ _ _ _ (hsStr _),
    soSubstNum_and, soSubstNum_s0, hlenY, hlenU]
  simp only [toSOCanonSO, hVT, hpos]

private theorem maxCount_soHasFreeNum_c' (B : BatchLayout) :
    soHasFreeNum B.c'Var (B.maxCount (.var B.cVar)) = false := by
  obtain ⟨hkc, hjc, hcc', hc'b, hbp, hpj1, hj1u1', hu1v', hnk, hkj, hposc, hnegc⟩ := B.var_order
  have hc'K : B.kVar ≠ B.c'Var := by omega
  have hc'J : B.jVar ≠ B.c'Var := by omega
  have hc'C : B.cVar ≠ B.c'Var := by omega
  have hju : B.j1Var ≠ B.c'Var := by omega
  have huu : B.u1Var ≠ B.c'Var := by omega
  have hvu : B.vVar ≠ B.c'Var := by omega
  have hc'Pos : soHasFreeNum B.c'Var B.posArm = false :=
    soHasFreeNum_of_gt B.c'Var B.posArm (by omega)
  have hmL : numHasNumVar B.c'Var B.mLenN = false :=
    numHasNumVar_of_gt B.c'Var B.mLenN (Nat.lt_of_le_of_lt B.mLenN_maxVar_le (by omega))
  simp [maxCount, maxBody, validTableB0, row0B0, stepB0, sumEqB0, lenY, lenU,
    SigmaB0Form.iff, SigmaB0Form.imp, tblIdx, K, soHasFreeNum, b0HasFreeNum, numHasNumVar,
    hc'K, hc'J, hc'C, hc'Pos, hmL, hju, huu, hvu]

private def maxCount_substNum_pair (B : BatchLayout) {i : Nat}
    (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula) (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (s : NumTerm)
    (hsMax : s.maxVar < B.j1Var) (hsStr : ∀ Z, s.hasStrVar Z = false) :
    ViProof (i + 1) L ((B.maxCount (.var B.cVar)).substNum B.cVar s :: Γ₀) [B.maxCount s] ×
    ViProof (i + 1) L (B.maxCount s :: Γ₀) [(B.maxCount (.var B.cVar)).substNum B.cVar s] :=
  have hcan := B.maxCount_substNum_canon s (fun _ => none) hsMax hsStr
  have h1 : IsSigmaOrPiB (max 1 (i + 1)) ((B.maxCount (.var B.cVar)).substNum B.cVar s) = true := by
    rw [isSigmaOrPiB_substNum, Nat.max_eq_right (by omega : 1 ≤ i + 1)]
    simp only [IsSigmaOrPiB, isSigmaB_mono (Nat.le_succ i) _ (B.maxCount_isSigmaB hi hψ _),
      Bool.true_or]
  have h2 : IsSigmaOrPiB (max 1 (i + 1)) (B.maxCount s) = true := by
    rw [Nat.max_eq_right (by omega : 1 ≤ i + 1)]
    simp only [IsSigmaOrPiB, isSigmaB_mono (Nat.le_succ i) _ (B.maxCount_isSigmaB hi hψ _),
      Bool.true_or]
  ⟨viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (fun _ h => h) (viOfSOCanon _ _ h1 hcan),
    viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (fun _ h => h) (viOfSOCanon _ _ h2 hcan.symm)⟩

/-- The only numeric variable of `.var z` is `z`. -/
theorem numHasNumVar_var {v z : Nat} (h : numHasNumVar v (.var z) = true) : v = z := by
  simp only [numHasNumVar, beq_iff_eq] at h
  exact h.symm

/-- Proof-theoretic pair relating capture-free and raw numeric substitution in `SigmaB0Form`. -/
def viS0SubstNumPair {i : Nat} {L : List (Nat × NumTerm)} (Γ₀ : List SOFormula)
    (x : Nat) (s : NumTerm) (hsS : ∀ Z, s.hasStrVar Z = false) (φ : SigmaB0Form)
    (hxφ : b0HasBoundNum x φ = false)
    (hcap : ∀ v, numHasNumVar v s = true → b0HasBoundNum v φ = false) :
    ViProof i L (.s0 (φ.substNum x s) :: Γ₀) [.s0 (φ.substNumRaw x s)] ×
    ViProof i L (.s0 (φ.substNumRaw x s) :: Γ₀) [.s0 (φ.substNum x s)] :=
  have hcan : toSOCanonSO (fun _ => none) (fun _ => none) (.s0 (φ.substNum x s)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (.s0 (φ.substNumRaw x s)) :=
    congrArg SOCanon.s0 (toSOCanonB0_substNum_eq_raw x s hsS φ hxφ hcap _)
  ⟨viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (fun _ h => h) (viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) hcan),
   viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (fun _ h => h) (viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) hcan.symm)⟩

private theorem validTableB0_renameStr (B : BatchLayout) (Y U : Nat)
    (hYU : Y ≠ B.UVar) (c : NumTerm) (hcY : c.hasStrVar B.YVar = false)
    (hcU : c.hasStrVar B.UVar = false) :
    sigmaB0RenameStr B.UVar U (sigmaB0RenameStr B.YVar Y (B.validTableB0 B.YVar B.UVar c)) =
      B.validTableB0 Y U c := by
  have hYneU : B.YVar ≠ B.UVar := by dsimp [ZVar, UVar]; omega
  have hRow : sigmaB0RenameStr B.UVar U (sigmaB0RenameStr B.YVar Y (B.row0B0 B.UVar)) =
      B.row0B0 U := by
    simp [row0B0, sigmaB0RenameStr, numTermRenameStr, tblIdx, K, hYneU.symm]
  have hStep : sigmaB0RenameStr B.UVar U (sigmaB0RenameStr B.YVar Y (B.stepB0 B.YVar B.UVar)) =
      B.stepB0 Y U := by
    simp [stepB0, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr, tblIdx, K,
      hYneU, hYneU.symm, hYU]
  have hSum : sigmaB0RenameStr B.UVar U (sigmaB0RenameStr B.YVar Y (B.sumEqB0 B.UVar c)) =
      B.sumEqB0 U c := by
    have hcs := numTerm_renameStr_unused B.YVar Y c hcY
    have hcs2 := numTerm_renameStr_unused B.UVar U c hcU
    simp [sumEqB0, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr, tblIdx, K,
      hYneU.symm, hcs, hcs2]
  dsimp only [validTableB0, sigmaB0RenameStr]
  rw [hRow, hStep, hSum]

/-- String variables at or above `B.UVar` do not occur in `B.posArm`. -/
theorem posArm_strFresh (B : BatchLayout) (Z : Nat) (hZ : B.UVar ≤ Z) :
    B.posArm.hasStrVar Z = false :=
  SOFormula.hasStrVar_of_gt _ (by
    have : B.posArm.maxStrVar < B.UVar := by dsimp only [ZVar, UVar]; omega
    omega)

private theorem maxBody_hasStrVar_false (B : BatchLayout) (Z : Nat) (hZ : B.UVar < Z)
    (c : NumTerm) (hcZ : c.hasStrVar Z = false) : (B.maxBody c).hasStrVar Z = false := by
  have hYU : B.YVar < B.UVar := by dsimp only [ZVar, UVar]; omega
  have hPos := B.posArm_strFresh Z (by omega)
  simp only [maxBody, validTableB0, SOFormula.hasStrVar, SigmaB0Form.hasStrVar,
    B.row0B0_hasStrVar_false_of_ne B.UVar Z (by omega),
    B.stepB0_hasStrVar_false_of_ne B.YVar B.UVar Z (by omega) (by omega),
    B.sumEqB0_hasStrVar_false_of_ne B.UVar Z (by omega) c hcZ, hPos, K, NumTerm.hasStrVar,
    Bool.or_false, Bool.false_or, decide_eq_false_iff_not]
  omega

private theorem maxCount_hasStrVar_false (B : BatchLayout) (hV : B.Valid) (Z : Nat)
    (hZ : B.UVar < Z) (c : NumTerm) (hcZ : c.hasStrVar Z = false) :
    (B.maxCount c).hasStrVar Z = false := by
  have hYU : B.YVar < B.UVar := by dsimp only [ZVar, UVar]; omega
  have hlenY : B.lenY.hasStrVar Z = false := by
    simp [lenY, K, NumTerm.hasStrVar, B.mLenN_hasStrVar_false hV Z]
  have hlenU : B.lenU.hasStrVar Z = false := by simp [lenU, K, NumTerm.hasStrVar]
  have h1 : B.YVar ≠ Z := by omega
  have h2 : B.UVar ≠ Z := by omega
  simp [maxCount, SOFormula.hasStrVar, hlenY, hlenU, B.maxBody_hasStrVar_false Z hZ c hcZ, h1, h2]

private def vi_maxBody_to_maxCount (B : BatchLayout) {i : Nat}
    (L : List (Nat × NumTerm)) (Γ : List SOFormula) (Y U : Nat)
    (hYL : (Y, B.lenY) ∈ L) (hUL : (U, B.lenU) ∈ L)
    (hYU : B.UVar < Y) (hUU : B.UVar < U) (hne : Y ≠ U) (c : NumTerm)
    (hcS : ∀ Z, c.hasStrVar Z = false)
    (hpf : ViProof (i + 1) L Γ [((B.maxBody c).renameStr B.YVar Y).renameStr B.UVar U]) :
    ViProof (i + 1) L Γ [B.maxCount c] := by
  have hlenUS : ∀ Z, B.lenU.hasStrVar Z = false := fun Z => by simp [lenU, K, NumTerm.hasStrVar]
  have hYneU : B.YVar ≠ B.UVar := by dsimp only [ZVar, UVar]; omega
  have hMC_Y : (B.maxBody c).hasBoundStrVar Y = false :=
    SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ (B.maxBody_hasStrVar_false Y hYU c (hcS Y))
  have hMC_U : ((B.maxBody c).renameStr B.YVar Y).hasBoundStrVar U = false :=
    SOFormula.hasBoundStrVar_false_of_hasStrVar_false _
      (soFormula_hasStrVar_renameStr_false B.YVar Y U (Ne.symm hne) _
        (B.maxBody_hasStrVar_false U hUU c (hcS U)))
  refine .exStrRename B.YVar Y B.lenY _ hYL (Or.inr ?_) ?_
  · have h1 : B.UVar ≠ Y := by omega
    simp [SOFormula.hasBoundStrVar, hMC_Y, h1]
  · simp only [SOFormula.renameStr, hYneU.symm, ↓reduceIte,
      numTerm_renameStr_unused B.YVar Y B.lenU (hlenUS B.YVar)]
    exact .exStrRename B.UVar U B.lenU _ hUL (Or.inr hMC_U) hpf

/-- Every embedded `SigmaB0Form` satisfies `IsSigmaOrPiB k`. -/
theorem rank_s0 {k : Nat} (b : SigmaB0Form) : IsSigmaOrPiB k (.s0 b) = true := by
  simp [IsSigmaOrPiB]

/-- An existential string quantifier over an embedded `SigmaB0Form` is `Σ^B_{i+1}`-or-`Π^B_{i+1}`. -/
theorem rank_exStr_s0 {i : Nat} (Y : Nat) (t : NumTerm) (b : SigmaB0Form) :
    IsSigmaOrPiB (max 1 (i + 1)) (.exStr Y t (.s0 b)) = true := by
  rw [Nat.max_eq_right (by omega : 1 ≤ i + 1)]
  simp [IsSigmaOrPiB]

/-- Close any sequent whose antecedent contains `b` and proves `¬b`. -/
def viNegContra {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (b : SigmaB0Form) (hneg : ViProof i L Γ [.s0 (.neg b)]) (hb : SOFormula.s0 b ∈ Γ) :
    ViProof i L Γ Δ :=
  viCut1 (.s0 (.neg b)) (rank_s0 _) hneg
    (.s0LiftL (S0Lift.neg b) (.negL (.s0 b)
      (viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact hb)
        (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) (.ax (.s0 b)))))

/-- String variable renaming does not change `maxNumVar`. -/
theorem soFormula_maxNumVar_renameStr' (A Z : Nat) :
    ∀ φ : SOFormula, (φ.renameStr A Z).maxNumVar = φ.maxNumVar
  | .s0 b => by
      simp only [SOFormula.renameStr, SOFormula.maxNumVar]
      exact sigmaB0_maxVar_renameStr A Z b
  | .neg φ => by simp only [SOFormula.renameStr, SOFormula.maxNumVar, soFormula_maxNumVar_renameStr' A Z φ]
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [SOFormula.renameStr, SOFormula.maxNumVar, soFormula_maxNumVar_renameStr' A Z φ,
        soFormula_maxNumVar_renameStr' A Z ψ]
  | .bAll x t φ | .bEx x t φ => by
      simp only [SOFormula.renameStr, SOFormula.maxNumVar, soFormula_maxNumVar_renameStr' A Z φ,
        numTerm_maxVar_renameStr]
  | .exStr W t φ | .allStr W t φ => by
      simp only [SOFormula.renameStr, SOFormula.maxNumVar, numTerm_maxVar_renameStr]
      split <;> simp only [soFormula_maxNumVar_renameStr' A Z φ]

/-- Row-major table index bound `a * k + b < (k + 1) * k` for `a, b < k`. -/
theorem tbl_lt_aux {a b k : Nat} (ha : a < k) (hb : b < k) : a * k + b < (k + 1) * k := by
  have h1 : (a + 1) * k ≤ k * k := Nat.mul_le_mul_right k ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Row-major table index bound `a * k + b < (k + 1) * k` for `a ≤ k`, `b < k`. -/
theorem tbl_lt_aux' {a b k : Nat} (ha : a ≤ k) (hb : b < k) : a * k + b < (k + 1) * k := by
  have h1 : a * k ≤ k * k := Nat.mul_le_mul_right k ha
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `V^{i+1}` proves the base case `B.maxCount .zero` (witnessed by all-zero `Y₀` and `U₀`). -/
def vi_succ_proves_maxCount_zero (B : BatchLayout) (hV : B.Valid)
    {i : Nat} (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 (i + 1)) Γ₀ = true) :
    ViProof (i + 1) L Γ₀ [B.maxCount .zero] := by
  obtain ⟨hkc, hjc, hcc', hc'b, hbp, hpj1, hj1u1', hu1v', hnk, hkj, hposc, hnegc⟩ := B.var_order
  let x := max (max (lenCtxMaxNumVar L) (soListMaxNumVar Γ₀))
    (max B.vVar (max B.lenY.maxVar B.lenU.maxVar)) + 1
  let Y₀ := max (max (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀)) B.UVar + 1
  let U₀ := Y₀ + 1
  let specY0Body : SigmaB0Form := .bAll x B.lenY (.iff (.mem (.var x) Y₀) (.const false))
  let specU0Body : SigmaB0Form := .bAll x B.lenU (.iff (.mem (.var x) U₀) (.const false))
  let L₁ := (Y₀, B.lenY) :: L
  let L₂ := (U₀, B.lenU) :: L₁
  let Γ₁ := SOFormula.s0 specY0Body :: Γ₀
  let Γ₂ := SOFormula.s0 specU0Body :: Γ₁
  have hlenYStr : ∀ Z, B.lenY.hasStrVar Z = false := fun Z => by
    simp [lenY, K, NumTerm.hasStrVar, B.mLenN_hasStrVar_false hV Z]
  have hlenUStr : ∀ Z, B.lenU.hasStrVar Z = false := fun Z => by
    simp [lenU, K, NumTerm.hasStrVar]
  have hxY : B.lenY.maxVar < x := by dsimp only [x]; omega
  have hxU : B.lenU.maxVar < x := by dsimp only [x]; omega
  have hY₀L : ∀ p ∈ L, p.1 ≠ Y₀ ∧ p.2.hasStrVar Y₀ = false :=
    lenCtx_fresh_of_gt (by dsimp only [Y₀]; omega)
  have hU₀L1 : ∀ p ∈ L₁, p.1 ≠ U₀ ∧ p.2.hasStrVar U₀ = false :=
    lenCtx_fresh_of_all_str_false hY₀L (by dsimp only [U₀, Y₀]; omega) hlenYStr
      (lenCtx_fresh_of_gt (by dsimp only [U₀, Y₀]; omega))
  have hY₀Γ₀ : ∀ γ ∈ Γ₀, γ.hasFreeStrVar Y₀ = false :=
    soList_fresh_of_gt (by dsimp only [Y₀]; omega)
  have hU₀Γ₁ : ∀ γ ∈ Γ₁, γ.hasFreeStrVar U₀ = false := by
    intro γ hγ
    rcases List.mem_cons.mp hγ with rfl | hγ
    · have hne : Y₀ ≠ U₀ := by dsimp only [U₀]; omega
      simp [specY0Body, SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar,
        SigmaB0Form.iff, SigmaB0Form.imp, hlenYStr U₀, hne, NumTerm.hasStrVar]
    · exact soList_fresh_of_gt (by dsimp only [U₀, Y₀]; omega) γ hγ
  have hY₀MC : (B.maxCount .zero).hasFreeStrVar Y₀ = false :=
    SOFormula.hasFreeStrVar_false_of_hasStrVar_false _
      (B.maxCount_hasStrVar_false hV Y₀ (by dsimp only [Y₀]; omega) .zero rfl)
  have hU₀MC : (B.maxCount .zero).hasFreeStrVar U₀ = false :=
    SOFormula.hasFreeStrVar_false_of_hasStrVar_false _
      (B.maxCount_hasStrVar_false hV U₀ (by dsimp only [U₀, Y₀]; omega) .zero rfl)
  have hCompY0 : ViProof (i + 1) L Γ₀ [.exStr Y₀ B.lenY (.s0 specY0Body)] :=
    ViProof.comp Y₀ B.lenY (.const false) x hxY (hlenYStr Y₀) rfl
  refine viCut1 _ (rank_exStr_s0 Y₀ B.lenY specY0Body) hCompY0 ?_
  refine .exStrL Y₀ Y₀ B.lenY (.s0 specY0Body) hY₀L (hlenYStr Y₀) hY₀Γ₀
    (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hY₀MC) (Or.inl rfl) ?_
  rw [soFormula_renameStr_self Y₀ (.s0 specY0Body)]
  have hCompU0 : ViProof (i + 1) L₁ Γ₁ [.exStr U₀ B.lenU (.s0 specU0Body)] :=
    ViProof.comp U₀ B.lenU (.const false) x hxU (hlenUStr U₀) rfl
  refine viCut1 _ (rank_exStr_s0 U₀ B.lenU specU0Body) hCompU0 ?_
  refine .exStrL U₀ U₀ B.lenU (.s0 specU0Body) hU₀L1 (hlenUStr U₀) hU₀Γ₁
    (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hU₀MC) (Or.inl rfl) ?_
  rw [soFormula_renameStr_self U₀ (.s0 specU0Body)]
  refine B.vi_maxBody_to_maxCount L₂ Γ₂ Y₀ U₀ (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self (by dsimp only [Y₀]; omega) (by dsimp only [U₀, Y₀]; omega)
    (by dsimp only [U₀]; omega) .zero (fun _ => rfl) ?_
  have hYneU : B.YVar ≠ B.UVar := by dsimp only [ZVar, UVar]; omega
  have hPosU_ren : (B.posArm.renameStr B.YVar Y₀).hasStrVar B.UVar = false :=
    soFormula_hasStrVar_renameStr_false B.YVar Y₀ B.UVar (by dsimp only [Y₀]; omega) _
      (B.posArm_strFresh B.UVar le_rfl)
  have hVT := B.validTableB0_renameStr Y₀ U₀ (by dsimp only [Y₀]; omega) .zero rfl rfl
  have hPosUn : (B.posArm.renameStr B.YVar Y₀).renameStr B.UVar U₀ = B.posArm.renameStr B.YVar Y₀ :=
    soFormula_renameStr_unused B.UVar U₀ _ hPosU_ren
  have hY0U : Y₀ ≠ B.UVar := by dsimp only [Y₀]; omega
  have hK1 : numTermRenameStr B.YVar Y₀ B.K = B.K := rfl
  have hK2 : numTermRenameStr B.UVar U₀ B.K = B.K := rfl
  have hJ1 : numTermRenameStr B.YVar Y₀ (.var B.jVar) = .var B.jVar := rfl
  have hJ2 : numTermRenameStr B.UVar U₀ (.var B.jVar) = .var B.jVar := rfl
  simp only [maxBody, SOFormula.renameStr, sigmaB0RenameStr, hVT, hK1, hK2, hJ1, hJ2, hPosUn,
    hYneU, hY0U, eq_self, ↓reduceIte]
  have hnbY : B0NoBinders (.iff (.mem (.var x) Y₀) (.const false)) := by
    dsimp [SigmaB0Form.iff, SigmaB0Form.imp, B0NoBinders]; trivial
  have hnbU : B0NoBinders (.iff (.mem (.var x) U₀) (.const false)) := by
    dsimp [SigmaB0Form.iff, SigmaB0Form.imp, B0NoBinders]; trivial
  have hNotY0 : ∀ (Γ : List SOFormula) (s : NumTerm),
      .s0 specY0Body ∈ Γ → ViProof (i + 1) L₂ Γ [.s0 (.lt s B.lenY)] →
      ViProof (i + 1) L₂ Γ [.s0 (.neg (.mem s Y₀))] := fun Γ s hm hlt => by
    refine viStructL (Γ₁ := .s0 specY0Body :: Γ) (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact hm
        · exact hγ) ?_
    refine viS0BAllElim x B.lenY s _ hnbY hlt ?_
    rw [show (SigmaB0Form.iff (.mem (.var x) Y₀) (.const false)).substNumRaw x s =
        .iff (.mem s Y₀) (.const false) by
      simp [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum]]
    refine .s0LiftR (S0Lift.neg _) (.negR _ ?_)
    refine viStructL (Γ₁ := .s0 (.iff (.mem s Y₀) (.const false)) :: .s0 (.mem s Y₀) :: Γ)
      (fun γ hγ => by simp only [List.mem_cons] at hγ ⊢; tauto) ?_
    exact viS0IffElimL (.mem s Y₀) (.const false)
      (viStruct (fun _ h => by rw [List.mem_singleton.mp h]; simp)
        (fun _ h => by rw [List.mem_singleton.mp h]; simp) (.ax (.s0 (.mem s Y₀))))
      (viBotL _ _)
  have hNotU0 : ∀ (Γ : List SOFormula) (s : NumTerm),
      .s0 specU0Body ∈ Γ → ViProof (i + 1) L₂ Γ [.s0 (.lt s B.lenU)] →
      ViProof (i + 1) L₂ Γ [.s0 (.neg (.mem s U₀))] := fun Γ s hm hlt => by
    refine viStructL (Γ₁ := .s0 specU0Body :: Γ) (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact hm
        · exact hγ) ?_
    refine viS0BAllElim x B.lenU s _ hnbU hlt ?_
    rw [show (SigmaB0Form.iff (.mem (.var x) U₀) (.const false)).substNumRaw x s =
        .iff (.mem s U₀) (.const false) by
      simp [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum]]
    refine .s0LiftR (S0Lift.neg _) (.negR _ ?_)
    refine viStructL (Γ₁ := .s0 (.iff (.mem s U₀) (.const false)) :: .s0 (.mem s U₀) :: Γ)
      (fun γ hγ => by simp only [List.mem_cons] at hγ ⊢; tauto) ?_
    exact viS0IffElimL (.mem s U₀) (.const false)
      (viStruct (fun _ h => by rw [List.mem_singleton.mp h]; simp)
        (fun _ h => by rw [List.mem_singleton.mp h]; simp) (.ax (.s0 (.mem s U₀))))
      (viBotL _ _)
  have hΓ₂Rank : AllSigmaOrPiB (max 1 (i + 1)) Γ₂ = true :=
    allSigmaOrPiB_cons (rank_s0 _) (allSigmaOrPiB_cons (rank_s0 _) hΓ₀)
  have hKlt : ∀ Γ : List SOFormula, ∀ a b : NumTerm,
      SOFormula.s0 (.lt a B.K) ∈ Γ → SOFormula.s0 (.lt b B.K) ∈ Γ →
      ViProof (i + 1) L₂ Γ [.s0 (.lt (B.tblIdx a b) B.lenU)] := fun Γ a b ha hb =>
    viArithImp [.lt a B.K, .lt b B.K] (.lt (B.tblIdx a b) B.lenU)
      (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; rfl; rcases List.mem_singleton.mp hc with rfl; rfl)
      rfl (fun ρ L' h => by
        have h1 := h _ List.mem_cons_self
        have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [satArithAtom, decide_eq_true_eq, tblIdx, lenU, K, NumTerm.evalLen] at h1 h2 ⊢
        exact tbl_lt_aux h1 h2)
      (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ha
        · rcases List.mem_singleton.mp hc with rfl; exact hb)
      List.mem_cons_self
  have hΓ₂Max : ∀ γ ∈ Γ₂, γ.maxNumVar < x + 1 := fun γ hγ => by
    simp only [Γ₂, Γ₁, List.mem_cons] at hγ
    rcases hγ with rfl | rfl | hγ
    · dsimp [x, SOFormula.maxNumVar, specU0Body, SigmaB0Form.maxVar,
        SigmaB0Form.iff, SigmaB0Form.imp, NumTerm.maxVar]; omega
    · dsimp [x, SOFormula.maxNumVar, specY0Body, SigmaB0Form.maxVar,
        SigmaB0Form.iff, SigmaB0Form.imp, NumTerm.maxVar]; omega
    · exact Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) (by dsimp [x]; omega)
  refine .andR _ _ ?_ ?_
  · refine .s0LiftR (S0Lift.and _ _) (.andR _ _ (.s0LiftR (S0Lift.and _ _) (.andR _ _ ?_ ?_)) ?_)
    · -- Row 0: `∀ u₁ < K, ¬ U₀[0, u₁]`
      let u' := x + 1
      refine .s0LiftR (S0Lift.bAll _ _ _) (.bAllR B.u1Var u' B.K _ hΓ₂Rank rfl
        ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) (by
          dsimp [u', x, L₂, L₁, lenCtxMaxNumVar]; omega),
         by dsimp only [u', x, K, NumTerm.maxVar]; omega,
         by dsimp [u', x, SOFormula.maxNumVar, SigmaB0Form.maxVar, tblIdx, K, NumTerm.maxVar]; omega,
         hΓ₂Max, fun _ h => by cases h⟩ ?_)
      have hsub : (SOFormula.s0 (.neg (.mem (B.tblIdx .zero (.var B.u1Var)) U₀))).substNum B.u1Var (.var u') =
          .s0 (.neg (.mem (B.tblIdx .zero (.var u')) U₀)) := by
        have hku : B.kVar ≠ B.u1Var := by omega
        rw [soSubstNum_s0, b0NoBinders_substNum_eq_raw _ _ _ (by simp [B0NoBinders])]
        simp [SigmaB0Form.substNumRaw, tblIdx, K, NumTerm.substNum, hku]
      rw [hsub]
      refine hNotU0 (.s0 (.lt (.var u') B.K) :: Γ₂) (B.tblIdx .zero (.var u'))
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      exact viArithImp [.lt (.var u') B.K] (.lt (B.tblIdx .zero (.var u')) B.lenU)
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl) rfl
        (fun ρ L' h => by
          have hu := h _ List.mem_cons_self
          simp only [satArithAtom, decide_eq_true_eq, tblIdx, lenU, K, NumTerm.evalLen] at hu ⊢
          exact tbl_lt_aux' (Nat.zero_le _) hu)
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        List.mem_cons_self
    · -- Step: `∀ j₁ < K, ∀ u₁ < K, ...`
      let j' := x + 1
      let u' := x + 2
      let stepMid : SigmaB0Form :=
        .bAll B.u1Var B.K
          (.and
            ((SigmaB0Form.neg (.mem (.var B.j1Var) Y₀)).imp
              ((SigmaB0Form.mem (B.tblIdx (.add (.var B.j1Var) .one) (.var B.u1Var)) U₀).iff
                (.mem (B.tblIdx (.var B.j1Var) (.var B.u1Var)) U₀)))
            ((SigmaB0Form.mem (.var B.j1Var) Y₀).imp
              (.and
                ((SigmaB0Form.eq (.var B.u1Var) .zero).imp
                  (.mem (B.tblIdx (.add (.var B.j1Var) .one) .zero) U₀))
                (.bAll B.vVar B.K
                  ((SigmaB0Form.eq (.var B.u1Var) (.add (.var B.vVar) .one)).imp
                    ((SigmaB0Form.mem (B.tblIdx (.add (.var B.j1Var) .one) (.var B.u1Var)) U₀).iff
                      (.mem (B.tblIdx (.var B.j1Var) (.var B.vVar)) U₀)))))))
      have hj'Gt : stepMid.maxVar < j' := by
        have hv : B.vVar < x := by dsimp [x]; omega
        have hk : B.kVar < x := by dsimp only [x]; omega
        have hu : B.u1Var < x := by dsimp only [x]; omega
        have hj1 : B.j1Var < x := by dsimp only [x]; omega
        dsimp only [j', stepMid, SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp,
          tblIdx, K, NumTerm.maxVar]
        omega
      refine .s0LiftR (S0Lift.bAll _ _ _) (.bAllR B.j1Var j' B.K _ hΓ₂Rank rfl
        ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) (by
          dsimp [j', x, L₂, L₁, lenCtxMaxNumVar]; omega),
         by dsimp only [j', x, K, NumTerm.maxVar]; omega,
         by dsimp [SOFormula.maxNumVar]; exact hj'Gt,
         hΓ₂Max, fun _ h => by cases h⟩ ?_)
      rw [soSubstNum_s0]
      refine viCut1 (.s0 (stepMid.substNumRaw B.j1Var (.var j'))) (rank_s0 _) ?_
        ((viS0SubstNumPair (.s0 (.lt (.var j') B.K) :: Γ₂) B.j1Var (.var j') (fun _ => rfl) stepMid
            (by
              have h1 : B.u1Var ≠ B.j1Var := by omega
              have h2 : B.vVar ≠ B.j1Var := by omega
              simp [stepMid, b0HasBoundNum, SigmaB0Form.iff, SigmaB0Form.imp, h1, h2])
            (fun v hv => by
              rw [numHasNumVar_var hv]; exact b0HasBoundNum_of_gt j' stepMid hj'Gt)).2)
      let stepBodyRaw := stepMid.substNumRaw B.j1Var (.var j')
      have hj1u1 : B.j1Var ≠ B.u1Var := by omega
      have hj1v : B.j1Var ≠ B.vVar := by omega
      have hj1k : B.j1Var ≠ B.kVar := by omega
      have hk_u : B.kVar ≠ B.u1Var := by omega
      have hstepEq : stepBodyRaw =
          .bAll B.u1Var B.K
            (.and
              ((SigmaB0Form.neg (.mem (.var j') Y₀)).imp
                ((SigmaB0Form.mem (B.tblIdx (.add (.var j') .one) (.var B.u1Var)) U₀).iff
                  (.mem (B.tblIdx (.var j') (.var B.u1Var)) U₀)))
              ((SigmaB0Form.mem (.var j') Y₀).imp
                (.and
                  ((SigmaB0Form.eq (.var B.u1Var) .zero).imp
                    (.mem (B.tblIdx (.add (.var j') .one) .zero) U₀))
                  (.bAll B.vVar B.K
                    ((SigmaB0Form.eq (.var B.u1Var) (.add (.var B.vVar) .one)).imp
                      ((SigmaB0Form.mem (B.tblIdx (.add (.var j') .one) (.var B.u1Var)) U₀).iff
                        (.mem (B.tblIdx (.var j') (.var B.vVar)) U₀))))))) := by
        simp [stepBodyRaw, stepMid, SigmaB0Form.substNumRaw, SigmaB0Form.iff, SigmaB0Form.imp,
          tblIdx, K, NumTerm.substNum, hj1u1.symm, hj1v.symm, hj1k.symm]
      rw [show stepMid.substNumRaw B.j1Var (.var j') = _ from hstepEq]
      let stepInner : SigmaB0Form :=
        .and
          ((SigmaB0Form.neg (.mem (.var j') Y₀)).imp
            ((SigmaB0Form.mem (B.tblIdx (.add (.var j') .one) (.var B.u1Var)) U₀).iff
              (.mem (B.tblIdx (.var j') (.var B.u1Var)) U₀)))
          ((SigmaB0Form.mem (.var j') Y₀).imp
            (.and
              ((SigmaB0Form.eq (.var B.u1Var) .zero).imp
                (.mem (B.tblIdx (.add (.var j') .one) .zero) U₀))
              (.bAll B.vVar B.K
                ((SigmaB0Form.eq (.var B.u1Var) (.add (.var B.vVar) .one)).imp
                  ((SigmaB0Form.mem (B.tblIdx (.add (.var j') .one) (.var B.u1Var)) U₀).iff
                    (.mem (B.tblIdx (.var j') (.var B.vVar)) U₀))))))
      have hu'Gt : stepInner.maxVar < u' := by
        have hv : B.vVar < x := by dsimp [x]; omega
        have hk : B.kVar < x := by dsimp only [x]; omega
        have hu : B.u1Var < x := by dsimp only [x]; omega
        dsimp only [u', j', stepInner, SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp,
          tblIdx, K, NumTerm.maxVar]
        omega
      let ΓJ := .s0 (.lt (.var j') B.K) :: Γ₂
      have hΓJRank : AllSigmaOrPiB (max 1 (i + 1)) ΓJ = true :=
        allSigmaOrPiB_cons (by simp [IsSigmaOrPiB]) hΓ₂Rank
      refine .s0LiftR (S0Lift.bAll _ _ _) (.bAllR B.u1Var u' B.K _ hΓJRank rfl
        ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) (by
          dsimp [u', j', x, L₂, L₁, lenCtxMaxNumVar]; omega),
         by dsimp only [u', j', x, K, NumTerm.maxVar]; omega,
         by dsimp [SOFormula.maxNumVar]; exact hu'Gt,
         fun γ hγ => by
           rcases List.mem_cons.mp hγ with rfl | hγ
           · dsimp [u', j', SOFormula.maxNumVar, SigmaB0Form.maxVar, K, NumTerm.maxVar]; omega
           · exact Nat.lt_trans (hΓ₂Max γ hγ) (by dsimp [u', j']; omega),
         fun _ h => by cases h⟩ ?_)
      have hu1v : B.u1Var ≠ B.vVar := by omega
      have hju' : B.jVar ≠ u' := by dsimp only [u', x]; omega
      have hj'u' : j' ≠ B.u1Var := by
        have : B.u1Var < x := by dsimp only [x]; omega
        dsimp [j']; omega
      rw [soSubstNum_s0]
      refine viCut1 (.s0 (stepInner.substNumRaw B.u1Var (.var u'))) (rank_s0 _) ?_
        ((viS0SubstNumPair (.s0 (.lt (.var u') B.K) :: ΓJ) B.u1Var (.var u') (fun _ => rfl) stepInner
            (by simp [stepInner, b0HasBoundNum, SigmaB0Form.iff, SigmaB0Form.imp, hu1v.symm])
            (fun v hv => by
              rw [numHasNumVar_var hv]; exact b0HasBoundNum_of_gt u' stepInner hu'Gt)).2)
      let ΓJU := .s0 (.lt (.var u') B.K) :: ΓJ
      have hmemY0 : SOFormula.s0 specY0Body ∈ ΓJU :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hmemU0 : SOFormula.s0 specU0Body ∈ ΓJU :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnotJ : ViProof (i + 1) L₂ ΓJU [.s0 (.neg (.mem (.var j') Y₀))] :=
        hNotY0 ΓJU (.var j') hmemY0
          (viArithImp [.lt (.var j') B.K] (.lt (.var j') B.lenY)
            (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl) rfl
            (fun ρ L' h => by
              have hj := h _ List.mem_cons_self
              simp only [satArithAtom, decide_eq_true_eq, lenY, K, NumTerm.evalLen] at hj ⊢
              exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
            (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
            List.mem_cons_self)
      have hnotU1 : ViProof (i + 1) L₂ ΓJU [.s0 (.neg (.mem (B.tblIdx (.var j') (.var u')) U₀))] :=
        hNotU0 ΓJU (B.tblIdx (.var j') (.var u')) hmemU0
          (hKlt ΓJU (.var j') (.var u') (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      have hnotU2 : ViProof (i + 1) L₂ ΓJU [.s0 (.neg (.mem (B.tblIdx (.add (.var j') .one) (.var u')) U₀))] :=
        hNotU0 ΓJU (B.tblIdx (.add (.var j') .one) (.var u')) hmemU0
          (viArithImp [.lt (.var j') B.K, .lt (.var u') B.K]
            (.lt (B.tblIdx (.add (.var j') .one) (.var u')) B.lenU)
            (fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hc
              · rfl
              · rcases List.mem_singleton.mp hc with rfl; rfl)
            rfl (fun ρ L' h => by
              have h1 := h _ List.mem_cons_self
              have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
              simp only [satArithAtom, decide_eq_true_eq, tblIdx, lenU, K, NumTerm.evalLen] at h1 h2 ⊢
              exact tbl_lt_aux' (Nat.succ_le_of_lt h1) h2)
            (fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hc
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_singleton.mp hc with rfl; exact List.mem_cons_self)
            List.mem_cons_self)
      have hrawEq : stepInner.substNumRaw B.u1Var (.var u') =
          .and
            ((SigmaB0Form.neg (.mem (.var j') Y₀)).imp
              ((SigmaB0Form.mem (B.tblIdx (.add (.var j') .one) (.var u')) U₀).iff
                (.mem (B.tblIdx (.var j') (.var u')) U₀)))
            ((SigmaB0Form.mem (.var j') Y₀).imp
              (.and
                ((SigmaB0Form.eq (.var u') .zero).imp
                  (.mem (B.tblIdx (.add (.var j') .one) .zero) U₀))
                (.bAll B.vVar B.K
                  ((SigmaB0Form.eq (.var u') (.add (.var B.vVar) .one)).imp
                    ((SigmaB0Form.mem (B.tblIdx (.add (.var j') .one) (.var u')) U₀).iff
                      (.mem (B.tblIdx (.var j') (.var B.vVar)) U₀)))))) := by
        simp [stepInner, SigmaB0Form.substNumRaw, SigmaB0Form.iff, SigmaB0Form.imp,
          tblIdx, K, NumTerm.substNum, hk_u, hk_u.symm, hj'u', hu1v.symm]
      rw [hrawEq]
      refine .s0LiftR (S0Lift.and _ _) (.andR _ _ ?_ ?_)
      · refine viS0ImpR _ _ (.s0LiftR (S0Lift.and _ _) (.andR _ _ ?_ ?_))
        · refine viS0ImpR _ _ ?_
          exact viNegContra _ (viStructL (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
            hnotU2) List.mem_cons_self
        · refine viS0ImpR _ _ ?_
          exact viNegContra _ (viStructL (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
            hnotU1) List.mem_cons_self
      · refine viS0ImpR _ _ ?_
        exact viNegContra _ (viStructL (fun _ h => List.mem_cons_of_mem _ h) hnotJ) List.mem_cons_self
    · -- SumEq 0: `∀ u₁ < K, U₀[K, u₁] ↔ u₁ < 0`
      let u' := x + 1
      refine .s0LiftR (S0Lift.bAll _ _ _) (.bAllR B.u1Var u' B.K _ hΓ₂Rank rfl
        ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) (by
          dsimp [u', x, L₂, L₁, lenCtxMaxNumVar]; omega),
         by dsimp only [u', x, K, NumTerm.maxVar]; omega,
         by dsimp [u', x, SOFormula.maxNumVar, SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp,
           tblIdx, K, NumTerm.maxVar]; omega,
         hΓ₂Max, fun _ h => by cases h⟩ ?_)
      have hsub : (SOFormula.s0 (.iff (.mem (B.tblIdx B.K (.var B.u1Var)) U₀)
          (.lt (.var B.u1Var) .zero))).substNum B.u1Var (.var u') =
          .s0 (.iff (.mem (B.tblIdx B.K (.var u')) U₀) (.lt (.var u') .zero)) := by
        have hku : B.kVar ≠ B.u1Var := by omega
        rw [soSubstNum_s0, b0NoBinders_substNum_eq_raw _ _ _
          (by simp [B0NoBinders, SigmaB0Form.iff, SigmaB0Form.imp])]
        simp [SigmaB0Form.substNumRaw, SigmaB0Form.iff, SigmaB0Form.imp, tblIdx, K, NumTerm.substNum, hku]
      rw [hsub]
      let ΓU := .s0 (.lt (.var u') B.K) :: Γ₂
      have hmemU0 : SOFormula.s0 specU0Body ∈ ΓU := List.mem_cons_of_mem _ List.mem_cons_self
      have hnotKU := hNotU0 ΓU (B.tblIdx B.K (.var u')) hmemU0
        (viArithImp [.lt (.var u') B.K] (.lt (B.tblIdx B.K (.var u')) B.lenU)
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl) rfl
          (fun ρ L' h => by
            have hu := h _ List.mem_cons_self
            simp only [satArithAtom, decide_eq_true_eq, tblIdx, lenU, K, NumTerm.evalLen] at hu ⊢
            exact tbl_lt_aux' (Nat.le_refl _) hu)
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
          List.mem_cons_self)
      refine viS0IffR _ _ ?_ ?_
      · exact viNegContra _ (viStructL (fun _ h => List.mem_cons_of_mem _ h) hnotKU) List.mem_cons_self
      · exact viArithBotList [.lt (.var u') .zero]
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
          (fun ρ L' h => by
            have hu := h _ List.mem_cons_self
            simp [satArithAtom, NumTerm.evalLen] at hu)
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
  · -- PosArm vacuously: `∀ j < K, j ∈ Y₀ → posArm`
    let j' := x + 1
    refine .bAllR B.jVar j' B.K _ hΓ₂Rank rfl
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) (by
        dsimp [j', x, L₂, L₁, lenCtxMaxNumVar]; omega),
       by dsimp only [j', x, K, NumTerm.maxVar]; omega,
       by
         have hjPos := soFormula_maxNumVar_renameStr' B.YVar Y₀ B.posArm
         have hltP : B.posArm.maxNumVar < x := by dsimp only [x]; omega
         simp only [j', SOFormula.maxNumVar, SigmaB0Form.maxVar, NumTerm.maxVar, hjPos]
         omega,
       hΓ₂Max, fun _ h => by cases h⟩ ?_
    dsimp only [SOFormula.substNum]
    refine .impR _ _ ?_
    rw [b0NoBinders_substNum_eq_raw _ _ _ (by simp [B0NoBinders])]
    simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, eq_self, ↓reduceIte]
    let ΓJ := .s0 (.mem (.var j') Y₀) :: .s0 (.lt (.var j') B.K) :: Γ₂
    have hmemY0 : SOFormula.s0 specY0Body ∈ ΓJ :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hnotJ := hNotY0 ΓJ (.var j') hmemY0
      (viArithImp [.lt (.var j') B.K] (.lt (.var j') B.lenY)
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl) rfl
        (fun ρ L' h => by
          have hj := h _ List.mem_cons_self
          simp only [satArithAtom, decide_eq_true_eq, lenY, K, NumTerm.evalLen] at hj ⊢
          exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
        List.mem_cons_self)
    exact viNegContra _ hnotJ List.mem_cons_self

/-- `V^{i+1}` proves `B.maxPrefix`: existence of a maximal achievable prefix-table count
`c < K + 1` (via `Σ^B_i`-MAX applied to the base case `B.maxCount 0`). -/
def vi_succ_proves_maxPrefix (B : BatchLayout) (hV : B.Valid)
    {i : Nat} (hi : 1 ≤ i) (hψ : IsPiB (i - 1) B.ψ = true)
    (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 (i + 1)) Γ₀ = true) :
    ViProof (i + 1) L Γ₀ [B.maxPrefix] := by
  obtain ⟨hkc, hjc, hcc', hc'b, hbp, hpj1, hj1u1', hu1v', hnk, hkj, hposc, hnegc⟩ := B.var_order
  have hmax1 : max 1 (i + 1) = i + 1 := Nat.max_eq_right (by omega)
  have hMC : ∀ c, IsSigmaB i (B.maxCount c) = true := B.maxCount_isSigmaB hi hψ
  have hMP_rank : IsSigmaOrPiB (max 1 (i + 1)) B.maxPrefix = true := by
    rw [hmax1]
    simp only [IsSigmaOrPiB, maxPrefix, isSigmaB_succ_bEx, isSigmaB_succ_and, isSigmaB_succ_bAll,
      isSigmaB_succ_imp, isPiB_succ_bAll, isPiB_s0, isSigmaB_neg, isPiB_neg, isPiB_substNum,
      isSigmaB_substNum, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true]
    exact Or.inl ⟨isSigmaB_mono (Nat.le_succ i) _ (hMC _), isSigmaB_to_isPiB_succ (hMC _)⟩
  have hcne : B.cVar ≠ B.c'Var := by omega
  have hck : numHasNumVar B.cVar (.add B.K .one) = false := by
    simp [numHasNumVar, K, show B.kVar ≠ B.cVar by omega]
  have hMaxWit := vi_succ_proves_sigmaB_i_max (L := L) Γ₀ [] hΓ₀ rfl
    B.cVar B.c'Var (.add B.K .one) (B.maxCount (.var B.cVar)) (hMC _) hcne
    B.maxCount_soHasFreeNum_c' hck
  have hZeroEx : ViProof (i + 1) L Γ₀ [.bEx B.cVar (.add B.K .one) (B.maxCount (.var B.cVar))] :=
    viBExIntro B.cVar (.add B.K .one) .zero _
      (viArithValid [.lt .zero (.add B.K .one)]
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
        (fun ρ L' => ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen]⟩)
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self))
      (viCut1 (B.maxCount .zero)
        (by rw [hmax1]; simp only [IsSigmaOrPiB, isSigmaB_mono (Nat.le_succ i) _ (hMC _), Bool.true_or])
        (B.vi_succ_proves_maxCount_zero hV L Γ₀ hΓ₀)
        (B.maxCount_substNum_pair L Γ₀ hi hψ .zero
          (by dsimp only [NumTerm.maxVar]; omega) (fun _ => rfl)).2)
  exact viCut1 (.bEx B.cVar (.add B.K .one) (B.maxCount (.var B.cVar)))
    (by
      rw [hmax1]
      simp only [IsSigmaOrPiB, isSigmaB_succ_bEx, isSigmaB_mono (Nat.le_succ i) _ (hMC _),
        Bool.true_or])
    hZeroEx hMaxWit

end BatchLayout







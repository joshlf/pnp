/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.DvorakKoucky21CardModelCore
import PNP.CF91A5CommutatorAndSafeStorageCore
import PNP.FMP82FullBasisFormulaCore
import PNP.SavickySielingRestrictedBPModelCore
/-!
# Dvořák–Koucký (STACS 2021): Conditional Swap, Barrington's Theorem, and `5-PBP ⊆ SP`
Formalizes Theorems 1, 4, and 6 of Pavel Dvořák and Michal Koucký, *"Barrington Plays Cards:
The Complexity of Card-Based Protocols"*, *STACS 2021*, LIPIcs Vol. 187, Art. 26, pp. 26:1–26:17
(`doi:10.4230/LIPIcs.STACS.2021.26`, `arXiv:2010.08445v1`): arbitrary-length conditional swap
(`condSwapSubProto L`) with `[DK21-E1]` refutation, complexity classes & `DetBP`/`B2Form` anchor
bridges, inline Barrington (`PB = NC¹ = 5-PBP`), reusable `StageOK` combinators, and 15-card
`5-PBP ⊆ SP` simulation.
-/
set_option autoImplicit false
namespace PNP.DvorakKoucky21BarringtonSimTheorem
open PNP.DvorakKoucky21CardModelCore PNP.CF91A5CommutatorAndSafeStorageCore
open PNP.FMP82FullBasisFormulaCore PNP.SavickySielingRestrictedBPModelCore
/-! ## Section 1: Theorem 4 (Arbitrary-Length Conditional Swap) and `[DK21-E1]` -/
/-- Initial `(2 * L + 4)`-slot local state for **Theorem 4**: `♣ γ α̃ ♣ δ β̃`. -/
def condSwapInit (L : ℕ) (b : Bool) (α β : Fin L → Fin 2) : TableState 2 0 (2 * L + 4) :=
  ⟨Fin.elim0, fun i =>
    if h0 : i.val = 0 then faceUpSlot clubSuit
    else if h1 : i.val = 1 then faceDownSlot (bitSuit b)
    else if hα : i.val < L + 2 then faceDownSlot (α ⟨i.val - 2, by omega⟩)
    else if h2 : i.val = L + 2 then faceUpSlot clubSuit
    else if h3 : i.val = L + 3 then faceDownSlot (bitSuit (!b))
    else faceDownSlot (β ⟨i.val - (L + 4), by have := i.isLt; omega⟩)⟩
/-- Expected final `(2 * L + 4)`-slot local state of **Theorem 4**:
`♣ ♣ (if b then β̃ else α̃) ♣ ♡ (if b then α̃ else β̃)`. -/
def condSwapFinal (L : ℕ) (b : Bool) (α β : Fin L → Fin 2) : TableState 2 0 (2 * L + 4) :=
  ⟨Fin.elim0, fun i =>
    if h0 : i.val = 0 then faceUpSlot clubSuit
    else if h1 : i.val = 1 then faceUpSlot clubSuit
    else if hα : i.val < L + 2 then faceDownSlot ((if b then β else α) ⟨i.val - 2, by omega⟩)
    else if h2 : i.val = L + 2 then faceUpSlot clubSuit
    else if h3 : i.val = L + 3 then faceUpSlot heartSuit
    else faceDownSlot ((if b then α else β) ⟨i.val - (L + 4), by have := i.isLt; omega⟩)⟩
/-- Half-ring shift `j ↦ (j + L + 2) mod (2L + 4)`. -/
def halfShiftPerm (L : ℕ) : Equiv.Perm (Fin (2 * L + 4)) := cyclicShiftPerm (2 * L + 4) ⟨L + 2, by omega⟩
private theorem halfShiftPerm_inv_val (L : ℕ) (i : Fin (2 * L + 4)) :
    (halfShiftPerm L)⁻¹ i = ⟨if i.val < L + 2 then i.val + (L + 2) else i.val - (L + 2), by
      have := i.isLt; split_ifs <;> omega⟩ := by
  ext; simp only [halfShiftPerm, cyclicShiftPerm, FinDist.finAddPerm, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk]
  have := i.isLt; rw [show 2 * L + 4 - (L + 2) = L + 2 by omega]; split_ifs
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + (L + 2) = (i.val - (L + 2)) + (2 * L + 4) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
/-- **Half-Ring Involution Symmetry:** rotating `condSwapInit L b α β` by `L + 2` yields
`condSwapInit L (!b) β α`. -/
theorem condSwapInit_halfShift (L : ℕ) (b : Bool) (α β : Fin L → Fin 2) :
    (condSwapInit L b α β).permWork (halfShiftPerm L) = condSwapInit L (!b) β α := by
  refine TableState.ext (funext fun i => Fin.elim0 i) (funext fun i => ?_)
  have := i.isLt; simp only [TableState.permWork, halfShiftPerm_inv_val, condSwapInit]
  by_cases h0 : i.val = 0; · simp [h0]
  by_cases h1 : i.val = 1; · simp [h1, show 1 + (L + 2) = L + 3 by omega]
  by_cases hlt : i.val < L + 2
  · simp only [hlt, h0, h1, ↓reduceIte, ↓reduceDIte, show i.val + (L + 2) ≠ 0 by omega,
      show i.val + (L + 2) ≠ 1 by omega, show ¬(i.val + (L + 2) < L + 2) by omega,
      show i.val + (L + 2) ≠ L + 2 by omega, show i.val + (L + 2) ≠ L + 3 by omega]
    congr 3; omega
  by_cases h2 : i.val = L + 2; · simp [h2]
  by_cases h3 : i.val = L + 3
  · simp [h3, show ¬(L + 3 < L + 2) by omega, show L + 3 - (L + 2) = 1 by omega]
  simp only [hlt, h0, h1, h2, h3, ↓reduceIte, ↓reduceDIte, show i.val - (L + 2) ≠ 0 by omega,
    show i.val - (L + 2) ≠ 1 by omega, show i.val - (L + 2) < L + 2 by omega]; congr 3
private theorem find?_finRange_unique {M : ℕ} (P : Fin M → Bool) (target : Fin M)
    (h : ∀ j : Fin M, P j = true ↔ j = target) : (List.finRange M).find? P = some target := by
  cases hf : (List.finRange M).find? P with
  | none => exact absurd ((h target).mpr rfl) (List.find?_eq_none.mp hf target (List.mem_finRange _))
  | some j => exact congrArg some ((h j).mp (List.find?_some hf))
private theorem find?_finRange_least {M : ℕ} (P : Fin M → Bool) (target : Fin M)
    (hmin : ∀ j : Fin M, j.val < target.val → P j = false) (hok : P target = true) :
    (List.finRange M).find? P = some target := by
  cases hf : (List.finRange M).find? P with
  | none => exact absurd hok (List.find?_eq_none.mp hf target (List.mem_finRange _))
  | some u =>
    have hu := List.find?_some hf
    have hnotlt : ¬ u.val < target.val := fun hlt => by rw [hmin u hlt] at hu; cases hu
    have hle : u.val ≤ target.val := by
      by_contra hgt; rcases List.find?_eq_some_iff_getElem.mp hf with ⟨_, i, _, heq, hbef⟩
      have hi : i = u.val := by simpa [List.getElem_finRange] using congrArg Fin.val heq
      have hbt := hbef target.val (by omega)
      rw [show (List.finRange M)[target.val]'(by simp) = target from Fin.ext (by simp), hok] at hbt; simp at hbt
    exact congrArg some (Fin.ext (by omega))
/-- First ring position showing `faceUp ♣`. -/
def firstFaceUpClub (L : ℕ) (vis : VisState 2 0 (2 * L + 4)) : Fin (2 * L + 4) :=
  match (List.finRange (2 * L + 4)).find? (fun i => decide (vis.workVis i = .faceUp clubSuit)) with
  | some i => i | none => ⟨0, by omega⟩
/-- Second marker `♣` opposite a `faceUp ♣` whose cyclic successor is still `faceDown`. -/
def secondFaceUpClub (L : ℕ) (vis : VisState 2 0 (2 * L + 4)) : Fin (2 * L + 4) :=
  match (List.finRange (2 * L + 4)).find? (fun i =>
      decide (vis.workVis i = .faceUp clubSuit ∧ vis.workVis (halfShiftPerm L i) = .faceUp clubSuit ∧
        vis.workVis ⟨(i.val + 1) % (2 * L + 4), Nat.mod_lt _ (by omega)⟩ = .faceDown)) with
  | some i => i | none => ⟨0, by omega⟩
/-- Unique ring position `pos` where `pos` and `(pos + 1) % M` both show `faceUp ♣`. -/
def findClubClub (L : ℕ) (vis : VisState 2 0 (2 * L + 4)) : Fin (2 * L + 4) :=
  match (List.finRange (2 * L + 4)).find? (fun i => decide (vis.workVis i = .faceUp clubSuit ∧
      vis.workVis ⟨(i.val + 1) % (2 * L + 4), Nat.mod_lt _ (by omega)⟩ = .faceUp clubSuit)) with
  | some i => i | none => ⟨0, by omega⟩
/-- 3-step deterministic reveal-and-rotate suffix of Theorem 4. -/
def condSwapRevealRot (L : ℕ) : SubProto 2 0 (2 * L + 4) where
  steps := 3
  action t vis := match t with
    | ⟨0, _⟩ => .turn .alice (.inr ⟨((firstFaceUpClub L vis).val + 1) % (2 * L + 4), Nat.mod_lt _ (by omega)⟩)
    | ⟨1, _⟩ => .turn .alice (.inr ⟨((secondFaceUpClub L vis).val + 1) % (2 * L + 4), Nat.mod_lt _ (by omega)⟩)
    | ⟨2, _⟩ => .shuffle .alice (detPermSpec (cyclicShiftPerm (2 * L + 4) (findClubClub L vis))⁻¹)
/-- **Theorem 4 (Arbitrary-Length Oblivious Conditional Swap Protocol):** 5-step oblivious protocol
swapping length-`L` (`L ≥ 1`) face-down sequences `α̃, β̃` controlled by 2-card bit `b`. -/
def condSwapSubProto (L : ℕ) : SubProto 2 0 (2 * L + 4) :=
  (doubleCyclicSubProto (by omega : 0 < 2 * L + 4) (Function.Embedding.refl _)).seq (condSwapRevealRot L)
/-- Shifted state after applying cyclic shift `r` to `condSwapInit L b α β`. -/
def condSwapShifted (L : ℕ) (b : Bool) (α β : Fin L → Fin 2) (r : Fin (2 * L + 4)) : TableState 2 0 (2 * L + 4) :=
  (condSwapInit L b α β).permWork (cyclicShiftPerm (2 * L + 4) r)
private theorem isDetSubProto_condSwapRevealRot (L : ℕ) : IsDetSubProto (condSwapRevealRot L) :=
  fun t _ _ _ h => by fin_cases t <;> cases h; rfl
private theorem cyclicShift_succ {M : ℕ} (hM : 0 < M) (r k : Fin M) :
    (⟨((cyclicShiftPerm M r k).val + 1) % M, Nat.mod_lt _ hM⟩ : Fin M) =
    cyclicShiftPerm M r ⟨(k.val + 1) % M, Nat.mod_lt _ hM⟩ := by
  ext; simp only [cyclicShiftPerm, FinDist.finAddPerm, Equiv.coe_fn_mk]
  exact (Nat.ModEq.add_right 1 (Nat.mod_modEq (k.val + r.val) M)).trans
    (by rw [show k.val + r.val + 1 = k.val + 1 + r.val by omega]
        exact (Nat.ModEq.add_right r.val (Nat.mod_modEq (k.val + 1) M)).symm)
private theorem halfShift_comm (L : ℕ) (r k : Fin (2 * L + 4)) :
    halfShiftPerm L (cyclicShiftPerm (2 * L + 4) r k) = cyclicShiftPerm (2 * L + 4) r (halfShiftPerm L k) := by
  have h : halfShiftPerm L * cyclicShiftPerm (2 * L + 4) r = cyclicShiftPerm (2 * L + 4) r * halfShiftPerm L := by
    unfold halfShiftPerm; rw [cyclicShiftPerm_mul, cyclicShiftPerm_mul]; congr 1; ext; simp [Nat.add_comm]
  exact congrArg (fun π => π k) h
private theorem condSwapShifted_halfShift (L : ℕ) (b : Bool) (α β : Fin L → Fin 2) (r : Fin (2 * L + 4)) :
    condSwapShifted L b α β r = condSwapShifted L (!b) β α (halfShiftPerm L r) := by
  unfold condSwapShifted
  rw [← condSwapInit_halfShift L b α β, TableState.permWork_mul, halfShiftPerm, cyclicShiftPerm_mul]
  congr 2; ext; simp only [cyclicShiftPerm, FinDist.finAddPerm, Equiv.coe_fn_mk]
  have h1 := Nat.ModEq.add_left (L + 2) (Nat.mod_modEq (r.val + (L + 2)) (2 * L + 4))
  have h3 : (r.val + (2 * L + 4)) % (2 * L + 4) = r.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  exact h3.symm.trans ((show (L + 2) + (r.val + (L + 2)) = r.val + (2 * L + 4) by omega) ▸ h1.symm)
private theorem halfShift_lt_of_ge (L : ℕ) (r : Fin (2 * L + 4)) (h : ¬ r.val < L + 2) :
    (halfShiftPerm L r).val < L + 2 := by
  have := r.isLt; dsimp only [halfShiftPerm, cyclicShiftPerm, FinDist.finAddPerm, Equiv.coe_fn_mk]
  rw [show r.val + (L + 2) = (r.val - (L + 2)) + (2 * L + 4) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]; omega
private theorem condSwap_turn_eq (L : ℕ) (b : Bool) (α β : Fin L → Fin 2) :
    ((condSwapInit L b α β).turnAt (.inr ⟨1, by omega⟩)).turnAt (.inr ⟨L + 3, by omega⟩) =
    (condSwapFinal L b α β).permWork (if b then halfShiftPerm L else 1) := by
  have h13 : (⟨1, by omega⟩ : Fin (2 * L + 4)) ≠ ⟨L + 3, by omega⟩ := fun h => by cases h
  have hF : ∀ u v : Fin L → Fin 2,
      ((condSwapInit L false u v).turnAt (.inr ⟨1, by omega⟩)).turnAt (.inr ⟨L + 3, by omega⟩) =
      condSwapFinal L false u v := fun u v => by
    refine TableState.ext (funext fun i => Fin.elim0 i) (funext fun i => ?_)
    simp only [TableState.turnAt, TableState.set, TableState.get, condSwapInit, condSwapFinal,
      Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : i = ⟨L + 3, by omega⟩
    · subst h3; simp only [h13.symm, ↓reduceIte]; split_ifs <;> first | contradiction | omega | rfl
    by_cases h1 : i = ⟨1, by omega⟩; · subst h1; simp [turnSlotVal, faceDownSlot, faceUpSlot, bitSuit]
    simp only [h1, h3, show i.val ≠ 1 from fun hv => h1 (Fin.ext hv),
      show i.val ≠ L + 3 from fun hv => h3 (Fin.ext hv), ↓reduceIte, ↓reduceDIte]
  cases b; · simpa using hF α β
  have hinit : condSwapInit L true α β = (condSwapInit L false β α).permWork (halfShiftPerm L) :=
    (condSwapInit_halfShift L false β α).symm
  have hh1 : halfShiftPerm L ⟨L + 3, by omega⟩ = ⟨1, by omega⟩ := by
    ext; simp only [halfShiftPerm, cyclicShiftPerm, FinDist.finAddPerm, Equiv.coe_fn_mk]
    rw [show L + 3 + (L + 2) = 1 + (2 * L + 4) by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  have hh3 : halfShiftPerm L ⟨1, by omega⟩ = ⟨L + 3, by omega⟩ := by
    ext; simp only [halfShiftPerm, cyclicShiftPerm, FinDist.finAddPerm, Equiv.coe_fn_mk]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hst1 := TableState.permWork_turnAt (condSwapInit L false β α) (halfShiftPerm L) ⟨L + 3, by omega⟩
  have hst2 := TableState.permWork_turnAt
    ((condSwapInit L false β α).turnAt (.inr ⟨L + 3, by omega⟩)) (halfShiftPerm L) ⟨1, by omega⟩
  rw [hh1] at hst1; rw [hh3] at hst2; simp only [↓reduceIte]; rw [hinit, hst1, hst2]
  have hcomm : ((condSwapInit L false β α).turnAt (.inr ⟨L + 3, by omega⟩)).turnAt (.inr ⟨1, by omega⟩) =
      ((condSwapInit L false β α).turnAt (.inr ⟨1, by omega⟩)).turnAt (.inr ⟨L + 3, by omega⟩) := by
    refine TableState.ext (funext fun i => Fin.elim0 i) (funext fun i => ?_)
    simp only [TableState.turnAt, TableState.set, TableState.get]
    by_cases hi1 : i = ⟨1, by omega⟩; · subst hi1; simp
    by_cases hi3 : i = ⟨L + 3, by omega⟩; · subst hi3; simp
    simp [hi3]; rfl
  rw [hcomm, hF β α]; rfl
private theorem condSwap_small_steps (L : ℕ) (hL : 1 ≤ L) (b : Bool) (α β : Fin L → Fin 2)
    (r : Fin (2 * L + 4)) (hr : r.val < L + 2) :
    let σ := cyclicShiftPerm (2 * L + 4) r; let s₀ := condSwapShifted L b α β r
    let s₁ := ((condSwapInit L b α β).turnAt (.inr ⟨1, by omega⟩)).permWork σ
    let s₂ := (((condSwapInit L b α β).turnAt (.inr ⟨1, by omega⟩)).turnAt (.inr ⟨L + 3, by omega⟩)).permWork σ
    detExecFrom (condSwapRevealRot L) 3 (Nat.le_refl _) s₀ = condSwapFinal L b α β ∧
    detTraceFrom (condSwapRevealRot L) 3 (Nat.le_refl _) s₀ = [s₁.vis, s₂.vis, (condSwapFinal L b α β).vis] := by
  intro σ s₀ s₁ s₂
  have hσ0 : σ ⟨0, by omega⟩ = r := by ext; simp [σ, cyclicShiftPerm, FinDist.finAddPerm, Nat.mod_eq_of_lt r.isLt]
  have hσL : σ ⟨L + 2, by omega⟩ = ⟨r.val + L + 2, by omega⟩ := by
    ext; simp only [σ, cyclicShiftPerm, FinDist.finAddPerm, Equiv.coe_fn_mk]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hpull : ∀ (st : TableState 2 0 (2 * L + 4)) x, (st.permWork σ).vis.workVis (σ x) = st.vis.workVis x :=
    fun _ _ => by simp [TableState.vis, TableState.permWork]
  have hsucc := cyclicShift_succ (by omega : 0 < 2 * L + 4) r
  have hp : firstFaceUpClub L s₀.vis = r := by
    have hclub : ∀ j, s₀.vis.workVis j = .faceUp clubSuit ↔ j = σ ⟨0, by omega⟩ ∨ j = σ ⟨L + 2, by omega⟩ := by
      intro j; set u := σ⁻¹ j; have hj : j = σ u := (Equiv.apply_symm_apply σ j).symm; rw [hj]
      change ((condSwapInit L b α β).permWork σ).vis.workVis (σ u) = _ ↔ _
      rw [hpull, σ.injective.eq_iff, σ.injective.eq_iff]; simp only [TableState.vis, condSwapInit]
      by_cases hu0 : u.val = 0; · have : u = ⟨0, by omega⟩ := Fin.ext hu0; simp [this, Slot.vis, faceUpSlot]
      by_cases huL : u.val = L + 2; · have : u = ⟨L + 2, by omega⟩ := Fin.ext huL; simp [this, Slot.vis, faceUpSlot]
      simp only [hu0, huL, show u ≠ ⟨0, by omega⟩ from fun h => hu0 (congrArg Fin.val h),
        show u ≠ ⟨L + 2, by omega⟩ from fun h => huL (congrArg Fin.val h), ↓reduceDIte, or_self, iff_false]
      split_ifs <;> simp [Slot.vis, faceDownSlot]
    unfold firstFaceUpClub
    exact congrArg (fun o => match o with | some i => i | none => ⟨0, by omega⟩)
      (find?_finRange_least (fun i => decide (s₀.vis.workVis i = .faceUp clubSuit)) r
        (fun j hj => by
          rw [decide_eq_false_iff_not, hclub j, hσ0, hσL]
          rintro (rfl | rfl) <;> ((try dsimp at hj); omega))
        (by rw [decide_eq_true_eq, hclub r, hσ0]; exact Or.inl rfl))
  have hs1 : detStep ((condSwapRevealRot L).action ⟨0, by dsimp [condSwapRevealRot]; decide⟩ s₀.vis) s₀ = s₁ := by
    have h0 := hsucc ⟨0, by omega⟩; rw [hσ0] at h0
    have hidx : (⟨((firstFaceUpClub L s₀.vis).val + 1) % (2 * L + 4), Nat.mod_lt _ (by omega)⟩ : Fin _) =
        σ ⟨1, by omega⟩ := (Fin.ext (by simp [hp])).trans
      (h0.trans (congrArg σ (Fin.ext (Nat.mod_eq_of_lt (by omega : 0 + 1 < 2 * L + 4)))))
    change s₀.turnAt (.inr _) = s₁; rw [hidx]; exact TableState.permWork_turnAt _ σ ⟨1, by omega⟩
  have hq : secondFaceUpClub L s₁.vis = ⟨r.val + L + 2, by omega⟩ := by
    unfold secondFaceUpClub; rw [find?_finRange_unique _ ⟨r.val + L + 2, by omega⟩]
    intro j; simp only [decide_eq_true_eq]; set u := σ⁻¹ j; have hj : j = σ u := (Equiv.apply_symm_apply σ j).symm
    rw [hj, halfShift_comm, hsucc u, ← hσL, hpull, hpull, hpull, σ.injective.eq_iff]; constructor
    · rintro ⟨hc, hopp, hnx⟩; by_contra hne; have hne_v : u.val ≠ L + 2 := fun hv => hne (Fin.ext hv)
      by_cases hu0 : u.val = 0
      · rw [show (⟨(u.val + 1) % (2 * L + 4), Nat.mod_lt _ (by omega)⟩ : Fin _) = ⟨1, by omega⟩ from
          Fin.ext (by simp [hu0, Nat.mod_eq_of_lt (by omega : 1 < 2 * L + 4)])] at hnx
        simp [TableState.vis, TableState.turnAt, TableState.set, TableState.get, condSwapInit,
          turnSlotVal, faceDownSlot, Slot.vis] at hnx
      by_cases hu1 : u.val = 1
      · rw [show halfShiftPerm L u = ⟨L + 3, by omega⟩ by
          ext; simp only [halfShiftPerm, cyclicShiftPerm, FinDist.finAddPerm, Equiv.coe_fn_mk, hu1]
          rw [Nat.mod_eq_of_lt (by omega)]; omega] at hopp
        simp only [TableState.vis, TableState.turnAt, TableState.set, TableState.get,
          (show (⟨L + 3, by omega⟩ : Fin (2 * L + 4)) ≠ ⟨1, by omega⟩ from fun h => by cases h),
          ↓reduceIte, condSwapInit] at hopp
        split_ifs at hopp <;> simp [Slot.vis, faceDownSlot, faceUpSlot] at hopp <;> omega
      simp only [TableState.vis, TableState.turnAt, TableState.set, TableState.get,
        (show u ≠ ⟨1, by omega⟩ from fun h => hu1 (congrArg Fin.val h)), ↓reduceIte, condSwapInit] at hc
      split_ifs at hc <;> simp [Slot.vis, faceDownSlot] at hc
    · intro hu; rw [hu, show halfShiftPerm L ⟨L + 2, by omega⟩ = ⟨0, by omega⟩ by
        ext; simp only [halfShiftPerm, cyclicShiftPerm, FinDist.finAddPerm, Equiv.coe_fn_mk]
        rw [show L + 2 + (L + 2) = 2 * L + 4 by omega, Nat.mod_self],
        show (⟨((L + 2) + 1) % (2 * L + 4), Nat.mod_lt _ (by omega)⟩ : Fin _) = ⟨L + 3, by omega⟩ from
          Fin.ext (Nat.mod_eq_of_lt (by omega))]
      simp only [TableState.vis, TableState.turnAt, TableState.set, TableState.get,
        (show (⟨L + 2, by omega⟩ : Fin (2 * L + 4)) ≠ ⟨1, by omega⟩ from fun h => by cases h),
        (show (⟨0, by omega⟩ : Fin (2 * L + 4)) ≠ ⟨1, by omega⟩ from fun h => by cases h),
        (show (⟨L + 3, by omega⟩ : Fin (2 * L + 4)) ≠ ⟨1, by omega⟩ from fun h => by cases h),
        ↓reduceIte, condSwapInit]
      refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> first | contradiction | rfl | omega)
  have hs2 : detStep ((condSwapRevealRot L).action ⟨1, by dsimp [condSwapRevealRot]; decide⟩ s₁.vis) s₁ = s₂ := by
    have hL' := hsucc ⟨L + 2, by omega⟩; rw [hσL] at hL'
    have hidx : (⟨((secondFaceUpClub L s₁.vis).val + 1) % (2 * L + 4), Nat.mod_lt _ (by omega)⟩ : Fin _) =
        σ ⟨L + 3, by omega⟩ := (Fin.ext (by simp [hq])).trans
      (hL'.trans (congrArg σ (Fin.ext (Nat.mod_eq_of_lt (by omega : L + 2 + 1 < 2 * L + 4)))))
    change s₁.turnAt (.inr _) = s₂; rw [hidx]; exact TableState.permWork_turnAt _ σ ⟨L + 3, by omega⟩
  have hfindCC : ∀ pos : Fin (2 * L + 4),
      findClubClub L ((condSwapFinal L b α β).permWork (cyclicShiftPerm (2 * L + 4) pos)).vis = pos := fun pos => by
    unfold findClubClub; rw [find?_finRange_unique _ pos]; intro j; simp only [decide_eq_true_eq]
    set u := (cyclicShiftPerm (2 * L + 4) pos)⁻¹ j
    have hj : j = cyclicShiftPerm (2 * L + 4) pos u := (Equiv.apply_symm_apply _ j).symm
    have hτ0 : cyclicShiftPerm (2 * L + 4) pos ⟨0, by omega⟩ = pos := by
      ext; simp [cyclicShiftPerm, FinDist.finAddPerm, Nat.mod_eq_of_lt pos.isLt]
    have hpullτ : ∀ x, ((condSwapFinal L b α β).permWork (cyclicShiftPerm (2 * L + 4) pos)).vis.workVis
        (cyclicShiftPerm (2 * L + 4) pos x) = (condSwapFinal L b α β).vis.workVis x :=
      fun _ => by simp [TableState.vis, TableState.permWork]
    rw [show (j = pos) ↔ u = ⟨0, by omega⟩ from
      ⟨fun h => (cyclicShiftPerm _ pos).injective (hj.symm.trans (h.trans hτ0.symm)), fun h => hj.trans (h ▸ hτ0)⟩,
      hj, cyclicShift_succ (by omega) pos u, hpullτ, hpullτ]; constructor
    · rintro ⟨hc0, hc1⟩; ext; dsimp only; by_contra hu0; simp only [TableState.vis, condSwapFinal] at hc0 hc1
      by_cases hu1 : u.val = 1
      · simp only [show (u.val + 1) % (2 * L + 4) = 2 by rw [hu1]; exact Nat.mod_eq_of_lt (by omega)] at hc1
        split_ifs at hc1 <;> simp [Slot.vis, faceDownSlot, faceUpSlot] at hc1 <;> omega
      by_cases huL : u.val = L + 2
      · simp only [show (u.val + 1) % (2 * L + 4) = L + 3 by rw [huL]; exact Nat.mod_eq_of_lt (by omega)] at hc1
        split_ifs at hc1 <;> simp [Slot.vis, faceDownSlot, faceUpSlot, heartSuit, clubSuit] at hc1 <;> omega
      split_ifs at hc0 <;> simp [Slot.vis, faceDownSlot, faceUpSlot] at hc0
    · intro hu; rw [hu]
      simp [TableState.vis, condSwapFinal, Nat.mod_eq_of_lt (by omega : 1 < 2 * L + 4), Slot.vis, faceUpSlot]
  have hs3 : detStep ((condSwapRevealRot L).action ⟨2, by dsimp [condSwapRevealRot]; decide⟩ s₂.vis) s₂ =
      condSwapFinal L b α β := by
    have hs2_eq : ∃ pos, s₂ = (condSwapFinal L b α β).permWork (cyclicShiftPerm (2 * L + 4) pos) := by
      dsimp only [s₂]; rw [condSwap_turn_eq]; cases b
      · exact ⟨r, by simp [σ]⟩
      · refine ⟨⟨r.val + (L + 2), by omega⟩, ?_⟩
        simp only [↓reduceIte, TableState.permWork_mul, halfShiftPerm]; rw [cyclicShiftPerm_mul]
        exact congrArg (TableState.permWork _) (congrArg (cyclicShiftPerm _) (Fin.ext (by
          dsimp [FinDist.finAddPerm]; rw [Nat.mod_eq_of_lt (by omega : L + 2 + r.val < 2 * L + 4)]; omega)))
    rcases hs2_eq with ⟨pos, hpos⟩; rw [hpos]
    change ((condSwapFinal L b α β).permWork (cyclicShiftPerm (2 * L + 4) pos)).permWork
      (cyclicShiftPerm (2 * L + 4) (findClubClub L _))⁻¹ = _
    rw [hfindCC pos, TableState.permWork_mul, inv_mul_cancel, TableState.permWork_one]
  let t0 : Fin (condSwapRevealRot L).steps := ⟨0, by dsimp [condSwapRevealRot]; decide⟩
  let t1 : Fin (condSwapRevealRot L).steps := ⟨1, by dsimp [condSwapRevealRot]; decide⟩
  let t2 : Fin (condSwapRevealRot L).steps := ⟨2, by dsimp [condSwapRevealRot]; decide⟩
  let step := fun t (s : TableState 2 0 (2 * L + 4)) => detStep ((condSwapRevealRot L).action t s.vis) s
  exact ⟨by change step t2 (step t1 (step t0 s₀)) = _; dsimp only [step]; rw [hs1, hs2, hs3],
    by change [(step t0 s₀).vis, (step t1 (step t0 s₀)).vis, (step t2 (step t1 (step t0 s₀))).vis] = _
       dsimp only [step]; rw [hs1, hs2, hs3]⟩
/-- **Theorem 4 (Correctness, ALL `L ≥ 1`).** -/
theorem theorem4_condSwap_correct (L : ℕ) (hL : 1 ≤ L) (b : Bool) (α β : Fin L → Fin 2)
    (st : TableState 2 0 (2 * L + 4))
    (h : ReachableAt (condSwapSubProto L) (condSwapInit L b α β) 5 st) : st = condSwapFinal L b α β := by
  obtain ⟨_, hshuf, hdet⟩ := (reachableAt_seq_suffix _ _ _ (Nat.le_refl _)).mp (show
    ReachableAt ((doubleCyclicSubProto (by omega : 0 < 2 * L + 4) _).seq (condSwapRevealRot L))
      (condSwapInit L b α β) (2 + 3) st from h)
  obtain ⟨r, rfl⟩ := reachableAt_doubleCyclic (by omega) _ _ _ hshuf
  rw [reachableAt_detExecFrom (condSwapRevealRot L) (isDetSubProto_condSwapRevealRot L)
    (Nat.le_refl _) hdet, liftPerm_refl]
  change detExecFrom (condSwapRevealRot L) 3 (Nat.le_refl _) (condSwapShifted L b α β r) = _
  by_cases hr : r.val < L + 2
  · exact (condSwap_small_steps L hL b α β r hr).1
  · rw [condSwapShifted_halfShift, (condSwap_small_steps L hL (!b) β α _ (halfShift_lt_of_ge L r hr)).1]
    refine TableState.ext (funext fun i => Fin.elim0 i) (funext fun i => by cases b <;> simp [condSwapFinal])
/-- **Theorem 4 (Exact `ℚ` Committed-Output Security, ALL `L ≥ 1`).** -/
theorem theorem4_condSwap_secure (L : ℕ) (hL : 1 ≤ L) (b₁ b₂ : Bool) (α₁ β₁ α₂ β₂ : Fin L → Fin 2) :
    FinDist.Equiv ((runSubProto (condSwapSubProto L) (condSwapInit L b₁ α₁ β₁)).map Prod.snd)
      ((runSubProto (condSwapSubProto L) (condSwapInit L b₂ α₂ β₂)).map Prod.snd) := by
  let M := 2 * L + 4; let z : Fin L → Fin 2 := fun _ => 0
  have hexp : ∀ b' α' β', FinDist.Equiv
      ((runSubProto (condSwapSubProto L) (condSwapInit L b' α' β')).map Prod.snd)
      ((FinDist.uniformFin M).bind fun r₁ => (FinDist.uniformFin M).bind fun r₂ =>
        let s₂ := condSwapShifted L b' α' β' (FinDist.finAddPerm M r₁ r₂)
        FinDist.pure ((condSwapShifted L b' α' β' r₁).vis :: s₂.vis ::
          detTraceFrom (condSwapRevealRot L) 3 (Nat.le_refl _) s₂)) := fun b' α' β' =>
    (runSubProto_doubleCyclic_expand (by omega) (Function.Embedding.refl _)
      (condSwapRevealRot L) (condSwapInit L b' α' β')).trans
      (FinDist.bind_congr_right _ fun _ _ => FinDist.bind_congr_right _ fun _ _ => by
        simp only [liftPerm_refl]
        exact FinDist.Equiv.pushforward _ (runSubProtoFrom_of_det _ (isDetSubProto_condSwapRevealRot L) 3
          (Nat.le_refl _) _))
  have hflip : ∀ α β,
      FinDist.Equiv ((runSubProto (condSwapSubProto L) (condSwapInit L true α β)).map Prod.snd)
        ((runSubProto (condSwapSubProto L) (condSwapInit L false β α)).map Prod.snd) := fun α β =>
    (hexp true α β).trans ((FinDist.bind_uniformFin_perm (halfShiftPerm L) _ _ fun r₁ =>
      FinDist.bind_congr_right _ fun r₂ _ => by
        have hs₂ : halfShiftPerm L (FinDist.finAddPerm M r₁ r₂.1) =
            FinDist.finAddPerm M (halfShiftPerm L r₁) r₂.1 := by
          ext; simp only [halfShiftPerm, cyclicShiftPerm, FinDist.finAddPerm, Equiv.coe_fn_mk]
          exact (Nat.ModEq.add_right (L + 2) (Nat.mod_modEq (r₂.1.val + r₁.val) M)).trans
            (by rw [show r₂.1.val + r₁.val + (L + 2) = r₂.1.val + (r₁.val + (L + 2)) by omega]
                exact (Nat.ModEq.add_left r₂.1.val (Nat.mod_modEq (r₁.val + (L + 2)) M)).symm)
        dsimp only; rw [condSwapShifted_halfShift L true α β r₁, condSwapShifted_halfShift L true α β _, hs₂]
        exact FinDist.Equiv.refl _).trans (hexp false β α).symm)
  have hsm : ∀ b' α β (r : Fin M), r.val < L + 2 →
      detTraceFrom (condSwapRevealRot L) 3 (Nat.le_refl _) (condSwapShifted L b' α β r) =
      detTraceFrom (condSwapRevealRot L) 3 (Nat.le_refl _) (condSwapShifted L b' z z r) := fun b' α β r hr => by
    rw [(condSwap_small_steps L hL b' α β r hr).2, (condSwap_small_steps L hL b' z z r hr).2]
    simp only [List.cons.injEq, and_true]; refine ⟨?_, ?_, ?_⟩ <;> (
      refine VisState.ext (funext fun i => Fin.elim0 i) (funext fun i => ?_)
      simp only [TableState.vis, TableState.permWork, TableState.turnAt, TableState.set,
        TableState.get, condSwapInit, condSwapFinal]; split_ifs <;> first | contradiction | rfl | omega)
  have htr : ∀ b' α β (r : Fin M),
      (condSwapShifted L b' α β r).vis = (condSwapShifted L b' z z r).vis ∧
      detTraceFrom (condSwapRevealRot L) 3 (Nat.le_refl _) (condSwapShifted L b' α β r) =
      detTraceFrom (condSwapRevealRot L) 3 (Nat.le_refl _) (condSwapShifted L b' z z r) := fun b' α β r =>
    ⟨VisState.ext (funext fun i => Fin.elim0 i) (funext fun i => by
      simp only [TableState.vis, condSwapShifted, TableState.permWork, condSwapInit]; split_ifs <;> rfl),
     if hr : r.val < L + 2 then hsm b' α β r hr
     else by rw [condSwapShifted_halfShift L b' α β r, condSwapShifted_halfShift L b' z z r]
             exact hsm (!b') β α (halfShiftPerm L r) (halfShift_lt_of_ge L r hr)⟩
  have hfalse : ∀ α β,
      FinDist.Equiv ((runSubProto (condSwapSubProto L) (condSwapInit L false α β)).map Prod.snd)
        ((runSubProto (condSwapSubProto L) (condSwapInit L false z z)).map Prod.snd) := fun α β =>
    (hexp false α β).trans ((FinDist.bind_congr_right (FinDist.uniformFin M) fun r₁ _ =>
      FinDist.bind_congr_right (FinDist.uniformFin M) fun r₂ _ => by
        dsimp only; rw [(htr false α β r₁.1).1, (htr false α β _).1, (htr false α β _).2]
        exact FinDist.Equiv.refl _).trans (hexp false z z).symm)
  have hbase : ∀ (b : Bool) α β, FinDist.Equiv ((runSubProto (condSwapSubProto L) (condSwapInit L b α β)).map Prod.snd)
      ((runSubProto (condSwapSubProto L) (condSwapInit L false z z)).map Prod.snd) := fun b α β => by
    cases b; exact hfalse α β; exact (hflip α β).trans (hfalse β α)
  exact (hbase b₁ α₁ β₁).trans (hbase b₂ α₂ β₂).symm
/-- **Theorem 4 (Active-Cheating Robustness).** -/
theorem theorem4_condSwap_active_robust (L : ℕ) (b : Bool) (α β : Fin L → Fin 2) (rAdv : Fin (2 * L + 4)) :
    FinDist.Equiv ((FinDist.uniformFin (2 * L + 4)).bind fun rHonest =>
        let s₂ := condSwapShifted L b α β (FinDist.finAddPerm (2 * L + 4) rAdv rHonest)
        ((runSubProto (condSwapRevealRot L) s₂).map Prod.snd).map (fun tr => s₂.vis :: tr))
      ((FinDist.uniformFin (2 * L + 4)).bind fun rNet =>
        let s₂ := condSwapShifted L b α β rNet
        ((runSubProto (condSwapRevealRot L) s₂).map Prod.snd).map (fun tr => s₂.vis :: tr)) :=
  FinDist.bind_uniformFin_perm (FinDist.finAddPerm (2 * L + 4) rAdv) _ _ (fun _ => FinDist.Equiv.refl _)
/-- **Negative Control (`[DK21-E1]`):** Rotating `b = 1, L = 1, α = ♡, β = ♣` to `♣♣` first yields
`♣♣ β̃ ♣♡ α̃`, refuting the paper's displayed unswapped Step 3 diagram. -/
theorem dk21_e1_swap_diagram_refutation :
    let α : Fin 1 → Fin 2 := fun _ => heartSuit; let β : Fin 1 → Fin 2 := fun _ => clubSuit
    (condSwapFinal 1 true α β).work 2 = faceDownSlot clubSuit ∧
    (condSwapFinal 1 true α β).work 5 = faceDownSlot heartSuit ∧
    (condSwapFinal 1 false α β).work 2 = faceDownSlot heartSuit ∧
    (condSwapFinal 1 true α β).work 2 ≠ (condSwapFinal 1 false α β).work 2 := by decide
/-! ## Section 2: Complexity Classes (`LayeredBP`, `5-PBP`, `NC¹`, `s-SP`) & Anchor Bridges -/
/-- Boolean function family `f_n : {0, 1}^n → {0, 1}`. -/
abbrev BoolLang := ∀ n : ℕ, (Fin n → Bool) → Bool
/-- Predicate stating a protocol's output rule depends solely on its workspace slots. -/
def WorkOutputOnly {c inSlots workSlots : ℕ} (proto : ObliviousProtocol c inSlots workSlots) : Prop :=
  ∀ s₁ s₂ : TableState c inSlots workSlots, s₁.work = s₂.work → proto.outputOf s₁ = proto.outputOf s₂
/-- Embeds the 2-suit encoding `encodeInput2Card` into a `c`-suit deck (`c ≥ 2`). -/
def encodeInput2CardC {c m : ℕ} (hc : 2 ≤ c) (x : Fin m → Bool) : Fin (2 * m) → Slot c :=
  fun i => (encodeInput2Card x i).map (fun cd => ⟨⟨cd.suit.val, by omega⟩, cd.faceUp⟩)
/-- For `c = 2`, `encodeInput2CardC` equals `encodeInput2Card` identically. -/
theorem encodeInput2CardC_two {m : ℕ} (x : Fin m → Bool) :
    encodeInput2CardC (le_refl 2) x = encodeInput2Card x := by
  funext i; cases h : encodeInput2Card x i with
  | none => simp [encodeInput2CardC, h] | some cd => cases cd; simp [encodeInput2CardC, h]
/-- Complexity class `s-SP`: read-only committed-secure oblivious card protocols using `s n`
auxiliary cards (`2 * s n` workspace slots), constant suits `c ≥ 2`, polynomial length, and
input-schedule obliviousness (`[DK21-E2]`). -/
def InCardSP (s : ℕ → ℕ) (L : BoolLang) : Prop :=
  ∃ c : ℕ, ∃ hc : 2 ≤ c, ∃ (proto : ∀ n, ObliviousProtocol c (2 * n) (2 * s n)),
    PolyBounded (fun n => (proto n).steps) ∧ (∀ n, Computes (proto n) (encodeInput2CardC hc) (L n)) ∧
    (∀ n, CommittedSecure (proto n) (encodeInput2CardC hc)) ∧
    (∀ n, IsReadOnly (proto n) (encodeInput2CardC hc)) ∧
    (∀ n, InputScheduleOblivious (proto n) (encodeInput2CardC hc)) ∧ (∀ n, WorkOutputOnly (proto n))
/-- Constant-auxiliary-card class `SP = ⋃_{s : ℕ} s-SP`. -/
def InCardSPConst (L : BoolLang) : Prop := ∃ s : ℕ, InCardSP (fun _ => s) L
/-- Two-party 2-card encoding agrees with `encodeInput2Card (pairInput x y)`. -/
theorem encodeTwoParty2Card_eq_encodeInput2Card {n : ℕ} (x y : Fin n → Bool) (i : Fin (4 * n)) :
    encodeTwoParty2Card x y i = encodeInput2Card (pairInput x y) (Fin.cast (by omega) i) := by
  simp [encodeTwoParty2Card, encodeInput2Card]
/-- Layered deterministic branching program of width `w` and length `len` over `n` Boolean inputs. -/
structure LayeredBP (n w : ℕ) where
  -- Length, queried variable, transitions on 0/1, start state, and acceptance predicate.
  len : ℕ
  var : Fin len → Fin n
  edge0 : Fin len → Fin w → Fin w
  edge1 : Fin len → Fin w → Fin w
  start : Fin w
  accept : Fin w → Bool
namespace LayeredBP
/-- Evaluates `B` starting from layer `lo` for `span` transitions starting at state `u`. -/
def evalRange {n w : ℕ} (B : LayeredBP n w) :
    (lo span : ℕ) → lo + span ≤ B.len → Fin w → (Fin n → Bool) → Fin w
  | _, 0, _, u, _ => u
  | lo, span + 1, h, u, x =>
    let idx : Fin B.len := ⟨lo, by omega⟩
    evalRange B (lo + 1) span (by omega) (if x (B.var idx) then B.edge1 idx u else B.edge0 idx u) x
/-- Splitting law for `LayeredBP.evalRange`. -/
theorem evalRange_add {n w : ℕ} (B : LayeredBP n w) (lo a b : ℕ) (h : lo + (a + b) ≤ B.len)
    (u : Fin w) (x : Fin n → Bool) :
    B.evalRange lo (a + b) h u x = B.evalRange (lo + a) b (by omega) (B.evalRange lo a (by omega) u x) x := by
  induction a generalizing lo u with
  | zero => simp [evalRange]
  | succ a ih =>
    have hc : ∀ k₁ k₂ (hk₁ : lo + k₁ ≤ B.len) (hk₂ : lo + k₂ ≤ B.len), k₁ = k₂ →
        B.evalRange lo k₁ hk₁ u x = B.evalRange lo k₂ hk₂ u x := fun _ _ _ _ e => by subst e; rfl
    rw [hc (a + 1 + b) (a + b + 1) h (by omega) (by omega)]; simp only [evalRange]; rw [ih (lo + 1) (by omega)]
    have hc2 : ∀ l₁ l₂ (hl₁ : l₁ + b ≤ B.len) (hl₂ : l₂ + b ≤ B.len) s, l₁ = l₂ →
        B.evalRange l₁ b hl₁ s x = B.evalRange l₂ b hl₂ s x := fun _ _ _ _ _ e => by subst e; rfl
    exact hc2 (lo + 1 + a) (lo + (a + 1)) _ _ _ (by omega)
/-- Evaluates a `LayeredBP` on assignment `x`. -/
def eval {n w : ℕ} (B : LayeredBP n w) (x : Fin n → Bool) : Bool := B.accept (B.evalRange 0 B.len (by omega) B.start x)
/-- Anchor bridge translating `LayeredBP n w` (`w > 0`) into `SavickySielingRestrictedBPModelCore.DetBP n`. -/
def toDetBP {n w : ℕ} (B : LayeredBP n w) (hw : 0 < w) : DetBP n where
  nodes := (List.finRange ((B.len + 1) * w)).map fun idx =>
    let layer := idx.val / w; let st : Fin w := ⟨idx.val % w, Nat.mod_lt _ hw⟩
    if hlt : layer < B.len then
      .branch (B.var ⟨layer, hlt⟩) ((layer + 1) * w + (B.edge0 ⟨layer, hlt⟩ st).val)
        ((layer + 1) * w + (B.edge1 ⟨layer, hlt⟩ st).val)
    else .sink (B.accept st)
  start := B.start.val
  start_lt := by
    simp only [List.length_map, List.length_finRange]
    exact lt_of_lt_of_le B.start.isLt (by simpa using Nat.mul_le_mul_right w (by omega : 1 ≤ B.len + 1))
  children_lt u hu v lo hi hnd := by
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast] at hu hnd ⊢
    split_ifs at hnd with hlt; cases hnd
    have hm : (u / w + 2) * w ≤ (B.len + 1) * w := Nat.mul_le_mul_right w (by omega)
    have h0 := (B.edge0 ⟨u / w, hlt⟩ ⟨u % w, Nat.mod_lt _ hw⟩).isLt
    have h1 := (B.edge1 ⟨u / w, hlt⟩ ⟨u % w, Nat.mod_lt _ hw⟩).isLt; exact ⟨by nlinarith, by nlinarith⟩
  rank u := u / w
  rank_lt u hu v lo hi hnd := by
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast] at hu hnd
    split_ifs at hnd with hlt; cases hnd
    have hdiv : ∀ s : Fin w, ((u / w + 1) * w + s.val) / w = u / w + 1 := fun s => by
      rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
    rw [hdiv, hdiv]; exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
/-- Exact node-count preservation of the `DetBP` bridge: `(B.toDetBP hw).size = (B.len + 1) * w`. -/
theorem toDetBP_size {n w : ℕ} (B : LayeredBP n w) (hw : 0 < w) : (B.toDetBP hw).size = (B.len + 1) * w := by
  simp [DetBP.size, toDetBP]
/-- Exact semantic equivalence of the `DetBP` bridge: `(B.toDetBP hw).eval x = B.eval x`. -/
theorem toDetBP_eval {n w : ℕ} (B : LayeredBP n w) (hw : 0 < w) (x : Fin n → Bool) :
    (B.toDetBP hw).eval x = B.eval x := by
  have hdm : ∀ (lo : ℕ) (u : Fin w), (lo * w + u.val) / w = lo ∧ (lo * w + u.val) % w = u.val := fun lo u =>
    ⟨by rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt u.isLt, Nat.add_zero],
     by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]⟩
  have hbd : ∀ (lo : ℕ) (u : Fin w), lo ≤ B.len → lo * w + u.val < (B.toDetBP hw).nodes.length := fun lo u _ => by
    simp only [toDetBP, List.length_map, List.length_finRange]
    have hm : (lo + 1) * w ≤ (B.len + 1) * w := Nat.mul_le_mul_right w (by omega); linarith [Nat.add_mul lo 1 w, u.isLt]
  have hrec : ∀ (span lo : ℕ) (hle : lo + span = B.len) (u : Fin w),
      (B.toDetBP hw).evalFrom x (lo * w + u.val) (hbd lo u (by omega)) =
      B.accept (B.evalRange lo span (by omega) u x) := fun span => by
    induction span with
    | zero => intro lo hle u; exact (DetBP.evalFrom_sink _ x _ (show (B.toDetBP hw).nodes[lo * w + u.val]'(hbd lo u
        (by omega)) = .sink (B.accept u) by
          simp [toDetBP, (hdm lo u).1, (hdm lo u).2, show ¬(lo < B.len) by omega])).trans rfl
    | succ span ih =>
      intro lo hle u; have hlt : lo < B.len := by omega
      rw [DetBP.evalFrom_branch _ x _ (show (B.toDetBP hw).nodes[lo * w + u.val]'(hbd lo u (by omega)) =
        .branch (B.var ⟨lo, hlt⟩) ((lo + 1) * w + (B.edge0 ⟨lo, hlt⟩ u).val)
          ((lo + 1) * w + (B.edge1 ⟨lo, hlt⟩ u).val) by simp [toDetBP, (hdm lo u).1, (hdm lo u).2, hlt])]
      simp only [evalRange]; cases x (B.var ⟨lo, hlt⟩) <;> exact ih (lo + 1) (by omega) _
  simpa [DetBP.eval, toDetBP, eval] using hrec B.len 0 (by omega) B.start
end LayeredBP
/-- Class `PB`: bounded-width polynomial-length branching programs. -/
def InPB (L : BoolLang) : Prop :=
  ∃ w : ℕ, 0 < w ∧ ∃ (B : ∀ n, LayeredBP n w), PolyBounded (fun n => (B n).len) ∧ ∀ n x, (B n).eval x = L n x
/-- Class `BP-size(poly)`: polynomial-size (polynomial-width, polynomial-length) branching programs. -/
def InBPSizePoly (L : BoolLang) : Prop :=
  ∃ (w : ℕ → ℕ) (B : ∀ n, LayeredBP n (w n)),
    (∀ n, 0 < w n) ∧ PolyBounded w ∧ PolyBounded (fun n => (B n).len) ∧ ∀ n x, (B n).eval x = L n x
/-- Width-`w` permutation branching program (Section 2.2 / Definition 5). -/
structure RestrictedPBP (n w : ℕ) where
  -- Length, queried variable, 0/1 permutations, initial state, and acceptance predicate.
  len : ℕ
  var : Fin len → Fin n
  perm0 : Fin len → Equiv.Perm (Fin w)
  perm1 : Fin len → Equiv.Perm (Fin w)
  start : Fin w
  accept : Fin w → Bool
/-- Converts a `RestrictedPBP` into a `LayeredBP` of the same width and length. -/
def RestrictedPBP.toLayeredBP {n w : ℕ} (P : RestrictedPBP n w) : LayeredBP n w :=
  ⟨P.len, P.var, fun i s => P.perm0 i s, fun i s => P.perm1 i s, P.start, P.accept⟩
/-- Evaluates a `RestrictedPBP` on assignment `x`. -/
def RestrictedPBP.eval {n w : ℕ} (P : RestrictedPBP n w) (x : Fin n → Bool) : Bool := P.toLayeredBP.eval x
/-- Restricted normalization condition (Definition 5): `perm0 = 1` and `start = 0`. -/
def RestrictedPBP.IsNormalized {n w : ℕ} [OfNat (Fin w) 0] (P : RestrictedPBP n w) : Prop :=
  (∀ i, P.perm0 i = 1) ∧ P.start = 0
/-- Class `5-PBP`: polynomial-length normalized width-5 permutation branching programs. -/
def In5PBP (L : BoolLang) : Prop :=
  ∃ (P : ∀ n, RestrictedPBP n 5), PolyBounded (fun n => (P n).len) ∧
    (∀ n, (P n).IsNormalized) ∧ ∀ n x, (P n).eval x = L n x
/-- Fan-in-2 Boolean formula over `{const, var, not, and, or}`. -/
inductive NC1Formula (n : ℕ) where
  | const (b : Bool) | var (i : Fin n) | not (φ : NC1Formula n)
  | and (φ ψ : NC1Formula n) | or (φ ψ : NC1Formula n)
namespace NC1Formula
/-- Evaluates an `NC1Formula` on assignment `x`. -/
def eval {n : ℕ} : NC1Formula n → (Fin n → Bool) → Bool
  | .const b, _ => b | .var i, x => x i | .not φ, x => !(eval φ x)
  | .and φ ψ, x => eval φ x && eval ψ x | .or φ ψ, x => eval φ x || eval ψ x
/-- Depth of an `NC1Formula` (counting binary gates; `not` has `0` extra depth). -/
def depth {n : ℕ} : NC1Formula n → ℕ
  | .const _ => 0 | .var _ => 0 | .not φ => depth φ
  | .and φ ψ => max (depth φ) (depth ψ) + 1 | .or φ ψ => max (depth φ) (depth ψ) + 1
/-- Anchor bridge translating `NC1Formula n` into `FMP82FullBasisFormulaCore.B2Form n`. -/
def toB2Form {n : ℕ} : NC1Formula n → B2Form n
  | .const b => .const b | .var i => .var i | .not φ => .gate (fun a _ => !a) (toB2Form φ) (.const false)
  | .and φ ψ => .gate Bool.and (toB2Form φ) (toB2Form ψ) | .or φ ψ => .gate Bool.or (toB2Form φ) (toB2Form ψ)
/-- Exact semantic preservation of the `B2Form` bridge. -/
theorem toB2Form_eval {n : ℕ} (φ : NC1Formula n) (x : Fin n → Bool) : φ.toB2Form.eval x = φ.eval x := by
  induction φ with
  | const _ => rfl | var _ => rfl | not _ ih => simp [toB2Form, B2Form.eval, eval, ih]
  | and _ _ ih₁ ih₂ => simp [toB2Form, B2Form.eval, eval, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [toB2Form, B2Form.eval, eval, ih₁, ih₂]
end NC1Formula
/-- Class `NC¹`: Boolean function families computable by `O(log (n + 2))`-depth fan-in-2 formulas. -/
def InNC1 (L : BoolLang) : Prop :=
  ∃ c : ℕ, ∃ (φ : ∀ n, NC1Formula n), (∀ n, (φ n).depth ≤ c * Nat.clog 2 (n + 2)) ∧ ∀ n x, (φ n).eval x = L n x
/-! ## Section 3: Theorem 1 — Inline Barrington's Theorem (`PB ⊆ NC¹ ⊆ 5-PBP`) -/
private theorem clog_half_le (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ Nat.clog 2 m ∧ Nat.clog 2 (m / 2) ≤ Nat.clog 2 m - 1 ∧ Nat.clog 2 (m - m / 2) ≤ Nat.clog 2 m - 1 := by
  have hk : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
  have hpow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have hpow2 : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  exact ⟨hk, (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega),
         (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)⟩
/-- Balanced binary tree disjunction of a list of formulas. -/
def bigOrForm {n : ℕ} (l : List (NC1Formula n)) : NC1Formula n :=
  if h0 : l.length = 0 then .const false else if h1 : l.length = 1 then l[0]'(by omega)
  else .or (bigOrForm (l.take (l.length / 2))) (bigOrForm (l.drop (l.length / 2)))
termination_by l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega
private theorem bigOrForm_eval {n : ℕ} (l : List (NC1Formula n)) (x : Fin n → Bool) :
    (bigOrForm l).eval x = l.any (fun φ => φ.eval x) := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    subst hlen; unfold bigOrForm
    by_cases h0 : l.length = 0; · cases l with | nil => rfl | cons _ _ => simp at h0
    by_cases h1 : l.length = 1
    · cases l with | nil => simp at h1 | cons a t => cases t with | nil => simp | cons _ _ => simp at h1
    simp only [h0, h1, ↓reduceDIte, NC1Formula.eval]
    rw [ih _ (by simp only [List.length_take]; omega) _ rfl,
        ih _ (by simp only [List.length_drop]; omega) _ rfl, ← List.any_append, List.take_append_drop]
private theorem bigOrForm_depth {n : ℕ} (l : List (NC1Formula n)) (d : ℕ)
    (hd : ∀ φ ∈ l, φ.depth ≤ d) : (bigOrForm l).depth ≤ d + Nat.clog 2 l.length := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    subst hlen; unfold bigOrForm
    by_cases h0 : l.length = 0; · simp [h0, NC1Formula.depth]
    by_cases h1 : l.length = 1
    · simp only [h1, ↓reduceDIte]; exact le_trans (hd _ (List.getElem_mem _)) (Nat.le_add_right _ _)
    simp only [h0, h1, ↓reduceDIte, NC1Formula.depth]
    have hd1 := ih (l.take (l.length / 2)).length (by simp only [List.length_take]; omega) _
      (fun φ hφ => hd φ (List.mem_of_mem_take hφ)) rfl
    have hd2 := ih (l.drop (l.length / 2)).length (by simp only [List.length_drop]; omega) _
      (fun φ hφ => hd φ (List.mem_of_mem_drop hφ)) rfl
    have ⟨hk, hc1, hc2⟩ := clog_half_le l.length (by omega)
    rw [List.length_take, Nat.min_eq_left (by omega)] at hd1; rw [List.length_drop] at hd2; omega
/-- Divide-and-conquer Boolean matrix reachability formula for `LayeredBP`. -/
def bpReachForm {n w : ℕ} (B : LayeredBP n w) (lo span : ℕ) (h : lo + span ≤ B.len) (u v : Fin w) : NC1Formula n :=
  if h0 : span = 0 then .const (decide (u = v))
  else if h1 : span = 1 then
    let idx : Fin B.len := ⟨lo, by omega⟩
    .or (.and (.not (.var (B.var idx))) (.const (decide (B.edge0 idx u = v))))
        (.and (.var (B.var idx)) (.const (decide (B.edge1 idx u = v))))
  else bigOrForm ((List.finRange w).map fun m =>
    .and (bpReachForm B lo (span / 2) (by omega) u m)
         (bpReachForm B (lo + span / 2) (span - span / 2) (by omega) m v))
termination_by span
private theorem bpReachForm_eval {n w : ℕ} (B : LayeredBP n w) (lo span : ℕ)
    (h : lo + span ≤ B.len) (u v : Fin w) (x : Fin n → Bool) :
    (bpReachForm B lo span h u v).eval x = decide (B.evalRange lo span h u x = v) := by
  induction span using Nat.strong_induction_on generalizing lo u v with
  | _ span ih =>
    unfold bpReachForm
    by_cases h0 : span = 0; · subst h0; simp only [↓reduceDIte, LayeredBP.evalRange, NC1Formula.eval]; rfl
    by_cases h1 : span = 1
    · subst h1; simp only [show ¬(1 = 0) by decide, ↓reduceDIte, NC1Formula.eval, LayeredBP.evalRange]
      rcases Bool.eq_false_or_eq_true (x (B.var ⟨lo, by omega⟩)) with hx | hx <;> simp [hx]
    simp only [h0, h1, ↓reduceDIte, bigOrForm_eval, List.any_map, Function.comp_def, NC1Formula.eval]
    have hrew : B.evalRange lo span h u x = B.evalRange (lo + span / 2) (span - span / 2) (by omega)
        (B.evalRange lo (span / 2) (by omega) u x) x := by
      have hc : ∀ k₁ k₂ (hk₁ : lo + k₁ ≤ B.len) (hk₂ : lo + k₂ ≤ B.len), k₁ = k₂ →
          B.evalRange lo k₁ hk₁ u x = B.evalRange lo k₂ hk₂ u x := fun _ _ _ _ e => by subst e; rfl
      rw [hc span (span / 2 + (span - span / 2)) h (by omega) (by omega)]
      exact B.evalRange_add lo (span / 2) (span - span / 2) (by omega) u x
    rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq, hrew]; constructor
    · rintro ⟨m, hm1, hm2⟩
      rw [ih (span / 2) (by omega) lo (by omega) u m, decide_eq_true_eq] at hm1
      rw [ih (span - span / 2) (by omega) (lo + span / 2) (by omega) m v, decide_eq_true_eq] at hm2; rw [hm1, hm2]
    · intro heq; refine ⟨B.evalRange lo (span / 2) (by omega) u x, ?_, ?_⟩
      · rw [ih (span / 2) (by omega) lo (by omega) u _, decide_eq_true_eq]
      · rw [ih (span - span / 2) (by omega) (lo + span / 2) (by omega) _ v, decide_eq_true_eq]; exact heq
private theorem bpReachForm_depth {n w : ℕ} (B : LayeredBP n w) (lo span : ℕ) (h : lo + span ≤ B.len) (u v : Fin w) :
    (bpReachForm B lo span h u v).depth ≤ (Nat.clog 2 w + 1) * Nat.clog 2 span + 2 := by
  induction span using Nat.strong_induction_on generalizing lo u v with
  | _ span ih =>
    unfold bpReachForm
    by_cases h0 : span = 0; · simp [h0, NC1Formula.depth]
    by_cases h1 : span = 1; · simp [h1, NC1Formula.depth]
    simp only [h0, h1, ↓reduceDIte]; have ⟨hk, hcl1, hcl2⟩ := clog_half_le span (by omega)
    have hbound := bigOrForm_depth ((List.finRange w).map fun m =>
      .and (bpReachForm B lo (span / 2) (by omega) u m)
           (bpReachForm B (lo + span / 2) (span - span / 2) (by omega) m v))
      ((Nat.clog 2 w + 1) * (Nat.clog 2 span - 1) + 3) (by
        intro φ hφ; rcases List.mem_map.mp hφ with ⟨m, _, rfl⟩; simp only [NC1Formula.depth]
        have d1 := ih (span / 2) (by omega) lo (by omega) u m
        have d2 := ih (span - span / 2) (by omega) (lo + span / 2) (by omega) m v
        have m1 := Nat.mul_le_mul_left (Nat.clog 2 w + 1) hcl1
        have m2 := Nat.mul_le_mul_left (Nat.clog 2 w + 1) hcl2; omega)
    simp only [List.length_map, List.length_finRange] at hbound
    have hmul : (Nat.clog 2 w + 1) * (Nat.clog 2 span - 1) + (Nat.clog 2 w + 1) =
        (Nat.clog 2 w + 1) * Nat.clog 2 span := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hk]
    omega
/-- **Theorem 1 (Direction A, `PB ⊆ NC¹`).** -/
theorem barrington_pb_subset_nc1 {L : BoolLang} (hPB : InPB L) : InNC1 L := by
  obtain ⟨w, _, B, ⟨C, k, hlen⟩, heval⟩ := hPB
  let φ : ∀ n, NC1Formula n := fun n => bigOrForm ((List.finRange w).map fun v =>
    if (B n).accept v then bpReachForm (B n) 0 (B n).len (by omega) (B n).start v else .const false)
  have hclog_poly : ∀ n, Nat.clog 2 (B n).len ≤ (Nat.clog 2 (C + 1) + k) * Nat.clog 2 (n + 2) := fun n => by
    have h1 : (B n).len ≤ (C + 1) * (n + 2) ^ k :=
      le_trans (hlen n) (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k))
    have h3 : (n + 2) ^ k ≤ 2 ^ (k * Nat.clog 2 (n + 2)) := by
      rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) (n + 2)) k
    have h4 : (B n).len ≤ 2 ^ (Nat.clog 2 (C + 1) + k * Nat.clog 2 (n + 2)) := by
      rw [pow_add]; exact le_trans h1 (Nat.mul_le_mul (Nat.le_pow_clog (by decide) (C + 1)) h3)
    have hlog1 : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
    exact Nat.le_trans ((Nat.clog_le_iff_le_pow (by decide)).mpr h4) (Nat.le_trans (Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ (by omega)) _) (Nat.add_mul _ _ _).symm.le)
  refine ⟨(Nat.clog 2 w + 1) * (Nat.clog 2 (C + 1) + k) + Nat.clog 2 w + 2, φ, fun n => ?_, fun n x => ?_⟩
  · have hd := bigOrForm_depth ((List.finRange w).map fun v =>
        if (B n).accept v then bpReachForm (B n) 0 (B n).len (by omega) (B n).start v else .const false)
      ((Nat.clog 2 w + 1) * Nat.clog 2 (B n).len + 2) (by
        intro f hf; rcases List.mem_map.mp hf with ⟨v, _, rfl⟩; cases (B n).accept v
        · simp [NC1Formula.depth]
        · simp only [↓reduceIte]; exact bpReachForm_depth (B n) 0 (B n).len (by omega) (B n).start v)
    simp only [List.length_map, List.length_finRange] at hd
    have hlog1 : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
    have hm := Nat.mul_le_mul_left (Nat.clog 2 w + 1) (hclog_poly n)
    have hmul : (Nat.clog 2 w + 2) ≤ (Nat.clog 2 w + 2) * Nat.clog 2 (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have hadd : (Nat.clog 2 w + 1) * ((Nat.clog 2 (C + 1) + k) * Nat.clog 2 (n + 2)) +
        (Nat.clog 2 w + 2) * Nat.clog 2 (n + 2) =
        ((Nat.clog 2 w + 1) * (Nat.clog 2 (C + 1) + k) + Nat.clog 2 w + 2) * Nat.clog 2 (n + 2) := by ring
    exact le_trans hd (by omega)
  · rw [← heval n x]; dsimp only [φ, LayeredBP.eval]; rw [bigOrForm_eval, List.any_map, Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_finRange, true_and, Function.comp_def]; constructor
    · rintro ⟨v, hv⟩; split_ifs at hv with hacc
      · rw [bpReachForm_eval, decide_eq_true_eq] at hv; rw [hv]; exact hacc
      · simp [NC1Formula.eval] at hv
    · intro hacc; exact ⟨(B n).evalRange 0 (B n).len (by omega) (B n).start x, by
        simp only [hacc, ↓reduceIte, bpReachForm_eval, decide_eq_true_eq]⟩
/-- Normalized width-5 permutation instruction list `(var, perm1)` with trailing base permutation. -/
abbrev Perm5Prog (n : ℕ) := List (Fin n × Equiv.Perm (Fin 5)) × Equiv.Perm (Fin 5)
/-- Evaluates a list of `(var, perm1)` instructions left-to-right (step `0` acts first). -/
def evalInstrs {n : ℕ} (instrs : List (Fin n × Equiv.Perm (Fin 5))) (x : Fin n → Bool) : Equiv.Perm (Fin 5) :=
  instrs.foldl (fun acc p => (if x p.1 then p.2 else 1) * acc) 1
private theorem evalInstrs_foldl_shift {n : ℕ} (l : List (Fin n × Equiv.Perm (Fin 5)))
    (x : Fin n → Bool) (init : Equiv.Perm (Fin 5)) :
    l.foldl (fun acc p => (if x p.1 then p.2 else 1) * acc) init = evalInstrs l x * init := by
  induction l generalizing init with | nil => simp [evalInstrs] | cons a t ih =>
    unfold evalInstrs; rw [List.foldl_cons, List.foldl_cons, mul_one, ih, ih, mul_assoc]
private theorem evalInstrs_cons {n : ℕ} (a : Fin n × Equiv.Perm (Fin 5))
    (t : List (Fin n × Equiv.Perm (Fin 5))) (x : Fin n → Bool) :
    evalInstrs (a :: t) x = evalInstrs t x * (if x a.1 then a.2 else 1) := by
  unfold evalInstrs; rw [List.foldl_cons, mul_one]; exact evalInstrs_foldl_shift t x _
private theorem evalInstrs_append {n : ℕ} (l₁ l₂ : List (Fin n × Equiv.Perm (Fin 5))) (x : Fin n → Bool) :
    evalInstrs (l₁ ++ l₂) x = evalInstrs l₂ x * evalInstrs l₁ x := by
  unfold evalInstrs; rw [List.foldl_append, evalInstrs_foldl_shift]; rfl
private theorem evalInstrs_conj {n : ℕ} (g : Equiv.Perm (Fin 5)) (l : List (Fin n × Equiv.Perm (Fin 5)))
    (x : Fin n → Bool) : evalInstrs (l.map fun p => (p.1, g * p.2 * g⁻¹)) x = g * evalInstrs l x * g⁻¹ := by
  induction l with | nil => simp [evalInstrs] | cons a _ ih =>
    rw [List.map_cons, evalInstrs_cons, evalInstrs_cons, ih]
    cases x a.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> group
private theorem evalInstrs_reverse_inv {n : ℕ} (l : List (Fin n × Equiv.Perm (Fin 5))) (x : Fin n → Bool) :
    evalInstrs (l.reverse.map fun p => (p.1, p.2⁻¹)) x = (evalInstrs l x)⁻¹ := by
  induction l with | nil => simp [evalInstrs] | cons a _ ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, evalInstrs_append, evalInstrs_cons, ih,
      evalInstrs_cons, show evalInstrs [] x = 1 from rfl, one_mul, mul_inv_rev]; cases x a.1 <;> simp
/-- Evaluates a `Perm5Prog` as `P.2 * evalInstrs P.1 x`. -/
def evalPerm5Prog {n : ℕ} (P : Perm5Prog n) (x : Fin n → Bool) : Equiv.Perm (Fin 5) := P.2 * evalInstrs P.1 x
/-- Sequentially composes `P₁` then `P₂` (`eval = eval P₂ * eval P₁`). -/
def seqPerm5Prog {n : ℕ} (P₁ P₂ : Perm5Prog n) : Perm5Prog n :=
  (P₁.1 ++ P₂.1.map (fun p => (p.1, P₁.2⁻¹ * p.2 * P₁.2)), P₂.2 * P₁.2)
private theorem evalPerm5Prog_seq {n : ℕ} (P₁ P₂ : Perm5Prog n) (x : Fin n → Bool) :
    evalPerm5Prog (seqPerm5Prog P₁ P₂) x = evalPerm5Prog P₂ x * evalPerm5Prog P₁ x := by
  have hc := evalInstrs_conj P₁.2⁻¹ P₂.1 x; simp only [inv_inv] at hc
  simp only [evalPerm5Prog, seqPerm5Prog, evalInstrs_append, hc]; group
/-- Inverts a `Perm5Prog` (`eval = (eval P)⁻¹`) with zero instruction overhead. -/
def invPerm5Prog {n : ℕ} (P : Perm5Prog n) : Perm5Prog n :=
  (P.1.reverse.map (fun p => (p.1, P.2 * p.2⁻¹ * P.2⁻¹)), P.2⁻¹)
private theorem evalPerm5Prog_inv {n : ℕ} (P : Perm5Prog n) (x : Fin n → Bool) :
    evalPerm5Prog (invPerm5Prog P) x = (evalPerm5Prog P x)⁻¹ := by
  have hmap : P.1.reverse.map (fun p => (p.1, P.2 * p.2⁻¹ * P.2⁻¹)) =
      (P.1.reverse.map fun p => (p.1, p.2⁻¹)).map fun p => (p.1, P.2 * p.2 * P.2⁻¹) := by
    simp [List.map_map, Function.comp_def]
  simp only [evalPerm5Prog, invPerm5Prog, hmap, evalInstrs_conj, evalInstrs_reverse_inv, mul_inv_rev]; group
/-- Negates a `Perm5Prog` recognizing `φ` with target `σ` (`0` extra instructions). -/
def notPerm5Prog {n : ℕ} (P : Perm5Prog n) (σ : Equiv.Perm (Fin 5)) : Perm5Prog n :=
  let Q := invPerm5Prog P; (Q.1, σ * Q.2)
private theorem evalPerm5Prog_not {n : ℕ} (P : Perm5Prog n) (σ : Equiv.Perm (Fin 5)) (b : Bool)
    (x : Fin n → Bool) (h : evalPerm5Prog P x = if b then σ else 1) :
    evalPerm5Prog (notPerm5Prog P σ) x = if !b then σ else 1 := by
  have hi : evalPerm5Prog (invPerm5Prog P) x = (if b then σ else 1)⁻¹ := by rw [evalPerm5Prog_inv, h]
  simp only [notPerm5Prog, evalPerm5Prog] at hi ⊢; rw [mul_assoc, hi]; cases b <;> simp
/-- Commutator conjunction combinator for 5-cycles: builds `P₁ * P₂ * P₃ * P₄`. -/
def commPerm5Prog {n : ℕ} (P₁ P₂ P₃ P₄ : Perm5Prog n) : Perm5Prog n :=
  seqPerm5Prog (seqPerm5Prog P₄ P₃) (seqPerm5Prog P₂ P₁)
private theorem commPerm5Prog_spec {n : ℕ} (σ : Equiv.Perm (Fin 5)) (hσ : IsFiveCycle σ)
    (P₁ P₂ P₃ P₄ : Perm5Prog n) (a b : Bool) (x : Fin n → Bool)
    (h1 : evalPerm5Prog P₁ x = if a then fiveCycleConjFromGamma σ * alpha5 * (fiveCycleConjFromGamma σ)⁻¹ else 1)
    (h2 : evalPerm5Prog P₂ x = if b then fiveCycleConjFromGamma σ * beta5 * (fiveCycleConjFromGamma σ)⁻¹ else 1)
    (h3 : evalPerm5Prog P₃ x = if a then (fiveCycleConjFromGamma σ * alpha5 * (fiveCycleConjFromGamma σ)⁻¹)⁻¹ else 1)
    (h4 : evalPerm5Prog P₄ x = if b then (fiveCycleConjFromGamma σ * beta5 * (fiveCycleConjFromGamma σ)⁻¹)⁻¹ else 1) :
    evalPerm5Prog (commPerm5Prog P₁ P₂ P₃ P₄) x = if a && b then σ else 1 := by
  have hcomm : (fiveCycleConjFromGamma σ * alpha5 * (fiveCycleConjFromGamma σ)⁻¹) *
      (fiveCycleConjFromGamma σ * beta5 * (fiveCycleConjFromGamma σ)⁻¹) *
      (fiveCycleConjFromGamma σ * alpha5 * (fiveCycleConjFromGamma σ)⁻¹)⁻¹ *
      (fiveCycleConjFromGamma σ * beta5 * (fiveCycleConjFromGamma σ)⁻¹)⁻¹ = σ := by
    change gcomm _ _ = σ; rw [← gcomm_conj, alpha5_beta5_comm_eq_gamma5, fiveCycleConjFromGamma_spec σ hσ]
  simp only [commPerm5Prog, evalPerm5Prog_seq, h1, h2, h3, h4]
  cases a <;> cases b <;> first | (simp; done) | (simp only [Bool.true_and, ↓reduceIte]; rw [← mul_assoc, hcomm])
/-- Compiles any `NC1Formula n` and target 5-cycle `σ` into a `Perm5Prog n` of length `≤ 4 ^ φ.depth`. -/
def formulaToPerm5Prog {n : ℕ} : NC1Formula n → Equiv.Perm (Fin 5) → Perm5Prog n
  | .const b, σ => ([], if b then σ else 1)
  | .var i, σ => ([(i, σ)], 1)
  | .not φ, σ => notPerm5Prog (formulaToPerm5Prog φ σ) σ
  | .and φ ψ, σ =>
    let g := fiveCycleConjFromGamma σ; let σ₁ := g * alpha5 * g⁻¹; let σ₂ := g * beta5 * g⁻¹
    commPerm5Prog (formulaToPerm5Prog φ σ₁) (formulaToPerm5Prog ψ σ₂)
      (formulaToPerm5Prog φ σ₁⁻¹) (formulaToPerm5Prog ψ σ₂⁻¹)
  | .or φ ψ, σ =>
    let g := fiveCycleConjFromGamma σ; let σ₁ := g * alpha5 * g⁻¹; let σ₂ := g * beta5 * g⁻¹
    notPerm5Prog (commPerm5Prog
      (notPerm5Prog (formulaToPerm5Prog φ σ₁) σ₁) (notPerm5Prog (formulaToPerm5Prog ψ σ₂) σ₂)
      (notPerm5Prog (formulaToPerm5Prog φ σ₁⁻¹) σ₁⁻¹) (notPerm5Prog (formulaToPerm5Prog ψ σ₂⁻¹) σ₂⁻¹)) σ
private theorem four_pow_max_bound {a b c d d₁ d₂ : ℕ}
    (ha : a ≤ 4 ^ d₁) (hb : b ≤ 4 ^ d₂) (hc : c ≤ 4 ^ d₁) (hd : d ≤ 4 ^ d₂) :
    a + b + c + d ≤ 4 ^ (max d₁ d₂ + 1) := by
  have m1 := Nat.pow_le_pow_right (by decide : 1 ≤ 4) (le_max_left d₁ d₂)
  have m2 := Nat.pow_le_pow_right (by decide : 1 ≤ 4) (le_max_right d₁ d₂); simp only [pow_succ]; omega
private theorem formulaToPerm5Prog_spec {n : ℕ} (φ : NC1Formula n) :
    ∀ σ, IsFiveCycle σ →
      (∀ x, evalPerm5Prog (formulaToPerm5Prog φ σ) x = if φ.eval x then σ else 1) ∧
      (formulaToPerm5Prog φ σ).1.length ≤ 4 ^ φ.depth := by
  induction φ with
  | const b => intro σ _; exact ⟨fun _ => by
      cases b <;> simp [formulaToPerm5Prog, evalPerm5Prog, evalInstrs, NC1Formula.eval], by simp [formulaToPerm5Prog]⟩
  | var i => intro σ _; exact ⟨fun x => by
      cases hx : x i <;> simp [formulaToPerm5Prog, evalPerm5Prog, evalInstrs, NC1Formula.eval, hx],
      by simp [formulaToPerm5Prog, NC1Formula.depth]⟩
  | not φ ih => intro σ hσ; obtain ⟨he, hl⟩ := ih σ hσ; exact ⟨fun x => evalPerm5Prog_not _ σ _ x (he x),
      by simpa [formulaToPerm5Prog, notPerm5Prog, invPerm5Prog, NC1Formula.depth] using hl⟩
  | and φ ψ ih₁ ih₂ =>
    intro σ hσ; let g := fiveCycleConjFromGamma σ; let σ₁ := g * alpha5 * g⁻¹; let σ₂ := g * beta5 * g⁻¹
    have h₁ := ih₁ σ₁ (isFiveCycle_conj g isFiveCycle_alpha5)
    have h₂ := ih₂ σ₂ (isFiveCycle_conj g isFiveCycle_beta5)
    have h₃ := ih₁ σ₁⁻¹ (isFiveCycle_inv (isFiveCycle_conj g isFiveCycle_alpha5))
    have h₄ := ih₂ σ₂⁻¹ (isFiveCycle_inv (isFiveCycle_conj g isFiveCycle_beta5))
    refine ⟨fun x => commPerm5Prog_spec σ hσ _ _ _ _ (φ.eval x) (ψ.eval x) x (h₁.1 x) (h₂.1 x) (h₃.1 x) (h₄.1 x), ?_⟩
    rw [show (formulaToPerm5Prog (.and φ ψ) σ).1.length = (formulaToPerm5Prog φ σ₁).1.length +
        (formulaToPerm5Prog ψ σ₂).1.length + (formulaToPerm5Prog φ σ₁⁻¹).1.length +
        (formulaToPerm5Prog ψ σ₂⁻¹).1.length by
          simp [formulaToPerm5Prog, commPerm5Prog, seqPerm5Prog, g, σ₁, σ₂]; omega]
    exact four_pow_max_bound h₁.2 h₂.2 h₃.2 h₄.2
  | or φ ψ ih₁ ih₂ =>
    intro σ hσ; let g := fiveCycleConjFromGamma σ; let σ₁ := g * alpha5 * g⁻¹; let σ₂ := g * beta5 * g⁻¹
    have h₁ := ih₁ σ₁ (isFiveCycle_conj g isFiveCycle_alpha5)
    have h₂ := ih₂ σ₂ (isFiveCycle_conj g isFiveCycle_beta5)
    have h₃ := ih₁ σ₁⁻¹ (isFiveCycle_inv (isFiveCycle_conj g isFiveCycle_alpha5))
    have h₄ := ih₂ σ₂⁻¹ (isFiveCycle_inv (isFiveCycle_conj g isFiveCycle_beta5))
    refine ⟨fun x => by
      have hand := commPerm5Prog_spec σ hσ _ _ _ _ (!φ.eval x) (!ψ.eval x) x
        (evalPerm5Prog_not _ _ _ x (h₁.1 x)) (evalPerm5Prog_not _ _ _ x (h₂.1 x))
        (evalPerm5Prog_not _ _ _ x (h₃.1 x)) (evalPerm5Prog_not _ _ _ x (h₄.1 x))
      simpa [formulaToPerm5Prog, NC1Formula.eval, g, σ₁, σ₂] using evalPerm5Prog_not _ σ _ x hand, ?_⟩
    rw [show (formulaToPerm5Prog (.or φ ψ) σ).1.length = (formulaToPerm5Prog φ σ₁).1.length +
        (formulaToPerm5Prog ψ σ₂).1.length + (formulaToPerm5Prog φ σ₁⁻¹).1.length +
        (formulaToPerm5Prog ψ σ₂⁻¹).1.length by
          simp [formulaToPerm5Prog, commPerm5Prog, notPerm5Prog, invPerm5Prog, seqPerm5Prog, g, σ₁, σ₂]; omega]
    exact four_pow_max_bound h₁.2 h₂.2 h₃.2 h₄.2
/-- Converts a `Perm5Prog n` into a normalized `RestrictedPBP n 5` (`perm0 = 1`, `start = 0`). -/
def perm5ProgToRestrictedPBP {n : ℕ} (P : Perm5Prog n) : RestrictedPBP n 5 where
  len := P.1.length; var i := (P.1[i.val]'i.isLt).1; perm0 _ := 1; perm1 i := (P.1[i.val]'i.isLt).2
  start := 0; accept s := decide (s = P.2⁻¹ (gamma5 0))
private theorem evalRange_perm5Prog {n : ℕ} (P : Perm5Prog n) (x : Fin n → Bool) :
    (perm5ProgToRestrictedPBP P).toLayeredBP.evalRange 0 P.1.length
      (by simp [perm5ProgToRestrictedPBP, RestrictedPBP.toLayeredBP]) 0 x = evalInstrs P.1 x 0 := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ P.1.length) (s : Fin 5),
      (perm5ProgToRestrictedPBP P).toLayeredBP.evalRange (P.1.length - k) k
        (by simp [perm5ProgToRestrictedPBP, RestrictedPBP.toLayeredBP]; omega) s x =
      evalInstrs (P.1.drop (P.1.length - k)) x s := fun k => by
    induction k with | zero => intro _ _; simp [LayeredBP.evalRange, evalInstrs] | succ k ih =>
      intro hk s
      rw [show P.1.drop (P.1.length - (k + 1)) = P.1[P.1.length - (k + 1)] :: P.1.drop (P.1.length - k) by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega]
      have hc : ∀ a b (ha : a + k ≤ (perm5ProgToRestrictedPBP P).toLayeredBP.len)
          (hb : b + k ≤ (perm5ProgToRestrictedPBP P).toLayeredBP.len) u, a = b →
          (perm5ProgToRestrictedPBP P).toLayeredBP.evalRange a k ha u x =
          (perm5ProgToRestrictedPBP P).toLayeredBP.evalRange b k hb u x := fun _ _ _ _ _ e => by subst e; rfl
      simp only [LayeredBP.evalRange]
      rw [hc _ (P.1.length - k) _ (by simp [perm5ProgToRestrictedPBP, RestrictedPBP.toLayeredBP]; omega) _ (by omega),
        ih (by omega), evalInstrs_cons]; simp only [perm5ProgToRestrictedPBP, RestrictedPBP.toLayeredBP]
      rcases Bool.eq_false_or_eq_true (x (P.1[P.1.length - (k + 1)]'(by omega)).1) with hx | hx <;>
        simp [hx, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  simpa using hgen P.1.length (Nat.le_refl _) 0
/-- **Theorem 1 (Direction B, `NC¹ ⊆ 5-PBP`).** -/
theorem barrington_nc1_subset_5pbp {L : BoolLang} (hNC1 : InNC1 L) : In5PBP L := by
  obtain ⟨c, φ, hdepth, heval⟩ := hNC1
  let prog : ∀ n, Perm5Prog n := fun n => formulaToPerm5Prog (φ n) gamma5
  refine ⟨fun n => perm5ProgToRestrictedPBP (prog n), ?_, fun n => ⟨fun _ => rfl, rfl⟩, fun n x => ?_⟩
  · refine polyBounded_mono
      (polyBounded_pow (polyBounded_const_mul 2 (polyBounded_add_const polyBounded_id 2)) (2 * c)) fun n => ?_
    have hk : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
    have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 :=
      Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n + 2)
    have hlog : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := by
      have : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      omega
    calc (prog n).1.length ≤ 4 ^ (c * Nat.clog 2 (n + 2)) :=
          le_trans (formulaToPerm5Prog_spec (φ n) gamma5 isFiveCycle_gamma5).2
            (Nat.pow_le_pow_right (by decide) (hdepth n))
      _ = (2 ^ Nat.clog 2 (n + 2)) ^ (2 * c) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (2 * (n + 2)) ^ (2 * c) := Nat.pow_le_pow_left hlog (2 * c)
  · rw [← heval n x]; dsimp only [RestrictedPBP.eval, LayeredBP.eval]
    change (perm5ProgToRestrictedPBP (prog n)).accept
      ((perm5ProgToRestrictedPBP (prog n)).toLayeredBP.evalRange 0 (prog n).1.length _ 0 x) = _
    rw [evalRange_perm5Prog]
    have heq : evalInstrs (prog n).1 x = (prog n).2⁻¹ * (if (φ n).eval x then gamma5 else 1) := by
      rw [← (formulaToPerm5Prog_spec (φ n) gamma5 isFiveCycle_gamma5).1 x]
      exact (inv_mul_cancel_left (prog n).2 _).symm
    simp only [perm5ProgToRestrictedPBP, heq, Equiv.Perm.mul_apply]
    cases (φ n).eval x
    · simp only [decide_eq_false_iff_not]; intro h; exact gamma5_zero_ne_zero ((prog n).2⁻¹.injective h).symm
    · simp
/-- **Theorem 1 (Complete Inline Barrington Equivalence):** `PB = NC¹ = 5-PBP`. -/
theorem theorem1_barrington (L : BoolLang) : (InPB L → InNC1 L) ∧ (InNC1 L → In5PBP L) ∧ (In5PBP L → InPB L) :=
  ⟨barrington_pb_subset_nc1, barrington_nc1_subset_5pbp,
   fun ⟨P, hlen, _, heval⟩ => ⟨5, by decide, fun n => (P n).toLayeredBP, hlen, heval⟩⟩
/-! ## Section 4: Composable Stage Framework & Theorem 6 (`5-PBP ⊆ SP`, 15 Auxiliary Cards) -/
/-- Setting a slot to identically visible contents preserves visibility equality. -/
theorem vis_set_congr {c inSlots w : ℕ} {t₁ t₂ : TableState c inSlots w}
    (ht : t₁.vis = t₂.vis) (p : Pos inSlots w) {v₁ v₂ : Slot c} (hv : v₁.vis = v₂.vis) :
    (t₁.set p v₁).vis = (t₂.set p v₂).vis := by
  cases p with
  | inl i => exact VisState.ext (funext fun k => by
      simp only [TableState.vis, TableState.set]; split_ifs
      · exact hv
      · exact congrFun (congrArg VisState.inpVis ht) k) (funext fun k => congrFun (congrArg VisState.workVis ht) k)
  | inr j => exact VisState.ext (funext fun k => congrFun (congrArg VisState.inpVis ht) k) (funext fun k => by
      simp only [TableState.vis, TableState.set]; split_ifs
      · exact hv
      · exact congrFun (congrArg VisState.workVis ht) k)
/-- Moving a card between slots preserves visibility equality. -/
theorem vis_moveSlot_congr {c inSlots w : ℕ} {s₁ s₂ : TableState c inSlots w}
    (h : s₁.vis = s₂.vis) (src dst : Pos inSlots w) :
    (s₁.moveSlot src dst).vis = (s₂.moveSlot src dst).vis := by
  have hget : ∀ p, (s₁.get p).vis = (s₂.get p).vis := fun p => by
    cases p with
    | inl i => exact congrFun (congrArg VisState.inpVis h) i
    | inr j => exact congrFun (congrArg VisState.workVis h) j
  have hnone : s₁.get dst = none ↔ s₂.get dst = none := by
    have hd := hget dst; cases h1 : s₁.get dst <;> cases h2 : s₂.get dst <;> simp
    · rename_i a; rcases a with ⟨_, fu⟩; simp only [h1, h2, Slot.vis] at hd; cases fu <;> cases hd
    · rename_i a; rcases a with ⟨_, fu⟩; simp only [h1, h2, Slot.vis] at hd; cases fu <;> cases hd
  simp only [TableState.moveSlot]; split_ifs; · exact h
  cases h₁ : s₁.get dst <;> cases h₂ : s₂.get dst
  · exact vis_set_congr (vis_set_congr h dst (hget src)) src rfl
  · exact absurd h₁ (by rw [hnone, h₂]; intro h'; cases h')
  · exact absurd h₂ (by rw [← hnone, h₁]; intro h'; cases h')
  · exact h
/-- Permuting workspace slots preserves visibility equality. -/
theorem vis_permWork_congr {c inSlots w : ℕ} {s₁ s₂ : TableState c inSlots w}
    (h : s₁.vis = s₂.vis) (π : Equiv.Perm (Fin w)) : (s₁.permWork π).vis = (s₂.permWork π).vis :=
  VisState.ext (funext fun i => congrFun (congrArg VisState.inpVis h) i)
    (funext fun j => congrFun (congrArg VisState.workVis h) (π⁻¹ j))
/-- Turning a card preserves visibility equality whenever the turned slot has matching visibility. -/
theorem vis_turnAt_congr {c inSlots w : ℕ} {s₁ s₂ : TableState c inSlots w}
    (h : s₁.vis = s₂.vis) (p : Pos inSlots w) (hp : (turnSlotVal (s₁.get p)).vis = (turnSlotVal (s₂.get p)).vis) :
    (s₁.turnAt p).vis = (s₂.turnAt p).vis := vis_set_congr h p hp
/-- Patching a workspace slice preserves visibility equality. -/
theorem vis_patchState_congr {c inSlots wL wB : ℕ} (emb : Fin wL ↪ Fin wB)
    {b₁ b₂ : TableState c inSlots wB} {l₁ l₂ : TableState c 0 wL}
    (hb : b₁.vis = b₂.vis) (hl : l₁.vis = l₂.vis) :
    (patchState emb b₁ l₁).vis = (patchState emb b₂ l₂).vis := by simp only [vis_patchState, hb, hl]
/-- `base` equals `patchState emb base loc` whenever `base.work` agrees with `loc.work` on `emb`. -/
theorem eq_patchState_of_work {c inSlots wL wB : ℕ} (emb : Fin wL ↪ Fin wB)
    (base : TableState c inSlots wB) (loc : TableState c 0 wL)
    (h : ∀ k : Fin wL, base.work (emb k) = loc.work k) : base = patchState emb base loc := by
  refine TableState.ext rfl (funext fun j => ?_); simp only [patchState]
  cases hf : embIdx? emb j with | none => rfl | some k =>
    have hkj : emb k = j := by have ht := List.find?_some hf; simp only [decide_eq_true_eq] at ht; exact ht
    rw [← hkj, h k]
/-- On embedded indices, `(patchState emb base loc).work (emb k) = loc.work k`. -/
@[simp] theorem patchState_work_emb {c inSlots wL wB : ℕ} (emb : Fin wL ↪ Fin wB)
    (base : TableState c inSlots wB) (loc : TableState c 0 wL) (k : Fin wL) :
    (patchState emb base loc).work (emb k) = loc.work k := by simp [patchState, embIdx?_emb]
/-- Outside the range of `emb`, `(patchState emb base loc).work j = base.work j`. -/
theorem patchState_work_of_not_range {c inSlots wL wB : ℕ} (emb : Fin wL ↪ Fin wB)
    (base : TableState c inSlots wB) (loc : TableState c 0 wL) (j : Fin wB)
    (h : ∀ k : Fin wL, emb k ≠ j) : (patchState emb base loc).work j = base.work j := by
  have hnone : embIdx? emb j = none := List.find?_eq_none.mpr fun k _ => by simp [h k]
  simp [patchState, hnone]
/-- Moving an input slot `i` into an empty workspace slot `j`. -/
theorem moveSlot_inp_to_work {c inSlots w : ℕ} (st : TableState c inSlots w)
    (i : Fin inSlots) (j : Fin w) (hnone : st.work j = none) :
    st.moveSlot (.inl i) (.inr j) =
      ⟨fun k => if k = i then none else st.inp k, fun k => if k = j then st.inp i else st.work k⟩ := by
  have hne : (Sum.inl i : Pos inSlots w) ≠ Sum.inr j := fun h => by cases h
  refine TableState.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp [TableState.moveSlot, TableState.get, hnone, TableState.set, hne]
/-- Moving a workspace slot `j` into an empty input slot `i`. -/
theorem moveSlot_work_to_inp {c inSlots w : ℕ} (st : TableState c inSlots w)
    (j : Fin w) (i : Fin inSlots) (hnone : st.inp i = none) :
    st.moveSlot (.inr j) (.inl i) =
      ⟨fun k => if k = i then st.work j else st.inp k, fun k => if k = j then none else st.work k⟩ := by
  have hne : (Sum.inr j : Pos inSlots w) ≠ Sum.inl i := fun h => by cases h
  refine TableState.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp [TableState.moveSlot, TableState.get, hnone, TableState.set, hne]
/-- Evaluates a product of a transposition `(a, b)` with a permutation `π` fixing both `a` and `b`. -/
theorem disjoint_swap_mul {α : Type} [DecidableEq α] (a b : α) (π : Equiv.Perm α) (x : α)
    (hfix : π a = a ∧ π b = b) : (Equiv.swap a b * π) x = if x = a then b else if x = b then a else π x := by
  simp only [Equiv.Perm.mul_apply]
  by_cases ha : x = a; · subst ha; rw [hfix.1, Equiv.swap_apply_left]; simp
  by_cases hb : x = b; · subst hb; rw [hfix.2, Equiv.swap_apply_right]; simp [ha]
  simp only [ha, hb, ↓reduceIte]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (π.injective (h.trans hfix.1.symm)))
    (fun h => hb (π.injective (h.trans hfix.2.symm)))
/-- Any `ReachableAt P st₀ t st` satisfies `t ≤ P.steps`. -/
theorem reachableAt_le_steps {c inSlots w : ℕ} {P : SubProto c inSlots w}
    {st₀ st : TableState c inSlots w} {t : ℕ} (h : ReachableAt P st₀ t st) : t ≤ P.steps := by
  cases h with | zero => omega | step hlt _ _ => omega
/-- Reusable compositional stage specification for oblivious card subprotocols (used in Theorem 6
and reused in Theorems 8–11). -/
structure StageOK {c inSlots workSlots : ℕ} {α : Type} (P : SubProto c inSlots workSlots)
    (encode : α → Fin inSlots → Slot c) (inSt outSt : α → TableState c inSlots workSlots) : Prop where
  -- Final determinism, trace equivalence, read-only invariant, and schedule obliviousness.
  final_eq : ∀ a st, ReachableAt P (inSt a) P.steps st → st = outSt a
  trace_equiv : ∀ a a', FinDist.Equiv ((runSubProto P (inSt a)).map Prod.snd)
    ((runSubProto P (inSt a')).map Prod.snd)
  read_only : ∀ a t st, ReachableAt P (inSt a) t st →
    ∀ i card, st.inp i = some card → encode a i = some card
  sched : ∃ sc : Fin P.steps → Fin inSlots → VisSlot c,
    ∀ a (t : Fin P.steps) st, ReachableAt P (inSt a) t.val st → st.vis.inpVis = sc t
/-- Empty subprotocol satisfies `StageOK` on any read-only state map. -/
theorem stageOK_nil {c inSlots w : ℕ} {α : Type} {enc : α → Fin inSlots → Slot c}
    {st : α → TableState c inSlots w} (hro : ∀ a i card, (st a).inp i = some card → enc a i = some card) :
    StageOK SubProto.nil enc st st :=
  ⟨fun _ _ h => by cases h; rfl, fun _ _ => FinDist.Equiv.refl _,
   fun a _ _ h => by cases h with | zero => exact hro a | step ht _ _ => exact absurd ht (Nat.not_lt_zero _),
   ⟨Fin.elim0, fun _ t => Fin.elim0 t⟩⟩
/-- Sequential composition preserves `StageOK` cleanly. -/
theorem stageOK_seq {c inSlots w : ℕ} {α : Type} {P₁ P₂ : SubProto c inSlots w}
    {enc : α → Fin inSlots → Slot c} {s₀ s₁ s₂ : α → TableState c inSlots w}
    (h₁ : StageOK P₁ enc s₀ s₁) (h₂ : StageOK P₂ enc s₁ s₂) : StageOK (P₁.seq P₂) enc s₀ s₂ := by
  refine ⟨fun a st hr => ?_, fun a a' => ?_, fun a t st hr => ?_, ?_⟩
  · obtain ⟨m, hm1, hm2⟩ := (reachableAt_seq_suffix P₁ P₂ (s₀ a) (Nat.le_refl _)).mp hr
    exact h₂.final_eq a st (h₁.final_eq a m hm1 ▸ hm2)
  · exact subProto_seq_trace_equiv P₁ P₂ (fun s => ∃ b, s = s₁ b) (s₀ a) (s₀ a')
      (fun p hp => ⟨a, h₁.final_eq a p.1.1
        (mem_runSubProto_reachable P₁ _ P₁.steps (Nat.le_refl _) _ (by simpa using ReachableAt.zero) p hp)⟩)
      (fun p hp => ⟨a', h₁.final_eq a' p.1.1
        (mem_runSubProto_reachable P₁ _ P₁.steps (Nat.le_refl _) _ (by simpa using ReachableAt.zero) p hp)⟩)
      (h₁.trace_equiv a a') ((runSubProto P₂ (s₁ a)).map Prod.snd) (fun _ ⟨b, hb⟩ => hb ▸ h₂.trace_equiv b a)
  · by_cases ht : t ≤ P₁.steps
    · exact h₁.read_only a t st ((reachableAt_seq_prefix P₁ P₂ (s₀ a) ht).mp hr)
    · have hle := reachableAt_le_steps hr; rw [show t = P₁.steps + (t - P₁.steps) by omega] at hr
      obtain ⟨m, hm1, hm2⟩ :=
        (reachableAt_seq_suffix P₁ P₂ (s₀ a) (by dsimp [SubProto.seq] at hle; omega)).mp hr
      exact h₂.read_only a (t - P₁.steps) st (h₁.final_eq a m hm1 ▸ hm2)
  · obtain ⟨sc₁, hsc₁⟩ := h₁.sched; obtain ⟨sc₂, hsc₂⟩ := h₂.sched
    refine ⟨fun t => if h : t.val < P₁.steps then sc₁ ⟨t.val, h⟩
        else sc₂ ⟨t.val - P₁.steps, by have := t.isLt; dsimp [SubProto.seq] at this; omega⟩, fun a t st hr => ?_⟩
    by_cases ht : t.val < P₁.steps
    · simp only [ht, ↓reduceDIte]; exact hsc₁ a ⟨t.val, ht⟩ st ((reachableAt_seq_prefix P₁ P₂ (s₀ a) (by omega)).mp hr)
    · simp only [ht, ↓reduceDIte]; rw [show t.val = P₁.steps + (t.val - P₁.steps) by omega] at hr
      have hlt := t.isLt; dsimp [SubProto.seq] at hlt
      obtain ⟨m, hm1, hm2⟩ := (reachableAt_seq_suffix P₁ P₂ (s₀ a) (by omega)).mp hr
      exact hsc₂ a ⟨t.val - P₁.steps, by omega⟩ st (h₁.final_eq a m hm1 ▸ hm2)
/-- Lifting a workspace-only gadget along `emb` satisfies `StageOK` automatically. -/
theorem stageOK_lift {c inSlots wLocal wBig : ℕ} {α : Type} [Inhabited α]
    (emb : Fin wLocal ↪ Fin wBig) (Q : SubProto c 0 wLocal)
    {enc : α → Fin inSlots → Slot c} (base : α → TableState c inSlots wBig)
    (locIn locOut : α → TableState c 0 wLocal)
    (hfin : ∀ a loc, ReachableAt Q (locIn a) Q.steps loc → loc = locOut a)
    (hsec : ∀ a a', FinDist.Equiv ((runSubProto Q (locIn a)).map Prod.snd)
      ((runSubProto Q (locIn a')).map Prod.snd))
    (hvis : ∀ a a', (base a).vis = (base a').vis)
    (hro : ∀ a i card, (base a).inp i = some card → enc a i = some card) :
    StageOK (liftSubProto emb Q) enc
      (fun a => patchState emb (base a) (locIn a)) (fun a => patchState emb (base a) (locOut a)) :=
  ⟨fun a st hr => by obtain ⟨loc', rfl, hloc⟩ := reachableAt_lift emb Q (base a) (locIn a) hr; rw [hfin a loc' hloc],
   fun a a' => subProto_lift_trace_equiv emb Q (hvis a a') (hsec a a'),
   fun a t st hr => by obtain ⟨_, rfl, _⟩ := reachableAt_lift emb Q (base a) (locIn a) hr; exact hro a,
   ⟨fun _ => (base default).vis.inpVis, fun a _ st hr => by
     obtain ⟨_, rfl, _⟩ := reachableAt_lift emb Q (base a) (locIn a) hr
     exact funext fun i => congrFun (congrArg VisState.inpVis (hvis a default)) i⟩⟩
/-- Any single deterministic action satisfies `StageOK`. -/
theorem stageOK_detSingle {c inSlots w : ℕ} {α : Type} [Inhabited α]
    (act : Action inSlots w) (hdet : ∀ p spec, act = .shuffle p spec → spec.perms.length = 1)
    {enc : α → Fin inSlots → Slot c} (inSt outSt : α → TableState c inSlots w)
    (hstep : ∀ a, detStep act (inSt a) = outSt a)
    (hvisOut : ∀ a a', (outSt a).vis = (outSt a').vis)
    (hvisInp : ∀ a a', (inSt a).vis.inpVis = (inSt a').vis.inpVis)
    (hroIn : ∀ a i card, (inSt a).inp i = some card → enc a i = some card)
    (hroOut : ∀ a i card, (outSt a).inp i = some card → enc a i = some card) :
    StageOK (SubProto.single act) enc inSt outSt := by
  have hD : IsDetSubProto (SubProto.single (c := c) act) := fun _ _ p spec h => hdet p spec h
  refine ⟨fun a st hr => by rw [reachableAt_detExecFrom _ hD (Nat.le_refl _) hr]; exact hstep a,
    fun a a' => runSubProto_det_trace_equiv _ hD (by simp only [detTraceFrom, SubProto.single, hstep, hvisOut a a']),
    fun a t st hr => by
      have ht := reachableAt_le_steps hr; dsimp [SubProto.single] at ht; rw [reachableAt_detExecFrom _ hD ht hr]
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · exact hroIn a
      · rw [show detExecFrom (SubProto.single act) 1 (Nat.le_refl _) (inSt a) = outSt a from hstep a]; exact hroOut a,
    ⟨fun _ => (inSt default).vis.inpVis, fun a t st hr => by
      have ht0 : t.val = 0 := by have := t.isLt; dsimp [SubProto.single] at this; omega
      rw [ht0] at hr; cases hr; exact hvisInp a default⟩⟩
/-- Product of a list of transpositions `(u, v)` on `Fin 5` applied left-to-right. -/
def swapsProd (sw : List (Fin 5 × Fin 5)) : Equiv.Perm (Fin 5) :=
  sw.foldl (fun acc p => Equiv.swap p.1 p.2 * acc) 1
private theorem swapsProd_append (s₁ s₂ : List (Fin 5 × Fin 5)) :
    swapsProd (s₁ ++ s₂) = swapsProd s₂ * swapsProd s₁ := by
  have hshift : ∀ (l : List (Fin 5 × Fin 5)) (init : Equiv.Perm (Fin 5)),
      l.foldl (fun acc p => Equiv.swap p.1 p.2 * acc) init = swapsProd l * init := fun l => by
    induction l with | nil => intro _; simp [swapsProd] | cons a _ ih =>
      intro _; unfold swapsProd; rw [List.foldl_cons, List.foldl_cons, mul_one, ih, ih, mul_assoc]
  unfold swapsProd; rw [List.foldl_append, hshift]; rfl
/-- One peeling step of `perm5ToSwaps`: returns a `≤ 1`-element swap list fixing `a` and remainder. -/
def peelSwap5 (a : Fin 5) (σ : Equiv.Perm (Fin 5)) : List (Fin 5 × Fin 5) × Equiv.Perm (Fin 5) :=
  let s : List (Fin 5 × Fin 5) := if σ a = a then [] else [(a, σ a)]; (s, (swapsProd s)⁻¹ * σ)
private theorem peelSwap5_spec (a : Fin 5) (σ : Equiv.Perm (Fin 5)) :
    let (s, τ) := peelSwap5 a σ; τ = (swapsProd s)⁻¹ * σ ∧ τ a = a ∧ (∀ x, σ x = x → x ≠ a → τ x = x) ∧
    s.length ≤ 1 ∧ s.reverse = s ∧ (∀ p ∈ s, p.1 ≠ p.2) := by
  dsimp only [peelSwap5]; split_ifs with h
  · exact ⟨rfl, by simp [swapsProd, h], fun _ hx _ => by simpa [swapsProd] using hx,
      by decide, rfl, fun _ hp => by cases hp⟩
  · refine ⟨rfl, by simp [swapsProd, Equiv.Perm.mul_apply], fun x hx hxa => ?_, by simp, rfl,
      fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact Ne.symm h⟩
    simp only [swapsProd, List.foldl_cons, List.foldl_nil, mul_one, Equiv.swap_inv, Equiv.Perm.mul_apply, hx]
    exact Equiv.swap_apply_of_ne_of_ne hxa (hx ▸ fun e => hxa (σ.injective e))
/-- Decomposes any `π ∈ Equiv.Perm (Fin 5)` into `≤ 4` nontrivial swaps `(u, v)` (`u ≠ v`). -/
def perm5ToSwaps (π : Equiv.Perm (Fin 5)) : List (Fin 5 × Fin 5) :=
  let (s0, π1) := peelSwap5 0 π; let (s1, π2) := peelSwap5 1 π1
  let (s2, π3) := peelSwap5 2 π2; let (s3, _) := peelSwap5 3 π3; (s0 ++ s1 ++ s2 ++ s3).reverse
private theorem perm5ToSwaps_spec (π : Equiv.Perm (Fin 5)) :
    swapsProd (perm5ToSwaps π) = π ∧ (perm5ToSwaps π).length ≤ 4 ∧ (∀ p ∈ perm5ToSwaps π, p.1 ≠ p.2) := by
  unfold perm5ToSwaps
  have h0 := peelSwap5_spec 0 π; generalize peelSwap5 0 π = p0 at h0 ⊢; rcases p0 with ⟨s0, π1⟩; dsimp only at h0 ⊢
  have h1 := peelSwap5_spec 1 π1; generalize peelSwap5 1 π1 = p1 at h1 ⊢; rcases p1 with ⟨s1, π2⟩; dsimp only at h1 ⊢
  have h2 := peelSwap5_spec 2 π2; generalize peelSwap5 2 π2 = p2 at h2 ⊢; rcases p2 with ⟨s2, π3⟩; dsimp only at h2 ⊢
  have h3 := peelSwap5_spec 3 π3; generalize peelSwap5 3 π3 = p3 at h3 ⊢; rcases p3 with ⟨s3, τ⟩; dsimp only at h3 ⊢
  rcases h0 with ⟨hπ1, h0a, _, hl0, hr0, hne0⟩; rcases h1 with ⟨hπ2, h1a, h1p, hl1, hr1, hne1⟩
  rcases h2 with ⟨hπ3, h2a, h2p, hl2, hr2, hne2⟩; rcases h3 with ⟨hτ, h3a, h3p, hl3, hr3, hne3⟩
  have hτ0 : τ 0 = 0 := h3p 0 (h2p 0 (h1p 0 h0a (by decide)) (by decide)) (by decide)
  have hτ1 : τ 1 = 1 := h3p 1 (h2p 1 h1a (by decide)) (by decide); have hτ2 : τ 2 = 2 := h3p 2 h2a (by decide)
  have hτ_one : τ = 1 := by
    have h4 : (τ 4).val = 4 := by
      have hv : ∀ k : Fin 5, k ≠ 4 → τ k = k → (τ 4).val ≠ k.val :=
        fun k hk hf e => hk (τ.injective ((Fin.ext e).trans hf.symm)).symm
      have h0 := hv 0 (by decide) hτ0; have h1 := hv 1 (by decide) hτ1
      have h2 := hv 2 (by decide) hτ2; have h3 := hv 3 (by decide) h3a; have := (τ 4).isLt; omega
    exact Equiv.Perm.ext fun x => by
      fin_cases x <;> first | exact hτ0 | exact hτ1 | exact hτ2 | exact h3a | exact Fin.ext h4
  refine ⟨?_, by simp only [List.length_reverse, List.length_append]; omega, fun p hp => ?_⟩
  · have hsp : swapsProd (s0 ++ s1 ++ s2 ++ s3).reverse =
        swapsProd s0 * swapsProd s1 * swapsProd s2 * swapsProd s3 := by
      simp only [List.reverse_append, hr0, hr1, hr2, hr3, List.append_assoc, swapsProd_append, mul_assoc]
    rw [hsp]; subst hτ hπ3 hπ2 hπ1
    have hmul := congrArg (fun g => swapsProd s0 * swapsProd s1 * swapsProd s2 * swapsProd s3 * g) hτ_one
    simp only [mul_one] at hmul; rw [← hmul]; group
  · simp only [List.mem_reverse, List.mem_append] at hp
    rcases hp with (((h | h) | h) | h) <;> first | exact hne0 p h | exact hne1 p h | exact hne2 p h | exact hne3 p h
/-- Workspace state of the 30-slot (`15`-card) Theorem 6 protocol holding program state `s : Fin 5`. -/
def pbpWorkState (s : Fin 5) : Fin 30 → Slot 2 := fun j =>
  if h : j.val < 5 then faceDownSlot (if (⟨j.val, h⟩ : Fin 5) = s then heartSuit else clubSuit)
  else match j.val with
    | 7 => faceUpSlot heartSuit | 8 => faceUpSlot clubSuit | 9 => faceUpSlot heartSuit | 10 => faceUpSlot clubSuit
    | 11 => faceUpSlot heartSuit | 12 => faceUpSlot clubSuit | 13 => faceUpSlot clubSuit | 16 => faceUpSlot clubSuit
    | 19 => faceUpSlot heartSuit | 20 => faceUpSlot clubSuit | _ => none
/-- Embedding of the 8-slot copy buffer `5..12 ↪ Fin 30`. -/
def embCopy30 : Fin 8 ↪ Fin 30 :=
  ⟨fun i => ⟨i.val + 5, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
@[simp] private theorem embCopy30_val (k : Fin 8) : (embCopy30 k).val = k.val + 5 := rfl
/-- Embedding of the 6-slot `L = 1` conditional-swap buffer `13..18 ↪ Fin 30`. -/
def embSwap30 : Fin 6 ↪ Fin 30 :=
  ⟨fun i => ⟨i.val + 13, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
@[simp] private theorem embSwap30_val (k : Fin 6) : (embSwap30 k).val = k.val + 13 := rfl
/-- Disjoint-transposition workspace rearrangement loading `(copy2, state[u₁], state[u₂])` into `13..18`. -/
def prepSwapPerm (u₁ u₂ : Fin 5) : Equiv.Perm (Fin 30) :=
  Equiv.swap ⟨11, by decide⟩ ⟨14, by decide⟩ * Equiv.swap ⟨12, by decide⟩ ⟨17, by decide⟩ *
  Equiv.swap ⟨u₁.val, by omega⟩ ⟨15, by decide⟩ * Equiv.swap ⟨u₂.val, by omega⟩ ⟨18, by decide⟩
/-- Disjoint-transposition workspace rearrangement returning swapped state cards and restoring the
exact `15`-card auxiliary deck after `condSwapSubProto 1`. -/
def cleanupSwapPerm (u₁ u₂ : Fin 5) : Equiv.Perm (Fin 30) :=
  Equiv.swap ⟨5, by decide⟩ ⟨9, by decide⟩ * Equiv.swap ⟨6, by decide⟩ ⟨10, by decide⟩ *
  Equiv.swap ⟨11, by decide⟩ ⟨17, by decide⟩ * Equiv.swap ⟨12, by decide⟩ ⟨14, by decide⟩ *
  Equiv.swap ⟨u₁.val, by omega⟩ ⟨15, by decide⟩ * Equiv.swap ⟨u₂.val, by omega⟩ ⟨18, by decide⟩
/-- Core 7-step swap subprotocol (`prep`, `condSwapSubProto 1`, `cleanup`) acting on `pbpMidWork`. -/
def pbpSwapCoreSubProto (n : ℕ) (u₁ u₂ : Fin 5) : SubProto 2 (2 * n) 30 :=
  (SubProto.single (.shuffle .alice (detPermSpec (prepSwapPerm u₁ u₂)))).seq
    ((liftSubProto embSwap30 (condSwapSubProto 1)).seq
      (SubProto.single (.shuffle .alice (detPermSpec (cleanupSwapPerm u₁ u₂)))))
/-- 26-step oblivious subprotocol conditionally swapping state cards `u₁, u₂` (`u₁ ≠ u₂`) controlled
by input bit `x v`, conserving all 15 auxiliary cards and restoring `inp` identically. -/
def pbpSwapSubProto {n : ℕ} (v : Fin n) (u₁ u₂ : Fin 5) : SubProto 2 (2 * n) 30 :=
  (SubProto.single (.move .alice (.inl ⟨2 * v.val, by omega⟩) (.inr ⟨5, by decide⟩))).seq
    ((SubProto.single (.move .alice (.inl ⟨2 * v.val + 1, by omega⟩) (.inr ⟨6, by decide⟩))).seq
      ((liftSubProto embCopy30 copy8SubProto).seq
        ((SubProto.single (.move .alice (.inr ⟨9, by decide⟩) (.inl ⟨2 * v.val, by omega⟩))).seq
          ((SubProto.single (.move .alice (.inr ⟨10, by decide⟩) (.inl ⟨2 * v.val + 1, by omega⟩))).seq
            (pbpSwapCoreSubProto n u₁ u₂)))))
/-- Intermediate workspace state after restoring input bit `b` from `copy8SubProto`. -/
def pbpMidWork (b : Bool) (s : Fin 5) : Fin 30 → Slot 2 := fun j =>
  if j.val < 5 then pbpWorkState s j
  else match j.val with
    | 5 => faceUpSlot heartSuit | 6 => faceUpSlot clubSuit | 7 => faceUpSlot heartSuit | 8 => faceUpSlot clubSuit
    | 11 => faceDownSlot (bitSuit b) | 12 => faceDownSlot (bitSuit (!b)) | 13 => faceUpSlot clubSuit
    | 16 => faceUpSlot clubSuit | 19 => faceUpSlot heartSuit | 20 => faceUpSlot clubSuit | _ => none
private theorem swap30_apply (a b x : Fin 30) :
    Equiv.swap a b x = if x = a then b else if x = b then a else x := by
  by_cases h1 : x = a; · subst h1; simp
  by_cases h2 : x = b; · subst h2; simp [h1]
  simp [h1, h2, Equiv.swap_apply_of_ne_of_ne]
private theorem prepSwapPerm_inv_eval (u₁ u₂ : Fin 5) (hne : u₁ ≠ u₂) (j : Fin 30) :
    (prepSwapPerm u₁ u₂)⁻¹ j =
      if j = ⟨u₂.val, by omega⟩ then ⟨18, by decide⟩ else if j = ⟨18, by decide⟩ then ⟨u₂.val, by omega⟩
      else if j = ⟨u₁.val, by omega⟩ then ⟨15, by decide⟩ else if j = ⟨15, by decide⟩ then ⟨u₁.val, by omega⟩
      else if j = ⟨12, by decide⟩ then ⟨17, by decide⟩ else if j = ⟨17, by decide⟩ then ⟨12, by decide⟩
      else if j = ⟨11, by decide⟩ then ⟨14, by decide⟩ else if j = ⟨14, by decide⟩ then ⟨11, by decide⟩ else j := by
  have hu12 : (⟨u₂.val, by omega⟩ : Fin 30) ≠ ⟨u₁.val, by omega⟩ := fun h =>
    hne (Fin.ext (by simpa using (congrArg Fin.val h).symm))
  have hne5 : ∀ (u : Fin 5) (k : ℕ) (hk : k < 30), 5 ≤ k → (⟨u.val, by omega⟩ : Fin 30) ≠ ⟨k, hk⟩ :=
    fun u k hk h5 e => by have := congrArg Fin.val e; dsimp at this; omega
  rw [show (prepSwapPerm u₁ u₂)⁻¹ = Equiv.swap ⟨u₂.val, by omega⟩ ⟨18, by decide⟩ *
      (Equiv.swap ⟨u₁.val, by omega⟩ ⟨15, by decide⟩ *
        (Equiv.swap ⟨12, by decide⟩ ⟨17, by decide⟩ * Equiv.swap ⟨11, by decide⟩ ⟨14, by decide⟩))
      by simp only [prepSwapPerm, mul_inv_rev, Equiv.swap_inv, mul_assoc],
    disjoint_swap_mul, disjoint_swap_mul, disjoint_swap_mul, swap30_apply]
  · exact ⟨by decide, by decide⟩
  · exact ⟨by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hne5], by decide⟩
  · exact ⟨by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hne5, hu12],
           by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, (hne5 _ _ _ _).symm]⟩
private theorem cleanupSwapPerm_inv_eval (u₁ u₂ : Fin 5) (hne : u₁ ≠ u₂) (j : Fin 30) :
    (cleanupSwapPerm u₁ u₂)⁻¹ j =
      if j = ⟨u₂.val, by omega⟩ then ⟨18, by decide⟩ else if j = ⟨18, by decide⟩ then ⟨u₂.val, by omega⟩
      else if j = ⟨u₁.val, by omega⟩ then ⟨15, by decide⟩ else if j = ⟨15, by decide⟩ then ⟨u₁.val, by omega⟩
      else if j = ⟨12, by decide⟩ then ⟨14, by decide⟩ else if j = ⟨14, by decide⟩ then ⟨12, by decide⟩
      else if j = ⟨11, by decide⟩ then ⟨17, by decide⟩ else if j = ⟨17, by decide⟩ then ⟨11, by decide⟩
      else if j = ⟨6, by decide⟩ then ⟨10, by decide⟩ else if j = ⟨10, by decide⟩ then ⟨6, by decide⟩
      else if j = ⟨5, by decide⟩ then ⟨9, by decide⟩ else if j = ⟨9, by decide⟩ then ⟨5, by decide⟩ else j := by
  have hu12 : (⟨u₂.val, by omega⟩ : Fin 30) ≠ ⟨u₁.val, by omega⟩ := fun h =>
    hne (Fin.ext (by simpa using (congrArg Fin.val h).symm))
  have hne5 : ∀ (u : Fin 5) (k : ℕ) (hk : k < 30), 5 ≤ k → (⟨u.val, by omega⟩ : Fin 30) ≠ ⟨k, hk⟩ :=
    fun u k hk h5 e => by have := congrArg Fin.val e; dsimp at this; omega
  rw [show (cleanupSwapPerm u₁ u₂)⁻¹ = Equiv.swap ⟨u₂.val, by omega⟩ ⟨18, by decide⟩ *
      (Equiv.swap ⟨u₁.val, by omega⟩ ⟨15, by decide⟩ * (Equiv.swap ⟨12, by decide⟩ ⟨14, by decide⟩ *
        (Equiv.swap ⟨11, by decide⟩ ⟨17, by decide⟩ *
          (Equiv.swap ⟨6, by decide⟩ ⟨10, by decide⟩ * Equiv.swap ⟨5, by decide⟩ ⟨9, by decide⟩))))
      by simp only [cleanupSwapPerm, mul_inv_rev, Equiv.swap_inv, mul_assoc],
    disjoint_swap_mul, disjoint_swap_mul, disjoint_swap_mul, disjoint_swap_mul, disjoint_swap_mul, swap30_apply]
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hne5], by decide⟩
  · exact ⟨by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hne5, hu12],
           by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, (hne5 _ _ _ _).symm]⟩
private theorem copy8_sec_bool (a b : Bool) :
    FinDist.Equiv ((runSubProto copy8SubProto (copy8Init a)).map Prod.snd)
      ((runSubProto copy8SubProto (copy8Init b)).map Prod.snd) := by
  cases a <;> cases b
  · exact FinDist.Equiv.refl _
  · exact theorem3_copy8_secure
  · exact theorem3_copy8_secure.symm
  · exact FinDist.Equiv.refl _
private theorem pbpSwapCore_stageOK {n : ℕ} (u₁ u₂ : Fin 5) (hne : u₁ ≠ u₂) :
    StageOK (pbpSwapCoreSubProto n u₁ u₂) (fun q : (Fin n → Bool) × Bool × Fin 5 => encodeInput2Card q.1)
      (fun q => ⟨encodeInput2Card q.1, pbpMidWork q.2.1 q.2.2⟩)
      (fun q => ⟨encodeInput2Card q.1, pbpWorkState (if q.2.1 then Equiv.swap u₁ u₂ q.2.2 else q.2.2)⟩) := by
  let S5 (q : (Fin n → Bool) × Bool × Fin 5) : TableState 2 (2 * n) 30 := ⟨encodeInput2Card q.1, pbpMidWork q.2.1 q.2.2⟩
  let S6 (q : (Fin n → Bool) × Bool × Fin 5) := (S5 q).permWork (prepSwapPerm u₁ u₂)
  let αs (s : Fin 5) : Fin 1 → Fin 2 := fun _ => if u₁ = s then heartSuit else clubSuit
  let βs (s : Fin 5) : Fin 1 → Fin 2 := fun _ => if u₂ = s then heartSuit else clubSuit
  let S7 (q : (Fin n → Bool) × Bool × Fin 5) :=
    patchState embSwap30 (S6 q) (condSwapFinal 1 q.2.1 (αs q.2.2) (βs q.2.2))
  let S8 (q : (Fin n → Bool) × Bool × Fin 5) : TableState 2 (2 * n) 30 :=
    ⟨encodeInput2Card q.1, pbpWorkState (if q.2.1 then Equiv.swap u₁ u₂ q.2.2 else q.2.2)⟩
  have hu1_lt : u₁.val < 5 := u₁.isLt; have hu2_lt : u₂.val < 5 := u₂.isLt
  have hne5 : ∀ (u : Fin 5) (k : ℕ) (hk : k < 30), 5 ≤ k → (⟨u.val, by omega⟩ : Fin 30) ≠ ⟨k, hk⟩ :=
    fun u k hk h5 e => by have := congrArg Fin.val e; dsimp at this; omega
  have hge_ne : ∀ (m : ℕ) (hm : m < 30), 5 ≤ m → (⟨m, hm⟩ : Fin 30) ≠ ⟨u₁.val, by omega⟩ ∧
      (⟨m, hm⟩ : Fin 30) ≠ ⟨u₂.val, by omega⟩ := fun m hm h5 => ⟨(hne5 u₁ m hm h5).symm, (hne5 u₂ m hm h5).symm⟩
  have hS6_patch : ∀ q, S6 q = patchState embSwap30 (S6 q) (condSwapInit 1 q.2.1 (αs q.2.2) (βs q.2.2)) :=
    fun q => eq_patchState_of_work embSwap30 (S6 q) _ fun k => by
      have hg := hge_ne (k.val + 13) (by omega) (by omega)
      rw [show embSwap30 k = ⟨k.val + 13, by omega⟩ from rfl]
      simp only [S6, S5, TableState.permWork, prepSwapPerm_inv_eval u₁ u₂ hne, hg.1, hg.2, ↓reduceIte]
      fin_cases k <;> first | rfl | simp [pbpMidWork, pbpWorkState, condSwapInit, αs, βs]
  have hS7_clean : ∀ q, (S7 q).permWork (cleanupSwapPerm u₁ u₂) = S8 q := fun q => by
    have hu12 : (⟨u₁.val, by omega⟩ : Fin 30) ≠ ⟨u₂.val, by omega⟩ := fun e =>
      hne (Fin.ext (by simpa using congrArg Fin.val e))
    refine TableState.ext rfl (funext fun j => ?_)
    simp only [TableState.permWork, cleanupSwapPerm_inv_eval u₁ u₂ hne]
    by_cases hj1 : j = ⟨u₁.val, by omega⟩
    · subst hj1; have hemb : (⟨15, by decide⟩ : Fin 30) = embSwap30 ⟨2, by decide⟩ := rfl
      simp only [hu12, hne5 u₁ 18 _ (by decide), ↓reduceIte, S7, hemb, patchState_work_emb,
        condSwapFinal, αs, βs, S8, pbpWorkState, hu1_lt, ↓reduceDIte]
      cases q.2.1; · simp
      simp [Fin.eta, show (u₂ = q.2.2) ↔ (u₁ = Equiv.swap u₁ u₂ q.2.2) from
        ⟨fun he => by rw [← he, Equiv.swap_apply_right], fun he => by
          have := congrArg (Equiv.swap u₁ u₂) he; rwa [Equiv.swap_apply_left, Equiv.swap_apply_self] at this⟩]
    by_cases hj2 : j = ⟨u₂.val, by omega⟩
    · subst hj2; have hemb : (⟨18, by decide⟩ : Fin 30) = embSwap30 ⟨5, by decide⟩ := rfl
      simp only [↓reduceIte, S7, hemb, patchState_work_emb, condSwapFinal, αs, βs, S8,
        pbpWorkState, hu2_lt, ↓reduceDIte]
      cases q.2.1; · simp
      simp [Fin.eta, show (u₁ = q.2.2) ↔ (u₂ = Equiv.swap u₁ u₂ q.2.2) from
        ⟨fun he => by rw [← he, Equiv.swap_apply_left], fun he => by
          have := congrArg (Equiv.swap u₁ u₂) he; rwa [Equiv.swap_apply_right, Equiv.swap_apply_self] at this⟩]
    have hS7_out : ∀ k : Fin 30, (k.val < 13 ∨ 19 ≤ k.val) →
        (S7 q).work k = pbpMidWork q.2.1 q.2.2 ((prepSwapPerm u₁ u₂)⁻¹ k) := fun k hk =>
      patchState_work_of_not_range embSwap30 (S6 q) _ k fun m e => by
        have := congrArg Fin.val e; simp only [embSwap30_val] at this; omega
    by_cases hjout : j.val < 5 ∨ 19 ≤ j.val
    · have hnot : j ≠ ⟨5, by decide⟩ ∧ j ≠ ⟨6, by decide⟩ ∧ j ≠ ⟨9, by decide⟩ ∧ j ≠ ⟨10, by decide⟩ ∧
          j ≠ ⟨11, by decide⟩ ∧ j ≠ ⟨12, by decide⟩ ∧ j ≠ ⟨14, by decide⟩ ∧ j ≠ ⟨15, by decide⟩ ∧
          j ≠ ⟨17, by decide⟩ ∧ j ≠ ⟨18, by decide⟩ := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; have := congrArg Fin.val e; dsimp at this; omega)
      simp only [hj1, hj2, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1,
        hnot.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2, ↓reduceIte]
      rw [hS7_out j (by omega), prepSwapPerm_inv_eval u₁ u₂ hne]
      simp only [hj1, hj2, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.1,
        hnot.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2, ↓reduceIte, pbpMidWork, S8]
      rcases hjout with hj5 | h19
      · simp only [hj5, ↓reduceIte, pbpWorkState, ↓reduceDIte]
        have hju1 : (⟨j.val, hj5⟩ : Fin 5) ≠ u₁ := fun e => hj1 (Fin.ext (show j.val = u₁.val from congrArg Fin.val e))
        have hju2 : (⟨j.val, hj5⟩ : Fin 5) ≠ u₂ := fun e => hj2 (Fin.ext (show j.val = u₂.val from congrArg Fin.val e))
        cases q.2.1; · rfl
        have hsw : ((⟨j.val, hj5⟩ : Fin 5) = Equiv.swap u₁ u₂ q.2.2) ↔ (⟨j.val, hj5⟩ : Fin 5) = q.2.2 :=
          ⟨fun he => by have := congrArg (Equiv.swap u₁ u₂) he
                        rwa [Equiv.swap_apply_of_ne_of_ne hju1 hju2, Equiv.swap_apply_self] at this,
           fun he => by rw [he, Equiv.swap_apply_of_ne_of_ne (he ▸ hju1) (he ▸ hju2)]⟩
        simp [hsw]
      · simp only [show ¬(j.val < 5) by omega, ↓reduceIte, pbpWorkState, ↓reduceDIte]
        rcases j with ⟨jv, hjl⟩; dsimp only at h19 ⊢
        rcases (by omega : jv = 19 ∨ jv = 20 ∨ (19 ≤ jv ∧ jv ≠ 19 ∧ jv ≠ 20)) with rfl | rfl | ⟨_, _, _⟩ <;>
          first | rfl | (split <;> first | omega | (split <;> first | rfl | omega))
    · have hex : ∃ k : Fin 14, j = ⟨k.val + 5, by omega⟩ := ⟨⟨j.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rcases hex with ⟨k, hj⟩; rw [hj] at hj1 hj2 ⊢
      have hS7_m : ∀ (m : ℕ) (hm : m < 30), m < 13 →
          (S7 q).work ⟨m, hm⟩ = pbpMidWork q.2.1 q.2.2 ((prepSwapPerm u₁ u₂)⁻¹ ⟨m, hm⟩) :=
        fun m hm h => hS7_out ⟨m, hm⟩ (Or.inl h)
      have hmid_c : ∀ (m : ℕ) (hm : m < 30), 5 ≤ m → m ≤ 12 → (S7 q).work ⟨m, hm⟩ =
          pbpMidWork q.2.1 q.2.2 (if m = 12 then ⟨17, by decide⟩ else if m = 11 then ⟨14, by decide⟩ else ⟨m, hm⟩) := by
        intro m hm h5 h12; rw [hS7_m m hm (by omega), prepSwapPerm_inv_eval u₁ u₂ hne]; have hg := hge_ne m hm h5
        have hne : ∀ (a : ℕ) (ha : a < 30), 13 ≤ a → (⟨m, hm⟩ : Fin 30) ≠ ⟨a, ha⟩ :=
          fun a ha h13 e => by have := congrArg Fin.val e; dsimp at this; omega
        simp only [hg.1, hg.2, hne 18 _ (by decide), hne 15 _ (by decide), hne 17 _ (by decide),
          hne 14 _ (by decide), ↓reduceIte, Fin.mk.injEq]
      let pe (m : Fin 6) := patchState_work_emb embSwap30 (S6 q)
        (condSwapFinal 1 q.2.1 (αs q.2.2) (βs q.2.2)) m
      fin_cases k <;> simp only [hj1, hj2, Fin.mk.injEq, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] <;>
        first
        | (rw [hmid_c _ _ (by decide) (by decide)]; rfl)
        | exact pe ⟨0, by decide⟩ | exact pe ⟨1, by decide⟩ | exact pe ⟨3, by decide⟩ | exact pe ⟨4, by decide⟩
        | (rw [hS7_m u₁.val _ (by omega), prepSwapPerm_inv_eval u₁ u₂ hne]
           simp only [hu12, hne5 u₁ 18 _ (by decide), ↓reduceIte]; rfl)
        | (rw [hS7_m u₂.val _ (by omega), prepSwapPerm_inv_eval u₁ u₂ hne]; simp only [↓reduceIte]; rfl)
  have hvis5 : ∀ p q, (S5 p).vis = (S5 q).vis := fun p q =>
    VisState.ext (funext fun i => by simp [TableState.vis, S5, encodeInput2Card, faceDownSlot, Slot.vis])
      (funext fun j => by
        cases p.2.1 <;> cases q.2.1 <;> simp [TableState.vis, S5, pbpMidWork, pbpWorkState] <;>
          split_ifs <;> first | rfl | (split <;> rfl))
  have hvis6 := fun p q => vis_permWork_congr (hvis5 p q) (prepSwapPerm u₁ u₂)
  have hvis8 : ∀ p q, (S8 p).vis = (S8 q).vis := fun p q =>
    VisState.ext (funext fun i => by simp [TableState.vis, S8, encodeInput2Card, faceDownSlot, Slot.vis])
      (funext fun j => by simp [TableState.vis, S8, pbpWorkState]; split_ifs <;> rfl)
  let ro5 : ∀ q i card, (S5 q).inp i = some card → encodeInput2Card q.1 i = some card := fun _ _ _ h => h
  have stg7 : StageOK (liftSubProto embSwap30 (condSwapSubProto 1)) (fun q => encodeInput2Card q.1) S6 S7 := by
    have h7 := stageOK_lift embSwap30 (condSwapSubProto 1) S6 (fun q => condSwapInit 1 q.2.1 (αs q.2.2) (βs q.2.2))
      (fun q => condSwapFinal 1 q.2.1 (αs q.2.2) (βs q.2.2))
      (fun q loc hr => theorem4_condSwap_correct 1 (by decide) q.2.1 (αs q.2.2) (βs q.2.2) loc hr)
      (fun _ _ => theorem4_condSwap_secure 1 (by decide) _ _ _ _ _ _) hvis6 ro5
    rwa [show (fun q => patchState embSwap30 (S6 q) (condSwapInit 1 q.2.1 (αs q.2.2) (βs q.2.2))) = S6 from
      funext fun q => (hS6_patch q).symm] at h7
  have stg6 := stageOK_detSingle (.shuffle .alice (detPermSpec (prepSwapPerm u₁ u₂)))
    (fun _ _ h => by cases h; rfl) S5 S6 (fun _ => rfl) hvis6
    (fun p q => congrArg VisState.inpVis (hvis5 p q)) ro5 ro5
  have stg8 := stageOK_detSingle (.shuffle .alice (detPermSpec (cleanupSwapPerm u₁ u₂)))
    (fun _ _ h => by cases h; rfl) S7 S8 hS7_clean hvis8
    (fun p q => show (S6 p).vis.inpVis = (S6 q).vis.inpVis from congrArg VisState.inpVis (hvis6 p q)) ro5 ro5
  exact stageOK_seq stg6 (stageOK_seq stg7 stg8)
private theorem pbpSwapSubProto_stageOK {n : ℕ} (v : Fin n) (u₁ u₂ : Fin 5) (hne : u₁ ≠ u₂) :
    StageOK (pbpSwapSubProto v u₁ u₂) (fun p : (Fin n → Bool) × Fin 5 => encodeInput2Card p.1)
      (fun p => ⟨encodeInput2Card p.1, pbpWorkState p.2⟩)
      (fun p => ⟨encodeInput2Card p.1, pbpWorkState (if p.1 v then Equiv.swap u₁ u₂ p.2 else p.2)⟩) := by
  let i0 : Fin (2 * n) := ⟨2 * v.val, by omega⟩; let i1 : Fin (2 * n) := ⟨2 * v.val + 1, by omega⟩
  let S0 (p : (Fin n → Bool) × Fin 5) : TableState 2 (2 * n) 30 := ⟨encodeInput2Card p.1, pbpWorkState p.2⟩
  let S1 (p : (Fin n → Bool) × Fin 5) := (S0 p).moveSlot (.inl i0) (.inr ⟨5, by decide⟩)
  let S2 (p : (Fin n → Bool) × Fin 5) := (S1 p).moveSlot (.inl i1) (.inr ⟨6, by decide⟩)
  let S3 (p : (Fin n → Bool) × Fin 5) := patchState embCopy30 (S2 p) (copy8Final (p.1 v))
  let S4 (p : (Fin n → Bool) × Fin 5) := (S3 p).moveSlot (.inr ⟨9, by decide⟩) (.inl i0)
  let S5 (p : (Fin n → Bool) × Fin 5) : TableState 2 (2 * n) 30 := ⟨encodeInput2Card p.1, pbpMidWork (p.1 v) p.2⟩
  let S8 (p : (Fin n → Bool) × Fin 5) := S0 (p.1, if p.1 v then Equiv.swap u₁ u₂ p.2 else p.2)
  have hne_v : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hS1_eq : ∀ p, S1 p = ⟨fun i => if i = i0 then none else encodeInput2Card p.1 i,
      fun j => if j = ⟨5, by decide⟩ then faceDownSlot (bitSuit (p.1 v)) else pbpWorkState p.2 j⟩ := fun p => by
    have h := moveSlot_inp_to_work (S0 p) i0 ⟨5, by decide⟩ rfl
    simpa [S1, S0, i0, encodeInput2Card, show (2 * v.val) % 2 = 0 by omega,
      show (⟨(2 * v.val) / 2, by omega⟩ : Fin n) = v from Fin.ext (by dsimp; omega)] using h
  have hS2_eq : ∀ p, S2 p = ⟨fun i => if i = i1 then none else (S1 p).inp i,
      fun j => if j = ⟨6, by decide⟩ then faceDownSlot (bitSuit (!(p.1 v))) else (S1 p).work j⟩ := fun p => by
    have h := moveSlot_inp_to_work (S1 p) i1 ⟨6, by decide⟩ (by rw [hS1_eq]; rfl)
    simpa [S2, hS1_eq, i1, hne_v.symm, encodeInput2Card,
      show (⟨(2 * v.val + 1) / 2, by omega⟩ : Fin n) = v from Fin.ext (by dsimp; omega)] using h
  have hS2_patch : ∀ p, S2 p = patchState embCopy30 (S2 p) (copy8Init (p.1 v)) := fun p =>
    eq_patchState_of_work embCopy30 (S2 p) _ fun k => by
      fin_cases k <;> simp only [hS2_eq, hS1_eq, embCopy30, copy8Init, pbpWorkState] <;> rfl
  have hS3_i0 : ∀ p, (S3 p).inp i0 = none := fun p => by
    change (S2 p).inp i0 = none; rw [hS2_eq, hS1_eq]; simp [hne_v]
  have hS4_eq : ∀ p, S4 p = ⟨fun i => if i = i1 then none else encodeInput2Card p.1 i,
      fun j => if j = ⟨9, by decide⟩ then none else (S3 p).work j⟩ := fun p => by
    have h := moveSlot_work_to_inp (S3 p) ⟨9, by decide⟩ i0 (hS3_i0 p)
    rw [show (S3 p).work ⟨9, by decide⟩ = faceDownSlot (bitSuit (p.1 v)) from
      patchState_work_emb embCopy30 (S2 p) (copy8Final (p.1 v)) ⟨4, by decide⟩] at h
    refine h.trans (TableState.ext (funext fun i => ?_) rfl)
    by_cases hi0 : i = i0
    · subst hi0; simp [encodeInput2Card, i0, show (2 * v.val) % 2 = 0 by omega, hne_v]
    · simp only [hi0, ↓reduceIte]; change (S2 p).inp i = _; rw [hS2_eq, hS1_eq]; simp only [hi0, ↓reduceIte]
  have hS4_step : ∀ p, (S4 p).moveSlot (.inr ⟨10, by decide⟩) (.inl i1) = S5 p := fun p => by
    have h := moveSlot_work_to_inp (S4 p) ⟨10, by decide⟩ i1 (by rw [hS4_eq]; simp)
    rw [show (S4 p).work ⟨10, by decide⟩ = faceDownSlot (bitSuit (!(p.1 v))) by
      rw [hS4_eq]; exact patchState_work_emb embCopy30 (S2 p) (copy8Final (p.1 v)) ⟨5, by decide⟩] at h
    refine h.trans (TableState.ext (funext fun i => ?_) (funext fun j => ?_))
    · by_cases hi1 : i = i1
      · subst hi1; simp [S5, encodeInput2Card, i1,
          show (⟨(2 * v.val + 1) / 2, by omega⟩ : Fin n) = v from Fin.ext (by dsimp; omega)]
      · simp [S5, hi1, hS4_eq]
    · dsimp only [S5, pbpMidWork]; rw [hS4_eq]; dsimp only
      by_cases hmem : 5 ≤ j.val ∧ j.val < 13
      · rcases (⟨⟨j.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩ : ∃ k : Fin 8, j = embCopy30 k) with ⟨k, rfl⟩
        rw [patchState_work_emb]; fin_cases k <;> rfl
      · have hnr : ∀ k : Fin 8, embCopy30 k ≠ j := fun k e => by
          have := congrArg Fin.val e; simp only [embCopy30_val] at this; omega
        have hne_s : j ≠ ⟨5, by decide⟩ ∧ j ≠ ⟨6, by decide⟩ ∧ j ≠ ⟨9, by decide⟩ ∧ j ≠ ⟨10, by decide⟩ := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e; have := congrArg Fin.val e; dsimp at this; omega)
        simp only [hne_s.2.2.1, hne_s.2.2.2, ↓reduceIte]
        rw [patchState_work_of_not_range embCopy30 _ _ j hnr, hS2_eq, hS1_eq]
        simp only [hne_s.1, hne_s.2.1, ↓reduceIte]
        by_cases hlt : j.val < 5; · simp [hlt]
        simp only [hlt, ↓reduceIte, pbpWorkState, ↓reduceDIte]; rcases j with ⟨jv, hjl⟩; dsimp only at hmem hlt ⊢
        rcases (by omega : jv = 13 ∨ jv = 16 ∨ jv = 19 ∨ jv = 20 ∨
          (13 ≤ jv ∧ jv ≠ 13 ∧ jv ≠ 16 ∧ jv ≠ 19 ∧ jv ≠ 20)) with rfl | rfl | rfl | rfl | ⟨_, _, _, _, _⟩ <;>
          first | rfl | (split <;> first | omega | (split <;> first | rfl | omega))
  have hro_S1 : ∀ p i card, (S1 p).inp i = some card → encodeInput2Card p.1 i = some card := fun p i card h => by
    rw [hS1_eq] at h; dsimp at h; split_ifs at h; exact h
  have hro_S2 : ∀ p i card, (S2 p).inp i = some card → encodeInput2Card p.1 i = some card := fun p i card h => by
    rw [hS2_eq] at h; dsimp at h; split_ifs at h; exact hro_S1 p i card h
  have hro_S4 : ∀ p i card, (S4 p).inp i = some card → encodeInput2Card p.1 i = some card := fun p i card h => by
    rw [hS4_eq] at h; dsimp at h; split_ifs at h; exact h
  have hvis0 : ∀ p q, (S0 p).vis = (S0 q).vis := fun p q =>
    VisState.ext (funext fun i => by simp [TableState.vis, S0, encodeInput2Card, faceDownSlot, Slot.vis])
      (funext fun j => by simp [TableState.vis, S0, pbpWorkState]; split_ifs <;> rfl)
  have hvis1 := fun p q => vis_moveSlot_congr (hvis0 p q) (.inl i0) (.inr ⟨5, by decide⟩)
  have hvis2 := fun p q => vis_moveSlot_congr (hvis1 p q) (.inl i1) (.inr ⟨6, by decide⟩)
  have hvis3 : ∀ p q, (S3 p).vis = (S3 q).vis := fun p q =>
    vis_patchState_congr embCopy30 (hvis2 p q) (VisState.ext (funext fun i => Fin.elim0 i)
      (funext fun j => by cases p.1 v <;> cases q.1 v <;> fin_cases j <;> rfl))
  have hvis4 := fun p q => vis_moveSlot_congr (hvis3 p q) (.inr ⟨9, by decide⟩) (.inl i0)
  have hvis5 : ∀ p q, (S5 p).vis = (S5 q).vis := fun p q => by
    rw [← hS4_step p, ← hS4_step q]; exact vis_moveSlot_congr (hvis4 p q) _ _
  let ro0 : ∀ p i card, (S0 p).inp i = some card → encodeInput2Card p.1 i = some card := fun _ _ _ h => h
  have stg3 : StageOK (liftSubProto embCopy30 copy8SubProto) (fun p => encodeInput2Card p.1) S2 S3 := by
    have h3 := stageOK_lift embCopy30 copy8SubProto S2 (fun p => copy8Init (p.1 v))
      (fun p => copy8Final (p.1 v)) (fun p loc hr => theorem3_copy8_correct (p.1 v) loc hr)
      (fun p q => copy8_sec_bool (p.1 v) (q.1 v)) hvis2 hro_S2
    rwa [show (fun p => patchState embCopy30 (S2 p) (copy8Init (p.1 v))) = S2 from
      funext fun p => (hS2_patch p).symm] at h3
  have hc := pbpSwapCore_stageOK (n := n) u₁ u₂ hne
  let liftF (p : (Fin n → Bool) × Fin 5) : (Fin n → Bool) × Bool × Fin 5 := (p.1, p.1 v, p.2)
  have stgC : StageOK (pbpSwapCoreSubProto n u₁ u₂) (fun p => encodeInput2Card p.1) S5 S8 :=
    ⟨fun p st hr => hc.final_eq (liftF p) st hr, fun p q => hc.trace_equiv (liftF p) (liftF q),
     fun p t st hr => hc.read_only (liftF p) t st hr,
     let ⟨sc, hsc⟩ := hc.sched; ⟨sc, fun p t st hr => hsc (liftF p) t st hr⟩⟩
  have stg1 := stageOK_detSingle (.move .alice (.inl i0) (.inr ⟨5, by decide⟩)) (fun _ _ h => by cases h)
    S0 S1 (fun _ => rfl) hvis1 (fun p q => congrArg VisState.inpVis (hvis0 p q)) ro0 hro_S1
  have stg2 := stageOK_detSingle (.move .alice (.inl i1) (.inr ⟨6, by decide⟩)) (fun _ _ h => by cases h)
    S1 S2 (fun _ => rfl) hvis2 (fun p q => congrArg VisState.inpVis (hvis1 p q)) hro_S1 hro_S2
  have stg4 := stageOK_detSingle (.move .alice (.inr ⟨9, by decide⟩) (.inl i0)) (fun _ _ h => by cases h)
    S3 S4 (fun _ => rfl) hvis4 (fun p q => congrArg VisState.inpVis (hvis3 p q)) hro_S2 hro_S4
  have stg5 := stageOK_detSingle (.move .alice (.inr ⟨10, by decide⟩) (.inl i1)) (fun _ _ h => by cases h)
    S4 S5 hS4_step hvis5 (fun p q => congrArg VisState.inpVis (hvis4 p q)) hro_S4 ro0
  exact stageOK_seq stg1 (stageOK_seq stg2 (stageOK_seq stg3 (stageOK_seq stg4 (stageOK_seq stg5 stgC))))
/-- Compiles a list of conditional swaps `(v, u₁, u₂)` into an oblivious subprotocol on `30` slots. -/
def pbpSwapListSubProto {n : ℕ} : List (Fin n × Fin 5 × Fin 5) → SubProto 2 (2 * n) 30
  | [] => SubProto.nil | (v, u₁, u₂) :: rest => (pbpSwapSubProto v u₁ u₂).seq (pbpSwapListSubProto rest)
/-- Evaluates a list of conditional swaps `(v, u₁, u₂)` on state `s : Fin 5`. -/
def evalSwapList {n : ℕ} (x : Fin n → Bool) : List (Fin n × Fin 5 × Fin 5) → Fin 5 → Fin 5
  | [], s => s | (v, u₁, u₂) :: rest, s => evalSwapList x rest (if x v then Equiv.swap u₁ u₂ s else s)
private theorem pbpSwapListSubProto_stageOK {n : ℕ} (sws : List (Fin n × Fin 5 × Fin 5))
    (hne : ∀ e ∈ sws, e.2.1 ≠ e.2.2) :
    (pbpSwapListSubProto sws).steps = 26 * sws.length ∧
    StageOK (pbpSwapListSubProto sws) (fun p : (Fin n → Bool) × Fin 5 => encodeInput2Card p.1)
      (fun p => ⟨encodeInput2Card p.1, pbpWorkState p.2⟩)
      (fun p => ⟨encodeInput2Card p.1, pbpWorkState (evalSwapList p.1 sws p.2)⟩) := by
  induction sws with
  | nil => exact ⟨rfl, stageOK_nil (fun _ _ _ h => h)⟩
  | cons e rest ih =>
    rcases e with ⟨v, u₁, u₂⟩
    have hhead := pbpSwapSubProto_stageOK v u₁ u₂ (hne _ List.mem_cons_self)
    have htail := ih (fun a ha => hne a (List.mem_cons_of_mem _ ha))
    let nx (p : (Fin n → Bool) × Fin 5) := (p.1, if p.1 v then Equiv.swap u₁ u₂ p.2 else p.2)
    refine ⟨by simp [pbpSwapListSubProto, SubProto.seq, show (pbpSwapSubProto v u₁ u₂).steps = 26 from rfl, htail.1]
               omega,
      stageOK_seq hhead ⟨fun p st hr => htail.2.final_eq (nx p) st hr, fun p q => htail.2.trace_equiv (nx p) (nx q),
        fun p t st hr => htail.2.read_only (nx p) t st hr,
        let ⟨sc, hsc⟩ := htail.2.sched; ⟨sc, fun p t st hr => hsc (nx p) t st hr⟩⟩⟩
/-- Flattens a normalized `RestrictedPBP n 5` into its conditional swap list (`≤ 4 * P.len` swaps). -/
def pbpToSwapList {n : ℕ} (P : RestrictedPBP n 5) : List (Fin n × Fin 5 × Fin 5) :=
  (List.finRange P.len).flatMap fun i => (perm5ToSwaps (P.perm1 i)).map fun p => (P.var i, p)
/-- **Theorem 6 Construction:** Explicit 15-card (`30`-slot) oblivious card protocol simulating `P`. -/
def pbp5ToProtocol {n : ℕ} (P : RestrictedPBP n 5) : ObliviousProtocol 2 (2 * n) 30 where
  toSubProto := pbpSwapListSubProto (pbpToSwapList P); initDeck := pbpWorkState 0
  outputOf st := (List.finRange 5).any fun s =>
    P.accept s && decide (st.work ⟨s.val, by omega⟩ = faceDownSlot heartSuit)
/-- **Theorem 6 (`5-PBP ⊆ SP` with 15 Auxiliary Cards).** -/
theorem theorem6_pbp5_subset_sp {L : BoolLang} (h5 : In5PBP L) : InCardSP (fun _ => 15) L := by
  obtain ⟨P, hlen, hnorm, heval⟩ := h5
  have hspec : ∀ n, (pbp5ToProtocol (P n)).steps ≤ 104 * (P n).len ∧
      Computes (pbp5ToProtocol (P n)) encodeInput2Card (L n) ∧
      CommittedSecure (pbp5ToProtocol (P n)) encodeInput2Card ∧ IsReadOnly (pbp5ToProtocol (P n)) encodeInput2Card ∧
      InputScheduleOblivious (pbp5ToProtocol (P n)) encodeInput2Card := fun n => by
    have hne : ∀ e ∈ pbpToSwapList (P n), e.2.1 ≠ e.2.2 := fun e he => by
      simp only [pbpToSwapList, List.mem_flatMap, List.mem_map] at he
      rcases he with ⟨i, _, p, hp, rfl⟩; exact (perm5ToSwaps_spec ((P n).perm1 i)).2.2 p hp
    have hsl := pbpSwapListSubProto_stageOK (pbpToSwapList (P n)) hne
    have hflat_len : (pbpToSwapList (P n)).length ≤ 4 * (P n).len := by
      have haux : ∀ l : List (Fin (P n).len), (l.flatMap fun i =>
          (perm5ToSwaps ((P n).perm1 i)).map fun p => ((P n).var i, p)).length ≤ 4 * l.length := fun l => by
        induction l with | nil => simp | cons a _ ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          have := (perm5ToSwaps_spec ((P n).perm1 a)).2.1; omega
      simpa [pbpToSwapList] using haux (List.finRange (P n).len)
    have heval_swaps : ∀ x s, evalSwapList x (pbpToSwapList (P n)) s =
        (P n).toLayeredBP.evalRange 0 (P n).len (by simp [RestrictedPBP.toLayeredBP]) s x := fun x => by
      have hsw_app : ∀ l₁ l₂ s, evalSwapList x (l₁ ++ l₂) s = evalSwapList x l₂ (evalSwapList x l₁ s) := fun l₁ => by
        induction l₁ with | nil => intro _ _; rfl | cons a _ ih => rcases a with ⟨_, _, _⟩; exact fun l₂ _ => ih l₂ _
      have hsw_one : ∀ v (sw : List (Fin 5 × Fin 5)) s,
          evalSwapList x (sw.map fun p => (v, p)) s = (if x v then swapsProd sw else 1) s := fun v sw => by
        induction sw with | nil => intro _; cases x v <;> rfl | cons p t ih =>
          intro s; simp only [List.map_cons, evalSwapList, ih]
          cases x v <;> simp [show swapsProd (p :: t) = swapsProd t * Equiv.swap p.1 p.2 by
            simpa [swapsProd] using swapsProd_append [p] t, Equiv.Perm.mul_apply]
      have hrec : ∀ (k : ℕ) (hk : k ≤ (P n).len) s,
          evalSwapList x (((List.finRange (P n).len).drop ((P n).len - k)).flatMap
            fun i => (perm5ToSwaps ((P n).perm1 i)).map fun p => ((P n).var i, p)) s =
          (P n).toLayeredBP.evalRange ((P n).len - k) k (by simp [RestrictedPBP.toLayeredBP]; omega) s x := fun k => by
        induction k with | zero => intro _ _; rw [List.drop_eq_nil_iff.mpr (by simp)]; rfl | succ k ih =>
          intro hk s
          rw [show (List.finRange (P n).len).drop ((P n).len - (k + 1)) =
                ⟨(P n).len - (k + 1), by omega⟩ :: (List.finRange (P n).len).drop ((P n).len - k) by
                rw [List.drop_eq_getElem_cons (by simp; omega)]; simp only [List.getElem_finRange]; congr 2; omega,
              List.flatMap_cons, hsw_app, hsw_one, (perm5ToSwaps_spec _).1]
          have hc : ∀ a b (ha : a + k ≤ (P n).toLayeredBP.len) (hb : b + k ≤ (P n).toLayeredBP.len) u, a = b →
              (P n).toLayeredBP.evalRange a k ha u x = (P n).toLayeredBP.evalRange b k hb u x :=
            fun _ _ _ _ _ e => by subst e; rfl
          simp only [LayeredBP.evalRange]
          rw [hc _ ((P n).len - k) _ (by simp [RestrictedPBP.toLayeredBP]; omega) _ (by omega), ← ih (by omega)]
          simp only [RestrictedPBP.toLayeredBP]
          rcases Bool.eq_false_or_eq_true (x ((P n).var ⟨(P n).len - (k + 1), by omega⟩)) with hx | hx <;>
            simp [hx, (hnorm n).1]
      intro s; unfold pbpToSwapList; simpa using hrec (P n).len (Nat.le_refl _) s
    refine ⟨by dsimp [pbp5ToProtocol]; omega, fun x st hr => ?_, fun x₁ x₂ => ?_,
      fun x t st hr => hsl.2.read_only (x, 0) t st hr, ?_⟩
    · rw [hsl.2.final_eq (x, 0) st hr, heval_swaps, ← heval n x, ← (hnorm n).2]
      dsimp only [pbp5ToProtocol, RestrictedPBP.eval, LayeredBP.eval]
      set sf := (P n).toLayeredBP.evalRange 0 (P n).len (by simp [RestrictedPBP.toLayeredBP]) (P n).start x
      change ((List.finRange 5).any fun s => (P n).accept s &&
        decide (pbpWorkState sf ⟨s.val, by omega⟩ = faceDownSlot heartSuit)) = (P n).accept sf
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq, pbpWorkState]; constructor
      · rintro ⟨s, hacc, heq⟩; simp only [s.isLt, ↓reduceDIte, Fin.eta] at heq
        split_ifs at heq with hs; · rw [← hs]; exact hacc
        simp [faceDownSlot, clubSuit, heartSuit] at heq
      · intro hacc; exact ⟨sf, hacc, by simp [sf.isLt, Fin.eta]⟩
    · have hq : ∀ y, (runProtocol (pbp5ToProtocol (P n)) (encodeInput2Card y)).map Prod.snd =
          ((runSubProto (pbp5ToProtocol (P n)).toSubProto ⟨encodeInput2Card y, pbpWorkState 0⟩).map Prod.snd).map
            (List.cons (TableState.vis ⟨encodeInput2Card y, pbpWorkState 0⟩)) := fun _ => by
        simp only [runProtocol, FinDist.map_map]; rfl
      have hv : (TableState.vis (⟨encodeInput2Card x₁, pbpWorkState 0⟩ : TableState 2 (2 * n) 30)) =
          (TableState.vis ⟨encodeInput2Card x₂, pbpWorkState 0⟩) :=
        VisState.ext (funext fun i => by simp [TableState.vis, encodeInput2Card, faceDownSlot, Slot.vis]) rfl
      rw [hq x₁, hq x₂, hv]; exact FinDist.Equiv.pushforward _ (hsl.2.trace_equiv (x₁, 0) (x₂, 0))
    · obtain ⟨sc, hsc⟩ := hsl.2.sched; exact ⟨sc, fun x t st hr => hsc (x, 0) t st hr⟩
  have henc2 : ∀ n, encodeInput2CardC (m := n) (le_refl 2) = encodeInput2Card := fun _ => funext encodeInput2CardC_two
  exact ⟨2, le_refl 2, fun n => pbp5ToProtocol (P n), polyBounded_mono (polyBounded_const_mul 104 hlen)
    (fun n => (hspec n).1), fun n => by rw [henc2 n]; exact (hspec n).2.1,
    fun n => by rw [henc2 n]; exact (hspec n).2.2.1, fun n => by rw [henc2 n]; exact (hspec n).2.2.2.1,
    fun n => by rw [henc2 n]; exact (hspec n).2.2.2.2, fun n s₁ s₂ hw => by simp [pbp5ToProtocol, hw]⟩
end PNP.DvorakKoucky21BarringtonSimTheorem

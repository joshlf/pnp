/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Vi0AC0Extract

/-!
# `V⁰` General Polarity Witnessing (`ViProof 0 → AC⁰`) & Unconditional `V⁰ ⊊ V¹`

Establishes soundness of `vi0_extract` across all `Σ^B_0`, `Σ^B_1`, and `Π^B_1` sequents
(`vi0_extract_sound`, `vi0_general_witnessing`) and derives the unconditional `V⁰ ⊊ V¹` arithmetic
separation (`vi0_sigmaB1_witnessing_in_ac0`, `vi0_cannot_prove_parity`, `vi0_strictly_below_vi1`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
/-- Unfolding `inLeftSlot` across a cons-headed antecedent list. -/
@[simp] theorem filterMap_inLeftSlot_cons (φ : SOFormula) (Γ : List SOFormula) :
    (φ :: Γ).filterMap inLeftSlot =
      (if isStrictSigmaB1 φ then [(true, φ)] else []) ++ Γ.filterMap inLeftSlot := by
  simp only [List.filterMap_cons, inLeftSlot]; split_ifs <;> simp

/-- Unfolding `inRightSlot` across a cons-headed succedent list. -/
@[simp] theorem filterMap_inRightSlot_cons (φ : SOFormula) (Δ : List SOFormula) :
    (φ :: Δ).filterMap inRightSlot =
      (if isStrictPiB1 φ then [(false, φ)] else []) ++ Δ.filterMap inRightSlot := by
  simp only [List.filterMap_cons, inRightSlot]; split_ifs <;> simp

/-- Existential witness satisfaction: at least one slot in `ts` is satisfied by its paired
witness in `ws`. -/
def ExistsCheckH0 (ρ : Nat → Nat) (σ : Nat → Word)
    (ts : List (Bool × SOFormula)) (ws : List HVal0) : Prop :=
  ∃ p ∈ ts.zip ws, evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true

private theorem mem_zip_append_iff {α β : Type _} {a b : List α} {x y : List β}
    (h1 : x.length = a.length) (_h2 : y.length = b.length) (p : α × β) :
    p ∈ (a ++ b).zip (x ++ y) ↔ p ∈ a.zip x ∨ p ∈ b.zip y := by
  induction a generalizing x with
  | nil =>
      cases x with
      | nil => simp
      | cons _ _ => simp at h1
  | cons u us ih =>
      cases x with
      | nil => simp at h1
      | cons v vs =>
          simp only [List.cons_append, List.zip_cons_cons, List.mem_cons]
          rw [ih (Nat.succ.inj h1), or_assoc]

private theorem firstIdx0_spec_loc (bound : Nat) (P : Nat → Bool)
    (hex : ∃ m < bound, P m = true) :
    firstIdx0 bound P < bound ∧ P (firstIdx0 bound P) = true ∧ True := by
  dsimp only [firstIdx0]
  cases hf : (List.range bound).find? P with
  | none =>
      exfalso
      rcases hex with ⟨m, hm, hPm⟩
      have hn := List.find?_eq_none.mp hf m (List.mem_range.mpr hm)
      rw [hPm] at hn; exact absurd rfl hn
  | some k =>
      exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf), List.find?_some hf, trivial⟩

private theorem zip_map_exists {α β : Type _} (f : β → β) :
    ∀ {xs : List α} {ys : List β} {p : α × β},
      ys.length = xs.length → p ∈ xs.zip (ys.map f) → ∃ y₀, p.2 = f y₀ ∧ (p.1, y₀) ∈ xs.zip ys
  | [], _, _, _, hp => by simp at hp
  | x :: xs, [], _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, p, hlen, hp => by
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact ⟨y, rfl, by simp⟩
      · obtain ⟨y₀, hy, hm⟩ := zip_map_exists f (Nat.succ.inj hlen) htl
        exact ⟨y₀, hy, List.mem_cons_of_mem _ hm⟩

private theorem mem_zip_map {α β : Type _} (f : β → β) :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β},
      ys.length = xs.length → (a, b) ∈ xs.zip ys → (a, f b) ∈ xs.zip (ys.map f)
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, hlen, hp => by
      simp only [List.zip_cons_cons, List.mem_cons, List.map_cons] at hp ⊢
      rcases hp with hEq | htl
      · cases hEq; exact Or.inl rfl
      · exact Or.inr (mem_zip_map f (Nat.succ.inj hlen) htl)

private theorem mem_zip_zipWith_left {α β : Type _} (f : β → β → β) :
    ∀ {xs : List α} {ys zs : List β} {a : α} {b : β},
      ys.length = xs.length → zs.length = xs.length →
      (a, b) ∈ xs.zip ys → ∃ c, (a, f b c) ∈ xs.zip (List.zipWith f ys zs)
  | [], _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, hy, _, _ => by simp at hy
  | _ :: _, _ :: _, [], _, _, _, hz, _ => by simp at hz
  | _ :: _, _ :: _, c :: _, _, _, hy, hz, hp => by
      simp only [List.zip_cons_cons, List.mem_cons, List.zipWith_cons_cons] at hp ⊢
      rcases hp with hEq | htl
      · cases hEq; exact ⟨c, Or.inl rfl⟩
      · obtain ⟨c', hc'⟩ := mem_zip_zipWith_left f (Nat.succ.inj hy) (Nat.succ.inj hz) htl
        exact ⟨c', Or.inr hc'⟩

private theorem mem_zip_zipWith_right {α β : Type _} (f : β → β → β) :
    ∀ {xs : List α} {ys zs : List β} {a : α} {c : β},
      ys.length = xs.length → zs.length = xs.length →
      (a, c) ∈ xs.zip zs → ∃ b, (a, f b c) ∈ xs.zip (List.zipWith f ys zs)
  | [], _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, hy, _, _ => by simp at hy
  | _ :: _, b :: _, [], _, _, _, hz, _ => by simp at hz
  | _ :: _, b :: _, _ :: _, _, _, hy, hz, hp => by
      simp only [List.zip_cons_cons, List.mem_cons, List.zipWith_cons_cons] at hp ⊢
      rcases hp with hEq | htl
      · cases hEq; exact ⟨b, Or.inl rfl⟩
      · obtain ⟨b', hb'⟩ := mem_zip_zipWith_right f (Nat.succ.inj hy) (Nat.succ.inj hz) htl
        exact ⟨b', Or.inr hb'⟩

private theorem numTermHasVar_of_maxVar_lt :
    ∀ {z : Nat} {t : NumTerm}, t.maxVar < z → numTermHasVar z t = false
  | z, .var y, h => by simp [numTermHasVar, NumTerm.maxVar] at h ⊢; omega
  | _, .zero, _ | _, .one, _ | _, .len _, _ => rfl
  | z, .add a b, h | z, .mul a b, h => by
      dsimp only [NumTerm.maxVar] at h
      simp [numTermHasVar, numTermHasVar_of_maxVar_lt (z := z) (t := a) (by omega),
        numTermHasVar_of_maxVar_lt (z := z) (t := b) (by omega)]

/-- Eliminate `checkH0` on a `Σ^B_0` formula (`hasNoStrQuant = true`) when its truth value
contradicts polarity `pol`. -/
theorem checkH0_false_of_hasNoStrQuant_eq {pol : Bool} {φ : SOFormula}
    (hns : hasNoStrQuant φ = true) (h : HVal0) {ρ : Nat → Nat} {σ : Nat → Word}
    (hfail : if pol then ¬ satSO ρ σ φ else satSO ρ σ φ) :
    evalSymBool0 ρ σ (checkH0 pol φ h) = true → False := by
  intro hc
  have hs := (checkH0_hasNoStrQuant_iff hns h ρ σ).mp hc
  cases pol
  · simp only [Bool.false_eq_true, ↓reduceIte] at hfail
    exact hs hfail
  · exact hfail hs

/-- Updating a fresh numeric variable strictly above `L` preserves `satSOLenCtx`. -/
theorem satSOLenCtx_updateNum_fresh' {z v : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {L : List (Nat × NumTerm)} (hL : satSOLenCtx ρ σ L) (hz : ∀ p ∈ L, p.2.maxVar < z) :
    satSOLenCtx (updateEnv ρ z v) σ L := by
  intro p hp
  rw [SecondOrderPSpaceExpArith.eval_update_fresh z v ρ σ p.2 (hz p hp)]
  exact hL p hp

/-- Split `AllCheckH0 ρ σ (t :: ts) hs` into head satisfaction and tail `AllCheckH0`. -/
theorem allCheckH0_cons_split {ρ : Nat → Nat} {σ : Nat → Word}
    {t : Bool × SOFormula} {ts : List (Bool × SOFormula)} {hs : List HVal0}
    (h : AllCheckH0 ρ σ (t :: ts) hs) :
    evalSymBool0 ρ σ (checkH0 t.1 t.2 (hs.headD .unit)) = true ∧ AllCheckH0 ρ σ ts (hs.drop 1) := by
  rcases h with ⟨hlen, hmem⟩
  cases hs with
  | nil => simp at hlen
  | cons x xs =>
      simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, List.zip_cons_cons,
        List.mem_cons] at hmem ⊢
      exact ⟨hmem (t, x) (Or.inl rfl), ⟨Nat.succ.inj hlen, fun p hp => hmem p (Or.inr hp)⟩⟩

/-- Construct `AllCheckH0 ρ σ (t :: ts) (h :: hs)`. -/
theorem allCheckH0_cons_mk {ρ : Nat → Nat} {σ : Nat → Word}
    {t : Bool × SOFormula} {ts : List (Bool × SOFormula)} {h : HVal0} {hs : List HVal0}
    (hh : evalSymBool0 ρ σ (checkH0 t.1 t.2 h) = true) (hhs : AllCheckH0 ρ σ ts hs) :
    AllCheckH0 ρ σ (t :: ts) (h :: hs) := by
  refine ⟨by simp [hhs.1], fun p hp => ?_⟩
  rw [List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | htail
  · exact hh
  · exact hhs.2 p htail

/-- Insert a satisfied input witness at `a.length` inside `a ++ b`. -/
theorem allCheckH0_insertAt {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {t : Bool × SOFormula}
    {hs : List HVal0} {h : HVal0}
    (hhs : AllCheckH0 ρ σ (a ++ b) hs)
    (hh : evalSymBool0 ρ σ (checkH0 t.1 t.2 h) = true) :
    AllCheckH0 ρ σ (a ++ t :: b) (insertAt a.length h hs) := by
  obtain ⟨hs₁, hs₂, rfl, hlen₁, hlen₂⟩ := list_split_two a b hs hhs.1
  rw [← hlen₁, insertAt_append]
  refine ⟨by simp [hlen₁, hlen₂], fun p hp => ?_⟩
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with hm | rfl | hm
  · exact hhs.2 p ((mem_zip_append_iff hlen₁ hlen₂ p).mpr (Or.inl hm))
  · exact hh
  · exact hhs.2 p ((mem_zip_append_iff hlen₁ hlen₂ p).mpr (Or.inr hm))

/-- Split an `AllCheckH0` witness list at middle slot `a.length` into the slot check and the
remaining `removeAt a.length hs` witness list. -/
theorem allCheckH0_split_mid {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {t : Bool × SOFormula} {hs : List HVal0}
    (hhs : AllCheckH0 ρ σ (a ++ t :: b) hs) :
    evalSymBool0 ρ σ (checkH0 t.1 t.2 (hs.getD a.length .unit)) = true ∧
    AllCheckH0 ρ σ (a ++ b) (removeAt a.length hs) := by
  obtain ⟨hs₁, h, hs₂, rfl, hlen₁, hlen₂⟩ := list_split_cons a t b hs hhs.1
  rw [← hlen₁, getD_append_right, removeAt_append]
  refine ⟨hhs.2 (t, h) ((mem_zip_append_iff hlen₁ (by simp [hlen₂]) _).mpr (Or.inr (by simp))),
    ⟨by simp [hlen₁, hlen₂], fun p hp => ?_⟩⟩
  rw [mem_zip_append_iff hlen₁ hlen₂] at hp
  apply hhs.2
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.mem_cons]
  tauto

/-- Transport `AllCheckH0` across `listSwapAt a.length`. -/
theorem allCheckH0_listSwapAt {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {x y : Bool × SOFormula} {hs : List HVal0}
    (hhs : AllCheckH0 ρ σ (a ++ y :: x :: b) hs) :
    AllCheckH0 ρ σ (a ++ x :: y :: b) (listSwapAt a.length hs) := by
  obtain ⟨hs₁, w₁, w₂, hs₂, rfl, hlen₁, hlen₂⟩ := list_split_cons2 a y x b hs hhs.1
  rw [← hlen₁, listSwapAt_append]
  refine ⟨by simp [hlen₁, hlen₂], fun p hp => ?_⟩
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.zip_cons_cons,
    List.mem_cons, List.mem_cons] at hp
  apply hhs.2
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.zip_cons_cons,
    List.mem_cons, List.mem_cons]
  tauto

/-- Transport `AllCheckH0` across `rotateFrontTo a.length`. -/
theorem allCheckH0_rotateFrontTo {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {x x' : Bool × SOFormula} {hs : List HVal0}
    (hhs : AllCheckH0 ρ σ (x' :: (a ++ b)) hs)
    (hx : evalSymBool0 ρ σ (checkH0 x'.1 x'.2 (hs.headD .unit)) = true →
          evalSymBool0 ρ σ (checkH0 x.1 x.2 (hs.headD .unit)) = true) :
    AllCheckH0 ρ σ (a ++ x :: b) (rotateFrontTo a.length hs) := by
  cases hs with
  | nil => simp [AllCheckH0] at hhs
  | cons h hs' =>
      dsimp only [List.headD_cons] at hx
      obtain ⟨hs₁, hs₂, heq, hlen₁, hlen₂⟩ := list_split_two a b hs' (Nat.succ.inj hhs.1)
      rw [heq, ← hlen₁, rotateFrontTo_append]
      refine ⟨by simp [hlen₁, hlen₂], fun p hp => ?_⟩
      rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with hm | rfl | hm
      · exact hhs.2 p (by
          rw [List.zip_cons_cons, List.mem_cons]; right
          rw [heq, mem_zip_append_iff hlen₁ hlen₂]; exact Or.inl hm)
      · exact hx (hhs.2 (x', h) (by simp))
      · exact hhs.2 p (by
          rw [List.zip_cons_cons, List.mem_cons]; right
          rw [heq, mem_zip_append_iff hlen₁ hlen₂]; exact Or.inr hm)

/-- Transport `AllCheckH0` across `rotateFrom a.length`. -/
theorem allCheckH0_rotateFrom {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {x x' : Bool × SOFormula} {hs : List HVal0}
    (hhs : AllCheckH0 ρ σ (a ++ x :: b) hs)
    (hx : ∀ h, evalSymBool0 ρ σ (checkH0 x.1 x.2 h) = true →
          evalSymBool0 ρ σ (checkH0 x'.1 x'.2 h) = true) :
    AllCheckH0 ρ σ (x' :: (a ++ b)) (rotateFrom a.length hs) := by
  obtain ⟨hs₁, h, hs₂, rfl, hlen₁, hlen₂⟩ := list_split_cons a x b hs hhs.1
  rw [← hlen₁, rotateFrom_append]
  refine ⟨by simp [hlen₁, hlen₂], fun p hp => ?_⟩
  rw [List.cons_append, List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hm
  · exact hx h (hhs.2 (x, h) ((mem_zip_append_iff hlen₁ (by simp [hlen₂]) _).mpr (Or.inr (by simp))))
  · rw [mem_zip_append_iff hlen₁ hlen₂] at hm
    apply hhs.2
    rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.mem_cons]
    tauto

/-- Split `ExistsCheckH0 ρ σ (t :: ts) ws` into the head witness or the tail `ws.drop 1`. -/
theorem existsCheckH0_head_or_drop {ρ : Nat → Nat} {σ : Nat → Word}
    {t : Bool × SOFormula} {ts : List (Bool × SOFormula)} {ws : List HVal0}
    (hlen : ws.length = (t :: ts).length) (hEx : ExistsCheckH0 ρ σ (t :: ts) ws) :
    evalSymBool0 ρ σ (checkH0 t.1 t.2 (ws.headD .unit)) = true ∨
    ExistsCheckH0 ρ σ ts (ws.drop 1) := by
  cases ws with
  | nil => simp at hlen
  | cons w ws' =>
      rcases hEx with ⟨p, hpm, hpe⟩
      rw [List.zip_cons_cons, List.mem_cons] at hpm
      rcases hpm with rfl | htail
      · exact Or.inl hpe
      · exact Or.inr ⟨p, htail, hpe⟩

/-- Witness at the head of `(t :: ts)` implies `ExistsCheckH0`. -/
theorem existsCheckH0_cons_of_head {ρ : Nat → Nat} {σ : Nat → Word}
    {t : Bool × SOFormula} {ts : List (Bool × SOFormula)} {w : HVal0} {ws : List HVal0}
    (hw : evalSymBool0 ρ σ (checkH0 t.1 t.2 w) = true) :
    ExistsCheckH0 ρ σ (t :: ts) (w :: ws) :=
  ⟨(t, w), by simp, hw⟩

/-- Witness in the tail `ts, ws` implies `ExistsCheckH0 ρ σ (t :: ts) (w :: ws)`. -/
theorem existsCheckH0_cons_of_tail {ρ : Nat → Nat} {σ : Nat → Word}
    {t : Bool × SOFormula} {ts : List (Bool × SOFormula)} {w : HVal0} {ws : List HVal0}
    (hEx : ExistsCheckH0 ρ σ ts ws) :
    ExistsCheckH0 ρ σ (t :: ts) (w :: ws) :=
  let ⟨p, hpm, hpe⟩ := hEx
  ⟨p, List.mem_cons_of_mem _ hpm, hpe⟩

/-- Split `ExistsCheckH0 ρ σ (a ++ t :: b) ws` into the middle witness at `a.length` or
`ExistsCheckH0 ρ σ (a ++ b) (removeAt a.length ws)`. -/
theorem existsCheckH0_mid_or_removeAt {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {t : Bool × SOFormula} {ws : List HVal0}
    (hlen : ws.length = (a ++ t :: b).length) (hEx : ExistsCheckH0 ρ σ (a ++ t :: b) ws) :
    evalSymBool0 ρ σ (checkH0 t.1 t.2 (ws.getD a.length .unit)) = true ∨
    ExistsCheckH0 ρ σ (a ++ b) (removeAt a.length ws) := by
  obtain ⟨ws₁, w, ws₂, rfl, hlen₁, hlen₂⟩ := list_split_cons a t b ws hlen
  rw [← hlen₁, getD_append_right, removeAt_append]
  rcases hEx with ⟨p, hpm, hpe⟩
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.mem_cons] at hpm
  rcases hpm with hm | rfl | hm
  · exact Or.inr ⟨p, (mem_zip_append_iff hlen₁ hlen₂ p).mpr (Or.inl hm), hpe⟩
  · exact Or.inl hpe
  · exact Or.inr ⟨p, (mem_zip_append_iff hlen₁ hlen₂ p).mpr (Or.inr hm), hpe⟩

/-- Introduce a witness at `a.length` via `insertAt` when either the new witness or `ws`
succeeds. -/
theorem existsCheckH0_insertAt {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {t : Bool × SOFormula} {w : HVal0} {ws : List HVal0}
    (hlen : ws.length = (a ++ b).length)
    (hor : evalSymBool0 ρ σ (checkH0 t.1 t.2 w) = true ∨ ExistsCheckH0 ρ σ (a ++ b) ws) :
    ExistsCheckH0 ρ σ (a ++ t :: b) (insertAt a.length w ws) := by
  obtain ⟨ws₁, ws₂, rfl, hlen₁, hlen₂⟩ := list_split_two a b ws hlen
  rw [← hlen₁, insertAt_append]
  rcases hor with hw | ⟨p, hpm, hpe⟩
  · exact ⟨(t, w), (mem_zip_append_iff hlen₁ (by simp [hlen₂]) _).mpr (Or.inr (by simp)), hw⟩
  · rw [mem_zip_append_iff hlen₁ hlen₂] at hpm
    refine ⟨p, ?_, hpe⟩
    rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.mem_cons]
    tauto

/-- Replace the witness at `a.length` via `replaceAt`. -/
theorem existsCheckH0_replaceAt {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {t t' : Bool × SOFormula} {w : HVal0} {ws : List HVal0}
    (hlen : ws.length = (a ++ t :: b).length) (hEx : ExistsCheckH0 ρ σ (a ++ t :: b) ws)
    (htrans : evalSymBool0 ρ σ (checkH0 t.1 t.2 (ws.getD a.length .unit)) = true →
              evalSymBool0 ρ σ (checkH0 t'.1 t'.2 w) = true) :
    ExistsCheckH0 ρ σ (a ++ t' :: b) (replaceAt a.length w ws) := by
  obtain ⟨ws₁, w₀, ws₂, rfl, hlen₁, hlen₂⟩ := list_split_cons a t b ws hlen
  rw [← hlen₁, getD_append_right] at htrans
  rw [← hlen₁, replaceAt_append]
  rcases hEx with ⟨p, hpm, hpe⟩
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.mem_cons] at hpm
  rcases hpm with hm | rfl | hm
  · exact ⟨p, (mem_zip_append_iff hlen₁ (by simp [hlen₂]) p).mpr (Or.inl hm), hpe⟩
  · exact ⟨(t', w), (mem_zip_append_iff hlen₁ (by simp [hlen₂]) _).mpr (Or.inr (by simp)), htrans hpe⟩
  · exact ⟨p, (mem_zip_append_iff hlen₁ (by simp [hlen₂]) p).mpr (Or.inr (List.mem_cons_of_mem _ hm)), hpe⟩

/-- Replace two adjacent witnesses at `a.length, a.length + 1` via `replaceTwoAt`. -/
theorem existsCheckH0_replaceTwoAt {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {t₁ t₂ t' : Bool × SOFormula} {w : HVal0} {ws : List HVal0}
    (hlen : ws.length = (a ++ t₁ :: t₂ :: b).length)
    (hEx : ExistsCheckH0 ρ σ (a ++ t₁ :: t₂ :: b) ws)
    (htrans : (evalSymBool0 ρ σ (checkH0 t₁.1 t₁.2 (ws.getD a.length .unit)) = true ∨
               evalSymBool0 ρ σ (checkH0 t₂.1 t₂.2 (ws.getD (a.length + 1) .unit)) = true) →
              evalSymBool0 ρ σ (checkH0 t'.1 t'.2 w) = true) :
    ExistsCheckH0 ρ σ (a ++ t' :: b) (replaceTwoAt a.length w ws) := by
  obtain ⟨ws₁, w₁, w₂, ws₂, rfl, hlen₁, hlen₂⟩ := list_split_cons2 a t₁ t₂ b ws hlen
  have hget1 : (ws₁ ++ w₁ :: w₂ :: ws₂).getD a.length .unit = w₁ := by
    rw [← hlen₁, getD_append_right]
  have hget2 : (ws₁ ++ w₁ :: w₂ :: ws₂).getD (a.length + 1) .unit = w₂ := by
    have heq : ws₁ ++ w₁ :: w₂ :: ws₂ = (ws₁ ++ [w₁]) ++ w₂ :: ws₂ := by simp
    rw [← hlen₁, heq, show ws₁.length + 1 = (ws₁ ++ [w₁]).length by simp, getD_append_right]
  rw [hget1, hget2] at htrans
  rw [← hlen₁, replaceTwoAt_append]
  rcases hEx with ⟨p, hpm, hpe⟩
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.zip_cons_cons,
    List.mem_cons, List.mem_cons] at hpm
  rcases hpm with hm | rfl | rfl | hm
  · exact ⟨p, (mem_zip_append_iff hlen₁ (by simp [hlen₂]) p).mpr (Or.inl hm), hpe⟩
  · exact ⟨(t', w), (mem_zip_append_iff hlen₁ (by simp [hlen₂]) _).mpr (Or.inr (by simp)),
      htrans (Or.inl hpe)⟩
  · exact ⟨(t', w), (mem_zip_append_iff hlen₁ (by simp [hlen₂]) _).mpr (Or.inr (by simp)),
      htrans (Or.inr hpe)⟩
  · exact ⟨p, (mem_zip_append_iff hlen₁ (by simp [hlen₂]) p).mpr (Or.inr (List.mem_cons_of_mem _ hm)), hpe⟩

/-- Transport `ExistsCheckH0` across `contractAt a.length pol φ`. -/
theorem existsCheckH0_contractAt {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {pol : Bool} {φ : SOFormula} {ws : List HVal0}
    (hlen : ws.length = (a ++ (pol, φ) :: (pol, φ) :: b).length)
    (hEx : ExistsCheckH0 ρ σ (a ++ (pol, φ) :: (pol, φ) :: b) ws) :
    ExistsCheckH0 ρ σ (a ++ (pol, φ) :: b) (contractAt a.length pol φ ws) :=
  existsCheckH0_replaceTwoAt hlen hEx fun hor =>
    (checkH0_mergeSame_iff pol φ (ws.getD a.length .unit) (ws.getD (a.length + 1) .unit) ρ σ).mpr hor

/-- Transport `ExistsCheckH0` across `listSwapAt a.length`. -/
theorem existsCheckH0_listSwapAt {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {x y : Bool × SOFormula} {ws : List HVal0}
    (hlen : ws.length = (a ++ x :: y :: b).length) (hEx : ExistsCheckH0 ρ σ (a ++ x :: y :: b) ws) :
    ExistsCheckH0 ρ σ (a ++ y :: x :: b) (listSwapAt a.length ws) := by
  obtain ⟨ws₁, w₁, w₂, ws₂, rfl, hlen₁, hlen₂⟩ := list_split_cons2 a x y b ws hlen
  rw [← hlen₁, listSwapAt_append]
  rcases hEx with ⟨p, hpm, hpe⟩
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.zip_cons_cons,
    List.mem_cons, List.mem_cons] at hpm
  refine ⟨p, ?_, hpe⟩
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.zip_cons_cons,
    List.mem_cons, List.mem_cons]
  tauto

/-- Transport `ExistsCheckH0` across `rotateFrontTo a.length`. -/
theorem existsCheckH0_rotateFrontTo {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {x x' : Bool × SOFormula} {ws : List HVal0}
    (hlen : ws.length = (x :: (a ++ b)).length) (hEx : ExistsCheckH0 ρ σ (x :: (a ++ b)) ws)
    (hx : ∀ w, evalSymBool0 ρ σ (checkH0 x.1 x.2 w) = true →
          evalSymBool0 ρ σ (checkH0 x'.1 x'.2 w) = true) :
    ExistsCheckH0 ρ σ (a ++ x' :: b) (rotateFrontTo a.length ws) := by
  cases ws with
  | nil => simp at hlen
  | cons w ws' =>
      obtain ⟨ws₁, ws₂, heq, hlen₁, hlen₂⟩ := list_split_two a b ws' (Nat.succ.inj hlen)
      rw [heq, ← hlen₁, rotateFrontTo_append]
      rcases hEx with ⟨p, hpm, hpe⟩
      rw [List.zip_cons_cons, List.mem_cons] at hpm
      rcases hpm with rfl | hm
      · exact ⟨(x', w), (mem_zip_append_iff hlen₁ (by simp [hlen₂]) _).mpr (Or.inr (by simp)), hx w hpe⟩
      · rw [heq, mem_zip_append_iff hlen₁ hlen₂] at hm
        refine ⟨p, ?_, hpe⟩
        rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.mem_cons]
        tauto

/-- Transport `ExistsCheckH0` across `rotateFrom a.length`. -/
theorem existsCheckH0_rotateFrom {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {x x' : Bool × SOFormula} {ws : List HVal0}
    (hlen : ws.length = (a ++ x :: b).length) (hEx : ExistsCheckH0 ρ σ (a ++ x :: b) ws)
    (hx : ∀ w, evalSymBool0 ρ σ (checkH0 x.1 x.2 w) = true →
          evalSymBool0 ρ σ (checkH0 x'.1 x'.2 w) = true) :
    ExistsCheckH0 ρ σ (x' :: (a ++ b)) (rotateFrom a.length ws) := by
  obtain ⟨ws₁, w, ws₂, rfl, hlen₁, hlen₂⟩ := list_split_cons a x b ws hlen
  rw [← hlen₁, rotateFrom_append]
  rcases hEx with ⟨p, hpm, hpe⟩
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.mem_cons] at hpm
  rcases hpm with hm | rfl | hm
  · exact ⟨p, List.mem_cons_of_mem _ ((mem_zip_append_iff hlen₁ hlen₂ p).mpr (Or.inl hm)), hpe⟩
  · exact ⟨(x', w), List.mem_cons_self, hx w hpe⟩
  · exact ⟨p, List.mem_cons_of_mem _ ((mem_zip_append_iff hlen₁ hlen₂ p).mpr (Or.inr hm)), hpe⟩

/-- Transport `AllCheckH0` across `adaptInputNumSave` on all input slots. -/
theorem allCheckH0_adaptInputNumSave {ρ : Nat → Nat} {σ : Nat → Word}
    {inTs : List (Bool × SOFormula)} {hs : List HVal0} {z z' m : Nat}
    (hAll : AllCheckH0 ρ σ inTs hs)
    (hz : ∀ p ∈ inTs, soHasFreeNumVar z p.2 = false)
    (hz' : ∀ p ∈ inTs, soHasFreeNumVar z' p.2 = false)
    (hzz' : z ≠ z') (hhz' : maxListHVar hs < z') :
    AllCheckH0 (updateEnv (updateEnv ρ z' (ρ z)) z m) σ inTs
      ((inTs.zip hs).map fun p => adaptInputNumSave p.1.2 z z' p.2) := by
  have hmem : ∀ (ts : List (Bool × SOFormula)) (ws : List HVal0),
      AllCheckH0 ρ σ ts ws →
      (∀ p ∈ ts, soHasFreeNumVar z p.2 = false) →
      (∀ p ∈ ts, soHasFreeNumVar z' p.2 = false) →
      maxListHVar ws < z' →
      ∀ q ∈ ts.zip ((ts.zip ws).map fun p => adaptInputNumSave p.1.2 z z' p.2),
        evalSymBool0 (updateEnv (updateEnv ρ z' (ρ z)) z m) σ (checkH0 q.1.1 q.1.2 q.2) = true := by
    intro ts
    induction ts with
    | nil => intros; simp at *
    | cons t ts ih =>
        intro ws hws hzt hz't hwsz' q hq
        cases ws with
        | nil => simp [AllCheckH0] at hws
        | cons w ws' =>
            rw [List.zip_cons_cons, List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
            rcases hq with rfl | htail
            · exact checkH0_adaptInputNumSave t.1 t.2 z z' m w ρ σ
                (hzt t List.mem_cons_self) (hz't t List.mem_cons_self) hzz'
                (Nat.lt_of_le_of_lt (maxVar_le_maxListHVar List.mem_cons_self) hwsz')
                (hws.2 (t, w) (by simp))
            · have hws' : AllCheckH0 ρ σ ts ws' := (allCheckH0_cons_split hws).2
              have hle : maxListHVar ws' ≤ maxListHVar (w :: ws') := by
                dsimp only [maxListHVar]; simp [listMaxNat]
              exact ih ws' hws' (fun p hp => hzt p (List.mem_cons_of_mem _ hp))
                (fun p hp => hz't p (List.mem_cons_of_mem _ hp))
                (Nat.lt_of_le_of_lt hle hwsz') q htail
  exact ⟨by rw [List.length_map, List.length_zip, hAll.1, Nat.min_self],
    hmem inTs hs hAll hz hz' hhz'⟩

/-- Transport `AllCheckH0` across `adaptInputStrSave` on all input slots. -/
theorem allCheckH0_adaptInputStrSave {ρ : Nat → Nat} {σ : Nat → Word}
    {inTs : List (Bool × SOFormula)} {hs : List HVal0} {Z Z' : Nat} {w : Word}
    (hAll : AllCheckH0 ρ σ inTs hs)
    (hZ : ∀ p ∈ inTs, p.2.hasFreeStrVar Z = false)
    (hZ' : ∀ p ∈ inTs, p.2.hasFreeStrVar Z' = false)
    (hZZ' : Z ≠ Z') (hhZ' : maxListHStr hs < Z') :
    AllCheckH0 ρ (updateEnv (updateEnv σ Z' (σ Z)) Z w) inTs
      ((inTs.zip hs).map fun p => adaptInputStrSave p.1.2 Z Z' p.2) := by
  have hmem : ∀ (ts : List (Bool × SOFormula)) (hs' : List HVal0),
      AllCheckH0 ρ σ ts hs' →
      (∀ p ∈ ts, p.2.hasFreeStrVar Z = false) →
      (∀ p ∈ ts, p.2.hasFreeStrVar Z' = false) →
      maxListHStr hs' < Z' →
      ∀ q ∈ ts.zip ((ts.zip hs').map fun p => adaptInputStrSave p.1.2 Z Z' p.2),
        evalSymBool0 ρ (updateEnv (updateEnv σ Z' (σ Z)) Z w) (checkH0 q.1.1 q.1.2 q.2) = true := by
    intro ts
    induction ts with
    | nil => intros; simp at *
    | cons t ts ih =>
        intro hs' hhs' hZt hZ't hhsZ' q hq
        cases hs' with
        | nil => simp [AllCheckH0] at hhs'
        | cons h hs'' =>
            rw [List.zip_cons_cons, List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
            rcases hq with rfl | htail
            · exact checkH0_adaptInputStrSave t.1 t.2 Z Z' w h ρ σ
                (hZt t List.mem_cons_self) (hZ't t List.mem_cons_self) hZZ'
                (Nat.lt_of_le_of_lt (maxStrVar_le_maxListHStr List.mem_cons_self) hhsZ')
                (hhs'.2 (t, h) (by simp))
            · have hhs'' : AllCheckH0 ρ σ ts hs'' := (allCheckH0_cons_split hhs').2
              have hle : maxListHStr hs'' ≤ maxListHStr (h :: hs'') := by
                dsimp only [maxListHStr]; simp [listMaxNat]
              exact ih hs'' hhs'' (fun p hp => hZt p (List.mem_cons_of_mem _ hp))
                (fun p hp => hZ't p (List.mem_cons_of_mem _ hp))
                (Nat.lt_of_le_of_lt hle hhsZ') q htail
  exact ⟨by rw [List.length_map, List.length_zip, hAll.1, Nat.min_self],
    hmem inTs hs hAll hZ hZ' hhZ'⟩

/-- Lift `ExistsCheckH0` back from `(updateEnv (updateEnv ρ z' (ρ z)) z (evalSymNum0 ρ σ n), σ)`
via `ws.map (wrapSaveNumVal z z' n)`. -/
theorem existsCheckH0_map_wrapSaveNumVal {ρ : Nat → Nat} {σ : Nat → Word}
    {ts : List (Bool × SOFormula)} {ws : List HVal0} {z z' : Nat} {n : SymNum0}
    (hzz' : z ≠ z') (hnz' : n.maxVar < z')
    (hf : ∀ p ∈ ts, soHasFreeNumVar z p.2 = false ∧ soHasFreeNumVar z' p.2 = false)
    (hEx : ExistsCheckH0 (updateEnv (updateEnv ρ z' (ρ z)) z (evalSymNum0 ρ σ n)) σ ts ws) :
    ExistsCheckH0 ρ σ ts (ws.map (wrapSaveNumVal z z' n)) := by
  rcases hEx with ⟨⟨p, w⟩, hp, hchk⟩
  induction ts generalizing ws with
  | nil => simp at hp
  | cons t ts ih =>
      cases ws with
      | nil => simp at hp
      | cons w₀ ws' =>
          rw [List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with hEq | htail
          · cases hEq
            have hft := hf p List.mem_cons_self
            refine ⟨(p, wrapSaveNumVal z z' n w), by simp, ?_⟩
            rw [checkH0_wrapSaveNumVal p.1 p.2 z z' n w ρ σ hft.1 hft.2 hzz' hnz']
            exact hchk
          · exact existsCheckH0_cons_of_tail
              (ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) htail)

/-- Lift `ExistsCheckH0` back from `(ρ, updateEnv (updateEnv σ Z' (σ Z)) Z (evalSymStr0 ρ σ g))`
via `ws.map (wrapSaveStrVal Z Z' g)`. -/
theorem existsCheckH0_map_wrapSaveStrVal {ρ : Nat → Nat} {σ : Nat → Word}
    {ts : List (Bool × SOFormula)} {ws : List HVal0} {Z Z' : Nat} {g : SymStr0}
    (hZZ' : Z ≠ Z') (hgZ' : g.maxStrVar < Z')
    (hf : ∀ p ∈ ts, p.2.hasFreeStrVar Z = false ∧ p.2.hasFreeStrVar Z' = false)
    (hEx : ExistsCheckH0 ρ (updateEnv (updateEnv σ Z' (σ Z)) Z (evalSymStr0 ρ σ g)) ts ws) :
    ExistsCheckH0 ρ σ ts (ws.map (wrapSaveStrVal Z Z' g)) := by
  rcases hEx with ⟨⟨p, w⟩, hp, hchk⟩
  induction ts generalizing ws with
  | nil => simp at hp
  | cons t ts ih =>
      cases ws with
      | nil => simp at hp
      | cons w₀ ws' =>
          rw [List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with hEq | htail
          · cases hEq
            have hft := hf p List.mem_cons_self
            refine ⟨(p, wrapSaveStrVal Z Z' g w), by simp, ?_⟩
            rw [checkH0_wrapSaveStrVal p.1 p.2 Z Z' g w ρ σ hft.1 hft.2 hZZ' hgZ']
            exact hchk
          · exact existsCheckH0_cons_of_tail
              (ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) htail)

/-- Shared tail-or-universal dichotomy for non-strict `bAllR` and `bExL`: either the `letMin`
branch on `outTs` succeeds at `(ρ, σ)`, or NO slot in `outTs` succeeds for any `m < b.eval ρ σ`
under `updateEnv (updateEnv ρ z' (ρ z)) z m`. -/
theorem existsCheckH0_bQuant_nonStrict_tail_or_all {ρ : Nat → Nat} {σ : Nat → Word}
    {outTs : List (Bool × SOFormula)} {wsRest : List HVal0}
    {z z' z'' : Nat} {b : NumTerm}
    (hlen : wsRest.length = outTs.length)
    (hz_out : ∀ p ∈ outTs, p.2.maxNumVar < z)
    (hz_b : b.maxVar < z) (hzz' : z < z')
    (hz'' : max z' (max b.maxVar (maxCheckH0Num outTs wsRest)) < z'') :
    let wsWrapped := wsRest.map (wrapSaveNumBind z z' z'')
    let cond := disjCheck0 outTs wsWrapped
    ExistsCheckH0 ρ σ outTs (wsRest.map fun w => .letMin z'' b cond (wrapSaveNumBind z z' z'' w)) ∨
    ∀ m < b.eval ρ σ,
      ¬ ExistsCheckH0 (updateEnv (updateEnv ρ z' (ρ z)) z m) σ outTs wsRest := by
  intro wsWrapped cond
  have hcond_iff : ∀ m : Nat,
      evalSymBool0 (updateEnv ρ z'' m) σ cond = true ↔
        ExistsCheckH0 (updateEnv (updateEnv ρ z' (ρ z)) z m) σ outTs wsRest := by
    intro m
    dsimp only [cond]
    rw [evalSymBool0_disjCheck0_iff (updateEnv ρ z'' m) σ
      (by simp only [wsWrapped, List.length_map, hlen])]
    constructor
    · rintro ⟨⟨p, w⟩, hmem, hchk⟩
      obtain ⟨w₀, rfl, hw₀⟩ := zip_map_exists (wrapSaveNumBind z z' z'') hlen hmem
      have hp_mem : p ∈ outTs := (List.of_mem_zip hw₀).1
      have hpz : soHasFreeNumVar z p.2 = false := soHasFreeNumVar_of_maxNumVar_lt (hz_out p hp_mem)
      have hpz' : soHasFreeNumVar z' p.2 = false :=
        soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans (hz_out p hp_mem) hzz')
      rw [checkH0_wrapSaveNumBind p.1 p.2 z z' z'' w₀ (updateEnv ρ z'' m) σ hpz hpz'
        (Nat.ne_of_lt hzz') (Nat.ne_of_gt (by omega))] at hchk
      have hm_le : (checkH0 p.1 p.2 w₀).maxVar < z'' :=
        Nat.lt_of_le_of_lt (checkH0_maxVar_le_maxCheckH0Num hw₀) (by omega)
      have hcongr := evalSymBool0_congr_envs (checkH0 p.1 p.2 w₀)
        (updateEnv (updateEnv (updateEnv ρ z'' m) z' ((updateEnv ρ z'' m) z)) z ((updateEnv ρ z'' m) z''))
        (updateEnv (updateEnv ρ z' (ρ z)) z m) σ σ
        (fun y hy => by
          have hyz'' : y ≠ z'' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hm_le)
          by_cases hyz : y = z
          · subst hyz; simp [updateEnv]
          · by_cases hyz' : y = z'
            · subst hyz'; simp [updateEnv, hyz, Nat.ne_of_lt (by omega : z < z'')]
            · simp [updateEnv, hyz, hyz', hyz''])
        (fun _ _ => rfl)
      rw [hcongr] at hchk
      exact ⟨(p, w₀), hw₀, hchk⟩
    · rintro ⟨⟨p, w₀⟩, hw₀, hchk⟩
      have hp_mem : p ∈ outTs := (List.of_mem_zip hw₀).1
      have hpz : soHasFreeNumVar z p.2 = false := soHasFreeNumVar_of_maxNumVar_lt (hz_out p hp_mem)
      have hpz' : soHasFreeNumVar z' p.2 = false :=
        soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans (hz_out p hp_mem) hzz')
      have hmem : (p, wrapSaveNumBind z z' z'' w₀) ∈ outTs.zip wsWrapped :=
        mem_zip_map (wrapSaveNumBind z z' z'') hlen hw₀
      refine ⟨(p, wrapSaveNumBind z z' z'' w₀), hmem, ?_⟩
      rw [checkH0_wrapSaveNumBind p.1 p.2 z z' z'' w₀ (updateEnv ρ z'' m) σ hpz hpz'
        (Nat.ne_of_lt hzz') (Nat.ne_of_gt (by omega))]
      have hm_le : (checkH0 p.1 p.2 w₀).maxVar < z'' :=
        Nat.lt_of_le_of_lt (checkH0_maxVar_le_maxCheckH0Num hw₀) (by omega)
      have hcongr := evalSymBool0_congr_envs (checkH0 p.1 p.2 w₀)
        (updateEnv (updateEnv (updateEnv ρ z'' m) z' ((updateEnv ρ z'' m) z)) z ((updateEnv ρ z'' m) z''))
        (updateEnv (updateEnv ρ z' (ρ z)) z m) σ σ
        (fun y hy => by
          have hyz'' : y ≠ z'' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hm_le)
          by_cases hyz : y = z
          · subst hyz; simp [updateEnv]
          · by_cases hyz' : y = z'
            · subst hyz'; simp [updateEnv, hyz, Nat.ne_of_lt (by omega : z < z'')]
            · simp [updateEnv, hyz, hyz', hyz''])
        (fun _ _ => rfl)
      rw [hcongr]
      exact hchk
  by_cases hex : ∃ m < b.eval ρ σ,
      ExistsCheckH0 (updateEnv (updateEnv ρ z' (ρ z)) z m) σ outTs wsRest
  · left
    have hex_cond : ∃ m < b.eval ρ σ, evalSymBool0 (updateEnv ρ z'' m) σ cond = true :=
      let ⟨m, hm, hexm⟩ := hex
      ⟨m, hm, (hcond_iff m).mpr hexm⟩
    set k := firstIdx0 (b.eval ρ σ) (fun m => evalSymBool0 (updateEnv ρ z'' m) σ cond)
    have hk_spec := firstIdx0_spec_loc (b.eval ρ σ)
      (fun m => evalSymBool0 (updateEnv ρ z'' m) σ cond) hex_cond
    obtain ⟨⟨p, w₀⟩, hw₀, hchk⟩ := (hcond_iff k).mp hk_spec.2.1
    have hp_mem : p ∈ outTs := (List.of_mem_zip hw₀).1
    have hp_lt_z : p.2.maxNumVar < z := hz_out p hp_mem
    have hwrap_mem : (p, HVal0.letMin z'' b cond (wrapSaveNumBind z z' z'' w₀)) ∈
        outTs.zip (wsRest.map fun w => .letMin z'' b cond (wrapSaveNumBind z z' z'' w)) :=
      mem_zip_map (fun w => .letMin z'' b cond (wrapSaveNumBind z z' z'' w)) hlen hw₀
    refine ⟨(p, .letMin z'' b cond (wrapSaveNumBind z z' z'' w₀)), hwrap_mem, ?_⟩
    by_cases hns : hasNoStrQuant p.2 = true
    · rw [checkH0_eq_of_hasNoStrQuant hns _ w₀, checkH0_hasNoStrQuant_iff hns w₀ ρ σ]
      have hs' := (checkH0_hasNoStrQuant_iff hns w₀ (updateEnv (updateEnv ρ z' (ρ z)) z k) σ).mp hchk
      rw [satSO_updateNum_fresh z k _ σ p.2 hp_lt_z,
        satSO_updateNum_fresh z' (ρ z) ρ σ p.2 (Nat.lt_trans hp_lt_z hzz')] at hs'
      exact hs'
    · have hnsf : hasNoStrQuant p.2 = false := Bool.eq_false_iff.mpr hns
      have hpz : soHasFreeNumVar z p.2 = false := soHasFreeNumVar_of_maxNumVar_lt hp_lt_z
      have hpz' : soHasFreeNumVar z' p.2 = false :=
        soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans hp_lt_z hzz')
      have hpz'' : soHasFreeNumVar z'' p.2 = false :=
        soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans hp_lt_z (by omega))
      rw [checkH0.eq_def]
      simp only [hnsf, hpz'', Bool.false_eq_true, ↓reduceIte, evalSymBool0]
      change evalSymBool0 (updateEnv ρ z'' k) σ (checkH0 p.1 p.2 (wrapSaveNumBind z z' z'' w₀)) = true
      rw [checkH0_wrapSaveNumBind p.1 p.2 z z' z'' w₀ (updateEnv ρ z'' k) σ hpz hpz'
        (Nat.ne_of_lt hzz') (Nat.ne_of_gt (by omega))]
      have hm_le : (checkH0 p.1 p.2 w₀).maxVar < z'' :=
        Nat.lt_of_le_of_lt (checkH0_maxVar_le_maxCheckH0Num hw₀) (by omega)
      have hcongr := evalSymBool0_congr_envs (checkH0 p.1 p.2 w₀)
        (updateEnv (updateEnv (updateEnv ρ z'' k) z' ((updateEnv ρ z'' k) z)) z ((updateEnv ρ z'' k) z''))
        (updateEnv (updateEnv ρ z' (ρ z)) z k) σ σ
        (fun y hy => by
          have hyz'' : y ≠ z'' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hm_le)
          by_cases hyz : y = z
          · subst hyz; simp [updateEnv]
          · by_cases hyz' : y = z'
            · subst hyz'; simp [updateEnv, hyz, Nat.ne_of_lt (by omega : z < z'')]
            · simp [updateEnv, hyz, hyz', hyz''])
        (fun _ _ => rfl)
      rw [hcongr]
      exact hchk
  · right
    intro m hm hexm
    exact hex ⟨m, hm, hexm⟩

/-- Soundness helper for `ViProof.comp`. -/
theorem vi0_extract_sound_comp {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {hsIn : List HVal0} (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
    (hx : t.maxVar < x) (hYt : t.hasStrVar Y = false) (hYψ : ψ.hasStrVar Y = false)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ExistsCheckH0 ρ σ
      (outSlots Γ (.exStr Y t (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ))) :: Δ))
      (vi0_extract (ViProof.comp (i := 0) (L := L) (Γ := Γ) (Δ := Δ) Y t ψ x hx hYt hYψ) hsIn) := by
  have hpi : isStrictPiB1 (.exStr Y t (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ)))) = false := by
    simp [isStrictPiB1]
  simp only [vi0_extract, outSlots_cons_right, hpi, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
  refine existsCheckH0_cons_of_head ?_
  rw [checkH0.eq_def]
  simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.and_eq_true,
    decide_eq_true_eq, evalSymStr0, SigmaB0StrDef.eval_length]
  refine ⟨trivial, ?_⟩
  let F : SigmaB0StrDef := ⟨t, x, ψ⟩
  rw [checkH0_hasNoStrQuant_iff rfl .unit ρ (updateEnv σ Y (F.eval ρ σ))]
  simp only [↓reduceIte, satSO, satSigmaB0,
    SecondOrderPSpaceExpArith.eval_updateStr_unused Y (F.eval ρ σ) ρ σ t hYt,
    List.all_eq_true, List.mem_range]
  intro k hk
  rw [satSigmaB0_iff]
  have hlu : satSigmaB0 (updateEnv ρ x k) (updateEnv σ Y (F.eval ρ σ)) (.mem (.var x) Y) =
      satSigmaB0 (updateEnv ρ x k) σ ψ := by
    dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
    rw [updateEnv_same, updateEnv_same, SigmaB0StrDef.eval_lookup]
    dsimp only [F]
    rw [decide_eq_true hk, Bool.true_and]
  rw [hlu, satSigmaB0_updateStr_unused Y (F.eval ρ σ) σ ψ (updateEnv ρ x k) hYψ, beq_self_eq_true]

/-- Soundness helper for `ViProof.bAllR` at level `0`. -/
theorem vi0_extract_sound_bAllR {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {x z : Nat} {b : NumTerm} {φ : SOFormula}
    {hΓlow : AllSigmaOrPiB 1 Γ = true} {hΔlow : AllSigmaOrPiB 1 Δ = true}
    {hfresh : (∀ p ∈ L, p.2.maxVar < z) ∧ b.maxVar < z ∧ φ.maxNumVar < z ∧
      (∀ γ ∈ Γ, γ.maxNumVar < z) ∧ (∀ δ ∈ Δ, δ.maxNumVar < z)}
    (d : ViProof 0 L (.s0 (.lt (.var z) b) :: Γ) (φ.substNum x (.var z) :: Δ))
    (hlen : ∀ hs, (vi0_extract d hs).length =
      (outSlots (.s0 (.lt (.var z) b) :: Γ) (φ.substNum x (.var z) :: Δ)).length)
    (ih : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L →
      AllCheckH0 ρ σ (inSlots (.s0 (.lt (.var z) b) :: Γ) (φ.substNum x (.var z) :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots (.s0 (.lt (.var z) b) :: Γ) (φ.substNum x (.var z) :: Δ))
        (vi0_extract d hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L)
    (hIn : AllCheckH0 ρ σ (inSlots Γ (.bAll x b φ :: Δ)) hsIn) :
    ExistsCheckH0 ρ σ (outSlots Γ (.bAll x b φ :: Δ))
      (vi0_extract (ViProof.bAllR x z b φ hΓlow hΔlow hfresh d) hsIn) := by
  have hltf_in : isStrictSigmaB1 (.s0 (.lt (.var z) b)) = false := rfl
  have hltf_out : isStrictSigmaB1 (.s0 (.lt (.var z) b)) = false := rfl
  dsimp only [vi0_extract]
  by_cases hp : isStrictPiB1 (.bAll x b φ) = true
  · have hnsφ : hasNoStrQuant φ = false := by
      simp only [isStrictPiB1, hasNoStrQuant, Bool.and_eq_true, Bool.not_eq_true'] at hp; exact hp.2
    have hp' : isStrictPiB1 (φ.substNum x (.var z)) = true := by
      simpa [isStrictPiB1, hasNoStrQuant, hasNoStrQuant_substNum] using hp
    have hin_eq : inSlots Γ (.bAll x b φ :: Δ) =
        Γ.filterMap inLeftSlot ++ (false, .bAll x b φ) :: Δ.filterMap inRightSlot := by
      simp [inSlots, hp]
    rw [hin_eq] at hIn
    obtain ⟨hchk, hSide⟩ := allCheckH0_split_mid hIn
    change AllCheckH0 ρ σ (inSlots Γ Δ) (removeAt (Γ.filterMap inLeftSlot).length hsIn) at hSide
    simp only [hp, ↓reduceIte, outSlots_cons_right]
    refine checkH0_liftHVal0Wrappers_sequent L false (.bAll x b φ) Γ Δ (inSlots Γ Δ) (outSlots Γ Δ)
      (hsIn.getD (Γ.filterMap inLeftSlot).length .unit)
      (removeAt (Γ.filterMap inLeftSlot).length hsIn) _
      (by simp [hasNoStrQuant, hnsφ])
      (fun t ht => slots_maxNumVar_le (Or.inr ht))
      (fun t ht => slots_strCap_le (Or.inr ht))
      (fun h' => by
        rw [List.length_map, removeAt_length _ _ (by
          rw [hlen]; simp [outSlots, hp', hltf_out]), hlen]
        simp [outSlots, hp', hltf_out])
      (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hchk' => by
        set n := (elimNum0 h').1
        set r := (elimNum0 h').2
        have helim := checkH0_elimNum0 (pol := false) (x := x) (b := b) (ψ := φ) (h := h')
          (ρ := ρ') (σ := σ') (by simp [hasNoStrQuant, hnsφ]) hn1 hn2 hn3 hn4 (by simpa using hchk')
        set v := max x (max φ.maxNumVar r.maxVar) + 1
        set hsSide := removeAt (Γ.filterMap inLeftSlot).length hsIn
        set z' := max z (max v (max h'.maxVar
          (max (maxListHVar hsSide) (maxCheckH0Num (inSlots Γ Δ) hsSide)))) + 1
        have hzz' : z < z' := by dsimp only [z']; omega
        have hrz' : r.maxVar < z' := by
          have hrle : r.maxVar ≤ h'.maxVar := (elimNum0_maxVar_le h').2
          dsimp only [z']; omega
        have hnz' : n.maxVar < z' := by
          have hnle : n.maxVar ≤ h'.maxVar := (elimNum0_maxVar_le h').1
          dsimp only [z']; omega
        let ρ₂ := updateEnv (updateEnv ρ' z' (ρ' z)) z (evalSymNum0 ρ' σ' n)
        have hL₂ : satSOLenCtx ρ₂ σ' L :=
          satSOLenCtx_updateNum_fresh' (satSOLenCtx_updateNum_fresh' hL' (fun p hpL =>
            Nat.lt_trans (hfresh.1 p hpL) hzz')) hfresh.1
        have hSide_adapt : AllCheckH0 ρ₂ σ' (inSlots Γ Δ)
            (((inSlots Γ Δ).zip hsSide).map fun p => adaptInputNumSave p.1.2 z z' p.2) := by
          refine allCheckH0_adaptInputNumSave hSide' ?_ ?_ (Nat.ne_of_lt hzz') (by dsimp only [z']; omega)
          · intro p hpIn
            have hlt : p.2.maxNumVar < z := by
              have hle := slots_maxNumVar_le (Γ := Γ) (Δ := Δ) (Or.inl hpIn)
              simp only [inSlots, List.mem_append, List.mem_filterMap] at hpIn
              rcases hpIn with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
              · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq
                exact hfresh.2.2.2.1 γ hγ
              · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq
                exact hfresh.2.2.2.2 δ hδ
            exact soHasFreeNumVar_of_maxNumVar_lt hlt
          · intro p hpIn
            have hlt : p.2.maxNumVar < z' := by
              simp only [inSlots, List.mem_append, List.mem_filterMap] at hpIn
              rcases hpIn with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
              · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq
                exact Nat.lt_trans (hfresh.2.2.2.1 γ hγ) hzz'
              · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq
                exact Nat.lt_trans (hfresh.2.2.2.2 δ hδ) hzz'
            exact soHasFreeNumVar_of_maxNumVar_lt hlt
        have hr_adapt : evalSymBool0 ρ₂ σ'
            (checkH0 false (φ.substNum x (.var z)) (adaptSubstNumVarSave x v z z' φ r)) = true :=
          checkH0_adaptSubstNumVarSave false x v z z' (evalSymNum0 ρ' σ' n) φ r ρ' σ'
            (by dsimp only [v]; omega) hfresh.2.2.1 hzz' hrz' helim.2
        have hIn_prem : AllCheckH0 ρ₂ σ'
            (inSlots (.s0 (.lt (.var z) b) :: Γ) (φ.substNum x (.var z) :: Δ))
            (insertAt (Γ.filterMap inLeftSlot).length (adaptSubstNumVarSave x v z z' φ r)
              (((inSlots Γ Δ).zip hsSide).map fun p => adaptInputNumSave p.1.2 z z' p.2)) := by
          simp only [inSlots, filterMap_inLeftSlot_cons, filterMap_inRightSlot_cons,
            hltf_in, hp', Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
            List.append_assoc]
          exact allCheckH0_insertAt hSide_adapt hr_adapt
        have hprem := ih ρ₂ σ' hL₂ hIn_prem
        simp only [outSlots, filterMap_outRightSlot_cons, filterMap_outLeftSlot_cons,
          hp', hltf_out, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
          List.append_assoc] at hprem
        have hprem_len : (vi0_extract d (insertAt (Γ.filterMap inLeftSlot).length
            (adaptSubstNumVarSave x v z z' φ r)
            (((inSlots Γ Δ).zip hsSide).map fun p => adaptInputNumSave p.1.2 z z' p.2))).length =
            (Δ.filterMap outRightSlot ++ (false, .s0 (.lt (.var z) b)) :: Γ.filterMap outLeftSlot).length := by
          rw [hlen]; simp [outSlots, hp', hltf_out]
        rcases existsCheckH0_mid_or_removeAt hprem_len hprem with hlt_chk | hrest
        · exfalso
          refine checkH0_false_of_hasNoStrQuant_eq (pol := false) (φ := .s0 (.lt (.var z) b)) rfl _ ?_ hlt_chk
          dsimp only [satSO, satSigmaB0, ρ₂]
          rw [SecondOrderPSpaceExpArith.eval_update_fresh z (evalSymNum0 ρ' σ' n) _ σ' b hfresh.2.1,
            SecondOrderPSpaceExpArith.eval_update_fresh z' (ρ' z) ρ' σ' b (Nat.lt_trans hfresh.2.1 hzz')]
          have helim1 := helim.1
          simp only [NumTerm.eval] at helim1
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq]
          exact helim1
        · refine existsCheckH0_map_wrapSaveNumVal (Nat.ne_of_lt hzz') hnz' ?_ hrest
          intro p hpOut
          have hlt : p.2.maxNumVar < z := by
            simp only [outSlots, List.mem_append, List.mem_filterMap] at hpOut
            rcases hpOut with ⟨δ, hδ, heq⟩ | ⟨γ, hγ, heq⟩
            · dsimp only [outRightSlot] at heq; split_ifs at heq; cases heq
              exact hfresh.2.2.2.2 δ hδ
            · dsimp only [outLeftSlot] at heq; split_ifs at heq; cases heq
              exact hfresh.2.2.2.1 γ hγ
          exact ⟨soHasFreeNumVar_of_maxNumVar_lt hlt,
            soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans hlt hzz')⟩)
      ρ σ hL hSide hchk
  · have hpf : isStrictPiB1 (.bAll x b φ) = false := Bool.eq_false_iff.mpr hp
    have hpf' : isStrictPiB1 (φ.substNum x (.var z)) = false := by
      simpa [isStrictPiB1, hasNoStrQuant, hasNoStrQuant_substNum] using hpf
    have hin_eq : inSlots Γ (.bAll x b φ :: Δ) = inSlots Γ Δ := by simp [inSlots, hpf]
    rw [hin_eq] at hIn
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_right, List.singleton_append]
    set inTs := inSlots Γ Δ
    set z' := max z (max (maxListHVar hsIn) (maxCheckH0Num inTs hsIn)) + 1
    set hsIn' := (inTs.zip hsIn).map fun p => adaptInputNumSave p.1.2 z z' p.2
    set wsPrem := vi0_extract d hsIn'
    set outΔLen := (Δ.filterMap outRightSlot).length
    set wsRest := removeAt outΔLen (wsPrem.drop 1)
    set z'' := max z' (max b.maxVar
      (max (maxCheckH0Num inTs hsIn') (maxCheckH0Num (outSlots Γ Δ) wsRest))) + 1
    have hzz' : z < z' := by dsimp only [z']; omega
    have hz_out : ∀ p ∈ outSlots Γ Δ, p.2.maxNumVar < z := by
      intro p hpOut
      simp only [outSlots, List.mem_append, List.mem_filterMap] at hpOut
      rcases hpOut with ⟨δ, hδ, heq⟩ | ⟨γ, hγ, heq⟩
      · dsimp only [outRightSlot] at heq; split_ifs at heq; cases heq
        exact hfresh.2.2.2.2 δ hδ
      · dsimp only [outLeftSlot] at heq; split_ifs at heq; cases heq
        exact hfresh.2.2.2.1 γ hγ
    have hz_in : ∀ p ∈ inTs, p.2.maxNumVar < z := by
      intro p hpIn
      simp only [inTs, inSlots, List.mem_append, List.mem_filterMap] at hpIn
      rcases hpIn with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
      · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq
        exact hfresh.2.2.2.1 γ hγ
      · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq
        exact hfresh.2.2.2.2 δ hδ
    have hprem_len : wsPrem.length =
        ((true, φ.substNum x (.var z)) ::
          (Δ.filterMap outRightSlot ++ (false, .s0 (.lt (.var z) b)) :: Γ.filterMap outLeftSlot)).length := by
      dsimp only [wsPrem]
      rw [hlen]
      simp [outSlots, hpf', hltf_out]
    have hwsRest_len : wsRest.length = (outSlots Γ Δ).length := by
      dsimp only [wsRest]
      rw [removeAt_length _ _ (by rw [List.length_drop, hprem_len]; simp [outSlots]; omega),
        List.length_drop, hprem_len]
      simp [outSlots]
    rcases existsCheckH0_bQuant_nonStrict_tail_or_all (ρ := ρ) (σ := σ) (z'' := z'')
        hwsRest_len hz_out hfresh.2.1 hzz' (by omega) with htail | hall_neg
    · exact existsCheckH0_cons_of_tail htail
    · refine existsCheckH0_cons_of_head ?_
      have hall_m : ∀ m < b.eval ρ σ,
          evalSymBool0 (updateEnv (updateEnv ρ z' (ρ z)) z m) σ
            (checkH0 true (φ.substNum x (.var z)) (wsPrem.headD .unit)) = true := by
        intro m hm
        let ρ₂ := updateEnv (updateEnv ρ z' (ρ z)) z m
        have hL₂ : satSOLenCtx ρ₂ σ L :=
          satSOLenCtx_updateNum_fresh' (satSOLenCtx_updateNum_fresh' hL (fun p hpL =>
            Nat.lt_trans (hfresh.1 p hpL) hzz')) hfresh.1
        have hIn₂ : AllCheckH0 ρ₂ σ
            (inSlots (.s0 (.lt (.var z) b) :: Γ) (φ.substNum x (.var z) :: Δ)) hsIn' := by
          simp only [inSlots_cons_left, inSlots_cons_right, hltf_in, hpf', Bool.false_eq_true, ↓reduceIte,
            List.nil_append, List.append_nil]
          exact allCheckH0_adaptInputNumSave hIn
            (fun p hpIn => soHasFreeNumVar_of_maxNumVar_lt (hz_in p hpIn))
            (fun p hpIn => soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans (hz_in p hpIn) hzz'))
            (Nat.ne_of_lt hzz') (by dsimp only [z']; omega)
        have hprem := ih ρ₂ σ hL₂ hIn₂
        simp only [outSlots, filterMap_outRightSlot_cons, filterMap_outLeftSlot_cons,
          hpf', hltf_out, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
          List.append_assoc] at hprem
        rcases existsCheckH0_head_or_drop hprem_len hprem with hhead | hdrop
        · exact hhead
        · exfalso
          have hdrop_len : (wsPrem.drop 1).length =
              (Δ.filterMap outRightSlot ++ (false, .s0 (.lt (.var z) b)) :: Γ.filterMap outLeftSlot).length := by
            rw [List.length_drop, hprem_len]; simp
          rcases existsCheckH0_mid_or_removeAt hdrop_len hdrop with hlt_chk | hrest
          · refine checkH0_false_of_hasNoStrQuant_eq (pol := false) (φ := .s0 (.lt (.var z) b)) rfl _ ?_ hlt_chk
            dsimp only [satSO, satSigmaB0, ρ₂]
            rw [SecondOrderPSpaceExpArith.eval_update_fresh z m _ σ b hfresh.2.1,
              SecondOrderPSpaceExpArith.eval_update_fresh z' (ρ z) ρ σ b (Nat.lt_trans hfresh.2.1 hzz')]
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hm
          · exact hall_neg m hm hrest
      by_cases hnsφ : hasNoStrQuant φ = true
      · simp only [hnsφ, ↓reduceIte]
        rw [checkH0_hasNoStrQuant_iff (by simpa [hasNoStrQuant] using hnsφ) .unit ρ σ]
        simp only [↓reduceIte, satSO]
        intro m hm
        have hch := hall_m m hm
        have hns_sub : hasNoStrQuant (φ.substNum x (.var z)) = true := by
          rw [hasNoStrQuant_substNum]; exact hnsφ
        have hsat := (checkH0_hasNoStrQuant_iff hns_sub _ _ σ).mp hch
        simp only [↓reduceIte, satSO_substNum] at hsat
        have heq_m : (NumTerm.var z).eval (updateEnv (updateEnv ρ z' (ρ z)) z m) σ = m := by
          simp [NumTerm.eval, updateEnv_same]
        rw [heq_m] at hsat
        have hz_lt : φ.maxNumVar < z := hfresh.2.2.1
        by_cases hxz' : x = z'
        · have heq : updateEnv (updateEnv (updateEnv ρ z' (ρ z)) z m) x m =
              updateEnv (updateEnv ρ x m) z m := by
            funext u; dsimp only [updateEnv]; split_ifs <;> first | rfl | (exfalso; omega)
          rw [heq, satSO_updateNum_fresh z m _ σ φ hz_lt] at hsat
          exact hsat
        · by_cases hxz : x = z
          · have heq : updateEnv (updateEnv (updateEnv ρ z' (ρ z)) z m) x m =
                updateEnv (updateEnv ρ x m) z' (ρ z) := by
              funext u; dsimp only [updateEnv]; split_ifs <;> first | rfl | (exfalso; omega)
            rw [heq, satSO_updateNum_fresh z' (ρ z) _ σ φ (Nat.lt_trans hz_lt hzz')] at hsat
            exact hsat
          · have heq : updateEnv (updateEnv (updateEnv ρ z' (ρ z)) z m) x m =
                updateEnv (updateEnv (updateEnv ρ x m) z' (ρ z)) z m := by
              funext u; dsimp only [updateEnv]; split_ifs <;> first | rfl | (exfalso; omega)
            rw [heq, satSO_updateNum_fresh z m _ σ φ hz_lt,
              satSO_updateNum_fresh z' (ρ z) _ σ φ (Nat.lt_trans hz_lt hzz')] at hsat
            exact hsat
      · have hnsfφ : hasNoStrQuant φ = false := Bool.eq_false_iff.mpr hnsφ
        simp only [hnsfφ, Bool.false_eq_true, ↓reduceIte]
        have hz'_free : soHasFreeNumVar z' (.bAll x b φ) = false := by
          simp only [soHasFreeNumVar, Bool.or_eq_false_iff,
            numTermHasVar_of_maxVar_lt (Nat.lt_trans hfresh.2.1 hzz'), true_and]
          split_ifs
          · rfl
          · exact soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans hfresh.2.2.1 hzz')
        rw [checkH0.eq_def]
        simp only [hasNoStrQuant, hnsfφ, hz'_free, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
        change evalSymBool0 (updateEnv ρ z' (ρ z)) σ
          (checkH0 true (.bAll x b φ) (.lamBAll z (wsPrem.headD .unit))) = true
        have hz_guard : ((soHasFreeNumVar z φ && decide (z ≠ x)) || numTermHasVar z b) = false := by
          have h1 : soHasFreeNumVar z φ = false := soHasFreeNumVar_of_maxNumVar_lt hfresh.2.2.1
          have h2 : numTermHasVar z b = false := numTermHasVar_of_maxVar_lt hfresh.2.1
          simp [h1, h2]
        rw [checkH0.eq_def]
        simp only [hasNoStrQuant, hnsfφ, Bool.false_eq_true, ↓reduceIte, hz_guard]
        set sub := checkH0 true (φ.substNum x (.var z)) (wsPrem.headD .unit)
        set v := max z (max x (max φ.maxNumVar (max b.maxVar sub.maxVar))) + 1
        rw [evalSymBool0_bAll_renameVar0 z v b sub (by dsimp only [v]; omega)
          (by dsimp only [v]; omega) (updateEnv ρ z' (ρ z)) σ]
        intro m hm
        rw [SecondOrderPSpaceExpArith.eval_update_fresh z' (ρ z) ρ σ b
          (Nat.lt_trans hfresh.2.1 hzz')] at hm
        exact hall_m m hm

/-- Soundness helper for `ViProof.bExL` at level `0`. -/
theorem vi0_extract_sound_bExL {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {x z : Nat} {b : NumTerm} {φ : SOFormula}
    {hΓlow : AllSigmaOrPiB 1 Γ = true} {hΔlow : AllSigmaOrPiB 1 Δ = true}
    {hfresh : (∀ p ∈ L, p.2.maxVar < z) ∧ b.maxVar < z ∧ φ.maxNumVar < z ∧
      (∀ γ ∈ Γ, γ.maxNumVar < z) ∧ (∀ δ ∈ Δ, δ.maxNumVar < z)}
    (d : ViProof 0 L (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) Δ)
    (hlen : ∀ hs, (vi0_extract d hs).length =
      (outSlots (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) Δ).length)
    (ih : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L →
      AllCheckH0 ρ σ (inSlots (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) Δ) hs →
      ExistsCheckH0 ρ σ (outSlots (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) Δ)
        (vi0_extract d hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L)
    (hIn : AllCheckH0 ρ σ (inSlots (.bEx x b φ :: Γ) Δ) hsIn) :
    ExistsCheckH0 ρ σ (outSlots (.bEx x b φ :: Γ) Δ)
      (vi0_extract (ViProof.bExL x z b φ hΓlow hΔlow hfresh d) hsIn) := by
  have hltf : isStrictSigmaB1 (.s0 (.lt (.var z) b)) = false := rfl
  dsimp only [vi0_extract]
  by_cases hs : isStrictSigmaB1 (.bEx x b φ) = true
  · have hnsφ : hasNoStrQuant φ = false := by
      simp only [isStrictSigmaB1, hasNoStrQuant, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.2
    have hs' : isStrictSigmaB1 (φ.substNum x (.var z)) = true := by
      simpa [isStrictSigmaB1, hasNoStrQuant, hasNoStrQuant_substNum] using hs
    have hin_eq : inSlots (.bEx x b φ :: Γ) Δ = (true, .bEx x b φ) :: inSlots Γ Δ := by
      simp [inSlots, hs]
    rw [hin_eq] at hIn
    obtain ⟨hchk, hSide⟩ := allCheckH0_cons_split hIn
    simp only [hs, ↓reduceIte, outSlots_cons_left, List.nil_append, List.append_nil]
    refine checkH0_liftHVal0Wrappers_sequent L true (.bEx x b φ) Γ Δ (inSlots Γ Δ) (outSlots Γ Δ)
      (hsIn.headD .unit) (hsIn.drop 1) _
      (by simp [hasNoStrQuant, hnsφ])
      (fun t ht => slots_maxNumVar_le (Or.inr ht))
      (fun t ht => slots_strCap_le (Or.inr ht))
      (fun h' => by
        rw [List.length_map, removeAt_length _ _ (by
          rw [hlen]; simp [outSlots, hs', hltf]), hlen]
        simp [outSlots, hs', hltf, List.length_append])
      (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hchk' => by
        set n := (elimNum0 h').1
        set r := (elimNum0 h').2
        have helim := checkH0_elimNum0 (pol := true) (x := x) (b := b) (ψ := φ) (h := h')
          (ρ := ρ') (σ := σ') (by simp [hasNoStrQuant, hnsφ]) hn1 hn2 hn3 hn4 (by simpa using hchk')
        set v := max x (max φ.maxNumVar r.maxVar) + 1
        set hsSide := hsIn.drop 1
        set z' := max z (max v (max h'.maxVar
          (max (maxListHVar hsSide) (maxCheckH0Num (inSlots Γ Δ) hsSide)))) + 1
        have hzz' : z < z' := by dsimp only [z']; omega
        have hrz' : r.maxVar < z' := by
          have hrle : r.maxVar ≤ h'.maxVar := (elimNum0_maxVar_le h').2
          dsimp only [z']; omega
        have hnz' : n.maxVar < z' := by
          have hnle : n.maxVar ≤ h'.maxVar := (elimNum0_maxVar_le h').1
          dsimp only [z']; omega
        let ρ₂ := updateEnv (updateEnv ρ' z' (ρ' z)) z (evalSymNum0 ρ' σ' n)
        have hL₂ : satSOLenCtx ρ₂ σ' L :=
          satSOLenCtx_updateNum_fresh' (satSOLenCtx_updateNum_fresh' hL' (fun p hpL =>
            Nat.lt_trans (hfresh.1 p hpL) hzz')) hfresh.1
        have hSide_adapt : AllCheckH0 ρ₂ σ' (inSlots Γ Δ)
            (((inSlots Γ Δ).zip hsSide).map fun p => adaptInputNumSave p.1.2 z z' p.2) := by
          refine allCheckH0_adaptInputNumSave hSide' ?_ ?_ (Nat.ne_of_lt hzz') (by dsimp only [z']; omega)
          · intro p hpIn
            have hlt : p.2.maxNumVar < z := by
              simp only [inSlots, List.mem_append, List.mem_filterMap] at hpIn
              rcases hpIn with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
              · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq
                exact hfresh.2.2.2.1 γ hγ
              · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq
                exact hfresh.2.2.2.2 δ hδ
            exact soHasFreeNumVar_of_maxNumVar_lt hlt
          · intro p hpIn
            have hlt : p.2.maxNumVar < z' := by
              simp only [inSlots, List.mem_append, List.mem_filterMap] at hpIn
              rcases hpIn with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
              · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq
                exact Nat.lt_trans (hfresh.2.2.2.1 γ hγ) hzz'
              · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq
                exact Nat.lt_trans (hfresh.2.2.2.2 δ hδ) hzz'
            exact soHasFreeNumVar_of_maxNumVar_lt hlt
        have hr_adapt : evalSymBool0 ρ₂ σ'
            (checkH0 true (φ.substNum x (.var z)) (adaptSubstNumVarSave x v z z' φ r)) = true :=
          checkH0_adaptSubstNumVarSave true x v z z' (evalSymNum0 ρ' σ' n) φ r ρ' σ'
            (by dsimp only [v]; omega) hfresh.2.2.1 hzz' hrz' helim.2
        have hIn_prem : AllCheckH0 ρ₂ σ'
            (inSlots (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) Δ)
            (adaptSubstNumVarSave x v z z' φ r ::
              (((inSlots Γ Δ).zip hsSide).map fun p => adaptInputNumSave p.1.2 z z' p.2)) := by
          simp only [inSlots_cons_left, hltf, hs', Bool.false_eq_true, ↓reduceIte, List.nil_append,
            List.singleton_append]
          exact allCheckH0_cons_mk hr_adapt hSide_adapt
        have hprem := ih ρ₂ σ' hL₂ hIn_prem
        simp only [outSlots, filterMap_outRightSlot_cons, filterMap_outLeftSlot_cons, hltf, hs',
          Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
          List.append_assoc] at hprem
        have hprem_len : (vi0_extract d (adaptSubstNumVarSave x v z z' φ r ::
            (((inSlots Γ Δ).zip hsSide).map fun p => adaptInputNumSave p.1.2 z z' p.2))).length =
            (Δ.filterMap outRightSlot ++ (false, .s0 (.lt (.var z) b)) :: Γ.filterMap outLeftSlot).length := by
          rw [hlen]; simp [outSlots, hltf, hs', List.append_assoc]
        rcases existsCheckH0_mid_or_removeAt hprem_len hprem with hlt_chk | hrest
        · exfalso
          refine checkH0_false_of_hasNoStrQuant_eq (pol := false) (φ := .s0 (.lt (.var z) b)) rfl _ ?_ hlt_chk
          dsimp only [satSO, satSigmaB0, ρ₂]
          rw [SecondOrderPSpaceExpArith.eval_update_fresh z (evalSymNum0 ρ' σ' n) _ σ' b hfresh.2.1,
            SecondOrderPSpaceExpArith.eval_update_fresh z' (ρ' z) ρ' σ' b (Nat.lt_trans hfresh.2.1 hzz')]
          have helim1 := helim.1
          simp only [NumTerm.eval] at helim1
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq]
          exact helim1
        · refine existsCheckH0_map_wrapSaveNumVal (Nat.ne_of_lt hzz') hnz' ?_ hrest
          intro p hpOut
          have hlt : p.2.maxNumVar < z := by
            simp only [outSlots, List.mem_append, List.mem_filterMap] at hpOut
            rcases hpOut with ⟨δ, hδ, heq⟩ | ⟨γ, hγ, heq⟩
            · dsimp only [outRightSlot] at heq; split_ifs at heq; cases heq
              exact hfresh.2.2.2.2 δ hδ
            · dsimp only [outLeftSlot] at heq; split_ifs at heq; cases heq
              exact hfresh.2.2.2.1 γ hγ
          exact ⟨soHasFreeNumVar_of_maxNumVar_lt hlt,
            soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans hlt hzz')⟩)
      ρ σ hL hSide hchk
  · have hsf : isStrictSigmaB1 (.bEx x b φ) = false := Bool.eq_false_iff.mpr hs
    have hsf' : isStrictSigmaB1 (φ.substNum x (.var z)) = false := by
      simpa [isStrictSigmaB1, hasNoStrQuant, hasNoStrQuant_substNum] using hsf
    have hin_eq : inSlots (.bEx x b φ :: Γ) Δ = inSlots Γ Δ := by simp [inSlots, hsf]
    rw [hin_eq] at hIn
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_left, List.append_assoc,
      List.singleton_append]
    set inTs := inSlots Γ Δ
    set z' := max z (max (maxListHVar hsIn) (maxCheckH0Num inTs hsIn)) + 1
    set hsIn' := (inTs.zip hsIn).map fun p => adaptInputNumSave p.1.2 z z' p.2
    set wsPrem := vi0_extract d hsIn'
    set outΔLen := (Δ.filterMap outRightSlot).length
    set wsRest := removeAt outΔLen (removeAt outΔLen wsPrem)
    set z'' := max z' (max b.maxVar
      (max (maxCheckH0Num inTs hsIn') (maxCheckH0Num (outSlots Γ Δ) wsRest))) + 1
    have hzz' : z < z' := by dsimp only [z']; omega
    have hz_out : ∀ p ∈ outSlots Γ Δ, p.2.maxNumVar < z := by
      intro p hpOut
      simp only [outSlots, List.mem_append, List.mem_filterMap] at hpOut
      rcases hpOut with ⟨δ, hδ, heq⟩ | ⟨γ, hγ, heq⟩
      · dsimp only [outRightSlot] at heq; split_ifs at heq; cases heq
        exact hfresh.2.2.2.2 δ hδ
      · dsimp only [outLeftSlot] at heq; split_ifs at heq; cases heq
        exact hfresh.2.2.2.1 γ hγ
    have hz_in : ∀ p ∈ inTs, p.2.maxNumVar < z := by
      intro p hpIn
      simp only [inTs, inSlots, List.mem_append, List.mem_filterMap] at hpIn
      rcases hpIn with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
      · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq
        exact hfresh.2.2.2.1 γ hγ
      · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq
        exact hfresh.2.2.2.2 δ hδ
    have hprem_len : wsPrem.length =
        (Δ.filterMap outRightSlot ++
          (false, .s0 (.lt (.var z) b)) :: (false, φ.substNum x (.var z)) :: Γ.filterMap outLeftSlot).length := by
      dsimp only [wsPrem]
      rw [hlen]
      simp [outSlots, hltf, hsf', List.append_assoc]
    have hrm1_len : (removeAt outΔLen wsPrem).length =
        (Δ.filterMap outRightSlot ++ (false, φ.substNum x (.var z)) :: Γ.filterMap outLeftSlot).length := by
      rw [removeAt_length _ _ (by rw [hprem_len]; simp [outΔLen]), hprem_len]
      simp [outΔLen]
    have hwsRest_len : wsRest.length = (outSlots Γ Δ).length := by
      dsimp only [wsRest]
      rw [removeAt_length _ _ (by rw [hrm1_len]; simp [outΔLen]), hrm1_len]
      simp [outSlots, outΔLen]
    rcases existsCheckH0_bQuant_nonStrict_tail_or_all (ρ := ρ) (σ := σ) (z'' := z'')
        hwsRest_len hz_out hfresh.2.1 hzz' (by omega) with htail | hall_neg
    · exact existsCheckH0_insertAt (a := Δ.filterMap outRightSlot) (b := Γ.filterMap outLeftSlot)
        (by rw [List.length_map, hwsRest_len, outSlots, List.length_append]) (Or.inr htail)
    · have hws_map_len :
          (wsRest.map fun w =>
            HVal0.letMin z'' b (disjCheck0 (outSlots Γ Δ) (wsRest.map (wrapSaveNumBind z z' z'')))
              (wrapSaveNumBind z z' z'' w)).length =
            (Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot).length := by
        rw [List.length_map, hwsRest_len, outSlots, List.length_append]
      refine existsCheckH0_insertAt (a := Δ.filterMap outRightSlot) (b := Γ.filterMap outLeftSlot)
        hws_map_len (Or.inl ?_)
      have hall_m : ∀ m < b.eval ρ σ,
          evalSymBool0 (updateEnv (updateEnv ρ z' (ρ z)) z m) σ
            (checkH0 false (φ.substNum x (.var z)) (wsPrem.getD (outΔLen + 1) .unit)) = true := by
        intro m hm
        let ρ₂ := updateEnv (updateEnv ρ z' (ρ z)) z m
        have hL₂ : satSOLenCtx ρ₂ σ L :=
          satSOLenCtx_updateNum_fresh' (satSOLenCtx_updateNum_fresh' hL (fun p hpL =>
            Nat.lt_trans (hfresh.1 p hpL) hzz')) hfresh.1
        have hIn₂ : AllCheckH0 ρ₂ σ
            (inSlots (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) Δ) hsIn' := by
          simp only [inSlots_cons_left, hltf, hsf', Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact allCheckH0_adaptInputNumSave hIn
            (fun p hpIn => soHasFreeNumVar_of_maxNumVar_lt (hz_in p hpIn))
            (fun p hpIn => soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans (hz_in p hpIn) hzz'))
            (Nat.ne_of_lt hzz') (by dsimp only [z']; omega)
        have hprem := ih ρ₂ σ hL₂ hIn₂
        simp only [outSlots, filterMap_outRightSlot_cons, filterMap_outLeftSlot_cons, hltf, hsf',
          Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
          List.append_assoc] at hprem
        rcases existsCheckH0_mid_or_removeAt hprem_len hprem with hlt_chk | hrm1
        · exfalso
          refine checkH0_false_of_hasNoStrQuant_eq (pol := false) (φ := .s0 (.lt (.var z) b)) rfl _ ?_ hlt_chk
          dsimp only [satSO, satSigmaB0, ρ₂]
          rw [SecondOrderPSpaceExpArith.eval_update_fresh z m _ σ b hfresh.2.1,
            SecondOrderPSpaceExpArith.eval_update_fresh z' (ρ z) ρ σ b (Nat.lt_trans hfresh.2.1 hzz')]
          simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hm
        · rcases existsCheckH0_mid_or_removeAt hrm1_len hrm1 with hphi_chk | hrest
          · have hget_eq : (removeAt outΔLen wsPrem).getD outΔLen .unit =
                wsPrem.getD (outΔLen + 1) .unit := by
              obtain ⟨ws₁, w₁, w₂, ws₂, heq, hlen₁, _⟩ :=
                list_split_cons2 (Δ.filterMap outRightSlot)
                  (false, .s0 (.lt (.var z) b)) (false, φ.substNum x (.var z))
                  (Γ.filterMap outLeftSlot) wsPrem hprem_len
              rw [heq]; dsimp only [outΔLen]; rw [← hlen₁]
              rw [removeAt_append, getD_append_right]
              have heq2 : ws₁ ++ w₁ :: w₂ :: ws₂ = (ws₁ ++ [w₁]) ++ w₂ :: ws₂ := by simp
              rw [heq2, show ws₁.length + 1 = (ws₁ ++ [w₁]).length by simp, getD_append_right]
            rwa [hget_eq] at hphi_chk
          · exact False.elim (hall_neg m hm hrest)
      by_cases hnsφ : hasNoStrQuant φ = true
      · simp only [hnsφ, ↓reduceIte]
        rw [checkH0_hasNoStrQuant_iff (by simpa [hasNoStrQuant] using hnsφ) .unit ρ σ]
        simp only [Bool.false_eq_true, ↓reduceIte, satSO]
        intro ⟨m, hm, hsatm⟩
        have hch := hall_m m hm
        have hns_sub : hasNoStrQuant (φ.substNum x (.var z)) = true := by
          rw [hasNoStrQuant_substNum]; exact hnsφ
        have hnot := (checkH0_hasNoStrQuant_iff hns_sub _ _ σ).mp hch
        simp only [Bool.false_eq_true, ↓reduceIte, satSO_substNum] at hnot
        have heq_m : (NumTerm.var z).eval (updateEnv (updateEnv ρ z' (ρ z)) z m) σ = m := by
          simp [NumTerm.eval, updateEnv_same]
        rw [heq_m] at hnot
        have hz_lt : φ.maxNumVar < z := hfresh.2.2.1
        by_cases hxz' : x = z'
        · have heq : updateEnv (updateEnv (updateEnv ρ z' (ρ z)) z m) x m =
              updateEnv (updateEnv ρ x m) z m := by
            funext u; dsimp only [updateEnv]; split_ifs <;> first | rfl | (exfalso; omega)
          rw [heq, satSO_updateNum_fresh z m _ σ φ hz_lt] at hnot
          exact hnot hsatm
        · by_cases hxz : x = z
          · have heq : updateEnv (updateEnv (updateEnv ρ z' (ρ z)) z m) x m =
                updateEnv (updateEnv ρ x m) z' (ρ z) := by
              funext u; dsimp only [updateEnv]; split_ifs <;> first | rfl | (exfalso; omega)
            rw [heq, satSO_updateNum_fresh z' (ρ z) _ σ φ (Nat.lt_trans hz_lt hzz')] at hnot
            exact hnot hsatm
          · have heq : updateEnv (updateEnv (updateEnv ρ z' (ρ z)) z m) x m =
                updateEnv (updateEnv (updateEnv ρ x m) z' (ρ z)) z m := by
              funext u; dsimp only [updateEnv]; split_ifs <;> first | rfl | (exfalso; omega)
            rw [heq, satSO_updateNum_fresh z m _ σ φ hz_lt,
              satSO_updateNum_fresh z' (ρ z) _ σ φ (Nat.lt_trans hz_lt hzz')] at hnot
            exact hnot hsatm
      · have hnsfφ : hasNoStrQuant φ = false := Bool.eq_false_iff.mpr hnsφ
        simp only [hnsfφ, Bool.false_eq_true, ↓reduceIte]
        have hz'_free : soHasFreeNumVar z' (.bEx x b φ) = false := by
          simp only [soHasFreeNumVar, Bool.or_eq_false_iff,
            numTermHasVar_of_maxVar_lt (Nat.lt_trans hfresh.2.1 hzz'), true_and]
          split_ifs
          · rfl
          · exact soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans hfresh.2.2.1 hzz')
        rw [checkH0.eq_def]
        simp only [hasNoStrQuant, hnsfφ, hz'_free, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
        change evalSymBool0 (updateEnv ρ z' (ρ z)) σ
          (checkH0 false (.bEx x b φ) (.lamBAll z (wsPrem.getD (outΔLen + 1) .unit))) = true
        have hz_guard : ((soHasFreeNumVar z φ && decide (z ≠ x)) || numTermHasVar z b) = false := by
          have h1 : soHasFreeNumVar z φ = false := soHasFreeNumVar_of_maxNumVar_lt hfresh.2.2.1
          have h2 : numTermHasVar z b = false := numTermHasVar_of_maxVar_lt hfresh.2.1
          simp [h1, h2]
        rw [checkH0.eq_def]
        simp only [hasNoStrQuant, hnsfφ, Bool.false_eq_true, ↓reduceIte, hz_guard]
        set sub := checkH0 false (φ.substNum x (.var z)) (wsPrem.getD (outΔLen + 1) .unit)
        set v := max z (max x (max φ.maxNumVar (max b.maxVar sub.maxVar))) + 1
        rw [evalSymBool0_bAll_renameVar0 z v b sub (by dsimp only [v]; omega)
          (by dsimp only [v]; omega) (updateEnv ρ z' (ρ z)) σ]
        intro m hm
        rw [SecondOrderPSpaceExpArith.eval_update_fresh z' (ρ z) ρ σ b
          (Nat.lt_trans hfresh.2.1 hzz')] at hm
        exact hall_m m hm

/-- Soundness helper for `ViProof.exStrL` at level `0`. -/
theorem vi0_extract_sound_exStrL {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {Y Z : Nat} {t : NumTerm} {φ : SOFormula}
    {hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false}
    {hZt : t.hasStrVar Z = false}
    {hZΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false}
    {hZΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false}
    {hZφ : Z = Y ∨ φ.hasStrVar Z = false}
    (d : ViProof 0 ((Z, t) :: L) (φ.renameStr Y Z :: Γ) Δ)
    (_hΓ : AllSigmaOrPiB 1 Γ = true) (_hΔ : AllSigmaOrPiB 1 Δ = true)
    (hsig_ex : isStrictSigmaB1 (.exStr Y t φ) = true)
    (hlen : ∀ hs, (vi0_extract d hs).length = (outSlots (φ.renameStr Y Z :: Γ) Δ).length)
    (ih : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ ((Z, t) :: L) →
      AllCheckH0 ρ σ (inSlots (φ.renameStr Y Z :: Γ) Δ) hs →
      ExistsCheckH0 ρ σ (outSlots (φ.renameStr Y Z :: Γ) Δ) (vi0_extract d hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L)
    (hIn : AllCheckH0 ρ σ (inSlots (.exStr Y t φ :: Γ) Δ) hsIn) :
    ExistsCheckH0 ρ σ (outSlots (.exStr Y t φ :: Γ) Δ)
      (vi0_extract (ViProof.exStrL Y Z t φ hZL hZt hZΓ hZΔ hZφ d) hsIn) := by
  have hns_ex : hasNoStrQuant (.exStr Y t φ) = false := rfl
  have hsig_φ : IsSigmaB 1 φ = true := by
    simp only [isStrictSigmaB1, Bool.and_eq_true] at hsig_ex; exact hsig_ex.1
  have hsig_ren : IsSigmaB 1 (φ.renameStr Y Z) = true := by simpa using hsig_φ
  have hin_eq : inSlots (.exStr Y t φ :: Γ) Δ = (true, .exStr Y t φ) :: inSlots Γ Δ := by
    simp [inSlots, hsig_ex]
  rw [hin_eq] at hIn
  obtain ⟨hchk, hSide⟩ := allCheckH0_cons_split hIn
  dsimp only [vi0_extract]
  simp only [outSlots_cons_left, hsig_ex, ↓reduceIte, List.nil_append, List.append_nil]
  refine checkH0_liftHVal0Wrappers_sequent L true (.exStr Y t φ) Γ Δ (inSlots Γ Δ) (outSlots Γ Δ)
    (hsIn.headD .unit) (hsIn.drop 1) _ hns_ex
    (fun q hq => slots_maxNumVar_le (Or.inr hq))
    (fun q hq => slots_strCap_le (Or.inr hq))
    (fun h' => by
      rw [List.length_map]
      by_cases hs_sub : isStrictSigmaB1 (φ.renameStr Y Z) = true
      · simp only [hs_sub, ↓reduceIte]; rw [hlen]; simp [outSlots, hs_sub]
      · have hsf : isStrictSigmaB1 (φ.renameStr Y Z) = false := Bool.eq_false_iff.mpr hs_sub
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [removeAt_length _ _ (by rw [hlen]; simp [outSlots, hsf]), hlen]
        simp [outSlots, hsf, List.length_append]; try omega)
    (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hchk' => by
      set g := (elimStr0 h').1
      set r := (elimStr0 h').2
      have helim := checkH0_elimStr0 (pol := true) (Y := Y) (t := t) (ψ := φ) (h := h')
        (ρ := ρ') (σ := σ') hn1 hn2 hn3 hn4 (by simpa using hchk')
      set hsSide := hsIn.drop 1
      set inSide := inSlots Γ Δ
      set Z' := max Z (max Y (max (max (maxLenCtxStr L) (numTermMaxStrVar t))
        (max φ.strCap (max (maxListStrCap Γ) (max (maxListStrCap Δ)
          (max h'.maxStrVar (max r.maxStrVar
            (max (maxListHStr hsSide) (maxCheckH0Str inSide hsSide))))))))) + 1
      have hZZ' : Z < Z' := by dsimp only [Z']; omega
      have hgZ' : g.maxStrVar < Z' := by
        have hle := (elimStr0_maxStrVar_le h').1; dsimp only [g, Z'] at hle ⊢; omega
      have hrZ' : r.maxStrVar < Z' := by
        have hle := (elimStr0_maxStrVar_le h').2; dsimp only [r, Z'] at hle ⊢; omega
      let σ₂ := updateEnv (updateEnv σ' Z' (σ' Z)) Z (evalSymStr0 ρ' σ' g)
      have hL₂ : satSOLenCtx ρ' σ₂ ((Z, t) :: L) := by
        intro p hpL
        rw [List.mem_cons] at hpL
        rcases hpL with rfl | htail
        · simp only [σ₂, updateEnv_same]
          rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z (evalSymStr0 ρ' σ' g) ρ' _ t hZt,
            SecondOrderPSpaceExpArith.eval_updateStr_unused Z' (σ' Z) ρ' σ' t
              (numTerm_hasStrVar_of_gt t (by dsimp only [Z']; omega))]
          exact helim.1
        · obtain ⟨hpZ, hpZt⟩ := hZL p htail
          have hmp : max p.1 (numTermMaxStrVar p.2) ≤ maxLenCtxStr L :=
            le_listMaxNat (List.mem_map_of_mem htail)
          have hpZ' : p.1 ≠ Z' := Nat.ne_of_lt (by dsimp only [Z']; omega)
          have hpZ't : p.2.hasStrVar Z' = false :=
            numTerm_hasStrVar_of_gt p.2 (by dsimp only [Z']; omega)
          dsimp only [σ₂]
          rw [updateEnv_ne _ _ hpZ, updateEnv_ne _ _ hpZ',
            SecondOrderPSpaceExpArith.eval_updateStr_unused Z _ ρ' _ p.2 hpZt,
            SecondOrderPSpaceExpArith.eval_updateStr_unused Z' _ ρ' σ' p.2 hpZ't]
          exact hL' p htail
      have hSide_adapt : AllCheckH0 ρ' σ₂ inSide
          ((inSide.zip hsSide).map fun p => adaptInputStrSave p.1.2 Z Z' p.2) := by
        refine allCheckH0_adaptInputStrSave hSide' ?_ ?_ (Nat.ne_of_lt hZZ') (by dsimp only [Z']; omega)
        · intro p hpIn
          simp only [inSide, inSlots, List.mem_append, List.mem_filterMap] at hpIn
          rcases hpIn with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
          · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq; exact hZΓ γ hγ
          · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq; exact hZΔ δ hδ
        · intro p hpIn
          have hle := slots_strCap_le (Γ := Γ) (Δ := Δ) (Or.inl hpIn)
          exact soHasFreeStrVar_of_strCap_lt (Nat.lt_of_le_of_lt hle (by dsimp only [Z']; omega))
      have hr_adapt : evalSymBool0 ρ' σ₂
          (checkH0 true (φ.renameStr Y Z) (adaptRenameStrSave φ Y Z Z' r)) = true :=
        checkH0_adaptRenameStrSave true φ Y Z Z' (evalSymStr0 ρ' σ' g) r ρ' σ'
          hZφ (soHasFreeStrVar_of_strCap_lt (by dsimp only [Z']; omega))
          (by dsimp only [Z']; omega) (Nat.ne_of_lt hZZ') hrZ' helim.2
      have hOut_fresh : ∀ p ∈ outSlots Γ Δ,
          p.2.hasFreeStrVar Z = false ∧ p.2.hasFreeStrVar Z' = false := by
        intro p hpOut
        have hZ_p : p.2.hasFreeStrVar Z = false := by
          simp only [outSlots, List.mem_append, List.mem_filterMap] at hpOut
          rcases hpOut with ⟨δ, hδ, heq⟩ | ⟨γ, hγ, heq⟩
          · dsimp only [outRightSlot] at heq; split_ifs at heq; cases heq; exact hZΔ δ hδ
          · dsimp only [outLeftSlot] at heq; split_ifs at heq; cases heq; exact hZΓ γ hγ
        have hZ'_p : p.2.hasFreeStrVar Z' = false :=
          soHasFreeStrVar_of_strCap_lt
            (Nat.lt_of_le_of_lt (slots_strCap_le (Or.inr hpOut)) (by dsimp only [Z']; omega))
        exact ⟨hZ_p, hZ'_p⟩
      by_cases hs_sub : isStrictSigmaB1 (φ.renameStr Y Z) = true
      · have hIn_prem : AllCheckH0 ρ' σ₂ (inSlots (φ.renameStr Y Z :: Γ) Δ)
            (adaptRenameStrSave φ Y Z Z' r ::
              ((inSide.zip hsSide).map fun p => adaptInputStrSave p.1.2 Z Z' p.2)) := by
          simp only [inSlots_cons_left, hs_sub, ↓reduceIte, List.singleton_append]
          exact allCheckH0_cons_mk hr_adapt hSide_adapt
        have hprem := ih ρ' σ₂ hL₂ hIn_prem
        simp only [outSlots_cons_left, hs_sub, ↓reduceIte, List.nil_append, List.append_nil] at hprem
        change ExistsCheckH0 ρ' σ₂ (outSlots Γ Δ) (vi0_extract d _) at hprem
        simp only [hs_sub, ↓reduceIte]
        exact existsCheckH0_map_wrapSaveStrVal (Nat.ne_of_lt hZZ') hgZ' hOut_fresh hprem
      · have hsf : isStrictSigmaB1 (φ.renameStr Y Z) = false := Bool.eq_false_iff.mpr hs_sub
        have hns_sub : hasNoStrQuant (φ.renameStr Y Z) = true := by
          cases hns' : hasNoStrQuant (φ.renameStr Y Z)
          · simp [isStrictSigmaB1, hsig_ren, hns'] at hsf
          · rfl
        have hIn_prem : AllCheckH0 ρ' σ₂ (inSlots (φ.renameStr Y Z :: Γ) Δ)
            ((inSide.zip hsSide).map fun p => adaptInputStrSave p.1.2 Z Z' p.2) := by
          simp only [inSlots_cons_left, hsf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact hSide_adapt
        have hprem := ih ρ' σ₂ hL₂ hIn_prem
        simp only [outSlots, filterMap_outRightSlot_cons, filterMap_outLeftSlot_cons,
          hsf, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
          List.append_assoc] at hprem
        have hprem_len : (vi0_extract d ((inSide.zip hsSide).map fun p =>
            adaptInputStrSave p.1.2 Z Z' p.2)).length =
            (Δ.filterMap outRightSlot ++ (false, φ.renameStr Y Z) :: Γ.filterMap outLeftSlot).length := by
          rw [hlen]; simp [outSlots, hsf]
        rcases existsCheckH0_mid_or_removeAt hprem_len hprem with hphi_chk | hrest
        · exfalso
          refine checkH0_false_of_hasNoStrQuant_eq (pol := false) (φ := φ.renameStr Y Z) hns_sub _
            ?_ hphi_chk
          exact (checkH0_hasNoStrQuant_iff hns_sub _ ρ' σ₂).mp hr_adapt
        · simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          exact existsCheckH0_map_wrapSaveStrVal (Nat.ne_of_lt hZZ') hgZ' hOut_fresh hrest)
    ρ σ hL hSide hchk

/-- Soundness helper for `ViProof.allStrR` at level `0`. -/
theorem vi0_extract_sound_allStrR {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {Y Z : Nat} {t : NumTerm} {φ : SOFormula}
    {hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false}
    {hZt : t.hasStrVar Z = false}
    {hZΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false}
    {hZΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false}
    {hZφ : Z = Y ∨ φ.hasStrVar Z = false}
    (d : ViProof 0 ((Z, t) :: L) Γ (φ.renameStr Y Z :: Δ))
    (_hΓ : AllSigmaOrPiB 1 Γ = true) (_hΔ : AllSigmaOrPiB 1 Δ = true)
    (hpi_all : isStrictPiB1 (.allStr Y t φ) = true)
    (hlen : ∀ hs, (vi0_extract d hs).length = (outSlots Γ (φ.renameStr Y Z :: Δ)).length)
    (ih : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ ((Z, t) :: L) →
      AllCheckH0 ρ σ (inSlots Γ (φ.renameStr Y Z :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots Γ (φ.renameStr Y Z :: Δ)) (vi0_extract d hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L)
    (hIn : AllCheckH0 ρ σ (inSlots Γ (.allStr Y t φ :: Δ)) hsIn) :
    ExistsCheckH0 ρ σ (outSlots Γ (.allStr Y t φ :: Δ))
      (vi0_extract (ViProof.allStrR Y Z t φ hZL hZt hZΓ hZΔ hZφ d) hsIn) := by
  have hpi_φ : IsPiB 1 φ = true := by
    simp only [isStrictPiB1, Bool.and_eq_true] at hpi_all; exact hpi_all.1
  have hpi_ren : IsPiB 1 (φ.renameStr Y Z) = true := by simpa using hpi_φ
  have hin_eq : inSlots Γ (.allStr Y t φ :: Δ) =
      Γ.filterMap inLeftSlot ++ (false, .allStr Y t φ) :: Δ.filterMap inRightSlot := by
    simp [inSlots, hpi_all]
  rw [hin_eq] at hIn
  obtain ⟨hchk, hSide⟩ := allCheckH0_split_mid hIn
  change AllCheckH0 ρ σ (inSlots Γ Δ) (removeAt (Γ.filterMap inLeftSlot).length hsIn) at hSide
  dsimp only [vi0_extract]
  simp only [outSlots_cons_right, hpi_all, ↓reduceIte, List.nil_append]
  refine checkH0_liftHVal0Wrappers_sequent L false (.allStr Y t φ) Γ Δ (inSlots Γ Δ) (outSlots Γ Δ)
    (hsIn.getD (Γ.filterMap inLeftSlot).length .unit)
    (removeAt (Γ.filterMap inLeftSlot).length hsIn) _ rfl
    (fun q hq => slots_maxNumVar_le (Or.inr hq))
    (fun q hq => slots_strCap_le (Or.inr hq))
    (fun h' => by
      rw [List.length_map]
      by_cases hpi_sub : isStrictPiB1 (φ.renameStr Y Z) = true
      · simp only [hpi_sub, ↓reduceIte]; rw [hlen]; simp [outSlots, hpi_sub]
      · have hpf : isStrictPiB1 (φ.renameStr Y Z) = false := Bool.eq_false_iff.mpr hpi_sub
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [List.length_drop, hlen]; simp [outSlots, hpf])
    (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hchk' => by
      set g := (elimStr0 h').1
      set r := (elimStr0 h').2
      have helim := checkH0_elimStr0 (pol := false) (Y := Y) (t := t) (ψ := φ) (h := h')
        (ρ := ρ') (σ := σ') hn1 hn2 hn3 hn4 (by simpa using hchk')
      set hsSide := removeAt (Γ.filterMap inLeftSlot).length hsIn
      set inSide := inSlots Γ Δ
      set Z' := max Z (max Y (max (max (maxLenCtxStr L) (numTermMaxStrVar t))
        (max φ.strCap (max (maxListStrCap Γ) (max (maxListStrCap Δ)
          (max h'.maxStrVar (max r.maxStrVar
            (max (maxListHStr hsSide) (maxCheckH0Str inSide hsSide))))))))) + 1
      have hZZ' : Z < Z' := by dsimp only [Z']; omega
      have hgZ' : g.maxStrVar < Z' := by
        have hle := (elimStr0_maxStrVar_le h').1; dsimp only [g, Z'] at hle ⊢; omega
      have hrZ' : r.maxStrVar < Z' := by
        have hle := (elimStr0_maxStrVar_le h').2; dsimp only [r, Z'] at hle ⊢; omega
      let σ₂ := updateEnv (updateEnv σ' Z' (σ' Z)) Z (evalSymStr0 ρ' σ' g)
      have hL₂ : satSOLenCtx ρ' σ₂ ((Z, t) :: L) := by
        intro p hpL
        rw [List.mem_cons] at hpL
        rcases hpL with rfl | htail
        · simp only [σ₂, updateEnv_same]
          rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z (evalSymStr0 ρ' σ' g) ρ' _ t hZt,
            SecondOrderPSpaceExpArith.eval_updateStr_unused Z' (σ' Z) ρ' σ' t
              (numTerm_hasStrVar_of_gt t (by dsimp only [Z']; omega))]
          exact helim.1
        · obtain ⟨hpZ, hpZt⟩ := hZL p htail
          have hmp : max p.1 (numTermMaxStrVar p.2) ≤ maxLenCtxStr L :=
            le_listMaxNat (List.mem_map_of_mem htail)
          have hpZ' : p.1 ≠ Z' := Nat.ne_of_lt (by dsimp only [Z']; omega)
          have hpZ't : p.2.hasStrVar Z' = false :=
            numTerm_hasStrVar_of_gt p.2 (by dsimp only [Z']; omega)
          dsimp only [σ₂]
          rw [updateEnv_ne _ _ hpZ, updateEnv_ne _ _ hpZ',
            SecondOrderPSpaceExpArith.eval_updateStr_unused Z _ ρ' _ p.2 hpZt,
            SecondOrderPSpaceExpArith.eval_updateStr_unused Z' _ ρ' σ' p.2 hpZ't]
          exact hL' p htail
      have hSide_adapt : AllCheckH0 ρ' σ₂ inSide
          ((inSide.zip hsSide).map fun p => adaptInputStrSave p.1.2 Z Z' p.2) := by
        refine allCheckH0_adaptInputStrSave hSide' ?_ ?_ (Nat.ne_of_lt hZZ') (by dsimp only [Z']; omega)
        · intro p hpIn
          simp only [inSide, inSlots, List.mem_append, List.mem_filterMap] at hpIn
          rcases hpIn with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
          · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq; exact hZΓ γ hγ
          · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq; exact hZΔ δ hδ
        · intro p hpIn
          have hle := slots_strCap_le (Γ := Γ) (Δ := Δ) (Or.inl hpIn)
          exact soHasFreeStrVar_of_strCap_lt (Nat.lt_of_le_of_lt hle (by dsimp only [Z']; omega))
      have hr_adapt : evalSymBool0 ρ' σ₂
          (checkH0 false (φ.renameStr Y Z) (adaptRenameStrSave φ Y Z Z' r)) = true :=
        checkH0_adaptRenameStrSave false φ Y Z Z' (evalSymStr0 ρ' σ' g) r ρ' σ'
          hZφ (soHasFreeStrVar_of_strCap_lt (by dsimp only [Z']; omega))
          (by dsimp only [Z']; omega) (Nat.ne_of_lt hZZ') hrZ' helim.2
      have hOut_fresh : ∀ p ∈ outSlots Γ Δ,
          p.2.hasFreeStrVar Z = false ∧ p.2.hasFreeStrVar Z' = false := by
        intro p hpOut
        have hZ_p : p.2.hasFreeStrVar Z = false := by
          simp only [outSlots, List.mem_append, List.mem_filterMap] at hpOut
          rcases hpOut with ⟨δ, hδ, heq⟩ | ⟨γ, hγ, heq⟩
          · dsimp only [outRightSlot] at heq; split_ifs at heq; cases heq; exact hZΔ δ hδ
          · dsimp only [outLeftSlot] at heq; split_ifs at heq; cases heq; exact hZΓ γ hγ
        have hZ'_p : p.2.hasFreeStrVar Z' = false :=
          soHasFreeStrVar_of_strCap_lt
            (Nat.lt_of_le_of_lt (slots_strCap_le (Or.inr hpOut)) (by dsimp only [Z']; omega))
        exact ⟨hZ_p, hZ'_p⟩
      by_cases hpi_sub : isStrictPiB1 (φ.renameStr Y Z) = true
      · have hIn_prem : AllCheckH0 ρ' σ₂ (inSlots Γ (φ.renameStr Y Z :: Δ))
            (insertAt (Γ.filterMap inLeftSlot).length (adaptRenameStrSave φ Y Z Z' r)
              ((inSide.zip hsSide).map fun p => adaptInputStrSave p.1.2 Z Z' p.2)) := by
          simp only [inSlots, filterMap_inLeftSlot_cons, filterMap_inRightSlot_cons,
            hpi_sub, ↓reduceIte, List.singleton_append, List.append_assoc]
          exact allCheckH0_insertAt hSide_adapt hr_adapt
        have hprem := ih ρ' σ₂ hL₂ hIn_prem
        simp only [outSlots_cons_right, hpi_sub, ↓reduceIte, List.nil_append] at hprem
        change ExistsCheckH0 ρ' σ₂ (outSlots Γ Δ) (vi0_extract d _) at hprem
        simp only [hpi_sub, ↓reduceIte]
        exact existsCheckH0_map_wrapSaveStrVal (Nat.ne_of_lt hZZ') hgZ' hOut_fresh hprem
      · have hpf : isStrictPiB1 (φ.renameStr Y Z) = false := Bool.eq_false_iff.mpr hpi_sub
        have hns_sub : hasNoStrQuant (φ.renameStr Y Z) = true := by
          cases hns' : hasNoStrQuant (φ.renameStr Y Z)
          · simp [isStrictPiB1, hpi_ren, hns'] at hpf
          · rfl
        have hIn_prem : AllCheckH0 ρ' σ₂ (inSlots Γ (φ.renameStr Y Z :: Δ))
            ((inSide.zip hsSide).map fun p => adaptInputStrSave p.1.2 Z Z' p.2) := by
          simp only [inSlots, filterMap_inLeftSlot_cons, filterMap_inRightSlot_cons,
            hpf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact hSide_adapt
        have hprem := ih ρ' σ₂ hL₂ hIn_prem
        simp only [outSlots_cons_right, hpf, Bool.false_eq_true, ↓reduceIte,
          List.singleton_append] at hprem
        have hprem_len : (vi0_extract d ((inSide.zip hsSide).map fun p =>
            adaptInputStrSave p.1.2 Z Z' p.2)).length =
            ((true, φ.renameStr Y Z) :: outSlots Γ Δ).length := by
          rw [hlen]; simp [outSlots, hpf]
        rcases existsCheckH0_head_or_drop hprem_len hprem with hphi_chk | hrest
        · exfalso
          refine checkH0_false_of_hasNoStrQuant_eq (pol := true) (φ := φ.renameStr Y Z) hns_sub _
            ?_ hphi_chk
          exact (checkH0_hasNoStrQuant_iff hns_sub _ ρ' σ₂).mp hr_adapt
        · simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          exact existsCheckH0_map_wrapSaveStrVal (Nat.ne_of_lt hZZ') hgZ' hOut_fresh hrest)
    ρ σ hL hSide hchk

private theorem least_counterexample_lt (P : Nat → Prop) (n : Nat)
    (h0 : P 0) (hn : ¬ P n) : ∃ m < n, P m ∧ ¬ P (m + 1) := by
  induction n with
  | zero => exact absurd h0 hn
  | succ k ih =>
      by_cases hk : P k
      · exact ⟨k, Nat.lt_succ_self k, hk, hn⟩
      · obtain ⟨m, hm, hpm, hnp⟩ := ih hk
        exact ⟨m, Nat.lt_trans hm (Nat.lt_succ_self k), hpm, hnp⟩

/-- Soundness helper for `ViProof.ind` at level `0`. -/
theorem vi0_extract_sound_ind {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {x : Nat} {t : NumTerm} {φ : SOFormula}
    {hφrank : IsSigmaB 0 φ = true}
    {hΓlow : AllSigmaOrPiB 1 Γ = true} {hΔlow : AllSigmaOrPiB 1 Δ = true}
    {hfresh : (∀ p ∈ L, p.2.maxVar < x) ∧ t.maxVar < x ∧
      (∀ γ ∈ Γ, γ.maxNumVar < x) ∧ (∀ δ ∈ Δ, δ.maxNumVar < x)}
    (dBase : ViProof 0 L Γ (φ.substNum x .zero :: Δ))
    (dStep : ViProof 0 L (.s0 (.lt (.var x) t) :: φ :: Γ) (φ.substNum x (.add (.var x) .one) :: Δ))
    (hlenB : ∀ hs, (vi0_extract dBase hs).length = (outSlots Γ (φ.substNum x .zero :: Δ)).length)
    (hlenS : ∀ hs, (vi0_extract dStep hs).length =
      (outSlots (.s0 (.lt (.var x) t) :: φ :: Γ) (φ.substNum x (.add (.var x) .one) :: Δ)).length)
    (ihBase : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots Γ (φ.substNum x .zero :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots Γ (φ.substNum x .zero :: Δ)) (vi0_extract dBase hs))
    (ihStep : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L →
      AllCheckH0 ρ σ (inSlots (.s0 (.lt (.var x) t) :: φ :: Γ)
        (φ.substNum x (.add (.var x) .one) :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots (.s0 (.lt (.var x) t) :: φ :: Γ)
        (φ.substNum x (.add (.var x) .one) :: Δ)) (vi0_extract dStep hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hIn : AllCheckH0 ρ σ (inSlots Γ (φ.substNum x t :: Δ)) hsIn) :
    ExistsCheckH0 ρ σ (outSlots Γ (φ.substNum x t :: Δ))
      (vi0_extract (ViProof.ind x t φ hφrank hΓlow hΔlow hfresh dBase dStep) hsIn) := by
  have hnsφ : hasNoStrQuant φ = true := hφrank
  have hns0 : hasNoStrQuant (φ.substNum x .zero) = true := by
    rw [hasNoStrQuant_substNum]; exact hnsφ
  have hnst : hasNoStrQuant (φ.substNum x t) = true := by
    rw [hasNoStrQuant_substNum]; exact hnsφ
  have hns1 : hasNoStrQuant (φ.substNum x (.add (.var x) .one)) = true := by
    rw [hasNoStrQuant_substNum]; exact hnsφ
  have hp0 : isStrictPiB1 (φ.substNum x .zero) = false := by simp [isStrictPiB1, hns0]
  have hpt : isStrictPiB1 (φ.substNum x t) = false := by simp [isStrictPiB1, hnst]
  have hp1 : isStrictPiB1 (φ.substNum x (.add (.var x) .one)) = false := by simp [isStrictPiB1, hns1]
  have hsf : isStrictSigmaB1 φ = false := by simp [isStrictSigmaB1, hnsφ]
  have hltf : isStrictSigmaB1 (.s0 (.lt (.var x) t)) = false := rfl
  have hin_eq : inSlots Γ (φ.substNum x t :: Δ) = inSlots Γ Δ := by simp [inSlots, hpt]
  rw [hin_eq] at hIn
  dsimp only [vi0_extract]
  simp only [outSlots_cons_right, hpt, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
  set outΔLen := (Δ.filterMap outRightSlot).length
  set inTs := inSlots Γ Δ
  set x' := max (max x (max t.maxVar φ.maxNumVar))
    (max (max (maxListNum Γ) (maxListNum Δ))
      (max (maxListHVar hsIn) (maxCheckH0Num inTs hsIn))) + 1
  set hsIn' := (inTs.zip hsIn).map fun p => adaptInputNumSave p.1.2 x x' p.2
  set wsBase := (vi0_extract dBase hsIn).drop 1
  set wsStep := removeAt outΔLen (removeAt outΔLen ((vi0_extract dStep hsIn').drop 1))
  set cond₀ : SymBool0 := .not (.form (φ.substNum x .zero).toSigmaB0)
  set condStep : SymBool0 := .and (.form φ.toSigmaB0)
    (.not (.form (φ.substNum x (.add (.var x) .one)).toSigmaB0))
  set wsComb := List.zipWith (fun wB wS =>
    HVal0.ite cond₀ wB (.letNum x' (.term (.var x)) (.letMin x t condStep wS))) wsBase wsStep
  have hxx' : x < x' := by dsimp only [x']; omega
  have hwB_len : wsBase.length = (outSlots Γ Δ).length := by
    dsimp only [wsBase]; rw [List.length_drop, hlenB]; simp [outSlots, hp0]
  have hStep_raw_len : (vi0_extract dStep hsIn').length =
      ((true, φ.substNum x (.add (.var x) .one)) ::
        (Δ.filterMap outRightSlot ++ (false, .s0 (.lt (.var x) t)) :: (false, φ) ::
          Γ.filterMap outLeftSlot)).length := by
    rw [hlenS]; simp [outSlots, hp1, hltf, hsf, List.append_assoc]
  have hdrop_len : ((vi0_extract dStep hsIn').drop 1).length =
      (Δ.filterMap outRightSlot ++ (false, .s0 (.lt (.var x) t)) :: (false, φ) ::
        Γ.filterMap outLeftSlot).length := by
    rw [List.length_drop, hStep_raw_len]; simp
  have hrm1_len : (removeAt outΔLen ((vi0_extract dStep hsIn').drop 1)).length =
      (Δ.filterMap outRightSlot ++ (false, φ) :: Γ.filterMap outLeftSlot).length := by
    rw [removeAt_length _ _ (by rw [hdrop_len]; simp [outΔLen]), hdrop_len]
    simp [outΔLen]
  have hwS_len : wsStep.length = (outSlots Γ Δ).length := by
    dsimp only [wsStep]
    rw [removeAt_length _ _ (by rw [hrm1_len]; simp [outΔLen]), hrm1_len]
    simp [outSlots, outΔLen]
  have hx_out : ∀ p ∈ outSlots Γ Δ, p.2.maxNumVar < x := by
    intro p hpOut
    simp only [outSlots, List.mem_append, List.mem_filterMap] at hpOut
    rcases hpOut with ⟨δ, hδ, heq⟩ | ⟨γ, hγ, heq⟩
    · dsimp only [outRightSlot] at heq; split_ifs at heq; cases heq; exact hfresh.2.2.2 δ hδ
    · dsimp only [outLeftSlot] at heq; split_ifs at heq; cases heq; exact hfresh.2.2.1 γ hγ
  have hx_in : ∀ p ∈ inTs, p.2.maxNumVar < x := by
    intro p hpIn
    simp only [inTs, inSlots, List.mem_append, List.mem_filterMap] at hpIn
    rcases hpIn with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
    · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq; exact hfresh.2.2.1 γ hγ
    · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq; exact hfresh.2.2.2 δ hδ
  by_cases hsatt : satSO ρ σ (φ.substNum x t)
  · exact existsCheckH0_cons_of_head ((checkH0_hasNoStrQuant_iff hnst .unit ρ σ).mpr hsatt)
  · refine existsCheckH0_cons_of_tail ?_
    by_cases hsat0 : satSO ρ σ (φ.substNum x .zero)
    · have hc0_f : evalSymBool0 ρ σ cond₀ = false := by
        dsimp only [cond₀, evalSymBool0]
        rw [satSigmaB0_toSigmaB0 _ ρ σ hns0]
        simp only [Bool.not_eq_false', evalSOBool_iff_satSO]
        exact hsat0
      have hp0_sat : satSO (updateEnv ρ x 0) σ φ := (satSO_substNum x .zero φ ρ σ).mp hsat0
      have hpn_nsat : ¬ satSO (updateEnv ρ x (t.eval ρ σ)) σ φ := fun h =>
        hsatt ((satSO_substNum x t φ ρ σ).mpr h)
      obtain ⟨m, hm_lt, hpm, hnpm⟩ :=
        least_counterexample_lt (fun k => satSO (updateEnv ρ x k) σ φ) (t.eval ρ σ) hp0_sat hpn_nsat
      let ρ₁ := updateEnv ρ x' (ρ x)
      have hcondStep_eq : ∀ m' : Nat,
          evalSymBool0 (updateEnv ρ₁ x m') σ condStep = true ↔
            satSO (updateEnv ρ x m') σ φ ∧ ¬ satSO (updateEnv ρ x (m' + 1)) σ φ := by
        intro m'
        dsimp only [condStep, evalSymBool0]
        rw [satSigmaB0_toSigmaB0 _ _ σ hnsφ, satSigmaB0_toSigmaB0 _ _ σ hns1]
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          evalSOBool_iff_satSO, satSO_substNum]
        have h1 : satSO (updateEnv ρ₁ x m') σ φ ↔ satSO (updateEnv ρ x m') σ φ := by
          have hc : updateEnv ρ₁ x m' = updateEnv (updateEnv ρ x m') x' (ρ x) := by
            funext u; by_cases hux : u = x
            · subst hux; simp [updateEnv, Nat.ne_of_lt hxx']
            · simp [ρ₁, updateEnv, hux]
          rw [hc]
          exact satSO_updateNum_fresh x' (ρ x) (updateEnv ρ x m') σ φ (by dsimp only [x']; omega)
        have h2 : satSO (updateEnv (updateEnv ρ₁ x m') x
              ((NumTerm.add (.var x) .one).eval (updateEnv ρ₁ x m') σ)) σ φ ↔
            satSO (updateEnv ρ x (m' + 1)) σ φ := by
          have hev : (NumTerm.add (.var x) .one).eval (updateEnv ρ₁ x m') σ = m' + 1 := by
            simp [NumTerm.eval, updateEnv_same]
          have hc : updateEnv (updateEnv ρ₁ x m') x (m' + 1) =
              updateEnv (updateEnv ρ x (m' + 1)) x' (ρ x) := by
            funext u; by_cases hux : u = x
            · subst hux; simp [updateEnv, Nat.ne_of_lt hxx']
            · simp [ρ₁, updateEnv, hux]
          rw [hev, hc]
          exact satSO_updateNum_fresh x' (ρ x) (updateEnv ρ x (m' + 1)) σ φ (by dsimp only [x']; omega)
        simp [h1, h2]
      have ht₁ : t.eval ρ₁ σ = t.eval ρ σ :=
        SecondOrderPSpaceExpArith.eval_update_fresh x' (ρ x) ρ σ t (by dsimp only [x']; omega)
      have hex_cond : ∃ m' < t.eval ρ₁ σ, evalSymBool0 (updateEnv ρ₁ x m') σ condStep = true :=
        ⟨m, by rw [ht₁]; exact hm_lt, (hcondStep_eq m).mpr ⟨hpm, hnpm⟩⟩
      set k := firstIdx0 (t.eval ρ₁ σ) (fun m' => evalSymBool0 (updateEnv ρ₁ x m') σ condStep)
      have hk_spec := firstIdx0_spec_loc (t.eval ρ₁ σ)
        (fun m' => evalSymBool0 (updateEnv ρ₁ x m') σ condStep) hex_cond
      have hk_lt : k < t.eval ρ σ := Nat.lt_of_lt_of_eq hk_spec.1 ht₁
      have hpk_pair := (hcondStep_eq k).mp hk_spec.2.1
      let ρ₂ := updateEnv ρ₁ x k
      have hL₂ : satSOLenCtx ρ₂ σ L :=
        satSOLenCtx_updateNum_fresh' (satSOLenCtx_updateNum_fresh' hL (fun p hpL =>
          Nat.lt_trans (hfresh.1 p hpL) hxx')) hfresh.1
      have hIn₂ : AllCheckH0 ρ₂ σ
          (inSlots (.s0 (.lt (.var x) t) :: φ :: Γ) (φ.substNum x (.add (.var x) .one) :: Δ)) hsIn' := by
        simp only [inSlots, filterMap_inLeftSlot_cons, filterMap_inRightSlot_cons,
          hltf, hsf, hp1, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        change AllCheckH0 ρ₂ σ inTs hsIn'
        exact allCheckH0_adaptInputNumSave hIn
          (fun p hpIn => soHasFreeNumVar_of_maxNumVar_lt (hx_in p hpIn))
          (fun p hpIn => soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans (hx_in p hpIn) hxx'))
          (Nat.ne_of_lt hxx') (by dsimp only [x']; omega)
      have hstep := ihStep ρ₂ σ hL₂ hIn₂
      simp only [outSlots, filterMap_outRightSlot_cons, filterMap_outLeftSlot_cons,
        hp1, hltf, hsf, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
        List.append_assoc] at hstep
      have hstep_Ex : ExistsCheckH0 ρ₂ σ (outSlots Γ Δ) wsStep := by
        rcases existsCheckH0_head_or_drop hStep_raw_len hstep with h1_chk | hdrop
        · exfalso
          refine checkH0_false_of_hasNoStrQuant_eq (pol := true)
            (φ := φ.substNum x (.add (.var x) .one)) hns1 _ ?_ h1_chk
          rw [satSO_substNum]
          have hev : (NumTerm.add (.var x) .one).eval ρ₂ σ = k + 1 := by
            simp [ρ₂, NumTerm.eval, updateEnv_same]
          have hc : updateEnv ρ₂ x (k + 1) = updateEnv (updateEnv ρ x (k + 1)) x' (ρ x) := by
            funext u
            by_cases hux : u = x
            · subst hux; simp [updateEnv, Nat.ne_of_lt hxx']
            · simp [ρ₂, ρ₁, updateEnv, hux]
          rw [hev, hc, satSO_updateNum_fresh x' (ρ x) (updateEnv ρ x (k + 1)) σ φ
            (by dsimp only [x']; omega)]
          exact hpk_pair.2
        · rcases existsCheckH0_mid_or_removeAt hdrop_len hdrop with hlt_chk | hrm1
          · exfalso
            refine checkH0_false_of_hasNoStrQuant_eq (pol := false) (φ := .s0 (.lt (.var x) t)) rfl _ ?_ hlt_chk
            dsimp only [satSO, satSigmaB0, ρ₂]
            rw [SecondOrderPSpaceExpArith.eval_update_fresh x k ρ₁ σ t hfresh.2.1, ht₁]
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hk_lt
          · rcases existsCheckH0_mid_or_removeAt hrm1_len hrm1 with hphi_chk | hrest
            · exfalso
              refine checkH0_false_of_hasNoStrQuant_eq (pol := false) (φ := φ) hnsφ _ ?_ hphi_chk
              have hc : ρ₂ = updateEnv (updateEnv ρ x k) x' (ρ x) := by
                funext u
                by_cases hux : u = x
                · subst hux; simp [ρ₂, updateEnv, Nat.ne_of_lt hxx']
                · simp [ρ₂, ρ₁, updateEnv, hux]
              rw [hc, satSO_updateNum_fresh x' (ρ x) (updateEnv ρ x k) σ φ
                (by dsimp only [x']; omega)]
              exact hpk_pair.1
            · exact hrest
      rcases hstep_Ex with ⟨⟨p, wS⟩, hp_step, hchk_S⟩
      have hp_mem : p ∈ outSlots Γ Δ := (List.of_mem_zip hp_step).1
      have hpx : p.2.maxNumVar < x := hx_out p hp_mem
      obtain ⟨wB, hmem_comb⟩ := mem_zip_zipWith_right
        (fun wB wS => HVal0.ite cond₀ wB (.letNum x' (.term (.var x)) (.letMin x t condStep wS)))
        hwB_len hwS_len hp_step
      refine ⟨(p, .ite cond₀ wB (.letNum x' (.term (.var x)) (.letMin x t condStep wS))), hmem_comb, ?_⟩
      by_cases hnsp : hasNoStrQuant p.2 = true
      · rw [checkH0_eq_of_hasNoStrQuant hnsp _ wS, checkH0_hasNoStrQuant_iff hnsp wS ρ σ]
        have hsat_s := (checkH0_hasNoStrQuant_iff hnsp wS ρ₂ σ).mp hchk_S
        rwa [satSO_updateNum_fresh x k ρ₁ σ p.2 hpx,
          satSO_updateNum_fresh x' (ρ x) ρ σ p.2 (Nat.lt_trans hpx hxx')] at hsat_s
      · have hnsfp : hasNoStrQuant p.2 = false := Bool.eq_false_iff.mpr hnsp
        have hpx_free : soHasFreeNumVar x p.2 = false := soHasFreeNumVar_of_maxNumVar_lt hpx
        have hpx'_free : soHasFreeNumVar x' p.2 = false :=
          soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_trans hpx hxx')
        rw [checkH0.eq_def]
        simp only [hnsfp, Bool.false_eq_true, ↓reduceIte, evalSymBool0, hc0_f, Bool.false_and,
          Bool.false_or, Bool.not_false, Bool.true_and]
        rw [checkH0.eq_def]
        simp only [hnsfp, hpx'_free, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
        change evalSymBool0 ρ₁ σ (checkH0 p.1 p.2 (.letMin x t condStep wS)) = true
        rw [checkH0.eq_def]
        simp only [hnsfp, hpx_free, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
        exact hchk_S
    · have hc0_t : evalSymBool0 ρ σ cond₀ = true := by
        dsimp only [cond₀, evalSymBool0]
        rw [satSigmaB0_toSigmaB0 _ ρ σ hns0]
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, evalSOBool_iff_satSO]
        exact hsat0
      have hbase := ihBase ρ σ hL (by simpa [inTs, inSlots, hp0] using hIn)
      simp only [outSlots_cons_right, hp0, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hbase
      have hbase_len : (vi0_extract dBase hsIn).length = ((true, φ.substNum x .zero) :: outSlots Γ Δ).length := by
        rw [hlenB]; simp [outSlots, hp0]
      rcases existsCheckH0_head_or_drop hbase_len hbase with h0_chk | hbase_rest
      · exfalso
        exact checkH0_false_of_hasNoStrQuant_eq (pol := true) (φ := φ.substNum x .zero) hns0 _ hsat0 h0_chk
      · rcases hbase_rest with ⟨⟨p, wB⟩, hp_base, hchk_B⟩
        obtain ⟨wS, hmem_comb⟩ := mem_zip_zipWith_left
          (fun wB wS => HVal0.ite cond₀ wB (.letNum x' (.term (.var x)) (.letMin x t condStep wS)))
          hwB_len hwS_len hp_base
        refine ⟨(p, .ite cond₀ wB (.letNum x' (.term (.var x)) (.letMin x t condStep wS))), hmem_comb, ?_⟩
        by_cases hnsp : hasNoStrQuant p.2 = true
        · rwa [checkH0_eq_of_hasNoStrQuant hnsp _ wB]
        · have hnsfp : hasNoStrQuant p.2 = false := Bool.eq_false_iff.mpr hnsp
          rw [checkH0.eq_def]
          simp only [hnsfp, Bool.false_eq_true, ↓reduceIte, evalSymBool0, hc0_t, hchk_B, Bool.true_and,
            Bool.true_or]

end PNP.SecondOrderPHHierarchy

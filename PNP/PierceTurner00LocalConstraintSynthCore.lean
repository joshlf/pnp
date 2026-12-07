/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PierceTurner00BidirectionalTypingCore

/-!
# Local Type-Argument Constraint Synthesis (Pierce & Turner 2000, §3)

This module formalizes the local type-argument synthesis engine of Benjamin C. Pierce and
David N. Turner, *Local type inference* (*ACM Transactions on Programming Languages and
Systems* 22(1):1–44, January 2000, `doi:10.1145/345099.345100`, Section 3).

## Main Components

1. **Bounded Subtyping Lattice (`joinTy`, `meetTy`):**
   - Exact binary least upper bounds (`joinTy`, `S ∨ T`) and greatest lower bounds
     (`meetTy`, `S ∧ T`) over `Ty` under `Sub`, respecting contravariant arrow domains,
     covariant arrow codomains, universal quantifiers, and `Bot`/`Top` extrema.
2. **Variance-Aware Variable Elimination (`elimVarUp`, `elimVarDown`, PT00 §3.2):**
   - Computes the least supertype (`elimVarUp V T`) and greatest subtype
     (`elimVarDown V T`) of `T` avoiding forbidden type variables `V`, proved sound
     (`sub_elimVarUp`, `elimVarDown_sub`), `V`-free (`elimVarUp_avoids`,
     `elimVarDown_avoids`), and principal (`elimVarUp_principal`,
     `elimVarDown_principal`).
3. **Constraint Generation (`matchSub`, `matchUpper`, `matchLower`, `matchSubList`,
   PT00 §3.3, Theorem 3.4):**
   - Generates per-unknown lower/upper subtyping bounds `C : Nat → Ty × Ty` (`S_i <: X <: T_i`)
     satisfying exact soundness and completeness: for every valid substitution `σ`,
     `σ` satisfies `C` if and only if `Sub S (substTy σ T)` (`matchSub_sound_complete`,
     `matchSub_none_unsat`).
4. **Variance Analysis & Optimal Substitution Solver (`Variance`, `varianceOf`,
   `solveConstraint`, `localSynthPoly`, PT00 §3.5, Theorem 3.5):**
   - Chooses lower bounds for covariant/unused unknowns, upper bounds for contravariant
     unknowns, and exact equality checks (`S_i = T_i`) for invariant unknowns.
   - Proves **Flagship Theorem 2 (`pt00_local_synth_minimal`, `localSynthPoly_optimal`)**:
     whenever local synthesis succeeds with `σ` (or type arguments `Us`), every argument
     subtyping constraint is satisfied and the resulting return type is the **minimum**
     possible under `Sub` across all valid instantiations.

## Prior-Art Credit

Variable elimination, constraint generation, and variance-directed optimal substitution
synthesis were introduced by Pierce and Turner (POPL 1998; TOPLAS 2000,
`doi:10.1145/345099.345100`) and further developed in Odersky, Zenger, and Zenger (2001)
and Dunfield and Krishnaswami (2021).
-/

namespace PNP.PierceTurner00LocalConstraintSynthCore

open PNP.PierceTurner00BidirectionalTypingCore

/-! ## Section 1: Exact Binary Joins and Meets on `Ty` -/

mutual
  /-- Exact least upper bound `S ∨ T` in the `(Ty, Sub)` bounded lattice. -/
  def joinTy : Ty → Ty → Ty
    | .bot, T => T
    | S, .bot => S
    | .top, _ => .top
    | _, .top => .top
    | .nat, .nat => .nat
    | .bool, .bool => .bool
    | .tvar m, .tvar n => if m == n then .tvar m else .top
    | .arr A₁ B₁, .arr A₂ B₂ => .arr (meetTy A₁ A₂) (joinTy B₁ B₂)
    | .all A, .all B => .all (joinTy A B)
    | _, _ => .top

  /-- Exact greatest lower bound `S ∧ T` in the `(Ty, Sub)` bounded lattice. -/
  def meetTy : Ty → Ty → Ty
    | .top, T => T
    | S, .top => S
    | .bot, _ => .bot
    | _, .bot => .bot
    | .nat, .nat => .nat
    | .bool, .bool => .bool
    | .tvar m, .tvar n => if m == n then .tvar m else .bot
    | .arr A₁ B₁, .arr A₂ B₂ => .arr (joinTy A₁ A₂) (meetTy B₁ B₂)
    | .all A, .all B => .all (meetTy A B)
    | _, _ => .bot
end

/-- Combined induction proving all six lattice laws for `joinTy` and `meetTy`. -/
private theorem join_meet_laws_aux :
    ∀ n : Nat, ∀ S T : Ty, sizeOf S + sizeOf T ≤ n →
      (Sub S (joinTy S T) ∧ Sub T (joinTy S T) ∧
        ∀ U, Sub S U → Sub T U → Sub (joinTy S T) U) ∧
      (Sub (meetTy S T) S ∧ Sub (meetTy S T) T ∧
        ∀ L, Sub L S → Sub L T → Sub L (meetTy S T))
  | 0, S, _, hle => by cases S <;> simp at hle
  | n + 1, S, T, hle => by
    constructor
    · -- Join laws
      cases S with
      | bot =>
        simp only [joinTy]
        exact ⟨.bot T, Sub.refl T, fun _ _ hT => hT⟩
      | top =>
        cases T <;> simp only [joinTy]
        all_goals exact ⟨.top _, .top _, fun U hS _ => hS⟩
      | nat =>
        cases T with
        | bot => simp only [joinTy]; exact ⟨.nat, .bot .nat, fun _ hS _ => hS⟩
        | nat => simp only [joinTy]; exact ⟨.nat, .nat, fun _ hS _ => hS⟩
        | top => simp only [joinTy]; exact ⟨.top _, .top _, fun _ _ hT => hT⟩
        | bool | tvar _ | arr _ _ | all _ =>
          simp only [joinTy]
          refine ⟨.top _, .top _, fun U hS hT => ?_⟩
          cases hS with
          | top => exact .top _
          | nat => cases hT
      | bool =>
        cases T with
        | bot => simp only [joinTy]; exact ⟨.bool, .bot .bool, fun _ hS _ => hS⟩
        | bool => simp only [joinTy]; exact ⟨.bool, .bool, fun _ hS _ => hS⟩
        | top => simp only [joinTy]; exact ⟨.top _, .top _, fun _ _ hT => hT⟩
        | nat | tvar _ | arr _ _ | all _ =>
          simp only [joinTy]
          refine ⟨.top _, .top _, fun U hS hT => ?_⟩
          cases hS with
          | top => exact .top _
          | bool => cases hT
      | tvar m =>
        cases T with
        | bot => simp only [joinTy]; exact ⟨.tvar m, .bot _, fun _ hS _ => hS⟩
        | top => simp only [joinTy]; exact ⟨.top _, .top _, fun _ _ hT => hT⟩
        | tvar k =>
          simp only [joinTy]
          by_cases hmk : m = k
          · subst hmk
            simp only [beq_self_eq_true, ↓reduceIte]
            exact ⟨.tvar m, .tvar m, fun _ hS _ => hS⟩
          · have hbeq : (m == k) = false := beq_false_of_ne hmk
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            refine ⟨.top _, .top _, fun U hS hT => ?_⟩
            cases hS with
            | top => exact .top _
            | tvar =>
              cases hT with
              | tvar => exact absurd rfl hmk
        | nat | bool | arr _ _ | all _ =>
          simp only [joinTy]
          refine ⟨.top _, .top _, fun U hS hT => ?_⟩
          cases hS with
          | top => exact .top _
          | tvar => cases hT
      | arr A₁ B₁ =>
        cases T with
        | bot => simp only [joinTy]; exact ⟨Sub.refl _, .bot _, fun _ hS _ => hS⟩
        | top => simp only [joinTy]; exact ⟨.top _, .top _, fun _ _ hT => hT⟩
        | arr A₂ B₂ =>
          have hA_sz : sizeOf A₁ + sizeOf A₂ ≤ n := by simp at hle; omega
          have hB_sz : sizeOf B₁ + sizeOf B₂ ≤ n := by simp at hle; omega
          have ihA := (join_meet_laws_aux n A₁ A₂ hA_sz).2
          have ihB := (join_meet_laws_aux n B₁ B₂ hB_sz).1
          simp only [joinTy]
          refine ⟨.arr ihA.1 ihB.1, .arr ihA.2.1 ihB.2.1, fun U hS hT => ?_⟩
          cases hS with
          | top => exact .top _
          | arr hSA hSB =>
            cases hT with
            | arr hTA hTB => exact .arr (ihA.2.2 _ hSA hTA) (ihB.2.2 _ hSB hTB)
        | nat | bool | tvar _ | all _ =>
          simp only [joinTy]
          refine ⟨.top _, .top _, fun U hS hT => ?_⟩
          cases hS with
          | top => exact .top _
          | arr _ _ => cases hT
      | all A =>
        cases T with
        | bot => simp only [joinTy]; exact ⟨Sub.refl _, .bot _, fun _ hS _ => hS⟩
        | top => simp only [joinTy]; exact ⟨.top _, .top _, fun _ _ hT => hT⟩
        | all B =>
          have hAB_sz : sizeOf A + sizeOf B ≤ n := by simp at hle; omega
          have ih := (join_meet_laws_aux n A B hAB_sz).1
          simp only [joinTy]
          refine ⟨.all ih.1, .all ih.2.1, fun U hS hT => ?_⟩
          cases hS with
          | top => exact .top _
          | all hSA =>
            cases hT with
            | all hTB => exact .all (ih.2.2 _ hSA hTB)
        | nat | bool | tvar _ | arr _ _ =>
          simp only [joinTy]
          refine ⟨.top _, .top _, fun U hS hT => ?_⟩
          cases hS with
          | top => exact .top _
          | all _ => cases hT
    · -- Meet laws
      cases S with
      | top =>
        simp only [meetTy]
        exact ⟨.top T, Sub.refl T, fun _ _ hT => hT⟩
      | bot =>
        cases T <;> simp only [meetTy]
        all_goals exact ⟨.bot _, .bot _, fun L hS _ => hS⟩
      | nat =>
        cases T with
        | top => simp only [meetTy]; exact ⟨.nat, .top .nat, fun _ hS _ => hS⟩
        | nat => simp only [meetTy]; exact ⟨.nat, .nat, fun _ hS _ => hS⟩
        | bot => simp only [meetTy]; exact ⟨.bot _, .bot _, fun _ _ hT => hT⟩
        | bool | tvar _ | arr _ _ | all _ =>
          simp only [meetTy]
          refine ⟨.bot _, .bot _, fun L hS hT => ?_⟩
          cases hS with
          | bot => exact .bot _
          | nat => cases hT
      | bool =>
        cases T with
        | top => simp only [meetTy]; exact ⟨.bool, .top .bool, fun _ hS _ => hS⟩
        | bool => simp only [meetTy]; exact ⟨.bool, .bool, fun _ hS _ => hS⟩
        | bot => simp only [meetTy]; exact ⟨.bot _, .bot _, fun _ _ hT => hT⟩
        | nat | tvar _ | arr _ _ | all _ =>
          simp only [meetTy]
          refine ⟨.bot _, .bot _, fun L hS hT => ?_⟩
          cases hS with
          | bot => exact .bot _
          | bool => cases hT
      | tvar m =>
        cases T with
        | top => simp only [meetTy]; exact ⟨.tvar m, .top _, fun _ hS _ => hS⟩
        | bot => simp only [meetTy]; exact ⟨.bot _, .bot _, fun _ _ hT => hT⟩
        | tvar k =>
          simp only [meetTy]
          by_cases hmk : m = k
          · subst hmk
            simp only [beq_self_eq_true, ↓reduceIte]
            exact ⟨.tvar m, .tvar m, fun _ hS _ => hS⟩
          · have hbeq : (m == k) = false := beq_false_of_ne hmk
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            refine ⟨.bot _, .bot _, fun L hS hT => ?_⟩
            cases hS with
            | bot => exact .bot _
            | tvar =>
              cases hT with
              | tvar => exact absurd rfl hmk
        | nat | bool | arr _ _ | all _ =>
          simp only [meetTy]
          refine ⟨.bot _, .bot _, fun L hS hT => ?_⟩
          cases hS with
          | bot => exact .bot _
          | tvar => cases hT
      | arr A₁ B₁ =>
        cases T with
        | top => simp only [meetTy]; exact ⟨Sub.refl _, .top _, fun _ hS _ => hS⟩
        | bot => simp only [meetTy]; exact ⟨.bot _, .bot _, fun _ _ hT => hT⟩
        | arr A₂ B₂ =>
          have hA_sz : sizeOf A₁ + sizeOf A₂ ≤ n := by simp at hle; omega
          have hB_sz : sizeOf B₁ + sizeOf B₂ ≤ n := by simp at hle; omega
          have ihA := (join_meet_laws_aux n A₁ A₂ hA_sz).1
          have ihB := (join_meet_laws_aux n B₁ B₂ hB_sz).2
          simp only [meetTy]
          refine ⟨.arr ihA.1 ihB.1, .arr ihA.2.1 ihB.2.1, fun L hS hT => ?_⟩
          cases hS with
          | bot => exact .bot _
          | arr hSA hSB =>
            cases hT with
            | arr hTA hTB => exact .arr (ihA.2.2 _ hSA hTA) (ihB.2.2 _ hSB hTB)
        | nat | bool | tvar _ | all _ =>
          simp only [meetTy]
          refine ⟨.bot _, .bot _, fun L hS hT => ?_⟩
          cases hS with
          | bot => exact .bot _
          | arr _ _ => cases hT
      | all A =>
        cases T with
        | top => simp only [meetTy]; exact ⟨Sub.refl _, .top _, fun _ hS _ => hS⟩
        | bot => simp only [meetTy]; exact ⟨.bot _, .bot _, fun _ _ hT => hT⟩
        | all B =>
          have hAB_sz : sizeOf A + sizeOf B ≤ n := by simp at hle; omega
          have ih := (join_meet_laws_aux n A B hAB_sz).2
          simp only [meetTy]
          refine ⟨.all ih.1, .all ih.2.1, fun L hS hT => ?_⟩
          cases hS with
          | bot => exact .bot _
          | all hSA =>
            cases hT with
            | all hTB => exact .all (ih.2.2 _ hSA hTB)
        | nat | bool | tvar _ | arr _ _ =>
          simp only [meetTy]
          refine ⟨.bot _, .bot _, fun L hS hT => ?_⟩
          cases hS with
          | bot => exact .bot _
          | all _ => cases hT

/-- `S <: joinTy S T`. -/
theorem sub_joinTy_left (S T : Ty) : Sub S (joinTy S T) :=
  (join_meet_laws_aux (sizeOf S + sizeOf T) S T (Nat.le_refl _)).1.1

/-- `T <: joinTy S T`. -/
theorem sub_joinTy_right (S T : Ty) : Sub T (joinTy S T) :=
  (join_meet_laws_aux (sizeOf S + sizeOf T) S T (Nat.le_refl _)).1.2.1

/-- Universal property of `joinTy`: least upper bound of `S` and `T`. -/
theorem joinTy_sub_of {S T U : Ty} (hS : Sub S U) (hT : Sub T U) : Sub (joinTy S T) U :=
  (join_meet_laws_aux (sizeOf S + sizeOf T) S T (Nat.le_refl _)).1.2.2 U hS hT

/-- Equivalence characterizing `joinTy S T <: U`. -/
theorem joinTy_sub_iff (S T U : Ty) : Sub (joinTy S T) U ↔ Sub S U ∧ Sub T U :=
  ⟨fun h => ⟨(sub_joinTy_left S T).trans h, (sub_joinTy_right S T).trans h⟩,
   fun ⟨hS, hT⟩ => joinTy_sub_of hS hT⟩

/-- `meetTy S T <: S`. -/
theorem meetTy_sub_left (S T : Ty) : Sub (meetTy S T) S :=
  (join_meet_laws_aux (sizeOf S + sizeOf T) S T (Nat.le_refl _)).2.1

/-- `meetTy S T <: T`. -/
theorem meetTy_sub_right (S T : Ty) : Sub (meetTy S T) T :=
  (join_meet_laws_aux (sizeOf S + sizeOf T) S T (Nat.le_refl _)).2.2.1

/-- Universal property of `meetTy`: greatest lower bound of `S` and `T`. -/
theorem sub_meetTy_of {L S T : Ty} (hS : Sub L S) (hT : Sub L T) : Sub L (meetTy S T) :=
  (join_meet_laws_aux (sizeOf S + sizeOf T) S T (Nat.le_refl _)).2.2.2 L hS hT

/-- Equivalence characterizing `L <: meetTy S T`. -/
theorem sub_meetTy_iff (L S T : Ty) : Sub L (meetTy S T) ↔ Sub L S ∧ Sub L T :=
  ⟨fun h => ⟨h.trans (meetTy_sub_left S T), h.trans (meetTy_sub_right S T)⟩,
   fun ⟨hS, hT⟩ => sub_meetTy_of hS hT⟩

/-! ## Section 2: Forbidden-Variable Avoidance & Variable Elimination (PT00 §3.2) -/

/-- `avoids V T` asserts that no free type variable of `T` lies in the forbidden list `V`
(shifting `V` by `+1` under every `all` binder). -/
def avoids (V : List Nat) : Ty → Prop
  | .top => True
  | .bot => True
  | .nat => True
  | .bool => True
  | .tvar n => n ∉ V
  | .arr A B => avoids V A ∧ avoids V B
  | .all B => avoids (V.map (· + 1)) B

/-- Shifts every entry `≥ c` in a forbidden variable list upward by `1`. -/
def shiftList (c : Nat) (V : List Nat) : List Nat :=
  V.map (fun v => if v < c then v else v + 1)

/-- Mapping `(· + 1)` over `c :: shiftList c V` aligns with `c + 1 :: shiftList (c + 1)`. -/
theorem shiftList_map_succ (c : Nat) (V : List Nat) :
    (c :: shiftList c V).map (· + 1) = (c + 1) :: shiftList (c + 1) (V.map (· + 1)) := by
  simp only [shiftList, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply]
  by_cases h : v < c
  · have h' : v + 1 < c + 1 := Nat.succ_lt_succ h
    simp [h, h']
  · have h' : ¬ (v + 1 < c + 1) := by omega
    simp [h, h']

/-- `shiftTy 1 c T` avoids `c :: shiftList c V` if and only if `T` avoids `V`. -/
theorem avoids_shiftTy_one (c : Nat) :
    ∀ (V : List Nat) (T : Ty), avoids (c :: shiftList c V) (shiftTy 1 c T) ↔ avoids V T
  | _, .top => Iff.rfl
  | _, .bot => Iff.rfl
  | _, .nat => Iff.rfl
  | _, .bool => Iff.rfl
  | V, .tvar n => by
    simp only [shiftTy, avoids, shiftList]
    by_cases hn : n < c
    · simp only [hn, ↓reduceIte, avoids, List.mem_cons, List.mem_map]
      constructor
      · intro h hnV
        apply h
        exact Or.inr ⟨n, hnV, by simp [hn]⟩
      · intro h hmem
        rcases hmem with rfl | ⟨v, hvV, hveq⟩
        · exact Nat.lt_irrefl n hn
        · by_cases hv : v < c
          · simp only [hv, ↓reduceIte] at hveq
            subst hveq
            exact h hvV
          · simp only [hv, ↓reduceIte] at hveq
            omega
    · simp only [hn, ↓reduceIte, avoids, List.mem_cons, List.mem_map]
      constructor
      · intro h hnV
        apply h
        exact Or.inr ⟨n, hnV, by simp [hn]⟩
      · intro h hmem
        rcases hmem with hceq | ⟨v, hvV, hveq⟩
        · omega
        · by_cases hv : v < c
          · simp only [hv, ↓reduceIte] at hveq
            omega
          · simp only [hv, ↓reduceIte] at hveq
            have hvn : v = n := by omega
            subst hvn
            exact h hvV
  | V, .arr A B => by
    simp only [shiftTy, avoids, avoids_shiftTy_one c V A, avoids_shiftTy_one c V B]
  | V, .all B => by
    simp only [shiftTy, avoids, shiftList_map_succ]
    exact avoids_shiftTy_one (c + 1) (V.map (· + 1)) B

/-- Specialization of `avoids_shiftTy_one` at cutoff `0`. -/
theorem avoids_shiftTy_zero (V : List Nat) (T : Ty) :
    avoids (0 :: V.map (· + 1)) (shiftTy 1 0 T) ↔ avoids V T := by
  have h := avoids_shiftTy_one 0 V T
  simpa [shiftList] using h

/-- If `T` avoids `c :: shiftList c V`, then `shiftTy 1 c (unshiftTy c T) = T`. -/
theorem shiftTy_unshiftTy_of_avoids (c : Nat) :
    ∀ (V : List Nat) (T : Ty), avoids (c :: shiftList c V) T →
      shiftTy 1 c (unshiftTy c T) = T
  | _, .top, _ => rfl
  | _, .bot, _ => rfl
  | _, .nat, _ => rfl
  | _, .bool, _ => rfl
  | V, .tvar n, hav => by
    have hne : n ≠ c := by
      intro h
      subst h
      exact hav (List.mem_cons_self)
    by_cases hle : n ≤ c
    · have hlt : n < c := Nat.lt_of_le_of_ne hle hne
      simp [unshiftTy, shiftTy, hle, hlt]
    · have hlt : ¬ (n - 1 < c) := by omega
      simp only [unshiftTy, hle, ↓reduceIte, shiftTy, hlt]
      congr 1
      omega
  | V, .arr A B, ⟨hA, hB⟩ => by
    simp [unshiftTy, shiftTy, shiftTy_unshiftTy_of_avoids c V A hA,
      shiftTy_unshiftTy_of_avoids c V B hB]
  | V, .all B, hB => by
    simp only [unshiftTy, shiftTy]
    congr 1
    apply shiftTy_unshiftTy_of_avoids (c + 1) (V.map (· + 1)) B
    rw [← shiftList_map_succ]
    exact hB

/-- If `T` avoids `c :: shiftList c V`, then `unshiftTy c T` avoids `V`. -/
theorem avoids_unshiftTy (c : Nat) (V : List Nat) (T : Ty)
    (hav : avoids (c :: shiftList c V) T) : avoids V (unshiftTy c T) := by
  rw [← avoids_shiftTy_one c V (unshiftTy c T), shiftTy_unshiftTy_of_avoids c V T hav]
  exact hav

/-- `shiftTy k c T` avoids `(List.range k).map (· + c)`. -/
theorem avoids_range_shiftTy (k c : Nat) :
    ∀ T : Ty, avoids ((List.range k).map (· + c)) (shiftTy k c T)
  | .top => trivial
  | .bot => trivial
  | .nat => trivial
  | .bool => trivial
  | .tvar n => by
    simp only [shiftTy]
    by_cases hn : n < c
    · simp only [hn, ↓reduceIte, avoids, List.mem_map, List.mem_range]
      rintro ⟨i, _, hi⟩
      omega
    · simp only [hn, ↓reduceIte, avoids, List.mem_map, List.mem_range]
      rintro ⟨i, hik, hi⟩
      omega
  | .arr A B => ⟨avoids_range_shiftTy k c A, avoids_range_shiftTy k c B⟩
  | .all B => by
    simp only [shiftTy, avoids, List.map_map]
    have hmap : ((· + 1) ∘ (· + c)) = (· + (c + 1)) := by
      funext x; simp [Nat.add_assoc]
    rw [hmap]
    exact avoids_range_shiftTy k (c + 1) B

/-- If `T` avoids `(List.range k).map (· + c)`, then `shiftTy k c (unshiftTyN k c T) = T`. -/
theorem shiftTy_unshiftTyN_of_avoids (k c : Nat) :
    ∀ T : Ty, avoids ((List.range k).map (· + c)) T →
      shiftTy k c (unshiftTyN k c T) = T
  | .top, _ => rfl
  | .bot, _ => rfl
  | .nat, _ => rfl
  | .bool, _ => rfl
  | .tvar n, hav => by
    simp only [avoids, List.mem_map, List.mem_range] at hav
    by_cases hlt : n < c + k
    · rcases Nat.lt_or_ge n c with hnc | hge
      · simp [unshiftTyN, shiftTy, hlt, hnc]
      · exfalso
        exact hav ⟨n - c, by omega, by omega⟩
    · have hge : ¬ (n - k < c) := by omega
      simp only [unshiftTyN, hlt, ↓reduceIte, shiftTy, hge]
      congr 1
      omega
  | .arr A B, ⟨hA, hB⟩ => by
    simp [unshiftTyN, shiftTy, shiftTy_unshiftTyN_of_avoids k c A hA,
      shiftTy_unshiftTyN_of_avoids k c B hB]
  | .all B, hB => by
    simp only [unshiftTyN, shiftTy]
    congr 1
    apply shiftTy_unshiftTyN_of_avoids k (c + 1) B
    simp only [avoids, List.map_map] at hB
    have hmap : ((· + 1) ∘ (· + c)) = (· + (c + 1)) := by
      funext x; simp [Nat.add_assoc]
    rwa [hmap] at hB

/-- `joinTy` and `meetTy` preserve `avoids V`. -/
private theorem avoids_join_meet_aux :
    ∀ n : Nat, ∀ (V : List Nat) (S T : Ty), sizeOf S + sizeOf T ≤ n →
      avoids V S → avoids V T → avoids V (joinTy S T) ∧ avoids V (meetTy S T)
  | 0, _, S, _, hle, _, _ => by cases S <;> simp at hle
  | n + 1, V, S, T, hle, hS, hT => by
    cases S with
    | bot =>
      cases T <;> simp [joinTy, meetTy, avoids, hT]
    | top =>
      cases T <;> simp [joinTy, meetTy, avoids, hT]
    | nat =>
      cases T <;> simp [joinTy, meetTy, avoids]
    | bool =>
      cases T <;> simp [joinTy, meetTy, avoids]
    | tvar m =>
      cases T with
      | bot => simp [joinTy, meetTy, avoids, hS]
      | top => simp [joinTy, meetTy, avoids, hS]
      | tvar k =>
        simp only [joinTy, meetTy]
        by_cases hmk : (m == k) = true
        · simp [hmk, hS]
        · simp [hmk, avoids]
      | nat | bool | arr _ _ | all _ => simp [joinTy, meetTy, avoids]
    | arr A₁ B₁ =>
      cases T with
      | bot => simp [joinTy, meetTy, avoids, hS]
      | top => simp [joinTy, meetTy, avoids, hS]
      | arr A₂ B₂ =>
        have hA_sz : sizeOf A₁ + sizeOf A₂ ≤ n := by simp at hle; omega
        have hB_sz : sizeOf B₁ + sizeOf B₂ ≤ n := by simp at hle; omega
        have ihA := avoids_join_meet_aux n V A₁ A₂ hA_sz hS.1 hT.1
        have ihB := avoids_join_meet_aux n V B₁ B₂ hB_sz hS.2 hT.2
        simp only [joinTy, meetTy, avoids]
        exact ⟨⟨ihA.2, ihB.1⟩, ⟨ihA.1, ihB.2⟩⟩
      | nat | bool | tvar _ | all _ => simp [joinTy, meetTy, avoids]
    | all A =>
      cases T with
      | bot => simp [joinTy, meetTy, avoids, hS]
      | top => simp [joinTy, meetTy, avoids, hS]
      | all B =>
        have hAB_sz : sizeOf A + sizeOf B ≤ n := by simp at hle; omega
        simp only [joinTy, meetTy, avoids]
        exact avoids_join_meet_aux n (V.map (· + 1)) A B hAB_sz hS hT
      | nat | bool | tvar _ | arr _ _ => simp [joinTy, meetTy, avoids]

/-- `joinTy` preserves `avoids V`. -/
theorem avoids_joinTy {V : List Nat} {S T : Ty} (hS : avoids V S) (hT : avoids V T) :
    avoids V (joinTy S T) :=
  (avoids_join_meet_aux (sizeOf S + sizeOf T) V S T (Nat.le_refl _) hS hT).1

/-- `meetTy` preserves `avoids V`. -/
theorem avoids_meetTy {V : List Nat} {S T : Ty} (hS : avoids V S) (hT : avoids V T) :
    avoids V (meetTy S T) :=
  (avoids_join_meet_aux (sizeOf S + sizeOf T) V S T (Nat.le_refl _) hS hT).2

mutual
  /-- Pierce–Turner variable elimination upward (`T ⇑^V`): computes the **least** supertype
  of `T` avoiding all forbidden type variables in `V` (PT00 §3.2). -/
  def elimVarUp (V : List Nat) : Ty → Ty
    | .top => .top
    | .bot => .bot
    | .nat => .nat
    | .bool => .bool
    | .tvar n => if n ∈ V then .top else .tvar n
    | .arr A B => .arr (elimVarDown V A) (elimVarUp V B)
    | .all B => .all (elimVarUp (V.map (· + 1)) B)

  /-- Pierce–Turner variable elimination downward (`T ⇓^V`): computes the **greatest** subtype
  of `T` avoiding all forbidden type variables in `V` (PT00 §3.2). -/
  def elimVarDown (V : List Nat) : Ty → Ty
    | .top => .top
    | .bot => .bot
    | .nat => .nat
    | .bool => .bool
    | .tvar n => if n ∈ V then .bot else .tvar n
    | .arr A B => .arr (elimVarUp V A) (elimVarDown V B)
    | .all B => .all (elimVarDown (V.map (· + 1)) B)
end

/-- Combined proof of avoidance, soundness, and principality for `elimVarUp` and
`elimVarDown` (PT00 Proposition 3.2.1). -/
theorem elimVar_properties :
    ∀ (T : Ty) (V : List Nat),
      (avoids V (elimVarUp V T) ∧ Sub T (elimVarUp V T) ∧
        ∀ U, avoids V U → Sub T U → Sub (elimVarUp V T) U) ∧
      (avoids V (elimVarDown V T) ∧ Sub (elimVarDown V T) T ∧
        ∀ L, avoids V L → Sub L T → Sub L (elimVarDown V T))
  | .top, _ =>
    ⟨⟨trivial, .top .top, fun _ _ h => h⟩, ⟨trivial, .top .top, fun _ _ h => h⟩⟩
  | .bot, _ =>
    ⟨⟨trivial, .bot .bot, fun _ _ h => h⟩, ⟨trivial, .bot .bot, fun _ _ h => h⟩⟩
  | .nat, _ =>
    ⟨⟨trivial, .nat, fun _ _ h => h⟩, ⟨trivial, .nat, fun _ _ h => h⟩⟩
  | .bool, _ =>
    ⟨⟨trivial, .bool, fun _ _ h => h⟩, ⟨trivial, .bool, fun _ _ h => h⟩⟩
  | .tvar n, V => by
    constructor
    · simp only [elimVarUp]
      by_cases hn : n ∈ V
      · simp only [hn, ↓reduceIte]
        refine ⟨trivial, .top _, fun U hU hsub => ?_⟩
        cases hsub with
        | top => exact .top _
        | tvar => exact absurd hn hU
      · simp only [hn, ↓reduceIte]
        exact ⟨hn, .tvar n, fun _ _ h => h⟩
    · simp only [elimVarDown]
      by_cases hn : n ∈ V
      · simp only [hn, ↓reduceIte]
        refine ⟨trivial, .bot _, fun L hL hsub => ?_⟩
        cases hsub with
        | bot => exact .bot _
        | tvar => exact absurd hn hL
      · simp only [hn, ↓reduceIte]
        exact ⟨hn, .tvar n, fun _ _ h => h⟩
  | .arr A B, V => by
    have ihA := elimVar_properties A V
    have ihB := elimVar_properties B V
    constructor
    · refine ⟨⟨ihA.2.1, ihB.1.1⟩, .arr ihA.2.2.1 ihB.1.2.1, fun U hU hsub => ?_⟩
      cases hsub with
      | top => exact .top _
      | arr hdom hcod =>
        exact .arr (ihA.2.2.2 _ hU.1 hdom) (ihB.1.2.2 _ hU.2 hcod)
    · refine ⟨⟨ihA.1.1, ihB.2.1⟩, .arr ihA.1.2.1 ihB.2.2.1, fun L hL hsub => ?_⟩
      cases hsub with
      | bot => exact .bot _
      | arr hdom hcod =>
        exact .arr (ihA.1.2.2 _ hL.1 hdom) (ihB.2.2.2 _ hL.2 hcod)
  | .all B, V => by
    have ih := elimVar_properties B (V.map (· + 1))
    constructor
    · refine ⟨ih.1.1, .all ih.1.2.1, fun U hU hsub => ?_⟩
      cases hsub with
      | top => exact .top _
      | all hbody => exact .all (ih.1.2.2 _ hU hbody)
    · refine ⟨ih.2.1, .all ih.2.2.1, fun L hL hsub => ?_⟩
      cases hsub with
      | bot => exact .bot _
      | all hbody => exact .all (ih.2.2.2 _ hL hbody)

/-- `elimVarUp V T` avoids `V`. -/
theorem elimVarUp_avoids (V : List Nat) (T : Ty) : avoids V (elimVarUp V T) :=
  (elimVar_properties T V).1.1

/-- `elimVarDown V T` avoids `V`. -/
theorem elimVarDown_avoids (V : List Nat) (T : Ty) : avoids V (elimVarDown V T) :=
  (elimVar_properties T V).2.1

/-- `T <: elimVarUp V T`. -/
theorem sub_elimVarUp (V : List Nat) (T : Ty) : Sub T (elimVarUp V T) :=
  (elimVar_properties T V).1.2.1

/-- `elimVarDown V T <: T`. -/
theorem elimVarDown_sub (V : List Nat) (T : Ty) : Sub (elimVarDown V T) T :=
  (elimVar_properties T V).2.2.1

/-- Principality of `elimVarUp`: `elimVarUp V T` is the least `V`-avoiding supertype of `T`. -/
theorem elimVarUp_principal {V : List Nat} {T U : Ty}
    (hU : avoids V U) (hsub : Sub T U) : Sub (elimVarUp V T) U :=
  (elimVar_properties T V).1.2.2 U hU hsub

/-- Principality of `elimVarDown`: `elimVarDown V T` is the greatest `V`-avoiding subtype
of `T`. -/
theorem elimVarDown_principal {V : List Nat} {L T : Ty}
    (hL : avoids V L) (hsub : Sub L T) : Sub L (elimVarDown V T) :=
  (elimVar_properties T V).2.2.2 L hL hsub

/-- Exact equivalence for `elimVarUp` against any `V`-avoiding upper bound `U`. -/
theorem elimVarUp_sub_iff {V : List Nat} {T U : Ty} (hU : avoids V U) :
    Sub (elimVarUp V T) U ↔ Sub T U :=
  ⟨fun h => (sub_elimVarUp V T).trans h, elimVarUp_principal hU⟩

/-- Exact equivalence for `elimVarDown` against any `V`-avoiding lower bound `L`. -/
theorem sub_elimVarDown_iff {V : List Nat} {L T : Ty} (hL : avoids V L) :
    Sub L (elimVarDown V T) ↔ Sub L T :=
  ⟨fun h => h.trans (elimVarDown_sub V T), elimVarDown_principal hL⟩

/-! ## Section 3: Constraint Maps & Local Constraint Generation (PT00 §3.3, Theorem 3.4) -/

/-- A constraint map `C : Nat → Ty × Ty` assigns each unknown type variable `x` a
lower/upper subtyping interval `(S_x, T_x)` representing `S_x <: σ(x) <: T_x`. -/
abbrev ConstraintMap : Type := Nat → Ty × Ty

/-- The trivial (unconstrained) constraint map `⊥ <: X <: ⊤` for every unknown `X`. -/
def emptyC : ConstraintMap := fun _ => (.bot, .top)

/-- Single lower-bound constraint `lo <: X <: ⊤` on unknown `x`. -/
def singletonLower (x : Nat) (lo : Ty) : ConstraintMap :=
  fun y => if y = x then (lo, .top) else (.bot, .top)

/-- Single upper-bound constraint `⊥ <: X <: hi` on unknown `x`. -/
def singletonUpper (x : Nat) (hi : Ty) : ConstraintMap :=
  fun y => if y = x then (.bot, hi) else (.bot, .top)

/-- Conjunction (interval intersection) of two constraint maps via `joinTy` and `meetTy`. -/
def mergeC (C₁ C₂ : ConstraintMap) : ConstraintMap :=
  fun y => (joinTy (C₁ y).1 (C₂ y).1, meetTy (C₁ y).2 (C₂ y).2)

/-- Unshifts a constraint map produced under an `all` binder back to the outer scope. -/
def unshiftC (C : ConstraintMap) : ConstraintMap :=
  fun y => (unshiftTy 0 (C (y + 1)).1, unshiftTy 0 (C (y + 1)).2)

/-- `Sat X C σ` holds when substitution `σ` satisfies `C(x).1 <: σ(x) <: C(x).2` for every
unknown `x ∈ X`. -/
def Sat (X : List Nat) (C : ConstraintMap) (σ : Nat → Ty) : Prop :=
  ∀ x ∈ X, Sub (C x).1 (σ x) ∧ Sub (σ x) (C x).2

/-- `CAvoids V X C` holds when every lower and upper bound of `C` on `X` avoids `V`. -/
def CAvoids (V X : List Nat) (C : ConstraintMap) : Prop :=
  ∀ x ∈ X, avoids V (C x).1 ∧ avoids V (C x).2

/-- `ValidSubst V X σ` holds when `σ` acts as the identity outside `X` and maps every
unknown `x ∈ X` to a `V`-avoiding type. -/
def ValidSubst (V X : List Nat) (σ : Nat → Ty) : Prop :=
  (∀ y, y ∉ X → σ y = .tvar y) ∧ (∀ x ∈ X, avoids V (σ x))

/-- Lifting a valid substitution under an `all` binder preserves `ValidSubst`. -/
theorem ValidSubst.lift {V X : List Nat} {σ : Nat → Ty} (h : ValidSubst V X σ) :
    ValidSubst (0 :: V.map (· + 1)) (X.map (· + 1)) (liftSubst σ) := by
  constructor
  · intro y hy
    cases y with
    | zero => rfl
    | succ k =>
      have hk : k ∉ X := fun hkX => hy (List.mem_map_of_mem hkX)
      simp [liftSubst, h.1 k hk, shiftTy]
  · intro x hx
    rcases List.mem_map.mp hx with ⟨k, hkX, rfl⟩
    simp only [liftSubst]
    exact (avoids_shiftTy_zero V (σ k)).2 (h.2 k hkX)

/-- `Sat X emptyC σ` holds unconditionally. -/
theorem sat_emptyC (X : List Nat) (σ : Nat → Ty) : Sat X emptyC σ :=
  fun _ _ => ⟨.bot _, .top _⟩

/-- `CAvoids V X emptyC` holds unconditionally. -/
theorem cAvoids_emptyC (V X : List Nat) : CAvoids V X emptyC :=
  fun _ _ => ⟨trivial, trivial⟩

/-- Satisfaction of `mergeC C₁ C₂` is exact conjunction of `Sat X C₁ σ` and `Sat X C₂ σ`. -/
theorem sat_mergeC_iff (X : List Nat) (C₁ C₂ : ConstraintMap) (σ : Nat → Ty) :
    Sat X (mergeC C₁ C₂) σ ↔ Sat X C₁ σ ∧ Sat X C₂ σ := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have ⟨hlo, hhi⟩ := h x hx
      exact ⟨((joinTy_sub_iff _ _ _).1 hlo).1, ((sub_meetTy_iff _ _ _).1 hhi).1⟩
    · have ⟨hlo, hhi⟩ := h x hx
      exact ⟨((joinTy_sub_iff _ _ _).1 hlo).2, ((sub_meetTy_iff _ _ _).1 hhi).2⟩
  · rintro ⟨h₁, h₂⟩ x hx
    exact ⟨joinTy_sub_of (h₁ x hx).1 (h₂ x hx).1, sub_meetTy_of (h₁ x hx).2 (h₂ x hx).2⟩

/-- `mergeC` preserves `CAvoids V X`. -/
theorem cAvoids_mergeC {V X : List Nat} {C₁ C₂ : ConstraintMap}
    (h₁ : CAvoids V X C₁) (h₂ : CAvoids V X C₂) : CAvoids V X (mergeC C₁ C₂) :=
  fun x hx => ⟨avoids_joinTy (h₁ x hx).1 (h₂ x hx).1, avoids_meetTy (h₁ x hx).2 (h₂ x hx).2⟩

/-- `unshiftC` preserves `CAvoids`. -/
theorem cAvoids_unshiftC {V X : List Nat} {C : ConstraintMap}
    (h : CAvoids (0 :: V.map (· + 1)) (X.map (· + 1)) C) :
    CAvoids V X (unshiftC C) := by
  intro x hx
  have hx' := h (x + 1) (List.mem_map_of_mem hx)
  have h1 : avoids (0 :: shiftList 0 V) (C (x + 1)).1 := by simpa [shiftList] using hx'.1
  have h2 : avoids (0 :: shiftList 0 V) (C (x + 1)).2 := by simpa [shiftList] using hx'.2
  exact ⟨avoids_unshiftTy 0 V _ h1, avoids_unshiftTy 0 V _ h2⟩

/-- Satisfaction of `unshiftC C` by `σ` is equivalent to satisfaction of `C` by
`liftSubst σ` whenever `C` avoids index `0`. -/
theorem sat_unshiftC_iff {V X : List Nat} {C : ConstraintMap}
    (hC : CAvoids (0 :: V.map (· + 1)) (X.map (· + 1)) C) (σ : Nat → Ty) :
    Sat X (unshiftC C) σ ↔ Sat (X.map (· + 1)) C (liftSubst σ) := by
  constructor
  · intro h y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have ⟨hlo, hhi⟩ := h x hx
    have hCx := hC (x + 1) (List.mem_map_of_mem hx)
    have hlo' : avoids (0 :: shiftList 0 V) (C (x + 1)).1 := by simpa [shiftList] using hCx.1
    have hhi' : avoids (0 :: shiftList 0 V) (C (x + 1)).2 := by simpa [shiftList] using hCx.2
    have h1 := hlo.shift 1 0
    have h2 := hhi.shift 1 0
    simp only [unshiftC] at h1 h2
    rw [shiftTy_unshiftTy_of_avoids 0 V _ hlo'] at h1
    rw [shiftTy_unshiftTy_of_avoids 0 V _ hhi'] at h2
    exact ⟨h1, h2⟩
  · intro h x hx
    have ⟨hlo, hhi⟩ := h (x + 1) (List.mem_map_of_mem hx)
    have hCx := hC (x + 1) (List.mem_map_of_mem hx)
    have hlo' : avoids (0 :: shiftList 0 V) (C (x + 1)).1 := by simpa [shiftList] using hCx.1
    have hhi' : avoids (0 :: shiftList 0 V) (C (x + 1)).2 := by simpa [shiftList] using hCx.2
    rw [← shiftTy_unshiftTy_of_avoids 0 V _ hlo'] at hlo
    rw [← shiftTy_unshiftTy_of_avoids 0 V _ hhi'] at hhi
    exact ⟨Sub.of_shift hlo, Sub.of_shift hhi⟩

mutual
  /-- Structurally recursive upper constraint generation `V ⊢_X S <: σ(T) ⇒ C`
  (Pierce & Turner 2000 §3.3, Fig. 5): matches actual argument type `S` against
  polymorphic parameter type `T` with unknowns `X` and forbidden scoped variables `V`. -/
  def matchUpper (V X : List Nat) : Ty → Ty → Option ConstraintMap
    | .bot, _ => some emptyC
    | _, .top => some emptyC
    | S, .tvar x =>
      if x ∈ X then
        some (singletonLower x (elimVarUp V S))
      else
        match S with
        | .tvar y => if y == x then some emptyC else none
        | _ => none
    | .nat, .nat => some emptyC
    | .bool, .bool => some emptyC
    | .arr S₁ S₂, .arr T₁ T₂ =>
      match matchLowerFlip V X S₁ T₁, matchUpper V X S₂ T₂ with
      | some c₁, some c₂ => some (mergeC c₁ c₂)
      | _, _ => none
    | .all S', .all T' =>
      match matchUpper (0 :: V.map (· + 1)) (X.map (· + 1)) S' T' with
      | some c => some (unshiftC c)
      | none => none
    | _, _ => none

  /-- Structurally recursive contravariant constraint generation `V ⊢_X σ(T) <: S ⇒ C`
  with arguments ordered `(S, T)` so structural recursion decreases on `S`. -/
  def matchLowerFlip (V X : List Nat) : Ty → Ty → Option ConstraintMap
    | _, .bot => some emptyC
    | .top, _ => some emptyC
    | S, .tvar x =>
      if x ∈ X then
        some (singletonUpper x (elimVarDown V S))
      else
        match S with
        | .tvar y => if y == x then some emptyC else none
        | _ => none
    | .nat, .nat => some emptyC
    | .bool, .bool => some emptyC
    | .arr S₁ S₂, .arr T₁ T₂ =>
      match matchUpper V X S₁ T₁, matchLowerFlip V X S₂ T₂ with
      | some c₁, some c₂ => some (mergeC c₁ c₂)
      | _, _ => none
    | .all S', .all T' =>
      match matchLowerFlip (0 :: V.map (· + 1)) (X.map (· + 1)) S' T' with
      | some c => some (unshiftC c)
      | none => none
    | _, _ => none
end

/-- Contravariant constraint generation `V ⊢_X σ(T) <: S ⇒ C` (PT00 §3.3, Fig. 5),
thin wrapper around structurally recursive `matchLowerFlip`. -/
def matchLower (V X : List Nat) (T S : Ty) : Option ConstraintMap :=
  matchLowerFlip V X S T

/-- Public alias `matchSub` for Pierce & Turner's upper constraint-generation judgment
`V ⊢_X S <: σ(T) ⇒ C`. -/
abbrev matchSub : List Nat → List Nat → Ty → Ty → Option ConstraintMap := matchUpper

/-- Auxiliary equation rewriting `matchLowerFlip` back to `matchLower`. -/
private theorem matchLowerFlip_eq_matchLower (V X : List Nat) (S T : Ty) :
    matchLowerFlip V X S T = matchLower V X T S := rfl

/-- Simultaneous induction proving avoidance, soundness, and completeness of `matchUpper`
and `matchLower` (Pierce & Turner 2000, Theorem 3.4). -/
private theorem match_sound_complete_aux :
    ∀ n : Nat, ∀ (V X : List Nat) (S T : Ty), sizeOf S + sizeOf T ≤ n →
      (∀ C, matchUpper V X S T = some C → CAvoids V X C) ∧
      (∀ C, matchLower V X T S = some C → CAvoids V X C) ∧
      (∀ σ, ValidSubst V X σ →
        ((∃ C, matchUpper V X S T = some C ∧ Sat X C σ) ↔ Sub S (substTy σ T)) ∧
        ((∃ C, matchLower V X T S = some C ∧ Sat X C σ) ↔ Sub (substTy σ T) S))
  | 0, _, _, S, _, hle => by cases S <;> simp at hle
  | n + 1, V, X, S, T, hle => by
    -- Part 1: CAvoids for matchUpper
    have hAvUp : ∀ C, matchUpper V X S T = some C → CAvoids V X C := by
      intro C hC
      cases T with
      | top =>
        cases S <;> (simp only [matchUpper, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X)
      | bot =>
        cases S with
        | bot => simp only [matchUpper, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X
        | top | nat | bool | tvar _ | arr _ _ | all _ => simp [matchUpper] at hC
      | nat =>
        cases S with
        | bot | nat => simp only [matchUpper, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X
        | top | bool | tvar _ | arr _ _ | all _ => simp [matchUpper] at hC
      | bool =>
        cases S with
        | bot | bool => simp only [matchUpper, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X
        | top | nat | tvar _ | arr _ _ | all _ => simp [matchUpper] at hC
      | tvar x =>
        cases S with
        | bot => simp only [matchUpper, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X
        | top | nat | bool | arr _ _ | all _ =>
          simp only [matchUpper] at hC
          by_cases hx : x ∈ X
          · simp only [hx, ↓reduceIte, Option.some.injEq] at hC
            subst hC
            intro y _
            simp only [singletonLower]
            split
            · exact ⟨elimVarUp_avoids V _, trivial⟩
            · exact ⟨trivial, trivial⟩
          · simp [hx] at hC
        | tvar z =>
          simp only [matchUpper] at hC
          by_cases hx : x ∈ X
          · simp only [hx, ↓reduceIte, Option.some.injEq] at hC
            subst hC
            intro y _
            simp only [singletonLower]
            split
            · exact ⟨elimVarUp_avoids V _, trivial⟩
            · exact ⟨trivial, trivial⟩
          · simp only [hx, ↓reduceIte] at hC
            split at hC
            · cases hC; exact cAvoids_emptyC V X
            · cases hC
      | arr T₁ T₂ =>
        cases S with
        | bot => simp only [matchUpper, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X
        | arr S₁ S₂ =>
          have h₁ : sizeOf S₁ + sizeOf T₁ ≤ n := by simp at hle; omega
          have h₂ : sizeOf S₂ + sizeOf T₂ ≤ n := by simp at hle; omega
          have ih₁ := (match_sound_complete_aux n V X S₁ T₁ h₁).2.1
          have ih₂ := (match_sound_complete_aux n V X S₂ T₂ h₂).1
          simp only [matchUpper] at hC
          rw [matchLowerFlip_eq_matchLower] at hC
          cases hm₁ : matchLower V X T₁ S₁ with
          | none => simp [hm₁] at hC
          | some c₁ =>
            cases hm₂ : matchUpper V X S₂ T₂ with
            | none => simp [hm₁, hm₂] at hC
            | some c₂ =>
              simp only [hm₁, hm₂, Option.some.injEq] at hC
              subst hC
              exact cAvoids_mergeC (ih₁ c₁ hm₁) (ih₂ c₂ hm₂)
        | top | nat | bool | tvar _ | all _ => simp [matchUpper] at hC
      | all T' =>
        cases S with
        | bot => simp only [matchUpper, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X
        | all S' =>
          have h' : sizeOf S' + sizeOf T' ≤ n := by simp at hle; omega
          have ih := (match_sound_complete_aux n (0 :: V.map (· + 1)) (X.map (· + 1)) S' T' h').1
          simp only [matchUpper] at hC
          cases hm : matchUpper (0 :: V.map (· + 1)) (X.map (· + 1)) S' T' with
          | none => simp [hm] at hC
          | some c =>
            simp only [hm, Option.some.injEq] at hC
            subst hC
            exact cAvoids_unshiftC (ih c hm)
        | top | nat | bool | tvar _ | arr _ _ => simp [matchUpper] at hC
    -- Part 2: CAvoids for matchLower
    have hAvLo : ∀ C, matchLower V X T S = some C → CAvoids V X C := by
      intro C hC
      cases T with
      | bot =>
        simp only [matchLower, matchLowerFlip, Option.some.injEq] at hC
        subst hC
        exact cAvoids_emptyC V X
      | top =>
        cases S with
        | top => simp only [matchLower, matchLowerFlip, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X
        | bot | nat | bool | tvar _ | arr _ _ | all _ => simp [matchLower, matchLowerFlip] at hC
      | nat =>
        cases S with
        | top | nat =>
          simp only [matchLower, matchLowerFlip, Option.some.injEq] at hC
          subst hC
          exact cAvoids_emptyC V X
        | bot | bool | tvar _ | arr _ _ | all _ => simp [matchLower, matchLowerFlip] at hC
      | bool =>
        cases S with
        | top | bool =>
          simp only [matchLower, matchLowerFlip, Option.some.injEq] at hC
          subst hC
          exact cAvoids_emptyC V X
        | bot | nat | tvar _ | arr _ _ | all _ => simp [matchLower, matchLowerFlip] at hC
      | tvar x =>
        cases S with
        | top => simp only [matchLower, matchLowerFlip, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X
        | bot | nat | bool | arr _ _ | all _ =>
          simp only [matchLower, matchLowerFlip] at hC
          by_cases hx : x ∈ X
          · simp only [hx, ↓reduceIte, Option.some.injEq] at hC
            subst hC
            intro y _
            simp only [singletonUpper]
            split
            · exact ⟨trivial, elimVarDown_avoids V _⟩
            · exact ⟨trivial, trivial⟩
          · simp [hx] at hC
        | tvar z =>
          simp only [matchLower, matchLowerFlip] at hC
          by_cases hx : x ∈ X
          · simp only [hx, ↓reduceIte, Option.some.injEq] at hC
            subst hC
            intro y _
            simp only [singletonUpper]
            split
            · exact ⟨trivial, elimVarDown_avoids V _⟩
            · exact ⟨trivial, trivial⟩
          · simp only [hx, ↓reduceIte] at hC
            split at hC
            · cases hC; exact cAvoids_emptyC V X
            · cases hC
      | arr T₁ T₂ =>
        cases S with
        | top => simp only [matchLower, matchLowerFlip, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X
        | arr S₁ S₂ =>
          have h₁ : sizeOf S₁ + sizeOf T₁ ≤ n := by simp at hle; omega
          have h₂ : sizeOf S₂ + sizeOf T₂ ≤ n := by simp at hle; omega
          have ih₁ := (match_sound_complete_aux n V X S₁ T₁ h₁).1
          have ih₂ := (match_sound_complete_aux n V X S₂ T₂ h₂).2.1
          simp only [matchLower, matchLowerFlip] at hC
          cases hm₁ : matchUpper V X S₁ T₁ with
          | none => simp [hm₁] at hC
          | some c₁ =>
            rw [matchLowerFlip_eq_matchLower] at hC
            cases hm₂ : matchLower V X T₂ S₂ with
            | none => simp [hm₁, hm₂] at hC
            | some c₂ =>
              simp only [hm₁, hm₂, Option.some.injEq] at hC
              subst hC
              exact cAvoids_mergeC (ih₁ c₁ hm₁) (ih₂ c₂ hm₂)
        | bot | nat | bool | tvar _ | all _ => simp [matchLower, matchLowerFlip] at hC
      | all T' =>
        cases S with
        | top => simp only [matchLower, matchLowerFlip, Option.some.injEq] at hC; subst hC; exact cAvoids_emptyC V X
        | all S' =>
          have h' : sizeOf S' + sizeOf T' ≤ n := by simp at hle; omega
          have ih := (match_sound_complete_aux n (0 :: V.map (· + 1)) (X.map (· + 1)) S' T' h').2.1
          simp only [matchLower, matchLowerFlip] at hC
          rw [matchLowerFlip_eq_matchLower] at hC
          cases hm : matchLower (0 :: V.map (· + 1)) (X.map (· + 1)) T' S' with
          | none => simp [hm] at hC
          | some c =>
            simp only [hm, Option.some.injEq] at hC
            subst hC
            exact cAvoids_unshiftC (ih c hm)
        | bot | nat | bool | tvar _ | arr _ _ => simp [matchLower, matchLowerFlip] at hC
    refine ⟨hAvUp, hAvLo, ?_⟩
    intro σ hσ
    constructor
    · -- Equivalence for matchUpper
      cases T with
      | top =>
        cases S <;> simp only [matchUpper, substTy]
        all_goals exact ⟨fun _ => .top _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
      | bot =>
        cases S with
        | bot =>
          simp only [matchUpper, substTy]
          exact ⟨fun _ => .bot _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | top | nat | bool | tvar _ | arr _ _ | all _ =>
          simp only [matchUpper, substTy]
          exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
      | nat =>
        cases S with
        | bot =>
          simp only [matchUpper, substTy]
          exact ⟨fun _ => .bot _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | nat =>
          simp only [matchUpper, substTy]
          exact ⟨fun _ => .nat, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | top | bool | tvar _ | arr _ _ | all _ =>
          simp only [matchUpper, substTy]
          exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
      | bool =>
        cases S with
        | bot =>
          simp only [matchUpper, substTy]
          exact ⟨fun _ => .bot _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | bool =>
          simp only [matchUpper, substTy]
          exact ⟨fun _ => .bool, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | top | nat | tvar _ | arr _ _ | all _ =>
          simp only [matchUpper, substTy]
          exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
      | tvar x =>
        cases S with
        | bot =>
          simp only [matchUpper, substTy]
          exact ⟨fun _ => .bot _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | tvar y =>
          simp only [matchUpper, substTy]
          by_cases hx : x ∈ X
          · simp only [hx, ↓reduceIte]
            constructor
            · rintro ⟨C, hC, hsat⟩
              cases hC
              have hlo : Sub (elimVarUp V (.tvar y)) (σ x) := by
                have hxSat := (hsat x hx).1
                simpa [singletonLower] using hxSat
              exact (elimVarUp_sub_iff (hσ.2 x hx)).1 hlo
            · intro hsub
              refine ⟨singletonLower x (elimVarUp V (.tvar y)), rfl, ?_⟩
              intro z _
              simp only [singletonLower]
              split
              · rename_i hzx
                subst hzx
                exact ⟨elimVarUp_principal (hσ.2 z hx) hsub, .top _⟩
              · exact ⟨.bot _, .top _⟩
          · simp only [hx, ↓reduceIte, hσ.1 x hx]
            by_cases hyx : y = x
            · subst hyx
              simp only [beq_self_eq_true, ↓reduceIte]
              exact ⟨fun _ => .tvar y, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
            · have hbeq : (y == x) = false := beq_false_of_ne hyx
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              constructor
              · rintro ⟨_, h, _⟩; cases h
              · intro hsub
                cases hsub
                exact absurd rfl hyx
        | top | nat | bool | arr _ _ | all _ =>
          simp only [matchUpper, substTy]
          by_cases hx : x ∈ X
          · simp only [hx, ↓reduceIte]
            constructor
            · rintro ⟨C, hC, hsat⟩
              cases hC
              have hlo := (hsat x hx).1
              simp only [singletonLower, ↓reduceIte] at hlo
              exact (elimVarUp_sub_iff (hσ.2 x hx)).1 hlo
            · intro hsub
              refine ⟨singletonLower x _, rfl, ?_⟩
              intro z _
              simp only [singletonLower]
              split
              · rename_i hzx
                subst hzx
                exact ⟨elimVarUp_principal (hσ.2 z hx) hsub, .top _⟩
              · exact ⟨.bot _, .top _⟩
          · simp only [hx, ↓reduceIte, hσ.1 x hx]
            exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
      | arr T₁ T₂ =>
        cases S with
        | bot =>
          simp only [matchUpper, substTy]
          exact ⟨fun _ => .bot _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | arr S₁ S₂ =>
          have h₁ : sizeOf S₁ + sizeOf T₁ ≤ n := by simp at hle; omega
          have h₂ : sizeOf S₂ + sizeOf T₂ ≤ n := by simp at hle; omega
          have ih₁ := ((match_sound_complete_aux n V X S₁ T₁ h₁).2.2 σ hσ).2
          have ih₂ := ((match_sound_complete_aux n V X S₂ T₂ h₂).2.2 σ hσ).1
          simp only [matchUpper, substTy]
          constructor
          · rintro ⟨C, hC, hsat⟩
            rw [matchLowerFlip_eq_matchLower] at hC
            cases hm₁ : matchLower V X T₁ S₁ with
            | none => simp [hm₁] at hC
            | some c₁ =>
              cases hm₂ : matchUpper V X S₂ T₂ with
              | none => simp [hm₁, hm₂] at hC
              | some c₂ =>
                simp only [hm₁, hm₂, Option.some.injEq] at hC
                subst hC
                have ⟨hs₁, hs₂⟩ := (sat_mergeC_iff X c₁ c₂ σ).1 hsat
                exact .arr (ih₁.1 ⟨c₁, hm₁, hs₁⟩) (ih₂.1 ⟨c₂, hm₂, hs₂⟩)
          · intro hsub
            cases hsub with
            | arr hdom hcod =>
              obtain ⟨c₁, hm₁, hs₁⟩ := ih₁.2 hdom
              obtain ⟨c₂, hm₂, hs₂⟩ := ih₂.2 hcod
              exact ⟨mergeC c₁ c₂, by simp [matchLowerFlip_eq_matchLower, hm₁, hm₂],
                (sat_mergeC_iff X c₁ c₂ σ).2 ⟨hs₁, hs₂⟩⟩
        | top | nat | bool | tvar _ | all _ =>
          simp only [matchUpper, substTy]
          exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
      | all T' =>
        cases S with
        | bot =>
          simp only [matchUpper, substTy]
          exact ⟨fun _ => .bot _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | all S' =>
          have h' : sizeOf S' + sizeOf T' ≤ n := by simp at hle; omega
          have hpack := match_sound_complete_aux n (0 :: V.map (· + 1)) (X.map (· + 1)) S' T' h'
          have ih := (hpack.2.2 (liftSubst σ) hσ.lift).1
          simp only [matchUpper, substTy]
          constructor
          · rintro ⟨C, hC, hsat⟩
            cases hm : matchUpper (0 :: V.map (· + 1)) (X.map (· + 1)) S' T' with
            | none => simp [hm] at hC
            | some c =>
              simp only [hm, Option.some.injEq] at hC
              subst hC
              have hsat' := (sat_unshiftC_iff (hpack.1 c hm) σ).1 hsat
              exact .all (ih.1 ⟨c, hm, hsat'⟩)
          · intro hsub
            cases hsub with
            | all hbody =>
              obtain ⟨c, hm, hsat'⟩ := ih.2 hbody
              exact ⟨unshiftC c, by simp [hm],
                (sat_unshiftC_iff (hpack.1 c hm) σ).2 hsat'⟩
        | top | nat | bool | tvar _ | arr _ _ =>
          simp only [matchUpper, substTy]
          exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
    · -- Equivalence for matchLower
      cases T with
      | bot =>
        simp only [matchLower, matchLowerFlip, substTy]
        exact ⟨fun _ => .bot _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
      | top =>
        cases S with
        | top =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun _ => .top _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | bot | nat | bool | tvar _ | arr _ _ | all _ =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
      | nat =>
        cases S with
        | top =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun _ => .top _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | nat =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun _ => .nat, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | bot | bool | tvar _ | arr _ _ | all _ =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
      | bool =>
        cases S with
        | top =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun _ => .top _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | bool =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun _ => .bool, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | bot | nat | tvar _ | arr _ _ | all _ =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
      | tvar x =>
        cases S with
        | top =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun _ => .top _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | tvar y =>
          simp only [matchLower, matchLowerFlip, substTy]
          by_cases hx : x ∈ X
          · simp only [hx, ↓reduceIte]
            constructor
            · rintro ⟨C, hC, hsat⟩
              cases hC
              have hhi : Sub (σ x) (elimVarDown V (.tvar y)) := by
                have hxSat := (hsat x hx).2
                simpa [singletonUpper] using hxSat
              exact (sub_elimVarDown_iff (hσ.2 x hx)).1 hhi
            · intro hsub
              refine ⟨singletonUpper x (elimVarDown V (.tvar y)), rfl, ?_⟩
              intro z _
              simp only [singletonUpper]
              split
              · rename_i hzx
                subst hzx
                exact ⟨.bot _, elimVarDown_principal (hσ.2 z hx) hsub⟩
              · exact ⟨.bot _, .top _⟩
          · simp only [hx, ↓reduceIte, hσ.1 x hx]
            by_cases hyx : y = x
            · subst hyx
              simp only [beq_self_eq_true, ↓reduceIte]
              exact ⟨fun _ => .tvar y, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
            · have hbeq : (y == x) = false := beq_false_of_ne hyx
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              constructor
              · rintro ⟨_, h, _⟩; cases h
              · intro hsub
                cases hsub
                exact absurd rfl hyx
        | bot | nat | bool | arr _ _ | all _ =>
          simp only [matchLower, matchLowerFlip, substTy]
          by_cases hx : x ∈ X
          · simp only [hx, ↓reduceIte]
            constructor
            · rintro ⟨C, hC, hsat⟩
              cases hC
              have hhi := (hsat x hx).2
              simp only [singletonUpper, ↓reduceIte] at hhi
              exact (sub_elimVarDown_iff (hσ.2 x hx)).1 hhi
            · intro hsub
              refine ⟨singletonUpper x _, rfl, ?_⟩
              intro z _
              simp only [singletonUpper]
              split
              · rename_i hzx
                subst hzx
                exact ⟨.bot _, elimVarDown_principal (hσ.2 z hx) hsub⟩
              · exact ⟨.bot _, .top _⟩
          · simp only [hx, ↓reduceIte, hσ.1 x hx]
            exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
      | arr T₁ T₂ =>
        cases S with
        | top =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun _ => .top _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | arr S₁ S₂ =>
          have h₁ : sizeOf S₁ + sizeOf T₁ ≤ n := by simp at hle; omega
          have h₂ : sizeOf S₂ + sizeOf T₂ ≤ n := by simp at hle; omega
          have ih₁ := ((match_sound_complete_aux n V X S₁ T₁ h₁).2.2 σ hσ).1
          have ih₂ := ((match_sound_complete_aux n V X S₂ T₂ h₂).2.2 σ hσ).2
          simp only [matchLower, matchLowerFlip, substTy]
          constructor
          · rintro ⟨C, hC, hsat⟩
            cases hm₁ : matchUpper V X S₁ T₁ with
            | none => simp [hm₁] at hC
            | some c₁ =>
              rw [matchLowerFlip_eq_matchLower] at hC
              cases hm₂ : matchLower V X T₂ S₂ with
              | none => simp [hm₁, hm₂] at hC
              | some c₂ =>
                simp only [hm₁, hm₂, Option.some.injEq] at hC
                subst hC
                have ⟨hs₁, hs₂⟩ := (sat_mergeC_iff X c₁ c₂ σ).1 hsat
                exact .arr (ih₁.1 ⟨c₁, hm₁, hs₁⟩) (ih₂.1 ⟨c₂, hm₂, hs₂⟩)
          · intro hsub
            cases hsub with
            | arr hdom hcod =>
              obtain ⟨c₁, hm₁, hs₁⟩ := ih₁.2 hdom
              obtain ⟨c₂, hm₂, hs₂⟩ := ih₂.2 hcod
              exact ⟨mergeC c₁ c₂, by simp [matchLowerFlip_eq_matchLower, hm₁, hm₂],
                (sat_mergeC_iff X c₁ c₂ σ).2 ⟨hs₁, hs₂⟩⟩
        | bot | nat | bool | tvar _ | all _ =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩
      | all T' =>
        cases S with
        | top =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun _ => .top _, fun _ => ⟨emptyC, rfl, sat_emptyC X σ⟩⟩
        | all S' =>
          have h' : sizeOf S' + sizeOf T' ≤ n := by simp at hle; omega
          have hpack := match_sound_complete_aux n (0 :: V.map (· + 1)) (X.map (· + 1)) S' T' h'
          have ih := (hpack.2.2 (liftSubst σ) hσ.lift).2
          simp only [matchLower, matchLowerFlip, substTy]
          constructor
          · rintro ⟨C, hC, hsat⟩
            rw [matchLowerFlip_eq_matchLower] at hC
            cases hm : matchLower (0 :: V.map (· + 1)) (X.map (· + 1)) T' S' with
            | none => simp [hm] at hC
            | some c =>
              simp only [hm, Option.some.injEq] at hC
              subst hC
              have hsat' := (sat_unshiftC_iff (hpack.2.1 c hm) σ).1 hsat
              exact .all (ih.1 ⟨c, hm, hsat'⟩)
          · intro hsub
            cases hsub with
            | all hbody =>
              obtain ⟨c, hm, hsat'⟩ := ih.2 hbody
              exact ⟨unshiftC c, by simp [matchLowerFlip_eq_matchLower, hm],
                (sat_unshiftC_iff (hpack.2.1 c hm) σ).2 hsat'⟩
        | bot | nat | bool | tvar _ | arr _ _ =>
          simp only [matchLower, matchLowerFlip, substTy]
          exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => (by cases h)⟩

/-- Generated constraints from `matchSub` avoid all forbidden variables `V`. -/
theorem matchSub_avoids {V X : List Nat} {S T : Ty} {C : ConstraintMap}
    (h : matchSub V X S T = some C) : CAvoids V X C :=
  (match_sound_complete_aux (sizeOf S + sizeOf T) V X S T (Nat.le_refl _)).1 C h

/-- **Constraint Generation Soundness & Completeness (Pierce & Turner 2000, Theorem 3.4):**
Whenever `matchSub V X S T = some C`, a valid substitution `σ` satisfies `C` if and only if
`Sub S (substTy σ T)`. -/
theorem matchSub_sound_complete {V X : List Nat} {S T : Ty} {C : ConstraintMap}
    (h : matchSub V X S T = some C) {σ : Nat → Ty} (hσ : ValidSubst V X σ) :
    Sat X C σ ↔ Sub S (substTy σ T) := by
  unfold matchSub at h
  have hiff := ((match_sound_complete_aux (sizeOf S + sizeOf T) V X S T (Nat.le_refl _)).2.2 σ hσ).1
  constructor
  · intro hsat; exact hiff.1 ⟨C, h, hsat⟩
  · intro hsub
    obtain ⟨C', hC', hsat'⟩ := hiff.2 hsub
    rw [h] at hC'
    cases hC'
    exact hsat'

/-- If `matchSub V X S T = none`, then no valid substitution `σ` satisfies
`Sub S (substTy σ T)`. -/
theorem matchSub_none_unsat {V X : List Nat} {S T : Ty}
    (h : matchSub V X S T = none) {σ : Nat → Ty} (hσ : ValidSubst V X σ) :
    ¬ Sub S (substTy σ T) := by
  unfold matchSub at h
  intro hsub
  have hiff := ((match_sound_complete_aux (sizeOf S + sizeOf T) V X S T (Nat.le_refl _)).2.2 σ hσ).1
  obtain ⟨_, hC, _⟩ := hiff.2 hsub
  rw [h] at hC
  cases hC

/-- Multi-argument constraint generation matching actual argument types `Ss` against formal
parameter types `Ts`. -/
def matchSubList (V X : List Nat) : List Ty → List Ty → Option ConstraintMap
  | [], [] => some emptyC
  | S :: Ss, T :: Ts =>
    match matchSub V X S T, matchSubList V X Ss Ts with
    | some c₁, some c₂ => some (mergeC c₁ c₂)
    | _, _ => none
  | _, _ => none

/-- Multi-argument constraint generation preserves `CAvoids V X`. -/
theorem matchSubList_avoids {V X : List Nat} :
    ∀ {Ss Ts : List Ty} {C : ConstraintMap},
      matchSubList V X Ss Ts = some C → CAvoids V X C
  | [], [], _, h => by
    simp only [matchSubList, Option.some.injEq] at h
    subst h
    exact cAvoids_emptyC V X
  | S :: Ss, T :: Ts, C, h => by
    simp only [matchSubList] at h
    cases hm₁ : matchSub V X S T with
    | none => simp [hm₁] at h
    | some c₁ =>
      cases hm₂ : matchSubList V X Ss Ts with
      | none => simp [hm₁, hm₂] at h
      | some c₂ =>
        simp only [hm₁, hm₂, Option.some.injEq] at h
        subst h
        exact cAvoids_mergeC (matchSub_avoids hm₁) (matchSubList_avoids hm₂)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [matchSubList] at h

/-- Exact characterization of `matchSubList`: `∃ C, matchSubList V X Ss Ts = some C ∧ Sat X C σ`
holds if and only if `Ss` and `Ts` have equal length and satisfy pairwise subtyping under `σ`. -/
theorem matchSubList_iff {V X : List Nat} {σ : Nat → Ty} (hσ : ValidSubst V X σ) :
    ∀ (Ss Ts : List Ty),
      (∃ C, matchSubList V X Ss Ts = some C ∧ Sat X C σ) ↔
        (Ss.length = Ts.length ∧
          ∀ (i : Nat) (S T : Ty), Ss[i]? = some S → Ts[i]? = some T → Sub S (substTy σ T))
  | [], [] => by
    constructor
    · intro _
      exact ⟨rfl, fun _ _ _ hS _ => by simp at hS⟩
    · intro _
      exact ⟨emptyC, rfl, sat_emptyC X σ⟩
  | [], _ :: _ => by
    simp only [matchSubList, List.length_nil, List.length_cons]
    exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun ⟨h, _⟩ => (by cases h)⟩
  | _ :: _, [] => by
    simp only [matchSubList, List.length_nil, List.length_cons]
    exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun ⟨h, _⟩ => (by cases h)⟩
  | S :: Ss, T :: Ts => by
    have ih := matchSubList_iff hσ Ss Ts
    have hhead := ((match_sound_complete_aux (sizeOf S + sizeOf T) V X S T (Nat.le_refl _)).2.2 σ hσ).1
    constructor
    · rintro ⟨C, hC, hsat⟩
      simp only [matchSubList] at hC
      cases hm₁ : matchSub V X S T with
      | none => simp [hm₁] at hC
      | some c₁ =>
        cases hm₂ : matchSubList V X Ss Ts with
        | none => simp [hm₁, hm₂] at hC
        | some c₂ =>
          simp only [hm₁, hm₂, Option.some.injEq] at hC
          subst hC
          have ⟨hs₁, hs₂⟩ := (sat_mergeC_iff X c₁ c₂ σ).1 hsat
          have hSubHead := hhead.1 ⟨c₁, hm₁, hs₁⟩
          have ⟨hlen, htail⟩ := ih.1 ⟨c₂, hm₂, hs₂⟩
          refine ⟨by simp [hlen], ?_⟩
          intro i S' T' hS' hT'
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hS' hT'
            subst hS'; subst hT'
            exact hSubHead
          | succ k =>
            exact htail k S' T' hS' hT'
    · rintro ⟨hlen, hall⟩
      have hlen' : Ss.length = Ts.length := by simpa using hlen
      have hSubHead : Sub S (substTy σ T) := hall 0 S T rfl rfl
      have htail : ∀ (i : Nat) (S' T' : Ty), Ss[i]? = some S' → Ts[i]? = some T' →
          Sub S' (substTy σ T') := fun i S' T' hS' hT' => hall (i + 1) S' T' hS' hT'
      obtain ⟨c₁, hm₁, hs₁⟩ := hhead.2 hSubHead
      obtain ⟨c₂, hm₂, hs₂⟩ := ih.2 ⟨hlen', htail⟩
      exact ⟨mergeC c₁ c₂, by simp [matchSubList, hm₁, hm₂],
        (sat_mergeC_iff X c₁ c₂ σ).2 ⟨hs₁, hs₂⟩⟩

/-! ## Section 4: Variance & Optimal Substitution Solver (PT00 §3.5, Theorem 3.5) -/

/-- Polarity (variance) of a type variable `x` inside a return type `R` (PT00 §3.5). -/
inductive Variance : Type where
  -- `x` does not occur free in `R` (constant in `x`).
  | unused : Variance
  -- `x` occurs only positively in `R` (monotone in `x`).
  | covariant : Variance
  -- `x` occurs only negatively in `R` (antitone in `x`).
  | contravariant : Variance
  -- `x` occurs both positively and negatively in `R` (invariant in `x`).
  | invariant : Variance
  deriving DecidableEq, Repr

/-- Reverses polarity across a contravariant function domain. -/
def Variance.flip : Variance → Variance
  | .unused => .unused
  | .covariant => .contravariant
  | .contravariant => .covariant
  | .invariant => .invariant

/-- Combines two polarities in the 4-element variance diamond lattice. -/
def Variance.combine : Variance → Variance → Variance
  | .unused, v => v
  | v, .unused => v
  | .covariant, .covariant => .covariant
  | .contravariant, .contravariant => .contravariant
  | _, _ => .invariant

/-- Computes the exact variance of type variable `x` inside type `R`. -/
def varianceOf (x : Nat) : Ty → Variance
  | .top => .unused
  | .bot => .unused
  | .nat => .unused
  | .bool => .unused
  | .tvar y => if y == x then .covariant else .unused
  | .arr A B => Variance.combine (Variance.flip (varianceOf x A)) (varianceOf x B)
  | .all B => varianceOf (x + 1) B

/-- Pointwise subtyping relation required at variance `v` to ensure `substTy σ R <: substTy σ' R`. -/
def AgreeAt : Variance → Ty → Ty → Prop
  | .unused, _, _ => True
  | .covariant, A, B => Sub A B
  | .contravariant, A, B => Sub B A
  | .invariant, A, B => A = B

/-- Reflexivity of `AgreeAt` at any variance. -/
theorem AgreeAt.refl (v : Variance) (A : Ty) : AgreeAt v A A := by
  cases v with
  | unused => trivial
  | covariant => exact Sub.refl A
  | contravariant => exact Sub.refl A
  | invariant => rfl

/-- `AgreeAt` is preserved by `shiftTy`. -/
theorem AgreeAt.shift {v : Variance} {A B : Ty} (d c : Nat) (h : AgreeAt v A B) :
    AgreeAt v (shiftTy d c A) (shiftTy d c B) := by
  cases v with
  | unused => trivial
  | covariant => exact Sub.shift d c h
  | contravariant => exact Sub.shift d c h
  | invariant => subst h; rfl

/-- Monotonicity of `AgreeAt` under `Variance.combine` (left projection). -/
theorem AgreeAt.of_combine_left {v₁ v₂ : Variance} {A B : Ty}
    (h : AgreeAt (Variance.combine v₁ v₂) A B) : AgreeAt v₁ A B := by
  cases v₁ <;> cases v₂
  all_goals simp only [Variance.combine, AgreeAt] at h ⊢
  all_goals try trivial
  all_goals try exact h
  all_goals (subst h; exact Sub.refl A)

/-- Monotonicity of `AgreeAt` under `Variance.combine` (right projection). -/
theorem AgreeAt.of_combine_right {v₁ v₂ : Variance} {A B : Ty}
    (h : AgreeAt (Variance.combine v₁ v₂) A B) : AgreeAt v₂ A B := by
  cases v₁ <;> cases v₂
  all_goals simp only [Variance.combine, AgreeAt] at h ⊢
  all_goals try trivial
  all_goals try exact h
  all_goals (subst h; exact Sub.refl A)

/-- Polarity reversal of `AgreeAt` under `Variance.flip`. -/
theorem AgreeAt.of_flip {v : Variance} {A B : Ty}
    (h : AgreeAt (Variance.flip v) A B) : AgreeAt v B A := by
  cases v with
  | unused => trivial
  | covariant => exact h
  | contravariant => exact h
  | invariant => exact h.symm

/-- **Variance Monotonicity Theorem:**
If `σ` and `σ'` satisfy `AgreeAt (varianceOf y R) (σ y) (σ' y)` for every variable `y`,
then `Sub (substTy σ R) (substTy σ' R)`. -/
theorem substTy_sub_of_variance :
    ∀ (R : Ty) (σ σ' : Nat → Ty),
      (∀ y, AgreeAt (varianceOf y R) (σ y) (σ' y)) →
      Sub (substTy σ R) (substTy σ' R)
  | .top, _, _, _ => .top .top
  | .bot, _, _, _ => .bot .bot
  | .nat, _, _, _ => .nat
  | .bool, _, _, _ => .bool
  | .tvar y, σ, σ', h => by
    have hy := h y
    simpa [substTy, varianceOf, AgreeAt] using hy
  | .arr A B, σ, σ', h => by
    refine .arr (substTy_sub_of_variance A σ' σ ?_) (substTy_sub_of_variance B σ σ' ?_)
    · intro y
      exact AgreeAt.of_flip (AgreeAt.of_combine_left (h y))
    · intro y
      exact AgreeAt.of_combine_right (h y)
  | .all B, σ, σ', h => by
    refine .all (substTy_sub_of_variance B (liftSubst σ) (liftSubst σ') ?_)
    intro y
    cases y with
    | zero => exact AgreeAt.refl _ (.tvar 0)
    | succ k => exact (h k).shift 1 0

/-- Checks that constraint entry `C x = (S_x, T_x)` is satisfiable (`S_x <: T_x`) and has
a unique optimal solution for the variance of `x` in `R` (`S_x = T_x` if invariant). -/
def checkConstraintEntry (C : ConstraintMap) (R : Ty) (x : Nat) : Bool :=
  subDec (C x).1 (C x).2 &&
    match varianceOf x R with
    | .invariant => (C x).1 == (C x).2
    | _ => true

/-- Pierce & Turner's optimal constraint solver `solveConstraint X C R` (PT00 §3.5):
chooses lower bound `S_x` when `x` is covariant or unused in `R` (yielding `⊥` when
unconstrained), upper bound `T_x` when `x` is contravariant in `R`, and requires
`S_x = T_x` when `x` is invariant in `R`. -/
def solveConstraint (X : List Nat) (C : ConstraintMap) (R : Ty) : Option (Nat → Ty) :=
  if X.all (checkConstraintEntry C R) then
    some (fun x =>
      if x ∈ X then
        match varianceOf x R with
        | .contravariant => (C x).2
        | _ => (C x).1
      else
        .tvar x)
  else
    none

/-- **Solver Soundness (`solveConstraint_sat`):**
Whenever `solveConstraint X C R = some σ`, `σ` satisfies `C` on `X` and fixes every
variable outside `X`. -/
theorem solveConstraint_sat {X : List Nat} {C : ConstraintMap} {R : Ty} {σ : Nat → Ty}
    (h : solveConstraint X C R = some σ) :
    Sat X C σ ∧ (∀ y, y ∉ X → σ y = .tvar y) := by
  unfold solveConstraint at h
  split at h
  · rename_i hall
    cases h
    have hall' := List.all_eq_true.mp hall
    refine ⟨?_, ?_⟩
    · intro x hx
      have hchk := hall' x hx
      simp only [checkConstraintEntry, Bool.and_eq_true] at hchk
      have hsub : Sub (C x).1 (C x).2 := (subDec_iff _ _).1 hchk.1
      simp only [hx, ↓reduceIte]
      cases varianceOf x R with
      | contravariant => exact ⟨hsub, Sub.refl _⟩
      | unused | covariant | invariant => exact ⟨Sub.refl _, hsub⟩
    · intro y hy
      simp [hy]
  · cases h

/-- If all constraint bounds avoid `V`, then the solved substitution maps every unknown
`x ∈ X` to a `V`-avoiding type. -/
theorem solveConstraint_avoids {V X : List Nat} {C : ConstraintMap} {R : Ty} {σ : Nat → Ty}
    (hC : CAvoids V X C) (h : solveConstraint X C R = some σ) :
    ValidSubst V X σ := by
  have ⟨_, hfix⟩ := solveConstraint_sat h
  refine ⟨hfix, ?_⟩
  unfold solveConstraint at h
  split at h
  · cases h
    intro x hx
    simp only [hx, ↓reduceIte]
    cases varianceOf x R with
    | contravariant => exact (hC x hx).2
    | unused | covariant | invariant => exact (hC x hx).1
  · cases h

/-- **Flagship Theorem 2a — Best-Result Optimality (`pt00_local_synth_minimal`,
Pierce & Turner 2000, Theorem 3.5):**
Whenever `solveConstraint X C R = some σ`, `σ` satisfies `C` AND for every other
substitution `σ'` satisfying `C` (and fixing variables outside `X`),
`Sub (substTy σ R) (substTy σ' R)` — the locally synthesized return type is the
**minimum** possible under `Sub`. -/
theorem pt00_local_synth_minimal {X : List Nat} {C : ConstraintMap} {R : Ty} {σ : Nat → Ty}
    (h : solveConstraint X C R = some σ) :
    Sat X C σ ∧
    ∀ σ' : Nat → Ty, Sat X C σ' → (∀ y, y ∉ X → σ' y = .tvar y) →
      Sub (substTy σ R) (substTy σ' R) := by
  have ⟨hsat, hfix⟩ := solveConstraint_sat h
  refine ⟨hsat, ?_⟩
  intro σ' hsat' hfix'
  apply substTy_sub_of_variance R σ σ'
  intro y
  by_cases hy : y ∈ X
  · unfold solveConstraint at h
    split at h
    · rename_i hall
      cases h
      have hchk := List.all_eq_true.mp hall y hy
      simp only [checkConstraintEntry, Bool.and_eq_true] at hchk
      have ⟨hlo', hhi'⟩ := hsat' y hy
      simp only [hy, ↓reduceIte]
      cases hvar : varianceOf y R with
      | unused => trivial
      | covariant => exact hlo'
      | contravariant => exact hhi'
      | invariant =>
        simp only [hvar, beq_iff_eq] at hchk
        have hhiEq : Sub (σ' y) (C y).1 := by rwa [← hchk.2] at hhi'
        exact Sub.antisymm hlo' hhiEq
    · cases h
  · rw [hfix y hy, hfix' y hy]
    exact AgreeAt.refl _ (.tvar y)

/-! ## Section 5: Multi-Parameter Polymorphic Local Type-Argument Synthesis -/

/-- Lifts a list of outer type arguments `Us` (of length `k`) into a substitution over the
`k`-shifted scope of `∀^k. S̄ → R`. -/
def liftInstSubst (Us : List Ty) : Nat → Ty :=
  fun n =>
    match Us[n]? with
    | some U => shiftTy Us.length 0 U
    | none => .tvar n

/-- `liftInstSubst Us` is a valid substitution over unknowns `List.range Us.length`
avoiding `List.range Us.length`. -/
theorem liftInstSubst_valid (Us : List Ty) :
    ValidSubst (List.range Us.length) (List.range Us.length) (liftInstSubst Us) := by
  constructor
  · intro y hy
    have hge : Us.length ≤ y := by
      simp only [List.mem_range] at hy
      omega
    simp [liftInstSubst, List.getElem?_eq_none hge]
  · intro x hx
    have hlt : x < Us.length := List.mem_range.mp hx
    simp only [liftInstSubst, List.getElem?_eq_getElem hlt]
    have h := avoids_range_shiftTy Us.length 0 Us[x]
    simpa using h

/-- `substTy (liftInstSubst Us) T` equals `shiftTy Us.length 0 (instTyN Us T)`. -/
theorem substTy_liftInstSubst (Us : List Ty) (T : Ty) :
    substTy (liftInstSubst Us) T = shiftTy Us.length 0 (instTyN Us T) := by
  unfold instTyN
  rw [shiftTy_eq_renTy Us.length 0, renTy_substTy]
  apply substTy_ext
  intro n
  simp only [liftInstSubst, instSubstN]
  cases hget : Us[n]? with
  | some U =>
    simp [shiftTy_eq_renTy Us.length 0]
  | none =>
    have hge : Us.length ≤ n := List.getElem?_eq_none_iff.mp hget
    simp only [renTy, Nat.not_lt_zero, ↓reduceIte]
    congr 1
    omega

/-- Multi-parameter local type-argument synthesis `localSynthPoly k Ts R Ss`:
given `k` quantified type variables, formal parameter types `Ts`, return type `R`, and
synthesized actual argument types `Ss`, computes the optimal list `Us` of `k` outer type
arguments minimizing `instTyN Us R`. -/
def localSynthPoly (k : Nat) (Ts : List Ty) (R : Ty) (Ss : List Ty) : Option (List Ty) :=
  let X := List.range k
  match matchSubList X X (Ss.map (shiftTy k 0)) Ts with
  | none => none
  | some C =>
    match solveConstraint X C R with
    | none => none
    | some σ => some (X.map (fun i => unshiftTyN k 0 (σ i)))

/-- **Flagship Theorem 2b — Soundness and Principal Optimality of `localSynthPoly`:**
Whenever `localSynthPoly k Ts R Ss = some Us`:
1. `Us.length = k` and `Ss.length = Ts.length`;
2. Every actual argument type `Ss[i]` is a subtype of the instantiated parameter type
   `instTyN Us Ts[i]`;
3. For every other instantiation `Us'` of length `k` satisfying all argument subtyping
   obligations, `Sub (instTyN Us R) (instTyN Us' R)`. -/
theorem localSynthPoly_optimal {k : Nat} {Ts : List Ty} {R : Ty} {Ss Us : List Ty}
    (h : localSynthPoly k Ts R Ss = some Us) :
    Us.length = k ∧
    Ss.length = Ts.length ∧
    (∀ (i : Nat) (S T : Ty), Ss[i]? = some S → Ts[i]? = some T → Sub S (instTyN Us T)) ∧
    (∀ Us' : List Ty, Us'.length = k →
      (∀ (i : Nat) (S T : Ty), Ss[i]? = some S → Ts[i]? = some T → Sub S (instTyN Us' T)) →
      Sub (instTyN Us R) (instTyN Us' R)) := by
  unfold localSynthPoly at h
  dsimp only at h
  cases hm : matchSubList (List.range k) (List.range k) (Ss.map (shiftTy k 0)) Ts with
  | none => simp [hm] at h
  | some C =>
    cases hs : solveConstraint (List.range k) C R with
    | none => simp [hm, hs] at h
    | some σ =>
      simp only [hm, hs, Option.some.injEq] at h
      subst h
      have hlenUs : ((List.range k).map (fun i => unshiftTyN k 0 (σ i))).length = k := by
        simp
      have hValidσ : ValidSubst (List.range k) (List.range k) σ :=
        solveConstraint_avoids (matchSubList_avoids hm) hs
      have hOpt := pt00_local_synth_minimal hs
      have hσ_eq : ∀ n,
          liftInstSubst ((List.range k).map (fun i => unshiftTyN k 0 (σ i))) n = σ n := by
        intro n
        simp only [liftInstSubst, hlenUs]
        by_cases hn : n < k
        · have hget : ((List.range k).map (fun i => unshiftTyN k 0 (σ i)))[n]? =
              some (unshiftTyN k 0 (σ n)) := by
            simp [List.getElem?_map, List.getElem?_range hn]
          rw [hget]
          have hav : avoids ((List.range k).map (· + 0)) (σ n) := by
            simpa using hValidσ.2 n (List.mem_range.mpr hn)
          exact shiftTy_unshiftTyN_of_avoids k 0 (σ n) hav
        · have hget : ((List.range k).map (fun i => unshiftTyN k 0 (σ i)))[n]? = none := by
            apply List.getElem?_eq_none
            simp; omega
          rw [hget]
          have hnot : n ∉ List.range k := by simp [List.mem_range]; omega
          exact (hValidσ.1 n hnot).symm
      have hPair := (matchSubList_iff hValidσ (Ss.map (shiftTy k 0)) Ts).1 ⟨C, hm, hOpt.1⟩
      have hlenSsTs : Ss.length = Ts.length := by simpa using hPair.1
      refine ⟨hlenUs, hlenSsTs, ?_, ?_⟩
      · intro i S T hS hT
        have hS' : (Ss.map (shiftTy k 0))[i]? = some (shiftTy k 0 S) := by
          simp [List.getElem?_map, hS]
        have hsubShift : Sub (shiftTy k 0 S) (substTy σ T) := hPair.2 i _ T hS' hT
        rw [← substTy_ext hσ_eq T, substTy_liftInstSubst, hlenUs] at hsubShift
        exact Sub.of_shift hsubShift
      · intro Us' hlenUs' hall'
        have hValid' : ValidSubst (List.range k) (List.range k) (liftInstSubst Us') := by
          simpa [hlenUs'] using liftInstSubst_valid Us'
        have hSat' : Sat (List.range k) C (liftInstSubst Us') := by
          have hpair' : (Ss.map (shiftTy k 0)).length = Ts.length ∧
              ∀ (i : Nat) (S' T' : Ty),
                (Ss.map (shiftTy k 0))[i]? = some S' → Ts[i]? = some T' →
                Sub S' (substTy (liftInstSubst Us') T') := by
            refine ⟨by simp [hlenSsTs], ?_⟩
            intro i S' T' hS' hT'
            simp only [List.getElem?_map] at hS'
            cases hSi : Ss[i]? with
            | none => simp [hSi] at hS'
            | some S =>
              simp only [hSi, Option.map_some, Option.some.injEq] at hS'
              subst hS'
              rw [substTy_liftInstSubst, hlenUs']
              exact (hall' i S T' hSi hT').shift k 0
          obtain ⟨C', hC', hsat'⟩ :=
            (matchSubList_iff hValid' (Ss.map (shiftTy k 0)) Ts).2 hpair'
          rw [hm] at hC'
          cases hC'
          exact hsat'
        have hMin := hOpt.2 (liftInstSubst Us') hSat' hValid'.1
        rw [← substTy_ext hσ_eq R, substTy_liftInstSubst, hlenUs,
            substTy_liftInstSubst, hlenUs'] at hMin
        exact Sub.of_shift hMin

/-- **Flagship Theorem 2 (Pierce & Turner 2000 §3 — Variable Elimination, Constraint
Soundness/Completeness, & Best-Result Optimality):**
Unites principal variable elimination (`elimVarUp`/`elimVarDown`), exact constraint
generation (`matchSub_sound_complete`), optimal constraint solving
(`pt00_local_synth_minimal`), and multi-parameter local synthesis (`localSynthPoly_optimal`). -/
theorem pt00_local_constraint_synth_flagship :
    -- 1. Principal variable elimination
    (∀ (V : List Nat) (T : Ty),
      (avoids V (elimVarUp V T) ∧ Sub T (elimVarUp V T) ∧
        ∀ U, avoids V U → Sub T U → Sub (elimVarUp V T) U) ∧
      (avoids V (elimVarDown V T) ∧ Sub (elimVarDown V T) T ∧
        ∀ L, avoids V L → Sub L T → Sub L (elimVarDown V T))) ∧
    -- 2. Exact constraint generation soundness & completeness
    (∀ (V X : List Nat) (S T : Ty) (C : ConstraintMap),
      matchSub V X S T = some C →
      ∀ σ, ValidSubst V X σ → (Sat X C σ ↔ Sub S (substTy σ T))) ∧
    -- 3. Optimal constraint solver minimality
    (∀ (X : List Nat) (C : ConstraintMap) (R : Ty) (σ : Nat → Ty),
      solveConstraint X C R = some σ →
      Sat X C σ ∧
      ∀ σ', Sat X C σ' → (∀ y, y ∉ X → σ' y = .tvar y) →
        Sub (substTy σ R) (substTy σ' R)) ∧
    -- 4. Multi-parameter local polymorphic synthesis optimality
    (∀ (k : Nat) (Ts : List Ty) (R : Ty) (Ss Us : List Ty),
      localSynthPoly k Ts R Ss = some Us →
      Us.length = k ∧
      Ss.length = Ts.length ∧
      (∀ (i : Nat) (S T : Ty), Ss[i]? = some S → Ts[i]? = some T → Sub S (instTyN Us T)) ∧
      (∀ Us' : List Ty, Us'.length = k →
        (∀ (i : Nat) (S T : Ty), Ss[i]? = some S → Ts[i]? = some T → Sub S (instTyN Us' T)) →
        Sub (instTyN Us R) (instTyN Us' R))) :=
  ⟨fun V T => elimVar_properties T V,
   fun _ _ _ _ _ h _ hσ => matchSub_sound_complete h hσ,
   fun _ _ _ _ h => pt00_local_synth_minimal h,
   fun _ _ _ _ _ h => localSynthPoly_optimal h⟩

end PNP.PierceTurner00LocalConstraintSynthCore

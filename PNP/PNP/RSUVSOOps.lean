/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVV1ForwardCompiler

/-!
# `V¹` Equational Equivalence, Structural Combinators, and Simultaneous Substitution

This module factors out the core `V1SOProof` structural helpers, `V1Iff` equational combinators,
quantifier congruence rules, and capture-free simultaneous substitution infrastructure (`SubOp`,
`applyOps`, `v1_applyOps_congr`) used across `V¹` function-graph uniqueness and the Level-1
backward RSUV compiler.

## Main Results

- **`V1Iff` & LK Structural Combinators:** `V1Iff`, `v1_cut1L`, `v1_cut1R`, `v1_wL1`, `v1_wSwapL`,
  `v1_focusL`, `v1_s0_valid`, and fresh-witness intro/elim rules `v1_exStrL_any`..`v1_bAllR_any`.
- **Quantifier Congruence & Multi-Substitution (`applyOps`):** `v1_exStr_imp`, `v1_bEx_imp`,
  `v1_bAll_imp`, `v1_exStr_congr`, `v1_allStr_congr`, `v1_bEx_congr`, `v1_bAll_congr`,
  `opsNoCapture`, `v1_applyOps_congr`, `v1_substNumSO_unused_iff`, `v1_renameFreeStrSO_unused_iff`.
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 1: `V1Iff` Combinators, Structural Helpers, and Freshness Bounds -/

/-- Provable two-sorted equivalence `A ⊣⊢ B` in `V1SOProof` under side hypotheses `Γ₀`. -/
def V1Iff (Γ₀ : List SOForm) (A B : SOForm) : Prop :=
  V1SOProof (A :: Γ₀) [B] ∧ V1SOProof (B :: Γ₀) [A]

/-- Reflexivity of `V1Iff`. -/
theorem V1Iff.refl (Γ₀ : List SOForm) (A : SOForm) : V1Iff Γ₀ A A :=
  ⟨.ax List.mem_cons_self List.mem_cons_self, .ax List.mem_cons_self List.mem_cons_self⟩

/-- Symmetry of `V1Iff`. -/
theorem V1Iff.symm {Γ₀ : List SOForm} {A B : SOForm} (h : V1Iff Γ₀ A B) : V1Iff Γ₀ B A :=
  ⟨h.2, h.1⟩

/-- Context weakening for `V1Iff`. -/
theorem V1Iff.weaken {Γ₁ Γ₂ : List SOForm} {A B : SOForm}
    (h : ∀ g ∈ Γ₁, g ∈ Γ₂) (e : V1Iff Γ₁ A B) : V1Iff Γ₂ A B :=
  ⟨.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      (fun m => List.mem_cons_of_mem _ (h g m))) (fun _ m => m) e.1,
   .weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      (fun m => List.mem_cons_of_mem _ (h g m))) (fun _ m => m) e.2⟩

/-- Transitivity of `V1Iff`. -/
theorem V1Iff.trans {Γ₀ : List SOForm} {A B C : SOForm}
    (h1 : V1Iff Γ₀ A B) (h2 : V1Iff Γ₀ B C) : V1Iff Γ₀ A C :=
  ⟨.cut B (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      (fun m => False.elim (List.not_mem_nil m))) h1.1)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) (fun _ m => m) h2.1),
   .cut B (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      (fun m => False.elim (List.not_mem_nil m))) h2.2)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) (fun _ m => m) h1.2)⟩

/-- Conjunction congruence for `V1Iff`. -/
theorem V1Iff.and {Γ₀ : List SOForm} {A₁ A₂ B₁ B₂ : SOForm}
    (h1 : V1Iff Γ₀ A₁ A₂) (h2 : V1Iff Γ₀ B₁ B₂) : V1Iff Γ₀ (.and A₁ B₁) (.and A₂ B₂) :=
  ⟨.andL (.andR
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) (fun _ m => m) h1.1)
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) (fun _ m => m) h2.1)),
   .andL (.andR
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) (fun _ m => m) h1.2)
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) (fun _ m => m) h2.2))⟩

/-- Disjunction congruence for `V1Iff`. -/
theorem V1Iff.or {Γ₀ : List SOForm} {A₁ A₂ B₁ B₂ : SOForm}
    (h1 : V1Iff Γ₀ A₁ A₂) (h2 : V1Iff Γ₀ B₁ B₂) : V1Iff Γ₀ (.or A₁ B₁) (.or A₂ B₂) :=
  ⟨.orL (.orR (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      (fun m => False.elim (List.not_mem_nil m))) h1.1))
    (.orR (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
      (· ▸ List.mem_cons_of_mem _ List.mem_cons_self) (fun m => False.elim (List.not_mem_nil m))) h2.1)),
   .orL (.orR (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      (fun m => False.elim (List.not_mem_nil m))) h1.2))
    (.orR (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
      (· ▸ List.mem_cons_of_mem _ List.mem_cons_self) (fun m => False.elim (List.not_mem_nil m))) h2.2))⟩

/-- Single-conclusion left cut helper in `V1SOProof`. -/
theorem v1_cut1L {Γ Δ : List SOForm} (A : SOForm) (h1 : V1SOProof Γ [A]) (h2 : V1SOProof (A :: Γ) Δ) :
    V1SOProof Γ Δ :=
  .cut A (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
    (fun m => False.elim (List.not_mem_nil m))) h1) h2

/-- Single-conclusion right cut helper in `V1SOProof`. -/
theorem v1_cut1R {Γ Δ : List SOForm} {A B : SOForm}
    (h1 : V1SOProof Γ (A :: Δ)) (h2 : V1SOProof (A :: Γ) [B]) : V1SOProof Γ (B :: Δ) :=
  .cut A (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) h1)
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      (fun m => False.elim (List.not_mem_nil m))) h2)

/-- Single-hypothesis left weakening helper in `V1SOProof`. -/
theorem v1_wL1 {Γ Δ : List SOForm} {A : SOForm} (h : V1SOProof [A] Δ) (hm : A ∈ Γ) : V1SOProof Γ Δ :=
  .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ hm) (fun m => False.elim (List.not_mem_nil m)))
    (fun _ m => m) h

/-- Two-hypothesis left weakening helper in `V1SOProof`. -/
theorem v1_wL2 {Γ Δ : List SOForm} {A B : SOForm} (h : V1SOProof [A, B] Δ)
    (ha : A ∈ Γ) (hb : B ∈ Γ) : V1SOProof Γ Δ :=
  .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ ha) fun m1 =>
    (List.mem_cons.mp m1).elim (· ▸ hb) fun m2 => False.elim (List.not_mem_nil m2)) (fun _ m => m) h

/-- Swap the first two antecedent formulas in `V1SOProof`. -/
theorem v1_wSwapL {Γ Δ : List SOForm} {A B : SOForm} (h : V1SOProof (B :: A :: Γ) Δ) :
    V1SOProof (A :: B :: Γ) Δ :=
  .weaken (fun _ mg => (List.mem_cons.mp mg).elim (fun e => e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
      fun m2 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)) (fun _ m => m) h

/-- Bring an existing antecedent formula `A ∈ Γ` to the head of `Γ`. -/
theorem v1_focusL {Γ Δ : List SOForm} {A : SOForm} (h : V1SOProof (A :: Γ) Δ) (hm : A ∈ Γ) :
    V1SOProof Γ Δ :=
  .weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ hm) id) (fun _ m => m) h

/-- Bring two existing antecedent formulas `A, B ∈ Γ` to the head of `Γ`. -/
theorem v1_focusL2 {Γ Δ : List SOForm} {A B : SOForm} (h : V1SOProof (A :: B :: Γ) Δ)
    (ha : A ∈ Γ) (hb : B ∈ Γ) : V1SOProof Γ Δ :=
  .weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ ha) fun m1 => (List.mem_cons.mp m1).elim (· ▸ hb) id)
    (fun _ m => m) h

/-- Single-conclusion right weakening helper in `V1SOProof`. -/
theorem v1_wR1 {Γ Δ : List SOForm} {A : SOForm} (h : V1SOProof Γ [A]) (hm : A ∈ Δ) :
    V1SOProof Γ Δ :=
  .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ hm)
    (fun m => False.elim (List.not_mem_nil m))) h

/-- Single-conclusion `V1SOProof.baseValid` wrapper for `V1BaseEntry` sequents. -/
theorem v1_base1 (Γe : List V1BaseEntry) (d : V1BaseEntry)
    (hv : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool), (∀ g ∈ Γe, SOSat ρ σ g.toSO) → SOSat ρ σ d.toSO) :
    V1SOProof (Γe.map V1BaseEntry.toSO) [d.toSO] :=
  V1SOProof.baseValid Γe [d] fun ρ σ h => ⟨d, List.mem_cons_self, hv ρ σ h⟩

/-- Rewrite a mapped antecedent list along pointwise `V1Iff` equivalences. -/
theorem v1_mapL_iff {Γ₀ : List SOForm} {α : Type*} (f₁ f₂ : α → SOForm) :
    ∀ (Γ : List α) {Γ' Δ : List SOForm},
      (∀ g ∈ Γ₀, g ∈ Γ') → (∀ a ∈ Γ, V1Iff Γ₀ (f₁ a) (f₂ a)) →
      V1SOProof (Γ.map f₂ ++ Γ') Δ → V1SOProof (Γ.map f₁ ++ Γ') Δ
  | [], _, _, _, _, p => p
  | a :: Γ, Γ', _, hsub, hiff, p => by
      dsimp only [List.map, List.cons_append] at p ⊢
      have p_in : V1SOProof (Γ.map f₂ ++ (f₂ a :: Γ')) _ :=
        .weaken (fun _ mg => by
            rcases List.mem_cons.mp mg with rfl | m'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp m' with mL | mR
              · exact List.mem_append_left _ mL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ mR)) (fun _ m => m) p
      have p_rec := v1_mapL_iff f₁ f₂ Γ (fun g mg => List.mem_cons_of_mem _ (hsub g mg))
        (fun x mx => hiff x (List.mem_cons_of_mem _ mx)) p_in
      exact v1_cut1L (f₂ a)
        (.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            (fun m => List.mem_cons_of_mem _ (List.mem_append_right _ (hsub g m))))
          (fun _ m => m) (hiff a List.mem_cons_self).1)
        (.weaken (fun _ mg => by
            rcases List.mem_append.mp mg with mL | mR
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ mL))
            · rcases List.mem_cons.mp mR with rfl | mR'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ mR')))
          (fun _ m => m) p_rec)

/-- Rewrite a mapped succedent list along pointwise `V1Iff` equivalences. -/
theorem v1_mapR_iff {Γ₀ : List SOForm} {α : Type*} (f₁ f₂ : α → SOForm) :
    ∀ (Δ : List α) {Γ Δ' : List SOForm},
      (∀ g ∈ Γ₀, g ∈ Γ) → (∀ a ∈ Δ, V1Iff Γ₀ (f₁ a) (f₂ a)) →
      V1SOProof Γ (Δ.map f₁ ++ Δ') → V1SOProof Γ (Δ.map f₂ ++ Δ')
  | [], _, _, _, _, p => p
  | a :: Δ, Γ, Δ', hsub, hiff, p => by
      dsimp only [List.map, List.cons_append] at p ⊢
      have p_mid : V1SOProof Γ (f₂ a :: (Δ.map f₁ ++ Δ')) :=
        v1_cut1R p (.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (hsub g m))) (fun _ m => m) (hiff a List.mem_cons_self).1)
      have p_cut : V1SOProof Γ (Δ.map f₁ ++ (f₂ a :: Δ')) :=
        .weaken (fun _ m => m) (fun _ md => by
            rcases List.mem_cons.mp md with rfl | m'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp m' with mL | mR
              · exact List.mem_append_left _ mL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ mR)) p_mid
      exact .weaken (fun _ m => m) (fun _ md => by
          rcases List.mem_append.mp md with mL | mR
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ mL)
          · rcases List.mem_cons.mp mR with rfl | mR'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ mR'))
        (v1_mapR_iff f₁ f₂ Δ hsub (fun x mx => hiff x (List.mem_cons_of_mem _ mx)) p_cut)

/-- Semantic `Σ^B_0` sequent validity wrapper into `V1SOProof.baseValid`. -/
theorem v1_s0_valid (Γ Δ : List SigmaB0Form)
    (hv : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      (∀ g ∈ Γ, satSigmaB0 ρ σ g = true) → ∃ d ∈ Δ, satSigmaB0 ρ σ d = true) :
    V1SOProof (Γ.map .s0) (Δ.map .s0) := by
  have h := V1SOProof.baseValid (Γ.map .s0) (Δ.map .s0) fun ρ σ hall => by
    obtain ⟨d, md, hs⟩ := hv ρ σ fun g mg => hall (.s0 g) (List.mem_map_of_mem mg)
    exact ⟨.s0 d, List.mem_map_of_mem md, hs⟩
  rw [List.map_map, List.map_map] at h; exact h

/-- Single-conclusion semantic `Σ^B_0` sequent validity wrapper into `V1SOProof`. -/
theorem v1_s0_1 {Γ : List SigmaB0Form} {d : SigmaB0Form}
    (hv : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      (∀ g ∈ Γ, satSigmaB0 ρ σ g = true) → satSigmaB0 ρ σ d = true) :
    V1SOProof (Γ.map .s0) [.s0 d] :=
  v1_s0_valid Γ [d] fun ρ σ hall => ⟨d, List.mem_cons_self, hv ρ σ hall⟩

/-- Refutation semantic `Σ^B_0` sequent validity wrapper into `V1SOProof`. -/
theorem v1_s0_0 {Γ : List SigmaB0Form}
    (hv : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      (∀ g ∈ Γ, satSigmaB0 ρ σ g = true) → False) :
    V1SOProof (Γ.map .s0) [] :=
  v1_s0_valid Γ [] fun ρ σ hall => False.elim (hv ρ σ hall)

/-- Maximum string variable occurring in a list of `SOForm`s. -/
def maxStrList : List SOForm → Nat
  | [] => 0
  | φ :: L => max (maxStrVarSO φ) (maxStrList L)

/-- Every element of a list has `maxStrVarSO ≤ maxStrList`. -/
theorem maxStrVarSO_le_maxStrList {φ : SOForm} :
    ∀ {L : List SOForm}, φ ∈ L → maxStrVarSO φ ≤ maxStrList L
  | _ :: _, .head _ => Nat.le_max_left _ _
  | _ :: _, .tail _ m => Nat.le_trans (maxStrVarSO_le_maxStrList m) (Nat.le_max_right _ _)

/-- Maximum number variable occurring in a list of `SOForm`s. -/
def maxNumList : List SOForm → Nat
  | [] => 0
  | φ :: L => max (maxNumVarSO φ) (maxNumList L)

/-- Every element of a list has `maxNumVarSO ≤ maxNumList`. -/
theorem maxNumVarSO_le_maxNumList {φ : SOForm} :
    ∀ {L : List SOForm}, φ ∈ L → maxNumVarSO φ ≤ maxNumList L
  | _ :: _, .head _ => Nat.le_max_left _ _
  | _ :: _, .tail _ m => Nat.le_trans (maxNumVarSO_le_maxNumList m) (Nat.le_max_right _ _)

/-- Any string variable strictly exceeding `maxStrVarTerm t` does not occur in `t`. -/
theorem hasStrVarTerm_false_of_gt {t : NumTerm} {Z : Nat} (h : maxStrVarTerm t < Z) :
    t.hasStrVar Z = false := by
  induction t with
  | var _ | zero | one => rfl
  | len X => dsimp [maxStrVarTerm] at h; exact decide_eq_false (Nat.ne_of_lt h)
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      dsimp [maxStrVarTerm] at h; dsimp [NumTerm.hasStrVar]
      rw [ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl

/-- Fresh existential-string left elimination above an arbitrary floor in `V1SOProof`. -/
theorem v1_exStrL_any {Γ Δ : List SOForm} {Y : Nat} {t : NumTerm} {φ : SOForm} (floor : Nat := 0)
    (hp : ∀ Z : Nat, floor < Z → maxStrVarSO φ < Z →
      V1SOProof (.s0 (.eq (.len Z) t) :: renameFreeStrSO Y Z φ :: Γ) Δ) :
    V1SOProof (.exStr Y t φ :: Γ) Δ := by
  let Z := max floor (max (maxStrVarTerm t) (max (maxStrVarSO φ) (max (maxStrList Γ) (maxStrList Δ)))) + 1
  exact .exStrL Z ⟨hasStrVarTerm_false_of_gt (by omega), (soForm_freshStr_of_gt (by omega)).2,
    fun _ => (soForm_freshStr_of_gt (by omega)).1,
    fun _ mg => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt (maxStrVarSO_le_maxStrList mg) (by omega))).1,
    fun _ md => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt (maxStrVarSO_le_maxStrList md) (by omega))).1⟩
    (hp Z (by omega) (by omega))

/-- Fresh universal-string right introduction above an arbitrary floor in `V1SOProof`. -/
theorem v1_allStrR_any {Γ Δ : List SOForm} {Y : Nat} {t : NumTerm} {φ : SOForm} (floor : Nat := 0)
    (hp : ∀ Z : Nat, floor < Z → maxStrVarSO φ < Z →
      V1SOProof (.s0 (.eq (.len Z) t) :: Γ) (renameFreeStrSO Y Z φ :: Δ)) :
    V1SOProof Γ (.allStr Y t φ :: Δ) := by
  let Z := max floor (max (maxStrVarTerm t) (max (maxStrVarSO φ) (max (maxStrList Γ) (maxStrList Δ)))) + 1
  exact .allStrR Z ⟨hasStrVarTerm_false_of_gt (by omega), (soForm_freshStr_of_gt (by omega)).2,
    fun _ => (soForm_freshStr_of_gt (by omega)).1,
    fun _ mg => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt (maxStrVarSO_le_maxStrList mg) (by omega))).1,
    fun _ md => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt (maxStrVarSO_le_maxStrList md) (by omega))).1⟩
    (hp Z (by omega) (by omega))

/-- Fresh bounded-existential number left elimination above an arbitrary floor in `V1SOProof`. -/
theorem v1_bExL_any {Γ Δ : List SOForm} {x : Nat} {b : NumTerm} {φ : SOForm} (floor : Nat := 0)
    (hp : ∀ y : Nat, floor < y → maxNumVarSO φ < y →
      V1SOProof (.s0 (.lt (.var y) b) :: substNumSO x (.var y) φ :: Γ) Δ) :
    V1SOProof (.bEx x b φ :: Γ) Δ := by
  let y := max floor (max b.maxVar (max (maxNumVarSO φ) (max (maxNumList Γ) (maxNumList Δ)))) + 1
  exact .bExL y ⟨by omega, by omega, fun _ mg => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList mg) (by omega),
    fun _ md => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList md) (by omega)⟩ (hp y (by omega) (by omega))

/-- Fresh bounded-universal number right introduction above an arbitrary floor in `V1SOProof`. -/
theorem v1_bAllR_any {Γ Δ : List SOForm} {x : Nat} {b : NumTerm} {φ : SOForm} (floor : Nat := 0)
    (hp : ∀ y : Nat, floor < y → maxNumVarSO φ < y →
      V1SOProof (.s0 (.lt (.var y) b) :: Γ) (substNumSO x (.var y) φ :: Δ)) :
    V1SOProof Γ (.bAll x b φ :: Δ) := by
  let y := max floor (max b.maxVar (max (maxNumVarSO φ) (max (maxNumList Γ) (maxNumList Δ)))) + 1
  exact .bAllR y ⟨by omega, by omega, fun _ mg => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList mg) (by omega),
    fun _ md => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList md) (by omega)⟩ (hp y (by omega) (by omega))

/-- Self-renaming a free string variable leaves an `SOForm` unchanged. -/
theorem renameFreeStrSO_self (Y : Nat) : ∀ φ : SOForm, renameFreeStrSO Y Y φ = φ := by
  have hT : ∀ t : NumTerm, renameStrTerm Y Y t = t := by
    intro t; induction t with
    | var _ | zero | one => rfl
    | len X => dsimp only [renameStrTerm]; by_cases h : X = Y <;> simp only [h, ↓reduceIte]
    | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => dsimp only [renameStrTerm]; rw [ih1, ih2]
  have hS0 : ∀ θ : SigmaB0Form, renameStrS0 Y Y θ = θ := by
    intro θ; induction θ with
    | eq _ _ | le _ _ | lt _ _ => dsimp only [renameStrS0]; rw [hT, hT]
    | mem _ X => dsimp only [renameStrS0]; rw [hT]; by_cases h : X = Y <;> simp only [h, ↓reduceIte]
    | const _ => rfl
    | neg _ ih => exact congrArg SigmaB0Form.neg ih
    | and _ _ ih1 ih2 => exact congrArg₂ SigmaB0Form.and ih1 ih2
    | or _ _ ih1 ih2 => exact congrArg₂ SigmaB0Form.or ih1 ih2
    | bAll _ _ _ ih | bEx _ _ _ ih => dsimp only [renameStrS0]; rw [hT, ih]
  intro φ; induction φ with
  | s0 θ => exact congrArg SOForm.s0 (hS0 θ)
  | and _ _ ih1 ih2 => exact congrArg₂ SOForm.and ih1 ih2
  | or _ _ ih1 ih2 => exact congrArg₂ SOForm.or ih1 ih2
  | bAll _ _ _ ih | bEx _ _ _ ih => dsimp only [renameFreeStrSO]; rw [hT, ih]
  | exStr X _ _ ih | allStr X _ _ ih =>
      dsimp only [renameFreeStrSO]; rw [hT]; by_cases h : X = Y <;> simp only [h, ↓reduceIte, ih]


/-! ## Section 2: Quantifier Congruence & Simultaneous Substitution (`applyOps`) -/

/-- Existential-string congruence implication in `V1SOProof`. -/
theorem v1_exStr_imp {Γ₀ : List SOForm} {Y : Nat} {t : NumTerm} {φ₁ φ₂ : SOForm}
    (floor : Nat := 0)
    (hp : ∀ Z : Nat, floor < Z → maxStrVarTerm t < Z → maxStrVarSO φ₁ < Z → maxStrVarSO φ₂ < Z →
      maxStrList Γ₀ < Z →
      V1SOProof (renameFreeStrSO Y Z φ₁ :: .s0 (.eq (.len Z) t) :: Γ₀) [renameFreeStrSO Y Z φ₂]) :
    V1SOProof (.exStr Y t φ₁ :: Γ₀) [.exStr Y t φ₂] := by
  let fl := max floor (max (maxStrVarTerm t) (max (maxStrVarSO φ₁) (max (maxStrVarSO φ₂) (maxStrList Γ₀))))
  refine v1_exStrL_any fl fun Z hZ _ =>
    .exStrR Z (soForm_freshStr_of_gt (by omega : maxStrVarSO φ₂ < Z)).2 (.ax List.mem_cons_self List.mem_cons_self)
      (v1_wSwapL (hp Z (by omega) (by omega) (by omega) (by omega) (by omega)))

/-- Bounded-existential number congruence implication in `V1SOProof`. -/
theorem v1_bEx_imp {Γ₀ : List SOForm} {x : Nat} {b : NumTerm} {φ₁ φ₂ : SOForm}
    (hp : ∀ y : Nat, b.maxVar < y → maxNumVarSO φ₁ < y → maxNumVarSO φ₂ < y → maxNumList Γ₀ < y →
      V1SOProof (substNumSO x (.var y) φ₁ :: .s0 (.lt (.var y) b) :: Γ₀) [substNumSO x (.var y) φ₂]) :
    V1SOProof (.bEx x b φ₁ :: Γ₀) [.bEx x b φ₂] := by
  let fl := max x (max b.maxVar (max (maxNumVarSO φ₁) (max (maxNumVarSO φ₂) (maxNumList Γ₀))))
  refine v1_bExL_any fl fun y hy _ =>
    .bExR (.var y) (noCaptureSubstSO_var_of_gt (by omega : maxNumVarSO φ₂ < y))
      (.ax List.mem_cons_self List.mem_cons_self)
      (v1_wSwapL (hp y (by omega) (by omega) (by omega) (by omega)))

/-- Bounded-universal number congruence implication in `V1SOProof`. -/
theorem v1_bAll_imp {Γ₀ : List SOForm} {x : Nat} {b : NumTerm} {φ₁ φ₂ : SOForm}
    (hp : ∀ y : Nat, b.maxVar < y → maxNumVarSO φ₁ < y → maxNumVarSO φ₂ < y → maxNumList Γ₀ < y →
      V1SOProof (.s0 (.lt (.var y) b) :: substNumSO x (.var y) φ₁ :: Γ₀) [substNumSO x (.var y) φ₂]) :
    V1SOProof (.bAll x b φ₁ :: Γ₀) [.bAll x b φ₂] := by
  let fl := max x (max b.maxVar (max (maxNumVarSO φ₁) (max (maxNumVarSO φ₂) (maxNumList Γ₀))))
  refine v1_bAllR_any fl fun y hy _ => v1_wSwapL
    (.bAllL (.var y) (noCaptureSubstSO_var_of_gt (by omega : maxNumVarSO φ₁ < y))
      (.ax List.mem_cons_self List.mem_cons_self)
      (v1_wSwapL (hp y (by omega) (by omega) (by omega) (by omega))))

/-- Closed `NumTerm` substitution above `maxVar = 0` leaves the term unchanged. -/
theorem substNum_term_of_maxVar_zero {x : Nat} {s : NumTerm} :
    ∀ t : NumTerm, t.maxVar = 0 → 0 < x → t.substNum x s = t
  | .var y, h, hx => by
      dsimp only [NumTerm.maxVar] at h; dsimp only [NumTerm.substNum]
      have hne : y ≠ x := by omega
      simp only [hne, ↓reduceIte]
  | .zero, _, _ | .one, _, _ | .len _, _, _ => rfl
  | .add t₁ t₂, h, hx | .mul t₁ t₂, h, hx => by
      dsimp only [NumTerm.maxVar] at h
      have h1 : t₁.maxVar = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_left _ _)
      have h2 : t₂.maxVar = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_right _ _)
      dsimp only [NumTerm.substNum]
      rw [substNum_term_of_maxVar_zero t₁ h1 hx, substNum_term_of_maxVar_zero t₂ h2 hx]

/-- Bounded existential string quantifier congruence in `V1Iff`. -/
theorem v1_exStr_congr {Γ₀ : List SOForm} {Y : Nat} {t₁ t₂ : NumTerm} {φ₁ φ₂ : SOForm}
    (floor : Nat := 0) (ht : V1SOProof Γ₀ [.s0 (.eq t₁ t₂)])
    (hp : ∀ Z : Nat, floor < Z → maxStrVarTerm t₁ < Z → maxStrVarTerm t₂ < Z →
      maxStrVarSO φ₁ < Z → maxStrVarSO φ₂ < Z → maxStrList Γ₀ < Z →
      V1Iff (.s0 (.eq (.len Z) t₁) :: Γ₀) (renameFreeStrSO Y Z φ₁) (renameFreeStrSO Y Z φ₂)) :
    V1Iff Γ₀ (.exStr Y t₁ φ₁) (.exStr Y t₂ φ₂) := by
  let fl := max floor (max (maxStrVarTerm t₁) (max (maxStrVarTerm t₂)
    (max (maxStrVarSO φ₁) (max (maxStrVarSO φ₂) (maxStrList Γ₀)))))
  constructor
  · refine v1_exStrL_any fl fun Z hZ _ => ?_
    have hEq := hp Z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine .exStrR Z (soForm_freshStr_of_gt (by omega : maxStrVarSO φ₂ < Z)).2
      (v1_cut1L (.s0 (.eq t₁ t₂)) (.weaken (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) (fun _ m =>
        m) ht)
        (v1_wL2 (v1_s0_1 (Γ := [.eq (.len Z) t₁, .eq t₁ t₂]) (d := .eq (.len Z) t₂) fun ρ σ h => by
          have a := h _ List.mem_cons_self; have b := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [satSigmaB0, decide_eq_true_eq] at a b ⊢; exact a.trans b)
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
      (v1_wSwapL hEq.1)
  · refine v1_exStrL_any fl fun Z hZ _ => ?_
    have hEq := hp Z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine v1_cut1L (.s0 (.eq (.len Z) t₁))
      (v1_cut1L (.s0 (.eq t₁ t₂)) (.weaken (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) (fun _ m =>
        m) ht)
        (v1_wL2 (v1_s0_1 (Γ := [.eq (.len Z) t₂, .eq t₁ t₂]) (d := .eq (.len Z) t₁) fun ρ σ h => by
          have a := h _ List.mem_cons_self; have b := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [satSigmaB0, decide_eq_true_eq] at a b ⊢; exact a.trans b.symm)
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
      (.exStrR Z (soForm_freshStr_of_gt (by omega : maxStrVarSO φ₁ < Z)).2 (.ax List.mem_cons_self List.mem_cons_self)
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (fun e => e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) fun m =>
          (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m' =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m'))) (fun _ m => m) hEq.2))

/-- Bounded universal string quantifier congruence in `V1Iff`. -/
theorem v1_allStr_congr {Γ₀ : List SOForm} {Y : Nat} {t₁ t₂ : NumTerm} {φ₁ φ₂ : SOForm}
    (floor : Nat := 0) (ht : V1SOProof Γ₀ [.s0 (.eq t₁ t₂)])
    (hp : ∀ Z : Nat, floor < Z → maxStrVarTerm t₁ < Z → maxStrVarTerm t₂ < Z →
      maxStrVarSO φ₁ < Z → maxStrVarSO φ₂ < Z → maxStrList Γ₀ < Z →
      V1Iff (.s0 (.eq (.len Z) t₁) :: Γ₀) (renameFreeStrSO Y Z φ₁) (renameFreeStrSO Y Z φ₂)) :
    V1Iff Γ₀ (.allStr Y t₁ φ₁) (.allStr Y t₂ φ₂) := by
  let fl := max floor (max (maxStrVarTerm t₁) (max (maxStrVarTerm t₂)
    (max (maxStrVarSO φ₁) (max (maxStrVarSO φ₂) (maxStrList Γ₀)))))
  constructor
  · refine v1_allStrR_any fl fun Z hZ _ => ?_
    have hEq := hp Z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine v1_cut1L (.s0 (.eq (.len Z) t₁))
      (v1_cut1L (.s0 (.eq t₁ t₂)) (.weaken (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) (fun _ m =>
        m) ht)
        (v1_wL2 (v1_s0_1 (Γ := [.eq (.len Z) t₂, .eq t₁ t₂]) (d := .eq (.len Z) t₁) fun ρ σ h => by
          have a := h _ List.mem_cons_self; have b := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [satSigmaB0, decide_eq_true_eq] at a b ⊢; exact a.trans b.symm)
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)) ?_
    refine .weaken (fun _ mg => (List.mem_cons.mp mg).elim
      (fun e => e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) fun m =>
      (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m' =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m'))) (fun _ m => m)
      (.allStrL Z (soForm_freshStr_of_gt (by omega : maxStrVarSO φ₁ < Z)).2
        (.ax List.mem_cons_self List.mem_cons_self) hEq.1)
  · refine v1_allStrR_any fl fun Z hZ _ => ?_
    have hEq := hp Z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine v1_wSwapL (.allStrL Z (soForm_freshStr_of_gt (by omega : maxStrVarSO φ₂ < Z)).2
      (v1_cut1L (.s0 (.eq t₁ t₂)) (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) ht)
        (v1_wR1 (v1_wL2 (v1_s0_1 (Γ := [.eq (.len Z) t₁, .eq t₁ t₂]) (d := .eq (.len Z) t₂) fun ρ σ h => by
          have a := h _ List.mem_cons_self; have b := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [satSigmaB0, decide_eq_true_eq] at a b ⊢; exact a.trans b)
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) List.mem_cons_self)) hEq.2)

/-- Bounded existential number quantifier congruence in `V1Iff`. -/
theorem v1_bEx_congr {Γ₀ : List SOForm} {x : Nat} {b₁ b₂ : NumTerm} {φ₁ φ₂ : SOForm}
    (floor : Nat := 0) (hb : V1SOProof Γ₀ [.s0 (.eq b₁ b₂)])
    (hp : ∀ y : Nat, floor < y → b₁.maxVar < y → b₂.maxVar < y → maxNumVarSO φ₁ < y → maxNumVarSO φ₂ < y →
      maxNumList Γ₀ < y →
      V1Iff (.s0 (.lt (.var y) b₁) :: Γ₀) (substNumSO x (.var y) φ₁) (substNumSO x (.var y) φ₂)) :
    V1Iff Γ₀ (.bEx x b₁ φ₁) (.bEx x b₂ φ₂) := by
  let fl := max floor (max x (max b₁.maxVar (max b₂.maxVar (max (maxNumVarSO φ₁) (max (maxNumVarSO φ₂)
    (maxNumList Γ₀))))))
  constructor
  · refine v1_bExL_any fl fun y hy _ => ?_
    have hEq := hp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h12 : V1SOProof [.s0 (.lt (.var y) b₁), .s0 (.eq b₁ b₂)] [.s0 (.lt (.var y) b₂)] :=
      v1_s0_1 (Γ := [.lt (.var y) b₁, .eq b₁ b₂]) (d := .lt (.var y) b₂) fun ρ σ h => by
        have a := h _ List.mem_cons_self; have b := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [satSigmaB0, decide_eq_true_eq] at a b ⊢; exact b ▸ a
    refine .bExR (.var y) (noCaptureSubstSO_var_of_gt (by omega : maxNumVarSO φ₂ < y))
      (v1_cut1L (.s0 (.eq b₁ b₂)) (.weaken (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) (fun _ m =>
        m) hb)
        (v1_wL2 h12 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
      (v1_wSwapL hEq.1)
  · refine v1_bExL_any fl fun y hy _ => ?_
    have hEq := hp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h21 : V1SOProof [.s0 (.lt (.var y) b₂), .s0 (.eq b₁ b₂)] [.s0 (.lt (.var y) b₁)] :=
      v1_s0_1 (Γ := [.lt (.var y) b₂, .eq b₁ b₂]) (d := .lt (.var y) b₁) fun ρ σ h => by
        have a := h _ List.mem_cons_self; have b := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [satSigmaB0, decide_eq_true_eq] at a b ⊢; exact b.symm ▸ a
    refine v1_cut1L (.s0 (.lt (.var y) b₁))
      (v1_cut1L (.s0 (.eq b₁ b₂)) (.weaken (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) (fun _ m =>
        m) hb)
        (v1_wL2 h21 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
      (.bExR (.var y) (noCaptureSubstSO_var_of_gt (by omega : maxNumVarSO φ₁ < y))
        (.ax List.mem_cons_self List.mem_cons_self)
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (fun e => e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) fun m =>
          (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m' =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m'))) (fun _ m => m) hEq.2))

/-- Bounded universal number quantifier congruence in `V1Iff`. -/
theorem v1_bAll_congr {Γ₀ : List SOForm} {x : Nat} {b₁ b₂ : NumTerm} {φ₁ φ₂ : SOForm}
    (floor : Nat := 0) (hb : V1SOProof Γ₀ [.s0 (.eq b₁ b₂)])
    (hp : ∀ y : Nat, floor < y → b₁.maxVar < y → b₂.maxVar < y → maxNumVarSO φ₁ < y → maxNumVarSO φ₂ < y →
      maxNumList Γ₀ < y →
      V1Iff (.s0 (.lt (.var y) b₁) :: Γ₀) (substNumSO x (.var y) φ₁) (substNumSO x (.var y) φ₂)) :
    V1Iff Γ₀ (.bAll x b₁ φ₁) (.bAll x b₂ φ₂) := by
  let fl := max floor (max x (max b₁.maxVar (max b₂.maxVar (max (maxNumVarSO φ₁) (max (maxNumVarSO φ₂)
    (maxNumList Γ₀))))))
  constructor
  · refine v1_bAllR_any fl fun y hy _ => ?_
    have hEq := hp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h21 : V1SOProof [.s0 (.lt (.var y) b₂), .s0 (.eq b₁ b₂)] [.s0 (.lt (.var y) b₁)] :=
      v1_s0_1 (Γ := [.lt (.var y) b₂, .eq b₁ b₂]) (d := .lt (.var y) b₁) fun ρ σ h => by
        have a := h _ List.mem_cons_self; have b := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [satSigmaB0, decide_eq_true_eq] at a b ⊢; exact b.symm ▸ a
    refine v1_cut1L (.s0 (.lt (.var y) b₁))
      (v1_cut1L (.s0 (.eq b₁ b₂)) (.weaken (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) (fun _ m =>
        m) hb)
        (v1_wL2 h21 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)) ?_
    refine .weaken (fun _ mg => (List.mem_cons.mp mg).elim
      (fun e => e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) fun m =>
      (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m' =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m'))) (fun _ m => m)
      (.bAllL (.var y) (noCaptureSubstSO_var_of_gt (by omega : maxNumVarSO φ₁ < y))
        (.ax List.mem_cons_self List.mem_cons_self) hEq.1)
  · refine v1_bAllR_any fl fun y hy _ => ?_
    have hEq := hp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h12 : V1SOProof [.s0 (.lt (.var y) b₁), .s0 (.eq b₁ b₂)] [.s0 (.lt (.var y) b₂)] :=
      v1_s0_1 (Γ := [.lt (.var y) b₁, .eq b₁ b₂]) (d := .lt (.var y) b₂) fun ρ σ h => by
        have a := h _ List.mem_cons_self; have b := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [satSigmaB0, decide_eq_true_eq] at a b ⊢; exact b ▸ a
    refine v1_wSwapL (.bAllL (.var y) (noCaptureSubstSO_var_of_gt (by omega : maxNumVarSO φ₂ < y))
      (v1_cut1L (.s0 (.eq b₁ b₂)) (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) hb)
        (v1_wR1 (v1_wL2 h12 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) List.mem_cons_self)) hEq.2)

/-- Atomic substitution or string-renaming operation applied to `SOForm`. -/
abbrev SubOp := Sum (Nat × NumTerm) (Nat × Nat)

/-- Apply a list of `SubOp` operations sequentially to a `NumTerm`. -/
def applyOpsTerm : List SubOp → NumTerm → NumTerm
  | [], t => t
  | .inl (x, s) :: ops, t => (applyOpsTerm ops t).substNum x s
  | .inr (Y, Z) :: ops, t => renameStrTerm Y Z (applyOpsTerm ops t)

/-- Apply a list of `SubOp` operations sequentially to a `SigmaB0Form`. -/
def applyOpsS0 : List SubOp → SigmaB0Form → SigmaB0Form
  | [], θ => θ
  | .inl (x, s) :: ops, θ => (applyOpsS0 ops θ).substNum x s
  | .inr (Y, Z) :: ops, θ => renameStrS0 Y Z (applyOpsS0 ops θ)

/-- Apply a list of `SubOp` operations sequentially to an `SOForm`. -/
def applyOps : List SubOp → SOForm → SOForm
  | [], φ => φ
  | .inl (x, s) :: ops, φ => substNumSO x s (applyOps ops φ)
  | .inr (Y, Z) :: ops, φ => renameFreeStrSO Y Z (applyOps ops φ)

/-- Evaluate a list of `SubOp` operations onto numeric and string environments. -/
def evalOps : List SubOp → (Nat → Nat) → (Nat → List Bool) → (Nat → Nat) × (Nat → List Bool)
  | [], ρ, σ => (ρ, σ)
  | .inl (x, s) :: ops, ρ, σ => evalOps ops (updateEnv ρ x (s.eval ρ σ)) σ
  | .inr (Y, Z) :: ops, ρ, σ => evalOps ops ρ (updateEnv σ Y (σ Z))

/-- Remove number substitutions targeting a shadowed bound variable `z`. -/
def filterNumOps (z : Nat) : List SubOp → List SubOp
  | [] => []
  | .inl (x, s) :: ops => if z = x then filterNumOps z ops else .inl (x, s) :: filterNumOps z ops
  | .inr p :: ops => .inr p :: filterNumOps z ops

/-- Remove string renamings targeting a shadowed bound variable `Y`. -/
def filterStrOps (Y : Nat) : List SubOp → List SubOp
  | [] => []
  | .inl p :: ops => .inl p :: filterStrOps Y ops
  | .inr (A, B) :: ops => if Y = A then filterStrOps Y ops else .inr (A, B) :: filterStrOps Y ops

/-- Side-condition ensuring no `SubOp` introduces capture for bound number variable `z`. -/
def opsAvoidNum (z : Nat) : List SubOp → Prop
  | [] => True
  | .inl (x, s) :: ops => (z ≠ x → hasNumVarTerm z s = false) ∧ opsAvoidNum z ops
  | .inr _ :: ops => opsAvoidNum z ops

/-- Side-condition ensuring no `SubOp` introduces capture for bound string variable `Y`. -/
def opsAvoidStr (Y : Nat) : List SubOp → Prop
  | [] => True
  | .inl (_, s) :: ops => s.hasStrVar Y = false ∧ opsAvoidStr Y ops
  | .inr (A, B) :: ops => (Y ≠ A → B ≠ Y) ∧ opsAvoidStr Y ops

/-- Capture-freeness predicate for applying `ops : List SubOp` to an `SOForm`. -/
def opsNoCapture : List SubOp → SOForm → Prop
  | _, .s0 _ => True
  | ops, .and φ ψ | ops, .or φ ψ => opsNoCapture ops φ ∧ opsNoCapture ops ψ
  | ops, .bAll z _ φ | ops, .bEx z _ φ => opsAvoidNum z ops ∧ opsNoCapture (filterNumOps z ops) φ
  | ops, .exStr Y _ φ | ops, .allStr Y _ φ => opsAvoidStr Y ops ∧ opsNoCapture (filterStrOps Y ops) φ

/-- Distribution of `applyOps` over `SOForm.s0`. -/
theorem applyOps_s0 (ops : List SubOp) (θ : SigmaB0Form) :
    applyOps ops (.s0 θ) = .s0 (applyOpsS0 ops θ) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op with
    | inl p => exact congrArg (substNumSO p.1 p.2) ih
    | inr p => exact congrArg (renameFreeStrSO p.1 p.2) ih

/-- Distribution of `applyOps` over `SOForm.and`. -/
theorem applyOps_and (ops : List SubOp) (φ ψ : SOForm) :
    applyOps ops (.and φ ψ) = .and (applyOps ops φ) (applyOps ops ψ) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op with
    | inl _ => dsimp only [applyOps]; rw [ih]; rfl
    | inr _ => dsimp only [applyOps]; rw [ih]; rfl

/-- Distribution of `applyOps` over `SOForm.or`. -/
theorem applyOps_or (ops : List SubOp) (φ ψ : SOForm) :
    applyOps ops (.or φ ψ) = .or (applyOps ops φ) (applyOps ops ψ) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op with
    | inl _ => dsimp only [applyOps]; rw [ih]; rfl
    | inr _ => dsimp only [applyOps]; rw [ih]; rfl

/-- Distribution of `applyOps` over bounded number existential `SOForm.bEx`. -/
theorem applyOps_bEx (ops : List SubOp) (z : Nat) (b : NumTerm) (φ : SOForm) :
    applyOps ops (.bEx z b φ) = .bEx z (applyOpsTerm ops b) (applyOps (filterNumOps z ops) φ) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op with
    | inl p =>
        dsimp only [applyOps, applyOpsTerm, filterNumOps]; rw [ih]; dsimp only [substNumSO]
        rcases Decidable.em (z = p.1) with h | h <;> simp only [h, ↓reduceIte, applyOps]
    | inr _ => dsimp only [applyOps, applyOpsTerm, filterNumOps]; rw [ih]; rfl

/-- Distribution of `applyOps` over bounded number universal `SOForm.bAll`. -/
theorem applyOps_bAll (ops : List SubOp) (z : Nat) (b : NumTerm) (φ : SOForm) :
    applyOps ops (.bAll z b φ) = .bAll z (applyOpsTerm ops b) (applyOps (filterNumOps z ops) φ) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op with
    | inl p =>
        dsimp only [applyOps, applyOpsTerm, filterNumOps]; rw [ih]; dsimp only [substNumSO]
        rcases Decidable.em (z = p.1) with h | h <;> simp only [h, ↓reduceIte, applyOps]
    | inr _ => dsimp only [applyOps, applyOpsTerm, filterNumOps]; rw [ih]; rfl

/-- Distribution of `applyOps` over bounded string existential `SOForm.exStr`. -/
theorem applyOps_exStr (ops : List SubOp) (Y : Nat) (t : NumTerm) (φ : SOForm) :
    applyOps ops (.exStr Y t φ) = .exStr Y (applyOpsTerm ops t) (applyOps (filterStrOps Y ops) φ) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op with
    | inl _ => dsimp only [applyOps, applyOpsTerm, filterStrOps]; rw [ih]; rfl
    | inr p =>
        dsimp only [applyOps, applyOpsTerm, filterStrOps]; rw [ih]; dsimp only [renameFreeStrSO]
        rcases Decidable.em (Y = p.1) with h | h <;> simp only [h, ↓reduceIte, applyOps]

/-- Distribution of `applyOps` over bounded string universal `SOForm.allStr`. -/
theorem applyOps_allStr (ops : List SubOp) (Y : Nat) (t : NumTerm) (φ : SOForm) :
    applyOps ops (.allStr Y t φ) = .allStr Y (applyOpsTerm ops t) (applyOps (filterStrOps Y ops) φ) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op with
    | inl _ => dsimp only [applyOps, applyOpsTerm, filterStrOps]; rw [ih]; rfl
    | inr p =>
        dsimp only [applyOps, applyOpsTerm, filterStrOps]; rw [ih]; dsimp only [renameFreeStrSO]
        rcases Decidable.em (Y = p.1) with h | h <;> simp only [h, ↓reduceIte, applyOps]

/-- Semantic evaluation of `applyOpsTerm ops t` via `evalOps`. -/
theorem eval_applyOpsTerm : ∀ (ops : List SubOp) (t : NumTerm) (ρ : Nat → Nat) (σ : Nat → List Bool),
    (applyOpsTerm ops t).eval ρ σ = t.eval (evalOps ops ρ σ).1 (evalOps ops ρ σ).2
  | [], _, _, _ => rfl
  | .inl (x, s) :: ops, t, ρ, σ => by
      dsimp only [applyOpsTerm, evalOps]
      have hs : ((applyOpsTerm ops t).substNum x s).eval ρ σ =
          (applyOpsTerm ops t).eval (updateEnv ρ x (s.eval ρ σ)) σ := by
        generalize applyOpsTerm ops t = u
        induction u with
        | var z =>
            dsimp only [NumTerm.substNum]; rcases Decidable.em (z = x) with rfl | h
            · simp only [↓reduceIte, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            · simp only [h, ↓reduceIte, NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ h]
        | zero | one | len _ => rfl
        | add _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
        | mul _ _ ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2
      rw [hs, eval_applyOpsTerm ops t]
  | .inr (Y, Z) :: ops, t, ρ, σ => by
      dsimp only [applyOpsTerm, evalOps]
      have hr : (renameStrTerm Y Z (applyOpsTerm ops t)).eval ρ σ =
          (applyOpsTerm ops t).eval ρ (updateEnv σ Y (σ Z)) := by
        generalize applyOpsTerm ops t = u
        induction u with
        | var _ | zero | one => rfl
        | len X =>
            dsimp only [renameStrTerm]; rcases Decidable.em (X = Y) with rfl | h
            · simp only [↓reduceIte, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            · simp only [h, ↓reduceIte, NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ h]
        | add _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
        | mul _ _ ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2
      rw [hr, eval_applyOpsTerm ops t]

/-- Semantic evaluation of `applyOpsS0 ops θ` via `evalOps`. -/
theorem sat_applyOpsS0 : ∀ (ops : List SubOp) (θ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → List Bool),
    satSigmaB0 ρ σ (applyOpsS0 ops θ) = satSigmaB0 (evalOps ops ρ σ).1 (evalOps ops ρ σ).2 θ
  | [], _, _, _ => rfl
  | .inl (x, s) :: ops, θ, ρ, σ => by
      dsimp only [applyOpsS0, evalOps]; rw [satSigmaB0_substNum, sat_applyOpsS0 ops θ]
  | .inr (Y, Z) :: ops, θ, ρ, σ => by
      dsimp only [applyOpsS0, evalOps]
      have h : satSigmaB0 ρ σ (renameStrS0 Y Z (applyOpsS0 ops θ)) = true ↔
          satSigmaB0 ρ (updateEnv σ Y (σ Z)) (applyOpsS0 ops θ) = true :=
        soSat_renameFreeStrSO (Y := Y) (Z := Z) (φ := .s0 (applyOpsS0 ops θ)) rfl ρ σ
      rw [Bool.eq_iff_iff.mpr h, sat_applyOpsS0 ops θ]

/-- Updating an unused number variable leaves `NumTerm.evalLen` unchanged. -/
theorem evalLen_updateNum_unused {z : Nat} (v : Nat) (ρ L : Nat → Nat) :
    ∀ {t : NumTerm}, hasNumVarTerm z t = false → t.evalLen (updateEnv ρ z v) L = t.evalLen ρ L
  | .var x, h => by
      dsimp only [hasNumVarTerm] at h; dsimp only [NumTerm.evalLen]
      exact updateEnv_ne _ _ (decide_eq_false_iff_not.mp h)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h => by
      simp only [hasNumVarTerm, Bool.or_eq_false_iff] at h
      exact congrArg₂ (· + ·) (evalLen_updateNum_unused v ρ L h.1) (evalLen_updateNum_unused v ρ L h.2)
  | .mul t₁ t₂, h => by
      simp only [hasNumVarTerm, Bool.or_eq_false_iff] at h
      exact congrArg₂ (· * ·) (evalLen_updateNum_unused v ρ L h.1) (evalLen_updateNum_unused v ρ L h.2)

/-- Updating an unused number variable leaves `NumTerm.eval` unchanged. -/
theorem eval_updateNum_unused_term {z : Nat} (v : Nat) (ρ : Nat → Nat) (σ : Nat → List Bool)
    {t : NumTerm} (h : hasNumVarTerm z t = false) : t.eval (updateEnv ρ z v) σ = t.eval ρ σ :=
  evalLen_updateNum_unused v ρ (fun X => (σ X).length) h

/-- Updating an unused string variable leaves `NumTerm.eval` unchanged. -/
theorem eval_updateStr_unused_term {Y : Nat} (w : List Bool) (ρ : Nat → Nat) (σ : Nat → List Bool) :
    ∀ {t : NumTerm}, t.hasStrVar Y = false → t.eval ρ (updateEnv σ Y w) = t.eval ρ σ
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len X, h => by
      dsimp only [NumTerm.hasStrVar] at h; dsimp only [NumTerm.eval, NumTerm.evalLen]
      exact congrArg List.length (updateEnv_ne _ _ (decide_eq_false_iff_not.mp h))
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ (· + ·) (eval_updateStr_unused_term w ρ σ h.1) (eval_updateStr_unused_term w ρ σ h.2)
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ (· * ·) (eval_updateStr_unused_term w ρ σ h.1) (eval_updateStr_unused_term w ρ σ h.2)

private theorem evalOps_filterNumOps (z v : Nat) : ∀ (ops : List SubOp) (ρ : Nat → Nat) (σ : Nat → List Bool),
    opsAvoidNum z ops →
    evalOps (filterNumOps z ops) (updateEnv ρ z v) σ =
      (updateEnv (evalOps ops ρ σ).1 z v, (evalOps ops ρ σ).2)
  | [], _, _, _ => rfl
  | .inl (x, s) :: ops, ρ, σ, ⟨hs, ho⟩ => by
      dsimp only [filterNumOps, evalOps]
      rcases Decidable.em (z = x) with rfl | hzx
      · simp only [↓reduceIte]
        have h1 := evalOps_filterNumOps z v ops (updateEnv ρ z (s.eval ρ σ)) σ ho
        rwa [updateEnv_idem] at h1
      · simp only [hzx, ↓reduceIte, evalOps, eval_updateNum_unused_term v ρ σ (hs hzx)]
        rw [updateEnv_comm _ v _ hzx]
        exact evalOps_filterNumOps z v ops (updateEnv ρ x (s.eval ρ σ)) σ ho
  | .inr (Y, Z) :: ops, ρ, σ, ho => evalOps_filterNumOps z v ops ρ (updateEnv σ Y (σ Z)) ho

private theorem evalOps_filterStrOps (Y : Nat) (w : List Bool) :
    ∀ (ops : List SubOp) (ρ : Nat → Nat) (σ : Nat → List Bool),
    opsAvoidStr Y ops →
    evalOps (filterStrOps Y ops) ρ (updateEnv σ Y w) =
      ((evalOps ops ρ σ).1, updateEnv (evalOps ops ρ σ).2 Y w)
  | [], _, _, _ => rfl
  | .inl (x, s) :: ops, ρ, σ, ⟨hs, ho⟩ => by
      dsimp only [filterStrOps, evalOps]
      rw [eval_updateStr_unused_term w ρ σ hs]
      exact evalOps_filterStrOps Y w ops (updateEnv ρ x (s.eval ρ σ)) σ ho
  | .inr (A, B) :: ops, ρ, σ, ⟨hB, ho⟩ => by
      dsimp only [filterStrOps, evalOps]
      rcases Decidable.em (Y = A) with rfl | hYA
      · simp only [↓reduceIte]
        have h1 := evalOps_filterStrOps Y w ops ρ (updateEnv σ Y (σ B)) ho
        rwa [updateEnv_idem] at h1
      · simp only [hYA, ↓reduceIte, evalOps, updateEnv_ne _ _ (hB hYA)]
        rw [updateEnv_comm _ w _ hYA]
        exact evalOps_filterStrOps Y w ops ρ (updateEnv σ A (σ B)) ho

/-- Any number variable strictly above `t.maxVar` is absent from `t`. -/
theorem hasNumVarTerm_false_of_gt {t : NumTerm} {z : Nat} (h : t.maxVar < z) :
    hasNumVarTerm z t = false := by
  induction t with
  | var x => dsimp [NumTerm.maxVar] at h; exact decide_eq_false (Nat.ne_of_lt h)
  | zero | one | len _ => rfl
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      dsimp [NumTerm.maxVar] at h; dsimp [hasNumVarTerm]
      rw [ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl

/-- Empty substitution list `[]` is capture-free on every `SOForm`. -/
theorem opsNoCapture_nil : ∀ φ : SOForm, opsNoCapture [] φ
  | .s0 _ => trivial
  | .and φ ψ | .or φ ψ => ⟨opsNoCapture_nil φ, opsNoCapture_nil ψ⟩
  | .bAll _ _ φ | .bEx _ _ φ | .exStr _ _ φ | .allStr _ _ φ => ⟨trivial, opsNoCapture_nil φ⟩

/-- Single-variable substitution is capture-free under `noCaptureSubstSO`. -/
theorem opsNoCapture_single_num {x : Nat} {s : NumTerm} : ∀ {φ : SOForm},
    noCaptureSubstSO x s φ = true → opsNoCapture [.inl (x, s)] φ
  | .s0 _, _ => trivial
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [noCaptureSubstSO, Bool.and_eq_true] at h
      exact ⟨opsNoCapture_single_num h.1, opsNoCapture_single_num h.2⟩
  | .bAll z _ φ, h | .bEx z _ φ, h => by
      dsimp only [noCaptureSubstSO] at h
      dsimp only [opsNoCapture, opsAvoidNum, filterNumOps]
      rcases Decidable.em (z = x) with rfl | hzx
      · simp only [↓reduceIte]
        exact ⟨⟨fun hne => absurd rfl hne, trivial⟩, opsNoCapture_nil φ⟩
      · simp only [hzx, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
        simp only [hzx, ↓reduceIte]
        exact ⟨⟨fun _ => h.1, trivial⟩, opsNoCapture_single_num h.2⟩
  | .exStr Y _ φ, h | .allStr Y _ φ, h => by
      simp only [noCaptureSubstSO, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨⟨h.1, trivial⟩, opsNoCapture_single_num h.2⟩

/-- Prepending a fresh variable substitution `.inl (x, .var y)` preserves `opsNoCapture`. -/
theorem opsNoCapture_cons_num {x y : Nat} : ∀ {ops : List SubOp} {φ : SOForm},
    maxNumVarSO φ < y → opsNoCapture ops φ → opsNoCapture (.inl (x, .var y) :: ops) φ
  | _, .s0 _, _, _ => trivial
  | _, .and _ _, hy, ⟨h1, h2⟩ | _, .or _ _, hy, ⟨h1, h2⟩ =>
      ⟨opsNoCapture_cons_num (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy) h1,
       opsNoCapture_cons_num (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy) h2⟩
  | _, .bAll z _ _, hy, ⟨hz, hφ⟩ | _, .bEx z _ _, hy, ⟨hz, hφ⟩ => by
      dsimp [maxNumVarSO] at hy
      refine ⟨⟨fun _ => by dsimp [hasNumVarTerm]; exact decide_eq_false (Nat.ne_of_gt (Nat.lt_of_le_of_lt
        (Nat.le_max_left _ _) hy)), hz⟩, ?_⟩
      dsimp only [filterNumOps]
      rcases Decidable.em (z = x) with rfl | h
      · simp only [↓reduceIte]; exact hφ
      · simp only [h, ↓reduceIte]
        exact opsNoCapture_cons_num (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_max_right _ _)) hy) hφ
  | _, .exStr _ _ _, hy, ⟨hY, hφ⟩ | _, .allStr _ _ _, hy, ⟨hY, hφ⟩ =>
      ⟨⟨rfl, hY⟩, opsNoCapture_cons_num (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy) hφ⟩

/-- Prepending a fresh string renaming `.inr (Y, Z)` preserves `opsNoCapture`. -/
theorem opsNoCapture_cons_str {Y Z : Nat} : ∀ {ops : List SubOp} {φ : SOForm},
    maxStrVarSO φ < Z → opsNoCapture ops φ → opsNoCapture (.inr (Y, Z) :: ops) φ
  | _, .s0 _, _, _ => trivial
  | _, .and _ _, hZ, ⟨h1, h2⟩ | _, .or _ _, hZ, ⟨h1, h2⟩ =>
      ⟨opsNoCapture_cons_str (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZ) h1,
       opsNoCapture_cons_str (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hZ) h2⟩
  | _, .bAll _ _ _, hZ, ⟨hz, hφ⟩ | _, .bEx _ _ _, hZ, ⟨hz, hφ⟩ =>
      ⟨hz, opsNoCapture_cons_str (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hZ) hφ⟩
  | _, .exStr X _ _, hZ, ⟨hX, hφ⟩ | _, .allStr X _ _, hZ, ⟨hX, hφ⟩ => by
      dsimp [maxStrVarSO] at hZ
      refine ⟨⟨fun _ => Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZ), hX⟩, ?_⟩
      dsimp only [filterStrOps]
      rcases Decidable.em (X = Y) with rfl | h
      · simp only [↓reduceIte]; exact hφ
      · simp only [h, ↓reduceIte]
        exact opsNoCapture_cons_str (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_max_right _ _)) hZ) hφ

/-- Decidable check whether first-sort number variable `x` occurs free in a `SigmaB0Form`. -/
def hasFreeNumS0 (x : Nat) : SigmaB0Form → Bool
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => hasNumVarTerm x t₁ || hasNumVarTerm x t₂
  | .mem t _ => hasNumVarTerm x t
  | .const _ => false
  | .neg φ => hasFreeNumS0 x φ
  | .and φ ψ | .or φ ψ => hasFreeNumS0 x φ || hasFreeNumS0 x ψ
  | .bAll z b φ | .bEx z b φ => hasNumVarTerm x b || (if z = x then false else hasFreeNumS0 x φ)

/-- Decidable check whether first-sort number variable `x` occurs free in an `SOForm`. -/
def hasFreeNumSO (x : Nat) : SOForm → Bool
  | .s0 θ => hasFreeNumS0 x θ
  | .and φ ψ | .or φ ψ => hasFreeNumSO x φ || hasFreeNumSO x ψ
  | .bAll z b φ | .bEx z b φ => hasNumVarTerm x b || (if z = x then false else hasFreeNumSO x φ)
  | .exStr _ t φ | .allStr _ t φ => hasNumVarTerm x t || hasFreeNumSO x φ

private theorem evalTerm_congr_free {t : NumTerm} {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → List Bool}
    (hN : ∀ x, hasNumVarTerm x t = true → ρ₁ x = ρ₂ x)
    (hS : ∀ X, t.hasStrVar X = true → σ₁ X = σ₂ X) :
    t.eval ρ₁ σ₁ = t.eval ρ₂ σ₂ := by
  induction t with
  | var x => exact hN x (decide_eq_true rfl)
  | zero | one => rfl
  | len X => exact congrArg List.length (hS X (decide_eq_true rfl))
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      exact congrArg₂ _
        (ih1 (fun x hx => hN x (by simp [hasNumVarTerm, hx])) (fun X hX => hS X (by simp [NumTerm.hasStrVar, hX])))
        (ih2 (fun x hx => hN x (by simp [hasNumVarTerm, hx])) (fun X hX => hS X (by simp [NumTerm.hasStrVar, hX])))

private theorem satS0_congr_free : ∀ {θ : SigmaB0Form} {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → List Bool},
    (∀ x, hasFreeNumS0 x θ = true → ρ₁ x = ρ₂ x) →
    (∀ X, θ.hasStrVar X = true → σ₁ X = σ₂ X) →
    satSigmaB0 ρ₁ σ₁ θ = satSigmaB0 ρ₂ σ₂ θ
  | .eq t₁ t₂, _, _, _, _, hN, hS => by
      dsimp only [satSigmaB0]
      rw [evalTerm_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
          (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX])),
        evalTerm_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
          (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX]))]
  | .le t₁ t₂, _, _, _, _, hN, hS => by
      dsimp only [satSigmaB0]
      rw [evalTerm_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
          (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX])),
        evalTerm_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
          (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX]))]
  | .lt t₁ t₂, _, _, _, _, hN, hS => by
      dsimp only [satSigmaB0]
      rw [evalTerm_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
          (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX])),
        evalTerm_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
          (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX]))]
  | .mem t X, _, _, _, _, hN, hS => by
      dsimp only [satSigmaB0]
      rw [evalTerm_congr_free hN (fun Y hY => hS Y (by simp [SigmaB0Form.hasStrVar, hY])),
        hS X (by simp [SigmaB0Form.hasStrVar])]
  | .const _, _, _, _, _, _, _ => rfl
  | .neg _, _, _, _, _, hN, hS => congrArg (!·) (satS0_congr_free hN hS)
  | .and _ _, _, _, _, _, hN, hS =>
      congrArg₂ Bool.and
        (satS0_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
          (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX])))
        (satS0_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
          (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX])))
  | .or _ _, _, _, _, _, hN, hS =>
      congrArg₂ Bool.or
        (satS0_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
          (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX])))
        (satS0_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
          (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX])))
  | .bAll z b φ, ρ₁, ρ₂, σ₁, σ₂, hN, hS => by
      dsimp only [satSigmaB0]
      rw [evalTerm_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
        (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX]))]
      apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_range]
      refine forall_congr' fun j => imp_congr Iff.rfl ?_
      rw [satS0_congr_free (ρ₁ := updateEnv ρ₁ z j) (ρ₂ := updateEnv ρ₂ z j) (σ₁ := σ₁) (σ₂ := σ₂) (fun x hx => by
          rcases Decidable.em (x = z) with rfl | hxz
          · rw [updateEnv_same, updateEnv_same]
          · rw [updateEnv_ne _ _ hxz, updateEnv_ne _ _ hxz]
            exact hN x (by dsimp [hasFreeNumS0]; simp [Ne.symm hxz, hx]))
        (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX]))]
  | .bEx z b φ, ρ₁, ρ₂, σ₁, σ₂, hN, hS => by
      dsimp only [satSigmaB0]
      rw [evalTerm_congr_free (fun x hx => hN x (by simp [hasFreeNumS0, hx]))
        (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX]))]
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
      refine exists_congr fun j => and_congr Iff.rfl ?_
      rw [satS0_congr_free (ρ₁ := updateEnv ρ₁ z j) (ρ₂ := updateEnv ρ₂ z j) (σ₁ := σ₁) (σ₂ := σ₂) (fun x hx => by
          rcases Decidable.em (x = z) with rfl | hxz
          · rw [updateEnv_same, updateEnv_same]
          · rw [updateEnv_ne _ _ hxz, updateEnv_ne _ _ hxz]
            exact hN x (by dsimp [hasFreeNumS0]; simp [Ne.symm hxz, hx]))
        (fun X hX => hS X (by simp [SigmaB0Form.hasStrVar, hX]))]

/-- Extensional congruence for `applyOps`: equal free-variable environments yield `V1Iff`. -/
theorem v1_applyOps_congr : ∀ (φ : SOForm) (ops₁ ops₂ : List SubOp),
    opsNoCapture ops₁ φ → opsNoCapture ops₂ φ →
    (∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      (∀ x, hasFreeNumSO x φ = true → (evalOps ops₁ ρ σ).1 x = (evalOps ops₂ ρ σ).1 x) ∧
      (∀ X, hasFreeStrSO X φ = true → (evalOps ops₁ ρ σ).2 X = (evalOps ops₂ ρ σ).2 X)) →
    V1Iff [] (applyOps ops₁ φ) (applyOps ops₂ φ)
  | .s0 θ, ops₁, ops₂, _, _, hEq => by
      rw [applyOps_s0, applyOps_s0]
      have hsem : ∀ ρ σ, satSigmaB0 ρ σ (applyOpsS0 ops₁ θ) = satSigmaB0 ρ σ (applyOpsS0 ops₂ θ) := fun ρ σ => by
        rw [sat_applyOpsS0, sat_applyOpsS0]
        exact satS0_congr_free (hEq ρ σ).1 (hEq ρ σ).2
      exact ⟨v1_s0_1 (Γ := [applyOpsS0 ops₁ θ]) (d := applyOpsS0 ops₂ θ)
          (fun ρ σ hall => hsem ρ σ ▸ hall _ List.mem_cons_self),
        v1_s0_1 (Γ := [applyOpsS0 ops₂ θ]) (d := applyOpsS0 ops₁ θ)
          (fun ρ σ hall => (hsem ρ σ).symm ▸ hall _ List.mem_cons_self)⟩
  | .and φ ψ, ops₁, ops₂, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩, hEq => by
      rw [applyOps_and, applyOps_and]
      exact (v1_applyOps_congr φ ops₁ ops₂ h1a h2a fun ρ σ =>
          ⟨fun x hx => (hEq ρ σ).1 x (by simp [hasFreeNumSO, hx]),
           fun X hX => (hEq ρ σ).2 X (by simp [hasFreeStrSO, hX])⟩).and
        (v1_applyOps_congr ψ ops₁ ops₂ h1b h2b fun ρ σ =>
          ⟨fun x hx => (hEq ρ σ).1 x (by simp [hasFreeNumSO, hx]),
           fun X hX => (hEq ρ σ).2 X (by simp [hasFreeStrSO, hX])⟩)
  | .or φ ψ, ops₁, ops₂, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩, hEq => by
      rw [applyOps_or, applyOps_or]
      exact (v1_applyOps_congr φ ops₁ ops₂ h1a h2a fun ρ σ =>
          ⟨fun x hx => (hEq ρ σ).1 x (by simp [hasFreeNumSO, hx]),
           fun X hX => (hEq ρ σ).2 X (by simp [hasFreeStrSO, hX])⟩).or
        (v1_applyOps_congr ψ ops₁ ops₂ h1b h2b fun ρ σ =>
          ⟨fun x hx => (hEq ρ σ).1 x (by simp [hasFreeNumSO, hx]),
           fun X hX => (hEq ρ σ).2 X (by simp [hasFreeStrSO, hX])⟩)
  | .bEx z b φ, ops₁, ops₂, ⟨h1z, h1φ⟩, ⟨h2z, h2φ⟩, hEq => by
      rw [applyOps_bEx, applyOps_bEx]
      refine v1_bEx_congr (floor := maxNumVarSO φ)
        (v1_s0_1 (Γ := []) (d := .eq (applyOpsTerm ops₁ b) (applyOpsTerm ops₂ b)) fun ρ σ _ => by
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq, eval_applyOpsTerm, eval_applyOpsTerm]
          exact evalTerm_congr_free (fun x hx => (hEq ρ σ).1 x (by simp [hasFreeNumSO, hx]))
            (fun X hX => (hEq ρ σ).2 X (by simp [hasFreeStrSO, hX])))
        fun y hyf _ _ _ _ _ =>
        (v1_applyOps_congr φ (.inl (z, .var y) :: filterNumOps z ops₁) (.inl (z, .var y) :: filterNumOps z ops₂)
          (opsNoCapture_cons_num hyf h1φ) (opsNoCapture_cons_num hyf h2φ) fun ρ σ => by
            dsimp only [evalOps]
            rw [evalOps_filterNumOps z _ ops₁ ρ σ h1z, evalOps_filterNumOps z _ ops₂ ρ σ h2z]
            dsimp only
            exact ⟨fun x hx => by
                rcases Decidable.em (x = z) with rfl | hxz
                · rw [updateEnv_same, updateEnv_same]
                · rw [updateEnv_ne _ _ hxz, updateEnv_ne _ _ hxz]
                  exact (hEq ρ σ).1 x (by dsimp [hasFreeNumSO]; simp [Ne.symm hxz, hx]),
              fun X hX => (hEq ρ σ).2 X (by simp [hasFreeStrSO, hX])⟩).weaken
          (fun _ m => False.elim (List.not_mem_nil m))
  | .bAll z b φ, ops₁, ops₂, ⟨h1z, h1φ⟩, ⟨h2z, h2φ⟩, hEq => by
      rw [applyOps_bAll, applyOps_bAll]
      refine v1_bAll_congr (floor := maxNumVarSO φ)
        (v1_s0_1 (Γ := []) (d := .eq (applyOpsTerm ops₁ b) (applyOpsTerm ops₂ b)) fun ρ σ _ => by
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq, eval_applyOpsTerm, eval_applyOpsTerm]
          exact evalTerm_congr_free (fun x hx => (hEq ρ σ).1 x (by simp [hasFreeNumSO, hx]))
            (fun X hX => (hEq ρ σ).2 X (by simp [hasFreeStrSO, hX])))
        fun y hyf _ _ _ _ _ =>
        (v1_applyOps_congr φ (.inl (z, .var y) :: filterNumOps z ops₁) (.inl (z, .var y) :: filterNumOps z ops₂)
          (opsNoCapture_cons_num hyf h1φ) (opsNoCapture_cons_num hyf h2φ) fun ρ σ => by
            dsimp only [evalOps]
            rw [evalOps_filterNumOps z _ ops₁ ρ σ h1z, evalOps_filterNumOps z _ ops₂ ρ σ h2z]
            dsimp only
            exact ⟨fun x hx => by
                rcases Decidable.em (x = z) with rfl | hxz
                · rw [updateEnv_same, updateEnv_same]
                · rw [updateEnv_ne _ _ hxz, updateEnv_ne _ _ hxz]
                  exact (hEq ρ σ).1 x (by dsimp [hasFreeNumSO]; simp [Ne.symm hxz, hx]),
              fun X hX => (hEq ρ σ).2 X (by simp [hasFreeStrSO, hX])⟩).weaken
          (fun _ m => False.elim (List.not_mem_nil m))
  | .exStr Y t φ, ops₁, ops₂, ⟨h1Y, h1φ⟩, ⟨h2Y, h2φ⟩, hEq => by
      rw [applyOps_exStr, applyOps_exStr]
      refine v1_exStr_congr (floor := maxStrVarSO φ)
        (v1_s0_1 (Γ := []) (d := .eq (applyOpsTerm ops₁ t) (applyOpsTerm ops₂ t)) fun ρ σ _ => by
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq, eval_applyOpsTerm, eval_applyOpsTerm]
          exact evalTerm_congr_free (fun x hx => (hEq ρ σ).1 x (by simp [hasFreeNumSO, hx]))
            (fun X hX => (hEq ρ σ).2 X (by simp [hasFreeStrSO, hX])))
        fun Z hZf _ _ _ _ _ =>
        (v1_applyOps_congr φ (.inr (Y, Z) :: filterStrOps Y ops₁) (.inr (Y, Z) :: filterStrOps Y ops₂)
          (opsNoCapture_cons_str hZf h1φ) (opsNoCapture_cons_str hZf h2φ) fun ρ σ => by
            dsimp only [evalOps]
            rw [evalOps_filterStrOps Y _ ops₁ ρ σ h1Y, evalOps_filterStrOps Y _ ops₂ ρ σ h2Y]
            dsimp only
            exact ⟨fun x hx => (hEq ρ σ).1 x (by simp [hasFreeNumSO, hx]),
              fun X hX => by
                rcases Decidable.em (X = Y) with rfl | hXY
                · rw [updateEnv_same, updateEnv_same]
                · rw [updateEnv_ne _ _ hXY, updateEnv_ne _ _ hXY]
                  exact (hEq ρ σ).2 X (by dsimp [hasFreeStrSO]; simp [Ne.symm hXY, hX])⟩).weaken
          (fun _ m => False.elim (List.not_mem_nil m))
  | .allStr Y t φ, ops₁, ops₂, ⟨h1Y, h1φ⟩, ⟨h2Y, h2φ⟩, hEq => by
      rw [applyOps_allStr, applyOps_allStr]
      refine v1_allStr_congr (floor := maxStrVarSO φ)
        (v1_s0_1 (Γ := []) (d := .eq (applyOpsTerm ops₁ t) (applyOpsTerm ops₂ t)) fun ρ σ _ => by
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq, eval_applyOpsTerm, eval_applyOpsTerm]
          exact evalTerm_congr_free (fun x hx => (hEq ρ σ).1 x (by simp [hasFreeNumSO, hx]))
            (fun X hX => (hEq ρ σ).2 X (by simp [hasFreeStrSO, hX])))
        fun Z hZf _ _ _ _ _ =>
        (v1_applyOps_congr φ (.inr (Y, Z) :: filterStrOps Y ops₁) (.inr (Y, Z) :: filterStrOps Y ops₂)
          (opsNoCapture_cons_str hZf h1φ) (opsNoCapture_cons_str hZf h2φ) fun ρ σ => by
            dsimp only [evalOps]
            rw [evalOps_filterStrOps Y _ ops₁ ρ σ h1Y, evalOps_filterStrOps Y _ ops₂ ρ σ h2Y]
            dsimp only
            exact ⟨fun x hx => (hEq ρ σ).1 x (by simp [hasFreeNumSO, hx]),
              fun X hX => by
                rcases Decidable.em (X = Y) with rfl | hXY
                · rw [updateEnv_same, updateEnv_same]
                · rw [updateEnv_ne _ _ hXY, updateEnv_ne _ _ hXY]
                  exact (hEq ρ σ).2 X (by dsimp [hasFreeStrSO]; simp [Ne.symm hXY, hX])⟩).weaken
          (fun _ m => False.elim (List.not_mem_nil m))

/-! ### Free-Variable Absence, Substitution Elimination, and Arithmetic Existence Helpers -/

/-- Substituting an unused free number variable is provably equivalent to the original formula. -/
theorem v1_substNumSO_unused_iff {x : Nat} {s : NumTerm} {φ : SOForm}
    (hfree : hasFreeNumSO x φ = false) (hcap : noCaptureSubstSO x s φ = true) :
    V1Iff [] (substNumSO x s φ) φ :=
  v1_applyOps_congr φ [.inl (x, s)] [] (opsNoCapture_single_num hcap) (opsNoCapture_nil φ) fun ρ σ =>
    ⟨fun z hz => by
      have hzx : z ≠ x := fun e => by rw [e, hfree] at hz; exact Bool.noConfusion hz
      exact updateEnv_ne _ _ hzx, fun _ _ => rfl⟩

/-- Single string renaming is capture-free when the target is not bound. -/
theorem opsNoCapture_single_str {Y Z : Nat} : ∀ {φ : SOForm},
    hasBoundStrSO Z φ = false → opsNoCapture [.inr (Y, Z)] φ
  | .s0 _, _ => trivial
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [hasBoundStrSO, Bool.or_eq_false_iff] at h
      exact ⟨opsNoCapture_single_str h.1, opsNoCapture_single_str h.2⟩
  | .bAll _ _ φ, h | .bEx _ _ φ, h => ⟨trivial, opsNoCapture_single_str h⟩
  | .exStr X _ φ, h | .allStr X _ φ, h => by
      simp only [hasBoundStrSO, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [opsNoCapture, opsAvoidStr, filterStrOps]
      refine ⟨⟨fun _ => Ne.symm h.1, trivial⟩, ?_⟩
      rcases Decidable.em (X = Y) with rfl | hXY
      · simp only [↓reduceIte]; exact opsNoCapture_nil φ
      · simp only [hXY, ↓reduceIte]; exact opsNoCapture_single_str h.2

/-- Renaming an unused free string variable is provably equivalent to the original formula. -/
theorem v1_renameFreeStrSO_unused_iff {Y Z : Nat} {φ : SOForm}
    (hfree : hasFreeStrSO Y φ = false) (hbnd : hasBoundStrSO Z φ = false) :
    V1Iff [] (renameFreeStrSO Y Z φ) φ :=
  v1_applyOps_congr φ [.inr (Y, Z)] [] (opsNoCapture_single_str hbnd) (opsNoCapture_nil φ) fun _ σ =>
    ⟨fun _ _ => rfl, fun X hX => by
      have hXY : X ≠ Y := fun e => by rw [e, hfree] at hX; exact Bool.noConfusion hX
      exact updateEnv_ne _ _ hXY⟩


end PNP.RSUVIsomorphism
